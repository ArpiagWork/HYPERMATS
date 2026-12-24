//! Internal hash-consing batch evaluator.
//!
//! HYPERMATS is fully self-contained: this module is the default
//! evaluator used by the dense validation loops and by the directed
//! synthesis candidate filter. It interns expression DAGs (repeated
//! subexpressions share one [`NodeId`]), evaluates many roots over
//! many input rows, and bounds memory with an explicit mark-sweep
//! garbage collector over declared live roots.
//!
//! Numerical contract: every operation is the plain `f64` operation
//! of the same name (same libm call, no FMA contraction, no
//! reassociation), so results are bit-identical to evaluating the
//! original expression tree scalar-wise. Operations without that
//! guarantee are never interned here; callers fall back to the
//! original scalar path.
//!
//! An external accelerator is optional and not bundled: it only has
//! to provide this same small surface (`Engine`, `NodeId`, `Op`,
//! `SessionId`, `Stats`) with the same bit-exact contract to replace
//! this module. Nothing in HYPERMATS requires one.

use std::collections::HashMap;

/// Operations the internal evaluator can intern bit-exactly.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    Neg,
    Abs,
    Inv,
    Sq,
    Sqrt,
    Exp,
    Expm1,
    Log,
    Log1p,
    Sin,
    Cos,
    Tanh,
    Add,
    Sub,
    Mul,
    Div,
    Pow,
    CmpEq,
    CmpNe,
    CmpGe,
    CmpLe,
    CmpGt,
    CmpLt,
    Select,
}

impl Op {
    fn arity(self) -> usize {
        match self {
            Op::Neg
            | Op::Abs
            | Op::Inv
            | Op::Sq
            | Op::Sqrt
            | Op::Exp
            | Op::Expm1
            | Op::Log
            | Op::Log1p
            | Op::Sin
            | Op::Cos
            | Op::Tanh => 1,
            Op::Select => 3,
            _ => 2,
        }
    }

    fn eval(self, a: f64, b: f64, c: f64) -> f64 {
        match self {
            Op::Neg => -a,
            Op::Abs => a.abs(),
            Op::Inv => 1.0 / a,
            Op::Sq => a * a,
            Op::Sqrt => a.sqrt(),
            Op::Exp => a.exp(),
            Op::Expm1 => a.exp_m1(),
            Op::Log => a.ln(),
            Op::Log1p => a.ln_1p(),
            Op::Sin => a.sin(),
            Op::Cos => a.cos(),
            Op::Tanh => a.tanh(),
            Op::Add => a + b,
            Op::Sub => a - b,
            Op::Mul => a * b,
            Op::Div => a / b,
            Op::Pow => a.powf(b),
            Op::CmpEq => (a == b) as u8 as f64,
            Op::CmpNe => (a != b) as u8 as f64,
            Op::CmpGe => (a >= b) as u8 as f64,
            Op::CmpLe => (a <= b) as u8 as f64,
            Op::CmpGt => (a > b) as u8 as f64,
            Op::CmpLt => (a < b) as u8 as f64,
            // Both branches are evaluated (pure DAG); a NaN condition
            // selects the first branch, an exact 0.0 the second.
            Op::Select => {
                if a == 0.0 {
                    c
                } else {
                    b
                }
            }
        }
    }
}

/// Handle to an interned node. Carries a generation so a handle to a
/// collected node can never alias a different node (no ABA).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NodeId {
    index: u32,
    generation: u32,
}

/// Handle to an evaluation session (a fixed set of input rows).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SessionId {
    index: u32,
    generation: u32,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Stats {
    pub nodes_live: u64,
    pub bytes_approx: u64,
    pub intern_calls: u64,
    pub intern_hits: u64,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct GcStats {
    pub collected: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A handle refers to a collected or never-created node/session.
    Stale,
    /// The live-node capacity limit would be exceeded.
    Capacity,
    /// Malformed request (shape, arity, or range).
    Shape,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum NodeKey {
    Var(u32),
    Const(u64),
    Op(Op, u32, u32, u32),
}

#[derive(Clone, Copy)]
enum Node {
    Var(u32),
    Const(f64),
    Op(Op, [u32; 3]),
}

struct Session {
    vars: usize,
    points: Vec<f64>,
}

pub struct Engine {
    nodes: Vec<Option<Node>>,
    generations: Vec<u32>,
    free: Vec<u32>,
    index: HashMap<NodeKey, u32>,
    sessions: Vec<Option<Session>>,
    session_generations: Vec<u32>,
    free_sessions: Vec<u32>,
    capacity: Option<usize>,
    live: u64,
    intern_calls: u64,
    intern_hits: u64,
}

impl Default for Engine {
    fn default() -> Self {
        Self::new()
    }
}

impl Engine {
    pub fn new() -> Self {
        Self::with_capacity_limit(usize::MAX)
    }

    /// Engine with a hard cap on live nodes; interning a new node
    /// beyond the cap fails with [`Error::Capacity`] (hits still work).
    pub fn with_capacity_limit(capacity: usize) -> Self {
        Engine {
            nodes: Vec::new(),
            generations: Vec::new(),
            free: Vec::new(),
            index: HashMap::new(),
            sessions: Vec::new(),
            session_generations: Vec::new(),
            free_sessions: Vec::new(),
            capacity: if capacity == usize::MAX {
                None
            } else {
                Some(capacity)
            },
            live: 0,
            intern_calls: 0,
            intern_hits: 0,
        }
    }

    fn resolve(&self, id: NodeId) -> Result<u32, Error> {
        let i = id.index as usize;
        match self.nodes.get(i) {
            Some(Some(_)) if self.generations[i] == id.generation => Ok(id.index),
            _ => Err(Error::Stale),
        }
    }

    fn intern(&mut self, key: NodeKey, node: Node) -> Result<NodeId, Error> {
        self.intern_calls += 1;
        if let Some(&i) = self.index.get(&key) {
            if self.nodes[i as usize].is_some() {
                self.intern_hits += 1;
                return Ok(NodeId {
                    index: i,
                    generation: self.generations[i as usize],
                });
            }
        }
        if let Some(cap) = self.capacity {
            if self.live as usize >= cap {
                return Err(Error::Capacity);
            }
        }
        let i = match self.free.pop() {
            Some(i) => {
                self.nodes[i as usize] = Some(node);
                i
            }
            None => {
                self.nodes.push(Some(node));
                self.generations.push(0);
                (self.nodes.len() - 1) as u32
            }
        };
        self.index.insert(key, i);
        self.live += 1;
        Ok(NodeId {
            index: i,
            generation: self.generations[i as usize],
        })
    }

    pub fn var(&mut self, i: u32) -> Result<NodeId, Error> {
        self.intern(NodeKey::Var(i), Node::Var(i))
    }

    pub fn constant(&mut self, c: f64) -> Result<NodeId, Error> {
        // Keyed by bits: -0.0 != 0.0 and NaN payloads stay distinct.
        self.intern(NodeKey::Const(c.to_bits()), Node::Const(c))
    }

    pub fn unary(&mut self, op: Op, a: NodeId) -> Result<NodeId, Error> {
        if op.arity() != 1 {
            return Err(Error::Shape);
        }
        let a = self.resolve(a)?;
        self.intern(
            NodeKey::Op(op, a, u32::MAX, u32::MAX),
            Node::Op(op, [a, u32::MAX, u32::MAX]),
        )
    }

    pub fn binary(&mut self, op: Op, a: NodeId, b: NodeId) -> Result<NodeId, Error> {
        if op.arity() != 2 {
            return Err(Error::Shape);
        }
        let (a, b) = (self.resolve(a)?, self.resolve(b)?);
        self.intern(
            NodeKey::Op(op, a, b, u32::MAX),
            Node::Op(op, [a, b, u32::MAX]),
        )
    }

    pub fn select(&mut self, cond: NodeId, a: NodeId, b: NodeId) -> Result<NodeId, Error> {
        let (cond, a, b) = (self.resolve(cond)?, self.resolve(a)?, self.resolve(b)?);
        self.intern(
            NodeKey::Op(Op::Select, cond, a, b),
            Node::Op(Op::Select, [cond, a, b]),
        )
    }

    pub fn cmp_eq(&mut self, a: NodeId, b: NodeId) -> Result<NodeId, Error> {
        self.binary(Op::CmpEq, a, b)
    }
    pub fn cmp_ne(&mut self, a: NodeId, b: NodeId) -> Result<NodeId, Error> {
        self.binary(Op::CmpNe, a, b)
    }
    pub fn cmp_ge(&mut self, a: NodeId, b: NodeId) -> Result<NodeId, Error> {
        self.binary(Op::CmpGe, a, b)
    }
    pub fn cmp_le(&mut self, a: NodeId, b: NodeId) -> Result<NodeId, Error> {
        self.binary(Op::CmpLe, a, b)
    }
    pub fn cmp_gt(&mut self, a: NodeId, b: NodeId) -> Result<NodeId, Error> {
        self.binary(Op::CmpGt, a, b)
    }
    pub fn cmp_lt(&mut self, a: NodeId, b: NodeId) -> Result<NodeId, Error> {
        self.binary(Op::CmpLt, a, b)
    }

    /// True when `id` and its whole cone are live.
    pub fn is_deep_valid(&self, id: NodeId) -> bool {
        let mut stack = vec![id];
        let mut seen = std::collections::HashSet::new();
        while let Some(cur) = stack.pop() {
            let Ok(i) = self.resolve(cur) else {
                return false;
            };
            if !seen.insert(i) {
                continue;
            }
            if let Some(Node::Op(op, children)) = self.nodes[i as usize] {
                for &child in &children[..op.arity()] {
                    stack.push(NodeId {
                        index: child,
                        generation: self.generations[child as usize],
                    });
                }
            }
        }
        true
    }

    /// Mark-sweep collection: every live node not reachable from
    /// `roots` is collected and its handles become stale. If any
    /// root is stale, nothing is collected.
    pub fn gc_collect(&mut self, roots: &[NodeId]) -> Result<GcStats, Error> {
        let mut marked = vec![false; self.nodes.len()];
        let mut stack: Vec<u32> = Vec::new();
        for &root in roots {
            stack.push(self.resolve(root)?);
        }
        while let Some(i) = stack.pop() {
            if marked[i as usize] {
                continue;
            }
            marked[i as usize] = true;
            if let Some(Node::Op(op, children)) = self.nodes[i as usize] {
                stack.extend_from_slice(&children[..op.arity()]);
            }
        }
        let mut collected = 0u64;
        for i in 0..self.nodes.len() {
            if self.nodes[i].is_some() && !marked[i] {
                self.nodes[i] = None;
                self.generations[i] = self.generations[i].wrapping_add(1);
                self.free.push(i as u32);
                self.live -= 1;
                collected += 1;
            }
        }
        if collected > 0 {
            let nodes = &self.nodes;
            self.index.retain(|_, &mut i| nodes[i as usize].is_some());
        }
        Ok(GcStats { collected })
    }

    pub fn stats(&self) -> Stats {
        Stats {
            nodes_live: self.live,
            bytes_approx: self.live * 64 + (self.index.capacity() * 32) as u64,
            intern_calls: self.intern_calls,
            intern_hits: self.intern_hits,
        }
    }

    /// Create a session over row-major `points` (`vars` per row).
    /// The third argument is reserved for optional row weights and
    /// must currently be `None`.
    pub fn create_session(
        &mut self,
        vars: usize,
        points: Vec<f64>,
        weights: Option<Vec<f64>>,
    ) -> Result<SessionId, Error> {
        if vars == 0 || points.len() % vars != 0 || weights.is_some() {
            return Err(Error::Shape);
        }
        let session = Session { vars, points };
        let i = match self.free_sessions.pop() {
            Some(i) => {
                self.sessions[i as usize] = Some(session);
                i
            }
            None => {
                self.sessions.push(Some(session));
                self.session_generations.push(0);
                (self.sessions.len() - 1) as u32
            }
        };
        Ok(SessionId {
            index: i,
            generation: self.session_generations[i as usize],
        })
    }

    pub fn close_session(&mut self, id: SessionId) {
        let i = id.index as usize;
        if self.sessions.get(i).map_or(false, |s| s.is_some())
            && self.session_generations[i] == id.generation
        {
            self.sessions[i] = None;
            self.session_generations[i] = self.session_generations[i].wrapping_add(1);
            self.free_sessions.push(id.index);
        }
    }

    fn session(&self, id: SessionId) -> Result<&Session, Error> {
        let i = id.index as usize;
        match self.sessions.get(i) {
            Some(Some(s)) if self.session_generations[i] == id.generation => Ok(s),
            _ => Err(Error::Stale),
        }
    }

    /// Evaluate `roots` over every row of the session.
    /// Output is root-major: `out[root * rows + row]`.
    pub fn eval_batch(
        &self,
        session: SessionId,
        roots: &[NodeId],
        out: &mut [f64],
    ) -> Result<(), Error> {
        let rows = self.session(session)?.points.len() / self.session(session)?.vars;
        self.eval_batch_range(session, roots, 0, rows, out)
    }

    /// Evaluate `roots` over rows `[start, end)` of the session.
    /// Output is root-major over the range.
    pub fn eval_batch_range(
        &self,
        session: SessionId,
        roots: &[NodeId],
        start: usize,
        end: usize,
        out: &mut [f64],
    ) -> Result<(), Error> {
        let session = self.session(session)?;
        let rows = session.points.len() / session.vars;
        if start > end || end > rows || out.len() != roots.len() * (end - start) {
            return Err(Error::Shape);
        }
        let mut root_idx = Vec::with_capacity(roots.len());
        for &root in roots {
            root_idx.push(self.resolve(root)?);
        }
        // Postorder of the shared cone, computed once per batch:
        // shared subexpressions are evaluated once per row.
        let mut order: Vec<u32> = Vec::new();
        let mut seen = vec![false; self.nodes.len()];
        let mut stack: Vec<(u32, bool)> = root_idx.iter().map(|&r| (r, false)).collect();
        while let Some((i, expanded)) = stack.pop() {
            if expanded {
                order.push(i);
                continue;
            }
            if seen[i as usize] {
                continue;
            }
            seen[i as usize] = true;
            stack.push((i, true));
            if let Some(Node::Op(op, children)) = self.nodes[i as usize] {
                for &child in &children[..op.arity()] {
                    if self.nodes[child as usize].is_none() {
                        return Err(Error::Stale);
                    }
                    stack.push((child, false));
                }
            }
        }
        let width = end - start;
        let mut values = vec![0.0f64; self.nodes.len()];
        for row in start..end {
            let point = &session.points[row * session.vars..(row + 1) * session.vars];
            for &i in &order {
                values[i as usize] = match self.nodes[i as usize] {
                    Some(Node::Var(v)) => point.get(v as usize).copied().unwrap_or(f64::NAN),
                    Some(Node::Const(c)) => c,
                    Some(Node::Op(op, children)) => op.eval(
                        values[children[0] as usize],
                        if op.arity() > 1 {
                            values[children[1] as usize]
                        } else {
                            0.0
                        },
                        if op.arity() > 2 {
                            values[children[2] as usize]
                        } else {
                            0.0
                        },
                    ),
                    None => return Err(Error::Stale),
                };
            }
            for (r, &root) in root_idx.iter().enumerate() {
                out[r * width + (row - start)] = values[root as usize];
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hash_consing_and_bit_exact_batch() {
        let mut e = Engine::new();
        let x = e.var(0).unwrap();
        let three = e.constant(3.0).unwrap();
        let a = e.binary(Op::Pow, x, three).unwrap();
        let b = e.binary(Op::Pow, x, three).unwrap();
        assert_eq!(a, b);
        assert!(e.stats().intern_hits >= 1);
        let s = e
            .create_session(1, vec![2.0, -0.0, f64::NAN, f64::INFINITY], None)
            .unwrap();
        let mut out = vec![0.0; 4];
        e.eval_batch(s, &[a], &mut out).unwrap();
        for (got, input) in out.iter().zip([2.0, -0.0, f64::NAN, f64::INFINITY]) {
            assert_eq!(got.to_bits(), input.powf(3.0).to_bits());
        }
        e.close_session(s);
        assert_eq!(e.eval_batch(s, &[a], &mut out), Err(Error::Stale));
    }

    #[test]
    fn gc_makes_handles_stale_without_aliasing() {
        let mut e = Engine::with_capacity_limit(4);
        let x = e.var(0).unwrap();
        let keep = e.unary(Op::Exp, x).unwrap();
        let drop_me = e.unary(Op::Sin, x).unwrap();
        let g = e.gc_collect(&[keep]).unwrap();
        assert_eq!(g.collected, 1);
        assert!(e.is_deep_valid(keep));
        assert!(!e.is_deep_valid(drop_me));
        // Re-interning the collected node yields a fresh handle.
        let again = e.unary(Op::Sin, x).unwrap();
        assert_ne!(again, drop_me);
        assert!(e.is_deep_valid(again));
    }

    #[test]
    fn capacity_limit_rejects_new_nodes_but_not_hits() {
        let mut e = Engine::with_capacity_limit(2);
        let x = e.var(0).unwrap();
        let _ = e.unary(Op::Exp, x).unwrap();
        assert_eq!(e.unary(Op::Sin, x), Err(Error::Capacity));
        assert!(e.unary(Op::Exp, x).is_ok());
    }
}
