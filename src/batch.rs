//! Puente del evaluador interno a las rutas reales de
//! descubrimiento. Sustituye la
//! evaluación recursiva `A::eval` (que asigna `Box<Expr>` por nodo y
//! por punto) en los bucles densos del pipeline `procesar_repo`:
//! validación densa exacta (20.000 puntos), escaneo de dominios
//! inferidos (2.001) y puerta densa de aproximación (20.001).
//!
//! Contrato de trayectoria: mismos puntos, mismo orden de reducción,
//! mismas decisiones. Solo se internan operaciones cuyo resultado
//! en el evaluador interno es bit-idéntico al de `A::eval`/`Expr::eval_f64` (misma
//! llamada libm f64, sin FMA ni reasociación). Todo lo demás
//! (Cbrt/Tan/Asin/Acos/Atan/Atanh/Erf/Erfc/Lgamma/Digamma/Ncdf,
//! Max/Min/Hypot/Beta) devuelve `None` y el llamante usa la ruta
//! original intacta: fallback declarado, nunca aproximación.
//!
//! `Sel(cond,a,b)` -> `Select(cond_node,a,b)`: El evaluador interno evalúa ambas
//! ramas (DAG puro, sin efectos) y devuelve los bits de la elegida;
//! el original cortocircuita. Divergencia solo en coste, no en bits,
//! incluidos NaN/-0/∞ de la rama no elegida.
//!
//! El `Engine` es persistente entre candidatas y repos (hash-consing:
//! subárboles repetidos son hits, NodeId reutilizados entre
//! generaciones de candidatas). Memoria acotada: GC completo sin
//! raíces declaradas al superar el techo de nodos vivos; los
//! NodeId no se conservan entre lotes, así que nada queda stale.

use crate::breakthrough::extractor_completo::{Cond, A};
use crate::breakthrough::real::{Bin, Expr, Un};
use crate::evaluator::{Engine, NodeId, Op};

/// Techo de nodos vivos antes de GC (memoria acotada declarada).
pub const TECHO_NODOS_VIVOS: u64 = 200_000;

#[derive(Clone, Copy, Debug, Default)]
pub struct BatchStats {
    pub lotes: u64,
    pub filas: u64,
    pub raices: u64,
    pub fallbacks: u64,
    pub gcs: u64,
}

pub struct BatchEvaluator {
    engine: Engine,
    pub stats: BatchStats,
}

impl Default for BatchEvaluator {
    fn default() -> Self {
        Self::nuevo()
    }
}

impl BatchEvaluator {
    pub fn nuevo() -> Self {
        Self {
            engine: Engine::new(),
            stats: BatchStats::default(),
        }
    }

    pub fn nodos_vivos(&self) -> u64 {
        self.engine.stats().nodes_live
    }
    pub fn bytes_aprox(&self) -> u64 {
        self.engine.stats().bytes_approx
    }
    pub fn intern_hits(&self) -> u64 {
        self.engine.stats().intern_hits
    }
    pub fn intern_calls(&self) -> u64 {
        self.engine.stats().intern_calls
    }

    fn un(&mut self, op: Un, a: NodeId) -> Option<NodeId> {
        let mop = match op {
            Un::Neg => Op::Neg,
            Un::Abs => Op::Abs,
            Un::Inv => Op::Inv,
            Un::Sqr => Op::Sq,
            Un::Sqrt => Op::Sqrt,
            Un::Exp => Op::Exp,
            Un::Expm1 => Op::Expm1,
            Un::Log => Op::Log,
            Un::Log1p => Op::Log1p,
            Un::Sin => Op::Sin,
            Un::Cos => Op::Cos,
            Un::Tanh => Op::Tanh,
            // Sin equivalente bit-idéntico en the internal evaluator: fallback.
            Un::Cbrt
            | Un::Tan
            | Un::Asin
            | Un::Acos
            | Un::Atan
            | Un::Atanh
            | Un::Erf
            | Un::Erfc
            | Un::Lgamma
            | Un::Digamma
            | Un::Ncdf
            | Un::Sinh
            | Un::Cosh
            | Un::Asinh
            | Un::Acosh
            | Un::Log2
            | Un::Log10
            | Un::Exp2 => return None,
        };
        self.engine.unary(mop, a).ok()
    }

    fn bin(&mut self, op: Bin, a: NodeId, b: NodeId) -> Option<NodeId> {
        let mop = match op {
            Bin::Add => Op::Add,
            Bin::Sub => Op::Sub,
            Bin::Mul => Op::Mul,
            Bin::Div => Op::Div,
            Bin::Pow => Op::Pow,
            // Max/Min/Hypot/Beta: sin op bit-idéntica en el evaluador interno.
            Bin::Max | Bin::Min | Bin::Hypot | Bin::Beta | Bin::Atan2 => return None,
        };
        self.engine.binary(mop, a, b).ok()
    }

    fn intern_cond(&mut self, c: &Cond) -> Option<NodeId> {
        match c {
            Cond::Const(b) => self.engine.constant(if *b { 1.0 } else { 0.0 }).ok(),
            Cond::Cmp(op, a, b) => {
                let (na, nb) = (self.intern_a(a)?, self.intern_a(b)?);
                match *op {
                    "==" => self.engine.cmp_eq(na, nb),
                    "!=" => self.engine.cmp_ne(na, nb),
                    ">=" => self.engine.cmp_ge(na, nb),
                    "<=" => self.engine.cmp_le(na, nb),
                    ">" => self.engine.cmp_gt(na, nb),
                    _ => self.engine.cmp_lt(na, nb),
                }
                .ok()
            }
            // Valores cond exactos 0.0/1.0: And=Mul, Or=Select(a,1,b),
            // Not=Select(a,0,1). Bits idénticos a &&/||/! originales.
            Cond::And(a, b) => {
                let (na, nb) = (self.intern_cond(a)?, self.intern_cond(b)?);
                self.engine.binary(Op::Mul, na, nb).ok()
            }
            Cond::Or(a, b) => {
                let (na, nb) = (self.intern_cond(a)?, self.intern_cond(b)?);
                let uno = self.engine.constant(1.0).ok()?;
                self.engine.select(na, uno, nb).ok()
            }
            Cond::Not(a) => {
                let na = self.intern_cond(a)?;
                let cero = self.engine.constant(0.0).ok()?;
                let uno = self.engine.constant(1.0).ok()?;
                self.engine.select(na, cero, uno).ok()
            }
            Cond::EsNan(a) => {
                let na = self.intern_a(a)?;
                self.engine.cmp_ne(na, na).ok()
            }
            Cond::EsInf(a) => {
                let na = self.intern_a(a)?;
                let abs = self.engine.unary(Op::Abs, na).ok()?;
                let inf = self.engine.constant(f64::INFINITY).ok()?;
                self.engine.cmp_eq(abs, inf).ok()
            }
            Cond::EsFinito(a) => {
                let nan = self.intern_cond(&Cond::EsNan(a.clone()))?;
                let inf = self.intern_cond(&Cond::EsInf(a.clone()))?;
                let uno = self.engine.constant(1.0).ok()?;
                let alguno = self.engine.select(nan, uno, inf).ok()?;
                let cero = self.engine.constant(0.0).ok()?;
                self.engine.select(alguno, cero, uno).ok()
            }
        }
    }

    pub fn intern_a(&mut self, a: &A) -> Option<NodeId> {
        match a {
            A::Var(i) => self.engine.var(*i as u32).ok(),
            A::Const(c) => self.engine.constant(*c).ok(),
            A::Un(op, x) => {
                let nx = self.intern_a(x)?;
                self.un(*op, nx)
            }
            A::Bin(op, x, y) => {
                let (nx, ny) = (self.intern_a(x)?, self.intern_a(y)?);
                self.bin(*op, nx, ny)
            }
            A::Sel(c, x, y) => {
                let nc = self.intern_cond(c)?;
                let (nx, ny) = (self.intern_a(x)?, self.intern_a(y)?);
                self.engine.select(nc, nx, ny).ok()
            }
        }
    }

    pub fn intern_expr(&mut self, e: &Expr) -> Option<NodeId> {
        match e {
            Expr::Var(i) => self.engine.var(*i as u32).ok(),
            Expr::Const(c) => self.engine.constant(*c).ok(),
            Expr::Un(op, x) => {
                let nx = self.intern_expr(x)?;
                self.un(*op, nx)
            }
            Expr::Bin(op, x, y) => {
                let (nx, ny) = (self.intern_expr(x)?, self.intern_expr(y)?);
                self.bin(*op, nx, ny)
            }
        }
    }

    /// Evalúa `arboles` sobre `puntos` (fila-mayor, `nvars` por fila).
    /// Salida raíz-mayor: `out[r * filas + i]`. `None` si algún árbol
    /// usa una operación sin equivalente bit-idéntico o el evaluador
    /// rechaza la forma: el llamante cae a la ruta original.
    pub fn eval_lote_a(
        &mut self,
        arboles: &[&A],
        puntos: &[f64],
        nvars: usize,
    ) -> Option<Vec<f64>> {
        let vars = nvars.max(1);
        if puntos.len() % vars != 0 || arboles.is_empty() {
            self.stats.fallbacks += 1;
            return None;
        }
        let filas = puntos.len() / vars;
        let mut raices = Vec::with_capacity(arboles.len());
        for a in arboles {
            match self.intern_a(a) {
                Some(id) => raices.push(id),
                None => {
                    self.stats.fallbacks += 1;
                    return None;
                }
            }
        }
        self.eval_raices(&raices, puntos, vars, filas)
    }

    pub fn eval_lote_expr(
        &mut self,
        exprs: &[&Expr],
        puntos: &[f64],
        nvars: usize,
    ) -> Option<Vec<f64>> {
        let vars = nvars.max(1);
        if puntos.len() % vars != 0 || exprs.is_empty() {
            self.stats.fallbacks += 1;
            return None;
        }
        let filas = puntos.len() / vars;
        let mut raices = Vec::with_capacity(exprs.len());
        for e in exprs {
            match self.intern_expr(e) {
                Some(id) => raices.push(id),
                None => {
                    self.stats.fallbacks += 1;
                    return None;
                }
            }
        }
        self.eval_raices(&raices, puntos, vars, filas)
    }

    fn eval_raices(
        &mut self,
        raices: &[NodeId],
        puntos: &[f64],
        vars: usize,
        filas: usize,
    ) -> Option<Vec<f64>> {
        let sesion = self
            .engine
            .create_session(vars, puntos.to_vec(), None)
            .ok()?;
        let mut out = vec![0.0f64; raices.len() * filas];
        let r = self.engine.eval_batch(sesion, raices, &mut out);
        self.engine.close_session(sesion);
        if r.is_err() {
            self.stats.fallbacks += 1;
            return None;
        }
        self.stats.lotes += 1;
        self.stats.filas += filas as u64;
        self.stats.raices += raices.len() as u64;
        // Memoria acotada: sin NodeId retenidos entre lotes, el GC
        // completo sin raíces es seguro y conserva el hash-consing
        // solo hasta el techo declarado.
        if self.engine.stats().nodes_live > TECHO_NODOS_VIVOS {
            let _ = self.engine.gc_collect(&[]);
            self.stats.gcs += 1;
        }
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn arbol() -> A {
        // (x^3 + sin(y)) / (1 + exp(-x)) con Sel de guarda
        let x = A::Var(0);
        let y = A::Var(1);
        let num = A::Bin(
            Bin::Add,
            Box::new(A::Bin(
                Bin::Pow,
                Box::new(x.clone()),
                Box::new(A::Const(3.0)),
            )),
            Box::new(A::Un(Un::Sin, Box::new(y))),
        );
        let den = A::Bin(
            Bin::Add,
            Box::new(A::Const(1.0)),
            Box::new(A::Un(
                Un::Exp,
                Box::new(A::Un(Un::Neg, Box::new(x.clone()))),
            )),
        );
        A::Sel(
            Box::new(Cond::Cmp(">", x, A::Const(0.0))),
            Box::new(A::Bin(
                Bin::Div,
                Box::new(num.clone()),
                Box::new(den.clone()),
            )),
            Box::new(A::Bin(Bin::Div, Box::new(num), Box::new(den))),
        )
    }

    #[test]
    fn lote_bit_identico_a_eval_original() {
        let a = arbol();
        let mut puntos = Vec::new();
        for i in 0..5000 {
            puntos.push(-2.0 + 4.0 * (i % 977) as f64 / 977.0);
            puntos.push(-3.0 + 6.0 * (i % 613) as f64 / 613.0);
        }
        // Hostiles: NaN, -0, inf en ambas variables.
        puntos.extend_from_slice(&[f64::NAN, 1.0, -0.0, f64::INFINITY, 1e308, -1e308]);
        let mut ev = BatchEvaluator::nuevo();
        let out = ev.eval_lote_a(&[&a], &puntos, 2).expect("soportado");
        for (i, par) in puntos.chunks_exact(2).enumerate() {
            let esperado = a.eval(par);
            assert_eq!(
                out[i].to_bits(),
                esperado.to_bits(),
                "fila {i} {par:?}: lote={} original={}",
                out[i],
                esperado
            );
        }
    }

    #[test]
    fn fallback_declarado_sin_equivalente() {
        let a = A::Un(Un::Tan, Box::new(A::Var(0)));
        let mut ev = BatchEvaluator::nuevo();
        assert!(ev.eval_lote_a(&[&a], &[0.5, 1.0], 1).is_none());
        assert_eq!(ev.stats.fallbacks, 1);
        let h = A::Bin(Bin::Hypot, Box::new(A::Var(0)), Box::new(A::Var(1)));
        assert!(ev.eval_lote_a(&[&h], &[3.0, 4.0], 2).is_none());
    }

    #[test]
    fn reutilizacion_nodeid_entre_lotes() {
        let a = arbol();
        let mut ev = BatchEvaluator::nuevo();
        let p: Vec<f64> = (0..200).flat_map(|i| [i as f64 / 100.0, 0.5]).collect();
        ev.eval_lote_a(&[&a], &p, 2).unwrap();
        let (calls1, hits1) = (ev.intern_calls(), ev.intern_hits());
        ev.eval_lote_a(&[&a], &p, 2).unwrap();
        // Segundo lote: todo el árbol ya internado -> hits, 0 nodos nuevos.
        assert!(ev.intern_hits() > hits1);
        assert_eq!(ev.intern_calls() - calls1, ev.intern_hits() - hits1);
    }
}
