//! Pool persistente de NodeId del evaluador interno para las rutas reales de
//! descubrimiento (síntesis dirigida por niveles de tamaño =
//! "generaciones" de candidatas).
//!
//! Diseño:
//! * Un solo `Engine` vive en `Biblioteca`, entre hotspots, candidatas
//!   y repos: los átomos y subexpresiones recurrentes se internan una
//!   vez (hash-consing) y las candidatas de cada nivel se construyen
//!   en O(1) desde los NodeId de sus hijos, sin clonar árboles Expr
//!   para evaluar ni re-internar el cono.
//! * Memoria acotada: `max_nodes` duro en el Engine; GC mark-sweep
//!   (`gc_collect`) con raíces vivas declaradas (niveles retenidos)
//!   cuando `nodes_live` supera el umbral. Handles no declarados
//!   quedan stale (generación+1, sin ABA): nunca resuelven a otro nodo.
//! * Trayectoria idéntica: el filtro por muestra clasifica en el
//!   mismo orden y con los mismos umbrales que la ruta escalar
//!   original (primera fila que falla decide dominio vs muestra);
//!   solo cambia que los valores se calculan por lote (eval_batch,
//!   bit-idéntico para las ops soportadas). Ops sin equivalente
//!   bit-exacto en el evaluador interno (Cbrt/Tan/Asin/Acos/Atan/Atanh/Erf/Erfc/
//!   Lgamma/Digamma/Ncdf/Max/Min/Beta/Hypot) se abstienen: NodeId
//!   None y evaluación escalar original. Descomponerlas (p. ej.
//!   Hypot -> sqrt(a*a+b*b), Max -> Select) NO es bit-idéntico
//!   (overflow, payloads NaN, -0.0) y cambiaría la trayectoria.
//! * Sin unsafe.
use super::real::{Bin, Expr, Un};
use crate::evaluator::{Engine, NodeId, Op, SessionId};

/// Tope duro de nodos vivos en el Engine del pool.
pub const POOL_MAX_NODES: usize = 262_144;
/// GC cuando los vivos superan este umbral (con raíces declaradas).
pub const POOL_GC_THRESHOLD: u64 = 65_536;

#[derive(Default, Clone, Copy, Debug)]
pub struct PoolStats {
    pub intern_expr_calls: u64,
    pub abstenciones_op: u64,
    pub capacidad_rechazos: u64,
    pub lotes: u64,
    pub raices_lote: u64,
    pub gc_ciclos: u64,
    pub gc_recolectados: u64,
}

pub struct NodePool {
    engine: Engine,
    pub stats: PoolStats,
}

impl Default for NodePool {
    fn default() -> Self {
        Self::nuevo()
    }
}

fn op_un(op: Un) -> Option<Op> {
    Some(match op {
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
    })
}

fn op_bin(op: Bin) -> Option<Op> {
    Some(match op {
        Bin::Add => Op::Add,
        Bin::Sub => Op::Sub,
        Bin::Mul => Op::Mul,
        Bin::Div => Op::Div,
        Bin::Pow => Op::Pow,
        Bin::Max | Bin::Min | Bin::Beta | Bin::Hypot | Bin::Atan2 => return None,
    })
}

impl NodePool {
    pub fn nuevo() -> Self {
        NodePool {
            engine: Engine::with_capacity_limit(POOL_MAX_NODES),
            stats: PoolStats::default(),
        }
    }

    /// Interna un Expr completo (átomos del hotspot, subárboles
    /// propios). Recorre el árbol una vez; los subárboles ya
    /// internados en hotspots/repos anteriores son hits.
    /// None = abstención (op no soportada o capacidad): el llamante
    /// usa la ruta escalar original, trayectoria intacta.
    pub fn intern_expr(&mut self, e: &Expr) -> Option<NodeId> {
        self.stats.intern_expr_calls += 1;
        self.intern_rec(e)
    }

    fn intern_rec(&mut self, e: &Expr) -> Option<NodeId> {
        let r = match e {
            Expr::Var(i) => self.engine.var(*i as u32),
            Expr::Const(c) => self.engine.constant(*c),
            Expr::Un(op, a) => {
                let mop = op_un(*op)?;
                let na = self.intern_rec(a)?;
                self.engine.unary(mop, na)
            }
            Expr::Bin(op, a, b) => {
                let mop = op_bin(*op)?;
                let na = self.intern_rec(a)?;
                let nb = self.intern_rec(b)?;
                self.engine.binary(mop, na, nb)
            }
        };
        match r {
            Ok(id) => Some(id),
            Err(_) => {
                self.stats.capacidad_rechazos += 1;
                None
            }
        }
    }

    /// Candidata de un nivel desde los NodeId de los hijos: O(1),
    /// sin clonar Expr ni re-internar el cono. None si la op no es
    /// bit-exacta en el evaluador interno o algún hijo se abstuvo.
    pub fn unary_node(&mut self, op: Un, a: Option<NodeId>) -> Option<NodeId> {
        let mop = match op_un(op) {
            Some(m) => m,
            None => {
                self.stats.abstenciones_op += 1;
                return None;
            }
        };
        let na = a?;
        match self.engine.unary(mop, na) {
            Ok(id) => Some(id),
            Err(_) => {
                self.stats.capacidad_rechazos += 1;
                None
            }
        }
    }

    pub fn binary_node(&mut self, op: Bin, a: Option<NodeId>, b: Option<NodeId>) -> Option<NodeId> {
        let mop = match op_bin(op) {
            Some(m) => m,
            None => {
                self.stats.abstenciones_op += 1;
                return None;
            }
        };
        let (na, nb) = (a?, b?);
        match self.engine.binary(mop, na, nb) {
            Ok(id) => Some(id),
            Err(_) => {
                self.stats.capacidad_rechazos += 1;
                None
            }
        }
    }

    /// Sesión de muestra para un hotspot (xs fijas entre niveles).
    pub fn sesion_muestra(&mut self, nv: usize, xs: &[Vec<f64>]) -> Option<SessionId> {
        let points: Vec<f64> = xs.iter().flat_map(|x| x.iter().copied()).collect();
        self.engine.create_session(nv, points, None).ok()
    }

    pub fn cerrar_sesion(&mut self, s: SessionId) {
        self.engine.close_session(s);
    }

    /// Evalúa raíces por lote sobre la muestra. Salida raíz-mayor
    /// `out[r * filas + fila]`, bit-idéntica a `Expr::eval_f64`
    /// para ops soportadas. None ante cualquier error (el llamante
    /// cae a la ruta escalar sin cambiar decisiones).
    pub fn eval_lote(
        &mut self,
        s: SessionId,
        roots: &[NodeId],
        filas: usize,
        out: &mut Vec<f64>,
    ) -> bool {
        out.clear();
        out.resize(roots.len() * filas, 0.0);
        if roots.is_empty() {
            return true;
        }
        self.stats.lotes += 1;
        self.stats.raices_lote += roots.len() as u64;
        self.engine.eval_batch(s, roots, out).is_ok()
    }

    /// Evalúa raíces solo sobre filas `[start, end)` de la sesión
    /// de muestra (filtro por etapas con poda temprana: casi toda
    /// candidata muere en la primera fila; evaluar las 13 de todas
    /// era ~13x trabajo inútil). Salida raíz-mayor del rango,
    /// bit-idéntica a eval_lote. false ante error (fallback escalar).
    pub fn eval_lote_rango(
        &mut self,
        s: SessionId,
        roots: &[NodeId],
        start: usize,
        end: usize,
        out: &mut Vec<f64>,
    ) -> bool {
        out.clear();
        out.resize(roots.len() * (end - start), 0.0);
        if roots.is_empty() || start >= end {
            return true;
        }
        self.stats.lotes += 1;
        self.stats.raices_lote += roots.len() as u64;
        self.engine
            .eval_batch_range(s, roots, start, end, out)
            .is_ok()
    }

    /// GC acotado: solo si los vivos superan el umbral; raíces
    /// declaradas = niveles retenidos por la búsqueda. Devuelve
    /// recolectados. Si una raíz declarada estuviera stale (bug del
    /// llamante), gc_collect erra sin recolectar nada: se registra
    /// y se sigue (los NodeId siguen siendo válidos o stale
    /// detectables, nunca alias de otro nodo).
    pub fn gc_si_excede(&mut self, raices_vivas: &[NodeId]) -> u64 {
        if self.engine.stats().nodes_live <= POOL_GC_THRESHOLD {
            return 0;
        }
        match self.engine.gc_collect(raices_vivas) {
            Ok(g) => {
                self.stats.gc_ciclos += 1;
                self.stats.gc_recolectados += g.collected;
                g.collected
            }
            Err(_) => 0,
        }
    }

    pub fn engine_stats(&self) -> crate::evaluator::Stats {
        self.engine.stats()
    }

    pub fn is_valid(&self, id: NodeId) -> bool {
        self.engine.is_deep_valid(id)
    }
}
