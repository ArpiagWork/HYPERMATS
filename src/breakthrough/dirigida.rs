//! APROX12: busqueda dirigida de identidades segun la estructura y el
//! coste del problema real, en el nucleo unificado (extraccion +
//! reformulacion + certificacion de identidades APROX11 integrada).
//!
//! Sustituye la enumeracion masiva indiscriminada (APROX10/11: 558.815
//! expresiones generadas a tam=6, 3.000.002 a tam=7, sin mirar ningun
//! problema) por sintesis guiada por el objetivo:
//!
//! 1. Poda deductiva por coste (branch-and-bound): solo se generan
//!    candidatas cuyo coste parcial ya es < coste del subarbol caro
//!    (hotspot) que se quiere abaratar; coste aditivo positivo => poda
//!    sound, ninguna candidata util se pierde por esta via.
//! 2. Poda por clase de equivalencia: deduplicacion por forma normal
//!    (certificacion::forma_normal) antes de evaluar/certificar.
//! 3. Poda por dominio: candidata no finita donde el original es finito
//!    en la muestra, o precondicion de expansion no demostrable por
//!    rango intervalar, se descarta sin certificar.
//! 4. Operadores restringidos a los presentes en el hotspot mas sus
//!    inversos matematicos; atomos = subarboles propios del hotspot,
//!    la variable y constantes presentes (reutilizacion estructural).
//! 5. Composicion bidireccional: (a) hacia atras/goal-directed: sintesis
//!    de formas mas baratas equivalentes al hotspot; (b) hacia adelante:
//!    expansion por pares inversos (exp∘log, log∘exp, sqr∘sqrt,
//!    sqrt∘sqr, inv∘inv) con precondicion de rango, seguida de
//!    reformulacion; el resultado solo se acepta si el certificador
//!    exacto APROX11 lo certifica contra el original.
//! 6. Reutilizacion de identidades certificadas: biblioteca persistente
//!    entre candidatas y repositorios, clave = forma normal de la cara;
//!    un acierto evita repetir la busqueda.
//!
//! Aceptacion: SOLO certificado exacto (forma normal comun +
//! obligaciones de dominio intervalares). La muestra densa es filtro
//! barato, nunca garantia. Sin reconocedores por funcion/repo/familia
//! ni soluciones aportadas: las candidatas las genera el motor desde la
//! estructura del objetivo.
use super::certificacion::{certificar_exacta, forma_normal, forma_normal_bin, forma_normal_un};
use super::identidades::{mostrar, rango};
use super::nodepool::NodePool;
use super::real::{Bin, Expr, Un};
use super::simbolico::{coste, reformular};
use crate::evaluator::NodeId;
use std::collections::{HashMap, HashSet};

#[derive(Default, Clone, Debug)]
pub struct InformeDirigida {
    pub hotspots: usize,
    pub generadas: usize,
    pub podadas_coste: usize,
    pub podadas_clase: usize,
    pub podadas_dominio: usize,
    pub filtradas_muestra: usize,
    pub intentos_certificacion: usize,
    pub certificadas: usize,
    pub expansiones: usize,
    pub reutilizadas_cache: usize,
    pub pasos: Vec<String>,
    /// Guardas de rango exigidas por pasos que eliminan libm cara
    /// (p. ej. hypot -> sqrt(a*a+b*b)): la identidad es exacta en
    /// reales, pero en f64 exige fallback fuera de rango.
    pub guardas: Vec<String>,
    pub coste_antes: u64,
    pub coste_despues: u64,
    /// Telemetría del pool NodeId persistente :
    /// nodos vivos al cerrar, hits de internado acumulados del pool
    /// y recolectados por GC acotado acumulados.
    pub pool_nodos_vivos: u64,
    pub pool_intern_hits: u64,
    pub pool_gc_recolectados: u64,
}

/// Biblioteca de identidades certificadas reutilizable entre candidatas
/// y repositorios: forma_normal(cara) -> barata certificada.
#[derive(Default)]
pub struct Biblioteca {
    /// Clave = forma_normal estructural (antes mostrar(forma_normal)
    /// String formateada por consulta). Igualdad eq_mostrar.
    mapa: HashMap<ClaveBib, Expr>,
    /// Sintesis ya fallidas (forma+dominio+tamano bib): no repetir
    /// busquedas caras identicas entre rondas/repos.
    fallidas: HashSet<String>,
    /// Pares (cara original, barata) para composicion por
    /// sustitucion: la clave forma_normal ya expandio p. ej.
    /// hypot(x,y) a sqrt(sqr(x)+sqr(y)), perdiendo el patron.
    patrones: Vec<(Expr, Expr)>,
    /// Pool NodeId del evaluador interno persistente entre hotspots/candidatas/repos:
    /// reutilización estructural entre generaciones de candidatas
    /// con memoria acotada (ver nodepool.rs).
    pub pool: NodePool,
}
impl Biblioteca {
    pub fn nueva() -> Self {
        Self::default()
    }
    pub fn len(&self) -> usize {
        self.mapa.len()
    }
}
/// Clave estructural de biblioteca: Hash/Eq = semantica mostrar()
/// (Const por bits salvo NaN unificado), sin formatear Strings.
struct ClaveBib(Expr);
impl PartialEq for ClaveBib {
    fn eq(&self, o: &Self) -> bool {
        expr_eq_mostrar(&self.0, &o.0)
    }
}
impl Eq for ClaveBib {}
impl std::hash::Hash for ClaveBib {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        fn rec<H: std::hash::Hasher>(e: &Expr, h: &mut H) {
            use std::hash::Hash as _;
            match e {
                Expr::Var(i) => {
                    0u8.hash(h);
                    i.hash(h);
                }
                Expr::Const(c) => {
                    1u8.hash(h);
                    (if c.is_nan() {
                        f64::NAN.to_bits()
                    } else {
                        c.to_bits()
                    })
                    .hash(h);
                }
                Expr::Un(op, a) => {
                    2u8.hash(h);
                    op.hash(h);
                    rec(a, h);
                }
                Expr::Bin(op, a, b) => {
                    3u8.hash(h);
                    op.hash(h);
                    rec(a, h);
                    rec(b, h);
                }
            }
        }
        rec(&self.0, h)
    }
}

/// Internado estructural de Expr: id u32 por arbol distinto, clave
/// (op, ids hijos) sin Strings. Igualdad = la de mostrar(): Const
/// por bits salvo NaN unificado (-0 != 0; todo NaN imprime "NaN").
/// Sustituye HashSet<String> de mostrar(forma_normal(e)) por
/// candidata generada (asignacion + formato por candidata).
#[derive(Default)]
struct InternadorExpr {
    mapa: HashMap<ClaveExpr, u32>,
    /// Inverso id -> clave, para reconstruir la forma_normal de
    /// una entrada retenida sin retener el arbol por candidata
    /// (memoria: nivel completo con formas costaba +20 MB RSS).
    nodos: Vec<ClaveExpr>,
}
#[derive(PartialEq, Eq, Hash, Clone, Copy)]
enum ClaveExpr {
    Var(u8),
    Const(u64),
    Un(Un, u32),
    Bin(Bin, u32, u32),
}
impl InternadorExpr {
    fn internar(&mut self, e: &Expr) -> u32 {
        let clave = match e {
            Expr::Var(i) => ClaveExpr::Var(*i),
            Expr::Const(c) => ClaveExpr::Const(if c.is_nan() {
                f64::NAN.to_bits()
            } else {
                c.to_bits()
            }),
            Expr::Un(op, a) => {
                let ia = self.internar(a);
                ClaveExpr::Un(*op, ia)
            }
            Expr::Bin(op, a, b) => {
                let ia = self.internar(a);
                let ib = self.internar(b);
                ClaveExpr::Bin(*op, ia, ib)
            }
        };
        match self.mapa.get(&clave) {
            Some(&id) => id,
            None => {
                let id = self.mapa.len() as u32;
                self.mapa.insert(clave, id);
                self.nodos.push(clave);
                id
            }
        }
    }
    /// Reconstruye el Expr internado (Const NaN canonico: misma
    /// clase eq_mostrar que el original).
    fn reconstruir(&self, id: u32) -> Expr {
        match self.nodos[id as usize] {
            ClaveExpr::Var(i) => Expr::Var(i),
            ClaveExpr::Const(bits) => Expr::Const(f64::from_bits(bits)),
            ClaveExpr::Un(op, a) => Expr::Un(op, Box::new(self.reconstruir(a))),
            ClaveExpr::Bin(op, a, b) => Expr::Bin(
                op,
                Box::new(self.reconstruir(a)),
                Box::new(self.reconstruir(b)),
            ),
        }
    }
}
/// Igualdad con semantica mostrar() (para dedup sin Strings).
fn expr_eq_mostrar(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Var(i), Expr::Var(j)) => i == j,
        (Expr::Const(c), Expr::Const(d)) => {
            (c.is_nan() && d.is_nan()) || c.to_bits() == d.to_bits()
        }
        (Expr::Un(o1, x), Expr::Un(o2, y)) => o1 == o2 && expr_eq_mostrar(x, y),
        (Expr::Bin(o1, x1, y1), Expr::Bin(o2, x2, y2)) => {
            o1 == o2 && expr_eq_mostrar(x1, x2) && expr_eq_mostrar(y1, y2)
        }
        _ => false,
    }
}
fn contar_hypot(e: &Expr) -> usize {
    // Antes: format!("{e:?}").matches("Hypot").count() por llamada.
    match e {
        Expr::Bin(Bin::Hypot, a, b) => 1 + contar_hypot(a) + contar_hypot(b),
        Expr::Un(_, a) => contar_hypot(a),
        Expr::Bin(_, a, b) => contar_hypot(a) + contar_hypot(b),
        _ => 0,
    }
}
/// Coste del operador solo (tabla de simbolico::coste): permite
/// podar por coste ANTES de clonar hijos/construir la candidata.
fn contiene_alguna_var(e: &Expr) -> bool {
    match e {
        Expr::Var(_) => true,
        Expr::Const(_) => false,
        Expr::Un(_, a) => contiene_alguna_var(a),
        Expr::Bin(_, a, b) => contiene_alguna_var(a) || contiene_alguna_var(b),
    }
}
/// Indices estratificados: mitad mas baratos (orden del nivel) y
/// mitad repartida por todo el nivel. En 0.1.2 el cap `seg` tomaba
/// solo los primeros 1500, que tras ordenar por coste son basura
/// barata (constantes/negaciones) y nunca llegaba a entradas utiles
/// mas caras del mismo nivel (p. ej. sqr(x+3) para exp(sqr(x+3))).
fn indices_estratificados(len: usize, cap: usize) -> Vec<usize> {
    if len <= cap {
        return (0..len).collect();
    }
    let mitad = cap / 2;
    let mut out: Vec<usize> = (0..mitad).collect();
    let resto = len - mitad;
    let paso = resto as f64 / (cap - mitad) as f64;
    for k in 0..(cap - mitad) {
        out.push(mitad + ((k as f64 * paso) as usize).min(resto - 1));
    }
    out
}
fn coste_un(op: Un) -> u64 {
    match op {
        Un::Neg | Un::Abs => 1,
        Un::Inv | Un::Sqr => 2,
        Un::Sqrt | Un::Cbrt => 4,
        _ => 20,
    }
}
fn coste_bin(op: Bin) -> u64 {
    match op {
        Bin::Add | Bin::Sub | Bin::Max | Bin::Min => 1,
        Bin::Mul => 2,
        Bin::Div => 4,
        Bin::Hypot => 40,
        Bin::Pow | Bin::Beta | Bin::Atan2 => 25,
    }
}
fn subarboles_ref<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    out.push(e);
    match e {
        Expr::Un(_, a) => subarboles_ref(a, out),
        Expr::Bin(_, a, b) => {
            subarboles_ref(a, out);
            subarboles_ref(b, out);
        }
        _ => {}
    }
}
/// Preorden (camino, subarbol, coste) con coste bottom-up en una
/// pasada: antes caminos() clonaba un Vec<bool> por nodo y luego
/// coste(sub) re-recorria cada subarbol (O(n^2)) y sub se clonaba.
fn recolectar<'a>(
    e: &'a Expr,
    prefijo: &mut Vec<bool>,
    out: &mut Vec<(Vec<bool>, &'a Expr, u64)>,
) -> u64 {
    let idx = out.len();
    out.push((prefijo.clone(), e, 0));
    let c = match e {
        Expr::Var(_) | Expr::Const(_) => 0,
        Expr::Un(op, a) => {
            prefijo.push(false);
            let ca = recolectar(a, prefijo, out);
            prefijo.pop();
            coste_un(*op) + ca
        }
        Expr::Bin(op, a, b) => {
            prefijo.push(false);
            let ca = recolectar(a, prefijo, out);
            prefijo.pop();
            prefijo.push(true);
            let cb = recolectar(b, prefijo, out);
            prefijo.pop();
            coste_bin(*op) + ca + cb
        }
    };
    out[idx].2 = c;
    c
}

fn reemplazar(e: &Expr, camino: &[bool], nuevo: Expr) -> Expr {
    if camino.is_empty() {
        return nuevo;
    }
    match e {
        Expr::Un(op, a) => Expr::Un(*op, Box::new(reemplazar(a, &camino[1..], nuevo))),
        Expr::Bin(op, a, b) => {
            if camino[0] {
                Expr::Bin(*op, a.clone(), Box::new(reemplazar(b, &camino[1..], nuevo)))
            } else {
                Expr::Bin(*op, Box::new(reemplazar(a, &camino[1..], nuevo)), b.clone())
            }
        }
        _ => nuevo,
    }
}
fn inverso_un(op: Un) -> Option<Un> {
    Some(match op {
        Un::Exp => Un::Log,
        Un::Log => Un::Exp,
        Un::Expm1 => Un::Log1p,
        Un::Log1p => Un::Expm1,
        Un::Sqr => Un::Sqrt,
        Un::Sqrt => Un::Sqr,
        Un::Sin => Un::Asin,
        Un::Asin => Un::Sin,
        Un::Cos => Un::Acos,
        Un::Acos => Un::Cos,
        Un::Tan => Un::Atan,
        Un::Atan => Un::Tan,
        Un::Tanh => Un::Atanh,
        Un::Atanh => Un::Tanh,
        Un::Inv => Un::Inv,
        Un::Neg => Un::Neg,
        Un::Sinh => Un::Asinh,
        Un::Asinh => Un::Sinh,
        Un::Cosh => Un::Acosh,
        Un::Acosh => Un::Cosh,
        Un::Log2 => Un::Exp2,
        Un::Exp2 => Un::Log2,
        _ => return None,
    })
}

/// Sintesis goal-directed de una forma mas barata equivalente a `s`.
/// Devuelve la primera candidata (menor coste) con certificado exacto.
/// Fusion frentes6: redundancia eliminada (coste cacheado por
/// entrada, poda antes de clonar, clases por id u32) + NodeId
/// persistente por entrada (construccion O(1) desde hijos, lote
/// el evaluador interno, GC acotado). Orden/contadores/trayectoria originales.
fn sintetizar_barata(
    s: &Expr,
    dom: (f64, f64),
    inf: &mut InformeDirigida,
    pool: &mut NodePool,
    lemas: &[Expr],
    presupuesto: usize,
) -> Option<Expr> {
    let coste_s = coste(s);
    if coste_s < 4 {
        return None;
    }
    let generadas_inicio = inf.generadas;
    let mut subs: Vec<&Expr> = Vec::new();
    subarboles_ref(s, &mut subs);
    let mut internador = InternadorExpr::default();
    let mut atomos: Vec<(Expr, u64)> = Vec::new();
    let mut vistos: HashSet<u32> = HashSet::new();
    fn nvars(e: &Expr) -> usize {
        match e {
            Expr::Var(i) => *i as usize + 1,
            Expr::Un(_, a) => nvars(a),
            Expr::Bin(_, a, b) => nvars(a).max(nvars(b)),
            _ => 0,
        }
    }
    let nv = nvars(s).max(1);
    // Fusion generacion+composicion (atomos): variables desnudas y
    // constantes {1,2,0.5,3,-1} SIEMPRE (generacion: sin 3 como
    // atomo, 3*log(a) exigia componer (1+2) y la enumeracion por
    // coste lo enterraba; sin vars, var+compuesto inalcanzable),
    // mas constantes DERIVADAS de las presentes (composicion:
    // c/2, 2c, -c, 1/c, sqrt(c), c*c) y lemas certificados de la
    // biblioteca como atomos componibles. Propios size<=8
    // (generacion) con cap 10 (composicion) rellenan hasta
    // MAX_ATOMOS reservando hueco para derivadas/lemas; si la
    // reserva no se usa (duplicados), una segunda pasada de
    // propios la aprovecha. La exclusion de vars/constantes
    // cuando los compuestos cubren (composicion) NO se conserva:
    // contradice el atomo-var siempre de generacion.
    const MAX_ATOMOS: usize = 16;
    for i in 0..nv {
        let e = Expr::Var(i as u8);
        if vistos.insert(internador.internar(&e)) {
            atomos.push((e, 0));
        }
    }
    for &c in &[1.0f64, 2.0, 0.5, 3.0, -1.0] {
        let e = Expr::Const(c);
        if vistos.insert(internador.internar(&e)) {
            atomos.push((e, 0));
        }
    }
    // Constantes derivadas de las presentes en el hotspot.
    let mut derivadas: Vec<f64> = Vec::new();
    let mut presentes: Vec<f64> = Vec::new();
    for e in &subs {
        if let Expr::Const(c) = e {
            if c.is_finite() && *c != 0.0 && !presentes.iter().any(|p| p.to_bits() == c.to_bits()) {
                presentes.push(*c);
            }
        }
    }
    for &c in &presentes {
        let mut cand = vec![c / 2.0, 2.0 * c, -c, 1.0 / c];
        if c > 0.0 {
            cand.push(c.sqrt());
        }
        if c.abs() <= 1e6 {
            cand.push(c * c);
        }
        for d in cand {
            if d.is_finite()
                && d != 0.0
                && d.abs() >= 1e-12
                && d.abs() <= 1e12
                && ![1.0f64, 2.0, 0.5, 3.0, -1.0]
                    .iter()
                    .any(|p| p.to_bits() == d.to_bits())
                && !derivadas.iter().any(|p| p.to_bits() == d.to_bits())
            {
                derivadas.push(d);
            }
        }
    }
    // Lemas certificados como atomos (composicion de identidades
    // ya demostradas dentro de una candidata nueva).
    let mut lemas_ord: Vec<&Expr> = lemas
        .iter()
        .filter(|e| e.size() <= 9 && coste(e) < coste_s && nvars(e) <= nv)
        .collect();
    lemas_ord.sort_by_cached_key(|e| (coste(e), e.size(), mostrar(e)));
    let reserva = derivadas.len().min(2) + lemas_ord.len().min(2);
    let mut propios: Vec<(&Expr, u64)> = subs
        .iter()
        .skip(1)
        .filter(|e| e.size() <= 8)
        .map(|e| (*e, coste(e)))
        .collect();
    propios.sort_by_cached_key(|(_, c)| std::cmp::Reverse(*c));
    let mut n_propios = 0usize;
    for (e, c) in &propios {
        if n_propios < 10 && atomos.len() + reserva < MAX_ATOMOS && (nv == 1 || e.size() >= 2) {
            if vistos.insert(internador.internar(e)) && *c < coste_s {
                atomos.push(((*e).clone(), *c));
                n_propios += 1;
            }
        }
    }
    for &c in derivadas.iter().take(2) {
        if atomos.len() < MAX_ATOMOS {
            let e = Expr::Const(c);
            if vistos.insert(internador.internar(&e)) {
                atomos.push((e, 0));
            }
        }
    }
    for e in lemas_ord.into_iter().take(2) {
        if atomos.len() < MAX_ATOMOS && vistos.insert(internador.internar(e)) {
            atomos.push((e.clone(), coste(e)));
        }
    }
    // Segunda pasada: aprovechar huecos de reserva no usados.
    for (e, c) in &propios {
        if n_propios < 10 && atomos.len() < MAX_ATOMOS && (nv == 1 || e.size() >= 2) {
            if vistos.insert(internador.internar(e)) && *c < coste_s {
                atomos.push(((*e).clone(), *c));
                n_propios += 1;
            }
        }
    }
    // Clases objetivo: subexpresiones de forma_normal(s). La
    // retencion de nivel las prioriza: una candidata util es
    // composicion de bloques cuya forma normal ya aparece en el
    // objetivo (p. ej. dx^2+dy^2 dentro de sqrt(dx^2+dy^2));
    // sin esto, miles de combinaciones aritmeticas baratas
    // expulsan el bloque necesario al truncar por coste.
    let forma_objetivo = forma_normal(s);
    let mut subs_objetivo: Vec<&Expr> = Vec::new();
    subarboles_ref(&forma_objetivo, &mut subs_objetivo);
    let clases_objetivo: HashSet<u32> = subs_objetivo
        .iter()
        .map(|e| internador.internar(e))
        .collect();
    let mut un_ops: Vec<(Un, u64)> = Vec::new();
    let mut bin_ops: Vec<(Bin, u64)> = Vec::new();
    for e in &subs {
        match e {
            Expr::Un(op, _) => {
                if !un_ops.iter().any(|(o, _)| o == op) {
                    un_ops.push((*op, coste_un(*op)));
                }
                if let Some(inv) = inverso_un(*op) {
                    if !un_ops.iter().any(|(o, _)| *o == inv) {
                        un_ops.push((inv, coste_un(inv)));
                    }
                }
            }
            Expr::Bin(op, _, _) => {
                if !bin_ops.iter().any(|(o, _)| o == op) {
                    bin_ops.push((*op, coste_bin(*op)));
                }
            }
            _ => {}
        }
    }
    // Tan es el unico operador ausente introducible con certificado
    // exacto (forma_normal lo define como sin/cos) y mas barato que
    // sin/cos por separado; antes sin(x)/cos(x) nunca se abarataba.
    // Abs/Max/Min/Cbrt/Expm1/Log1p/Pow/Hypot ausentes NO se
    // introducen: su forma normal no los reduce a la cara algebraica
    // (certificado imposible) o su coste supera la expansion.
    if un_ops.iter().any(|(o, _)| matches!(o, Un::Sin | Un::Cos))
        && !un_ops.iter().any(|(o, _)| *o == Un::Tan)
    {
        un_ops.push((Un::Tan, coste_un(Un::Tan)));
    }
    for op in [Un::Sqrt, Un::Sqr, Un::Neg, Un::Inv] {
        if !un_ops.iter().any(|(o, _)| *o == op) {
            un_ops.push((op, coste_un(op)));
        }
    }
    // frentes8/representacion: cierre por familia libm. Si el
    // hotspot usa un miembro de la familia exp/log, los atomos
    // nativos hermanos entran en el espacio de sintesis (sinh
    // desde exp, log2 desde log, asinh desde log+sqrt...): sin
    // esto la forma nativa mas barata era inalcanzable aunque la
    // representacion la admitiera. Acotado: solo con miembro
    // presente, coste podado despues como el resto.
    let familia_exp = [Un::Exp, Un::Expm1, Un::Sinh, Un::Cosh, Un::Tanh, Un::Exp2];
    let familia_log = [
        Un::Log,
        Un::Log1p,
        Un::Log2,
        Un::Log10,
        Un::Asinh,
        Un::Acosh,
        Un::Atanh,
    ];
    for familia in [familia_exp.as_slice(), familia_log.as_slice()] {
        if un_ops.iter().any(|(o, _)| familia.contains(o)) {
            for &op in familia {
                if !un_ops.iter().any(|(o, _)| *o == op) {
                    un_ops.push((op, coste_un(op)));
                }
            }
        }
    }
    for op in [Bin::Add, Bin::Sub, Bin::Mul, Bin::Div] {
        if !bin_ops.iter().any(|(o, _)| *o == op) {
            bin_ops.push((op, coste_bin(op)));
        }
    }
    un_ops.retain(|(_, c)| *c < coste_s);
    bin_ops.retain(|(_, c)| *c < coste_s);
    fn halton(mut idx: usize, base: usize) -> f64 {
        let (mut f, mut r) = (1.0f64, 0.0f64);
        while idx > 0 {
            f /= base as f64;
            r += f * (idx % base) as f64;
            idx /= base;
        }
        r
    }
    let xs: Vec<Vec<f64>> = (0..13)
        .map(|k| {
            (0..nv)
                .map(|i| {
                    let base = [2usize, 3, 5, 7, 11, 13][i % 6];
                    dom.0 + (dom.1 - dom.0) * halton(k + 1, base)
                })
                .collect()
        })
        .collect();
    let ys: Vec<f64> = xs.iter().map(|x| s.eval_f64(x)).collect();
    if ys.iter().any(|y| !y.is_finite()) {
        return None;
    }
    // Entrada de nivel: (expr, coste, NodeId, id_clase de
    // forma_normal(expr)). La forma de las entradas retenidas se
    // reconstruye desde el internador al generar el nivel
    // siguiente y se reutiliza sin renormalizar el cono
    // ; no se retiene por candidata.
    let mut por_tam: Vec<Vec<(Expr, u64, Option<NodeId>, u32)>> = vec![Vec::new(); 9];
    // COMPOSICION: la clase por forma_normal conservaba la PRIMERA
    // forma generada y podaba equivalentes posteriores aunque
    // fueran mas baratos/componibles (sqr(a+3) podado porque
    // (sqr(a)+6a)+9 ya ocupaba su clase). Ahora una clase admite
    // una nueva representante solo si es estrictamente mas
    // barata que la mejor vista EN SU NIVEL (una forma barata de
    // nivel alto no debe bloquear una componible de nivel bajo):
    // acotado por descenso entero de coste por nivel.
    let mut clases: HashMap<(u32, usize), u64> = HashMap::new();
    for (a, ca) in &atomos {
        inf.generadas += 1;
        let forma = forma_normal(a);
        let id_clase = internador.internar(&forma);
        if clases
            .get(&(id_clase, 1))
            .map_or(true, |&mejor| *ca < mejor)
        {
            clases.insert((id_clase, 1), *ca);
            let id = pool.intern_expr(a);
            por_tam[1].push((a.clone(), *ca, id, id_clase));
        } else {
            inf.podadas_clase += 1;
        }
    }
    let mut supervivientes: Vec<Expr> = Vec::new();
    let sesion = pool.sesion_muestra(nv, &xs);
    let mut out_lote: Vec<f64> = Vec::new();
    evaluar_nivel(
        &por_tam[1],
        &xs,
        &ys,
        inf,
        &mut supervivientes,
        pool,
        sesion,
        &mut out_lote,
    );
    // Nivel 1 ordenado por coste: la enumeracion binaria por
    // diagonales asume hijos coste-ascendentes (los demas niveles
    // ya se ordenan tras evaluar).
    por_tam[1].sort_by_cached_key(|(e, c, _, _)| (*c, e.size()));
    // frentes8/generacion: tam 6->8 (composicion multivariante:
    // hypot3, armonica3, exp4 necesitan tam 7-8) y presupuestos
    // acordes a la velocidad 0.1.2 (dirigida 3,94x vs 0.5.6).
    // Overrides por entorno solo para ablacion experimental.
    // Tam 7-8 solo si el hotspot es caro: en coste bajo la
    // composicion larga rara vez abarata y la busqueda fallida
    // domina el tiempo integral.
    let tam_max: usize = std::env::var("HM_GEN_TAM")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(if coste_s >= 24 { 8 } else { 6 })
        .min(8);
    let seg_bin_max: usize = std::env::var("HM_GEN_SEG_BIN")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(10_000);
    // Presupuesto POR LLAMADA (antes global al informe: el primer
    // hotspot consumia todo y los demas nunca se intentaban;
    // medido: hypot3 regresaba de 80->49 a 80->80).
    let base_generadas = inf.generadas;
    // Presupuesto composicion (por llamada: hot 80k/25k,
    // sub-hotspot 20k) como tope del cap generacion (env/100k):
    // el reparto por nivel/fase de generacion opera dentro del
    // presupuesto, no por encima de el.
    let cap_total: usize = std::env::var("HM_GEN_CAP")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(100_000)
        .min(presupuesto.saturating_sub(base_generadas.saturating_sub(generadas_inicio)));
    let cap_generadas = base_generadas + cap_total;
    for tam in 2..=tam_max {
        // Presupuesto repartido por nivel: sin esto los niveles
        // tempranos agotan el cap y tam 7-8 nunca se alcanza
        // (medido: exp(dif_cuadrados) y vars_desnudas fallaban
        // con la candidata en tam 8 y el cap consumido en tam<=6).
        let limite_nivel = base_generadas + cap_total * tam / tam_max;
        // Presupuesto del nivel repartido por fase/particion/
        // operador: sin reparto, la primera particion consume
        // todo el nivel (medido: (1,3) tapaba la (2,2)).
        let inicio_nivel = inf.generadas;
        let presupuesto_nivel = limite_nivel.saturating_sub(inicio_nivel);
        let limite_un = inicio_nivel + presupuesto_nivel / 4;
        let mut nivel: Vec<(Expr, u64, Option<NodeId>, u32)> = Vec::new();
        let formas_prev: Vec<Expr> = por_tam[tam - 1]
            .iter()
            .map(|e| internador.reconstruir(e.3))
            .collect();
        for &(op, cop) in &un_ops {
            for idx in indices_estratificados(por_tam[tam - 1].len(), 4500) {
                if inf.generadas > limite_un {
                    break;
                }
                let ((a, ca, ida, _), forma_a) = (&por_tam[tam - 1][idx], &formas_prev[idx]);
                inf.generadas += 1;
                let ce = cop + ca;
                if ce >= coste_s {
                    inf.podadas_coste += 1;
                    continue;
                }
                // Sin variables: constante disfrazada; las constantes
                // utiles ya son atomos (base/derivadas/propios).
                if !contiene_alguna_var(a) {
                    continue;
                }
                let e = Expr::Un(op, Box::new(a.clone()));
                let forma = forma_normal_un(op, forma_a.clone());
                let id_clase = internador.internar(&forma);
                if !clases
                    .get(&(id_clase, tam))
                    .map_or(true, |&mejor| ce < mejor)
                {
                    inf.podadas_clase += 1;
                    continue;
                }
                clases.insert((id_clase, tam), ce);
                // Cuota unaria solo para no-objetivo: las clases
                // objetivo siempre entran (si no, la basura barata
                // anterior en el orden las deja fuera).
                if nivel.len() >= 2500 && !clases_objetivo.contains(&id_clase) {
                    continue;
                }
                let id = pool.unary_node(op, *ida);
                nivel.push((e, ce, id, id_clase));
            }
        }
        let n_particiones = (tam - 2).max(1);
        for (idx_part, t1) in (1..tam - 1).enumerate() {
            let t2 = tam - 1 - t1;
            if t2 < 1 {
                continue;
            }
            let formas1: Vec<Expr> = por_tam[t1]
                .iter()
                .map(|e| internador.reconstruir(e.3))
                .collect();
            let formas2: Vec<Expr> = por_tam[t2]
                .iter()
                .map(|e| internador.reconstruir(e.3))
                .collect();
            for (idx_op, &(op, cop)) in bin_ops.iter().enumerate() {
                // Cuota de nivel por (particion, operador): sin
                // ella la primera particion/operador llena el
                // nivel y las demas nunca generan (medido:
                // particion (1,3) tapaba la (2,2) de hypot_dx_dy).
                let cuota_nivel = 2500
                    + 5500 * (idx_part * bin_ops.len() + idx_op + 1)
                        / (n_particiones * bin_ops.len().max(1));
                let limite_fase = inicio_nivel
                    + presupuesto_nivel / 4
                    + (presupuesto_nivel * 3 / 4) * (idx_part * bin_ops.len() + idx_op + 1)
                        / (n_particiones * bin_ops.len().max(1));
                // frentes8/generacion: enumeracion best-first por
                // suma de costes de hijos (heap k-sumas menores,
                // hijos coste-ascendentes). Antes el bucle anidado
                // con corte seg>1500 exploraba solo el primer hijo
                // izquierdo cuando el nivel derecho era grande, y
                // la diagonal por indices perdia pares de coste
                // asimetrico (barato+caro, p. ej. (1+2)*log(a)).
                // Ahora el presupuesto se gasta en las candidatas
                // mas baratas primero, sea cual sea su orden de
                // construccion.
                let (n1, n2) = (por_tam[t1].len(), por_tam[t2].len());
                if n1 == 0 || n2 == 0 {
                    continue;
                }
                let mut heap: std::collections::BinaryHeap<std::cmp::Reverse<(u64, usize, usize)>> =
                    std::collections::BinaryHeap::new();
                let mut visitados: HashSet<(usize, usize)> = HashSet::new();
                heap.push(std::cmp::Reverse((
                    por_tam[t1][0].1 + por_tam[t2][0].1,
                    0,
                    0,
                )));
                visitados.insert((0, 0));
                let mut seg = 0usize;
                while let Some(std::cmp::Reverse((_, i, j))) = heap.pop() {
                    if seg > seg_bin_max || inf.generadas > limite_fase {
                        break;
                    }
                    for (ni, nj) in [(i + 1, j), (i, j + 1)] {
                        if ni < n1 && nj < n2 && visitados.insert((ni, nj)) {
                            heap.push(std::cmp::Reverse((
                                por_tam[t1][ni].1 + por_tam[t2][nj].1,
                                ni,
                                nj,
                            )));
                        }
                    }
                    let ((a, ca, ida, _), forma_a) = (&por_tam[t1][i], &formas1[i]);
                    let ((b, cb, idb, _), forma_b) = (&por_tam[t2][j], &formas2[j]);
                    seg += 1;
                    inf.generadas += 1;
                    let ce = cop + ca + cb;
                    if ce >= coste_s {
                        inf.podadas_coste += 1;
                        continue;
                    }
                    // Sin variables en ningun hijo: constante
                    // disfrazada; las utiles ya son atomos.
                    if !contiene_alguna_var(a) && !contiene_alguna_var(b) {
                        continue;
                    }
                    let e = Expr::Bin(op, Box::new(a.clone()), Box::new(b.clone()));
                    let forma = forma_normal_bin(op, forma_a.clone(), forma_b.clone());
                    let id_clase = internador.internar(&forma);
                    if !clases
                        .get(&(id_clase, tam))
                        .map_or(true, |&mejor| ce < mejor)
                    {
                        inf.podadas_clase += 1;
                        continue;
                    }
                    clases.insert((id_clase, tam), ce);
                    if nivel.len() >= cuota_nivel && !clases_objetivo.contains(&id_clase) {
                        continue;
                    }
                    let id = pool.binary_node(op, *ida, *idb);
                    nivel.push((e, ce, id, id_clase));
                }
            }
        }
        evaluar_nivel(
            &nivel,
            &xs,
            &ys,
            inf,
            &mut supervivientes,
            pool,
            sesion,
            &mut out_lote,
        );
        nivel.sort_by_cached_key(|(e, c, _, _)| (*c, e.size()));
        if nivel.len() > 4000 {
            // Retencion guiada+estratificada: primero bloques
            // cuya forma normal es subexpresion del objetivo
            // (generacion, todos), y el cupo restante se reparte
            // estratificado sobre el resto ordenado por coste
            // (composicion: mitad baratos, mitad repartida hasta
            // los caros componibles; no solo los 4000 mas baratos).
            let (mut objetivo, resto): (Vec<_>, Vec<_>) = nivel
                .into_iter()
                .partition(|(_, _, _, id)| clases_objetivo.contains(id));
            objetivo.sort_by_cached_key(|(e, c, _, _)| (*c, e.size()));
            let mut retenidas = objetivo;
            let mut resto = resto;
            resto.sort_by_cached_key(|(e, c, _, _)| (*c, e.size()));
            let cupo = 4000usize.saturating_sub(retenidas.len());
            if cupo > 0 {
                let idx = indices_estratificados(resto.len(), cupo);
                let mut resto_opt: Vec<Option<_>> = resto.into_iter().map(Some).collect();
                for i in idx {
                    retenidas.push(resto_opt[i].take().unwrap());
                }
            }
            retenidas.sort_by_cached_key(|(e, c, _, _)| (*c, e.size()));
            nivel = retenidas;
        }
        por_tam[tam] = nivel;
        let vivas: Vec<NodeId> = por_tam
            .iter()
            .flatten()
            .filter_map(|(_, _, id, _)| *id)
            .collect();
        pool.gc_si_excede(&vivas);
        if let Some(c) = certificar_supervivientes(s, dom, inf, &mut supervivientes) {
            if let Some(ses) = sesion {
                pool.cerrar_sesion(ses);
            }
            return Some(c);
        }
        if std::env::var("HM_DEBUG_DIR").is_ok() {
            let n_obj = por_tam[tam]
                .iter()
                .filter(|(_, _, _, id)| clases_objetivo.contains(id))
                .count();
            eprintln!(
                "tam={tam} generadas={} nivel={} supervivientes={} objetivo={n_obj}",
                inf.generadas,
                por_tam[tam].len(),
                supervivientes.len()
            );
        }
        if inf.generadas > cap_generadas {
            break;
        }
    }
    let r = certificar_supervivientes(s, dom, inf, &mut supervivientes);
    if let Some(ses) = sesion {
        pool.cerrar_sesion(ses);
    }
    r
}

/// Filtro por muestra de un nivel completo. Clasificación idéntica
/// a la ruta escalar original: candidatas en orden, filas en orden,
/// la primera fila que falla decide dominio (no finito) vs muestra
/// (desviación). Las soportadas se evalúan por lote del evaluador interno
/// (bit-idéntico); las abstenidas (None) o ante error de lote van
/// por `eval_f64` original. Supervivientes en el mismo orden.
#[allow(clippy::too_many_arguments)]
fn evaluar_nivel(
    nivel: &[(Expr, u64, Option<NodeId>, u32)],
    xs: &[Vec<f64>],
    ys: &[f64],
    inf: &mut InformeDirigida,
    supervivientes: &mut Vec<Expr>,
    pool: &mut NodePool,
    sesion: Option<crate::evaluator::SessionId>,
    out_lote: &mut Vec<f64>,
) {
    // Filtro por etapas con poda temprana :
    // medido en el bench dirigida, tras la fila 0 sobreviven
    // 0-72 de hasta ~21.000 candidatas por nivel; evaluar las 13
    // filas de todas era trabajo casi todo inútil. Etapas de filas
    // [0,1) -> resto (o duplicando si la supervivencia es alta):
    // cada etapa evalúa por lote del evaluador interno solo las raíces aún vivas
    // sobre ese rango de filas. Clasificación idéntica a la ruta
    // original: filas en orden, la primera que falla decide
    // dominio (no finito) vs muestra (desviación); supervivientes
    // en orden original. Las abstenidas (None) van por eval_f64
    // escalar con salida temprana, como antes.
    let filas = xs.len();
    let mut vivos: Vec<bool> = vec![true; nivel.len()];
    // Abstenidas: escalar original con salida temprana.
    for (i, (e, _, id, _)) in nivel.iter().enumerate() {
        if id.is_some() && sesion.is_some() {
            continue;
        }
        for f in 0..filas {
            let v = e.eval_f64(&xs[f]);
            if !v.is_finite() {
                inf.podadas_dominio += 1;
                vivos[i] = false;
                break;
            }
            if (v - ys[f]).abs() > 1e-9 * (1.0 + ys[f].abs()) {
                inf.filtradas_muestra += 1;
                vivos[i] = false;
                break;
            }
        }
    }
    if let Some(ses) = sesion {
        // Índices (en nivel) de candidatas soportadas aún vivas.
        let mut activas: Vec<usize> = nivel
            .iter()
            .enumerate()
            .filter(|(_, (_, _, id, _))| id.is_some())
            .map(|(i, _)| i)
            .collect();
        let total_activas = activas.len();
        let mut start = 0usize;
        let mut chunk = 1usize;
        while start < filas && !activas.is_empty() {
            let end = (start + chunk).min(filas);
            let roots: Vec<NodeId> = activas.iter().map(|&i| nivel[i].2.unwrap()).collect();
            if !pool.eval_lote_rango(ses, &roots, start, end, out_lote) {
                // Fallback escalar desde la fila actual: las filas
                // anteriores ya pasaron; la primera que falle
                // decide igual que en la ruta original.
                for &i in &activas {
                    let e = &nivel[i].0;
                    for f in start..filas {
                        let v = e.eval_f64(&xs[f]);
                        if !v.is_finite() {
                            inf.podadas_dominio += 1;
                            vivos[i] = false;
                            break;
                        }
                        if (v - ys[f]).abs() > 1e-9 * (1.0 + ys[f].abs()) {
                            inf.filtradas_muestra += 1;
                            vivos[i] = false;
                            break;
                        }
                    }
                }
                break;
            }
            let ancho = end - start;
            let mut siguientes: Vec<usize> = Vec::new();
            for (r, &i) in activas.iter().enumerate() {
                let mut sobrevive = true;
                for f in start..end {
                    let v = out_lote[r * ancho + (f - start)];
                    if !v.is_finite() {
                        inf.podadas_dominio += 1;
                        sobrevive = false;
                        break;
                    }
                    if (v - ys[f]).abs() > 1e-9 * (1.0 + ys[f].abs()) {
                        inf.filtradas_muestra += 1;
                        sobrevive = false;
                        break;
                    }
                }
                if sobrevive {
                    siguientes.push(i);
                } else {
                    vivos[i] = false;
                }
            }
            activas = siguientes;
            start = end;
            // Supervivencia baja: resto en una sola etapa. Alta:
            // duplicar el ancho (acota etapas/planes a log2).
            if activas.len() <= (total_activas / 16).max(64) {
                chunk = filas;
            } else {
                chunk = (chunk * 2).min(filas);
            }
        }
    }
    for (i, (e, _, _, _)) in nivel.iter().enumerate() {
        if vivos[i] {
            supervivientes.push(e.clone());
        }
    }
}

fn certificar_supervivientes(
    s: &Expr,
    dom: (f64, f64),
    inf: &mut InformeDirigida,
    supervivientes: &mut Vec<Expr>,
) -> Option<Expr> {
    supervivientes.sort_by_cached_key(|e| (coste(e), e.size()));
    supervivientes.dedup_by(|a, b| expr_eq_mostrar(a, b));
    let lista: Vec<Expr> = supervivientes.drain(..).collect();
    for cand in lista.into_iter().take(50) {
        inf.intentos_certificacion += 1;
        let cert = certificar_exacta(s, &cand, (dom, dom));
        if cert.estado == "exacta" {
            inf.certificadas += 1;
            return Some(cand);
        }
    }
    None
}

/// Expansion hacia adelante por pares inversos con precondicion de
/// rango + reformulacion; acepta solo con certificado exacto.
/// rango() (256 celdas intervalares) se cachea por subarbol
/// distinto: subarboles repetidos no lo repagan. Contadores y
/// orden identicos al original.
fn expandir_y_reformular(e: &Expr, dom: (f64, f64), inf: &mut InformeDirigida) -> Option<Expr> {
    let coste_e = coste(e);
    let mut lista: Vec<(Vec<bool>, &Expr, u64)> = Vec::new();
    recolectar(e, &mut Vec::new(), &mut lista);
    let mut internador = InternadorExpr::default();
    let mut rangos: HashMap<u32, (f64, f64)> = HashMap::new();
    for (camino, u, _) in &lista {
        if camino.is_empty() {
            continue;
        }
        if u.size() < 2 {
            continue;
        }
        let id = internador.internar(u);
        let (lo, _hi) = *rangos.entry(id).or_insert_with(|| rango(u, dom));
        let expansiones: Vec<Expr> = {
            let mut v = Vec::new();
            if lo > 0.0 {
                v.push(Expr::Un(
                    Un::Exp,
                    Box::new(Expr::Un(Un::Log, Box::new((*u).clone()))),
                ));
                v.push(Expr::Un(
                    Un::Sqr,
                    Box::new(Expr::Un(Un::Sqrt, Box::new((*u).clone()))),
                ));
            }
            if lo >= 0.0 {
                v.push(Expr::Un(
                    Un::Sqrt,
                    Box::new(Expr::Un(Un::Sqr, Box::new((*u).clone()))),
                ));
            }
            v.push(Expr::Un(
                Un::Log,
                Box::new(Expr::Un(Un::Exp, Box::new((*u).clone()))),
            ));
            v.push(Expr::Un(
                Un::Inv,
                Box::new(Expr::Un(Un::Inv, Box::new((*u).clone()))),
            ));
            v
        };
        for exp in expansiones {
            inf.expansiones += 1;
            inf.generadas += 1;
            let expandida = reemplazar(e, camino, exp);
            let (reformulada, _) = reformular(&expandida);
            if coste(&reformulada) >= coste_e {
                inf.podadas_coste += 1;
                continue;
            }
            inf.intentos_certificacion += 1;
            let cert = certificar_exacta(e, &reformulada, (dom, dom));
            if cert.estado == "exacta" {
                inf.certificadas += 1;
                return Some(reformulada);
            }
        }
    }
    None
}

/// Flujo dirigido completo sobre una expresion extraida: reformulacion
/// APROX9 + rondas de sintesis dirigida/bidireccional con biblioteca
/// reutilizable. Solo acepta pasos certificados exactos.
///
/// Redundancia eliminada: una pasada recolectar() por ronda da
/// caminos+subarboles+costes (antes caminos con clone por nodo,
/// coste() por camino y clone de cada subarbol); la consulta a
/// biblioteca (forma_normal+mostrar) se cachea por subarbol
/// distinto dentro de la ronda; contar_hypot es estructural
/// (antes format Debug completo). Orden de rondas, hotspots,
/// contadores y pasos identicos al original.
pub fn mejorar_dirigida(
    e: &Expr,
    dom: (f64, f64),
    bib: &mut Biblioteca,
) -> (Expr, InformeDirigida) {
    let mut inf = InformeDirigida {
        coste_antes: coste(e),
        ..Default::default()
    };
    let (mut actual, _) = reformular(e);
    for _ronda in 0..8 {
        // 1) Reutilizacion de biblioteca (identidades ya certificadas).
        let aplicacion_cache: Option<(Vec<bool>, Expr, String, bool)> = {
            let mut lista: Vec<(Vec<bool>, &Expr, u64)> = Vec::new();
            recolectar(&actual, &mut Vec::new(), &mut lista);
            let mut internador = InternadorExpr::default();
            let mut cache: HashMap<u32, Option<Expr>> = HashMap::new();
            // Entradas ordenadas deterministicamente para el
            // renombrado alfa (HashMap no garantiza orden).
            let mut entradas_bib: Vec<(&Expr, &Expr)> =
                bib.mapa.iter().map(|(k, v)| (&k.0, v)).collect();
            entradas_bib.sort_by_cached_key(|(k, v)| (coste(v), mostrar(k), mostrar(v)));
            let mut encontrada = None;
            for (camino, sub, coste_sub) in &lista {
                if *coste_sub < 8 {
                    continue;
                }
                let id = internador.internar(sub);
                let barata = cache
                    .entry(id)
                    .or_insert_with(|| {
                        let forma = forma_normal(sub);
                        if let Some(b) = bib.mapa.get(&ClaveBib(forma.clone())) {
                            return Some(b.clone());
                        }
                        // COMPOSICION alfa: un lema certificado para
                        // hypot(x,y) debe aplicar a hypot(y,z) por
                        // renombrado biyectivo de variables; en 0.1.2 la
                        // clave era literal y no aplicaba. Solo se acepta
                        // si toda variable de la barata esta en el mapa;
                        // el certificado original se transfiere por
                        // sustitucion (misma identidad, otras variables).
                        for (clave, valor) in &entradas_bib {
                            let mut mapa: HashMap<u8, u8> = HashMap::new();
                            let mut inverso: HashSet<u8> = HashSet::new();
                            if match_alfa(clave, &forma, &mut mapa, &mut inverso) {
                                if let Some(sust) = sustituir_vars(valor, &mapa) {
                                    return Some(sust);
                                }
                            }
                        }
                        // COMPOSICION por sustitucion: las variables del
                        // lema emparejan subexpresiones arbitrarias
                        // (hypot(x,y)=sqrt(sqr(x)+sqr(y)) instancia a
                        // hypot(a-b,b-2)). La transferencia NO se asume:
                        // el candidato instanciado debe pasar
                        // certificar_exacta contra el subarbol real en el
                        // dominio actual.
                        let mut patrones: Vec<&(Expr, Expr)> = bib.patrones.iter().collect();
                        patrones.sort_by_cached_key(|(_, v)| (coste(v), mostrar(v)));
                        for (clave, valor) in patrones {
                            let mut mapa: HashMap<u8, Expr> = HashMap::new();
                            if match_sustitucion(clave, sub, &mut mapa) {
                                if let Some(sust) = sustituir_exprs(valor, &mapa) {
                                    if coste(&sust) < coste(sub)
                                        && certificar_exacta(sub, &sust, (dom, dom)).estado
                                            == "exacta"
                                    {
                                        return Some(sust);
                                    }
                                }
                            }
                        }
                        None
                    })
                    .clone();
                if let Some(barata) = barata {
                    if coste(&barata) < *coste_sub {
                        let paso = format!("cache: {} = {}", mostrar(sub), mostrar(&barata));
                        let guarda = contar_hypot(&barata) < contar_hypot(sub);
                        encontrada = Some((camino.clone(), barata, paso, guarda));
                        break;
                    }
                }
            }
            encontrada
        };
        if let Some((camino, barata, paso, guarda)) = aplicacion_cache {
            inf.reutilizadas_cache += 1;
            inf.pasos.push(paso);
            if guarda {
                inf.guardas.push("guarda_rango_hypot: max(|a|,|b|) en [1e-150,1e150] -> sqrt(a*a+b*b); fuera (overflow/underflow/NaN/inf) fallback hypot(a,b)".into());
            }
            actual = reemplazar(&actual, &camino, barata);
            continue;
        }
        // 2) Hotspots por coste descendente: sintesis goal-directed.
        let aplicacion_dirigida: Option<(Vec<bool>, Expr, String, bool, ClaveBib)> = {
            let mut lista: Vec<(Vec<bool>, &Expr, u64)> = Vec::new();
            recolectar(&actual, &mut Vec::new(), &mut lista);
            let mut hot: Vec<usize> = lista
                .iter()
                .enumerate()
                .filter(|(_, (_, _, c))| *c >= 16)
                .map(|(i, _)| i)
                .collect();
            hot.sort_by(|&a, &b| lista[b].2.cmp(&lista[a].2));
            let mut encontrada = None;
            // COMPOSICION secuencial: sub-hotspots medianos
            // (coste 6..16) cuyas formas baratas componen el todo
            // en rondas sucesivas (p. ej. cada cuadrado perfecto
            // dentro de exp(p1+p2)), bottom-up y con presupuesto
            // menor; despues los hotspots grandes (take(5) de
            // generacion) con presupuesto composicion 80k/25k.
            let mut candidatos: Vec<(usize, usize)> = Vec::new();
            {
                let mut vistos_sub: HashSet<String> = HashSet::new();
                let mut sub: Vec<usize> = lista
                    .iter()
                    .enumerate()
                    .filter(|(_, (camino, _, c))| !camino.is_empty() && *c >= 6 && *c < 16)
                    .map(|(i, _)| i)
                    .collect();
                sub.sort_by(|&a, &b| lista[a].2.cmp(&lista[b].2));
                for i in sub {
                    if candidatos.len() >= 4 {
                        break;
                    }
                    if vistos_sub.insert(mostrar(lista[i].1)) {
                        candidatos.push((i, 20_000));
                    }
                }
            }
            let presup_hot = if inf.pasos.is_empty() {
                130_000
            } else {
                25_000
            };
            for &i in hot.iter().take(5) {
                candidatos.push((i, presup_hot));
            }
            for &(i, presupuesto) in &candidatos {
                let (camino, sub, _) = &lista[i];
                let sub = (*sub).clone();
                // Memo de fallos por sub+dominio+tamano bib
                // (composicion; sustituye al fallidos estructural
                // permanente de generacion: con lemas nuevos en la
                // biblioteca el reintento puede componer).
                let clave_fallo = format!(
                    "{}|{:x}|{:x}|{}",
                    mostrar(&sub),
                    dom.0.to_bits(),
                    dom.1.to_bits(),
                    bib.mapa.len()
                );
                if bib.fallidas.contains(&clave_fallo) {
                    continue;
                }
                inf.hotspots += 1;
                let lemas: Vec<Expr> = bib.mapa.values().cloned().collect();
                let resultado =
                    sintetizar_barata(&sub, dom, &mut inf, &mut bib.pool, &lemas, presupuesto);
                if resultado.is_none() {
                    bib.fallidas.insert(clave_fallo);
                }
                if let Some(barata) = resultado {
                    let clave_bib = ClaveBib(forma_normal(&sub));
                    let paso = format!("dirigida: {} = {}", mostrar(&sub), mostrar(&barata));
                    let guarda = contar_hypot(&barata) < contar_hypot(&sub);
                    encontrada = Some((camino.clone(), barata, paso, guarda, clave_bib));
                    break;
                }
            }
            encontrada
        };
        if let Some((camino, barata, paso, guarda, clave_bib)) = aplicacion_dirigida {
            bib.mapa.insert(clave_bib, barata.clone());
            // patron para sustitucion: cara = subarbol original;
            // se recupera de la lista por el camino aplicado.
            {
                let mut lista2: Vec<(Vec<bool>, &Expr, u64)> = Vec::new();
                recolectar(&actual, &mut Vec::new(), &mut lista2);
                if let Some((_, cara, _)) = lista2.iter().find(|(c, _, _)| *c == camino) {
                    let cara = (*cara).clone();
                    if !bib.patrones.iter().any(|(c, _)| expr_eq_mostrar(c, &cara)) {
                        bib.patrones.push((cara, barata.clone()));
                    }
                }
            }
            inf.pasos.push(paso);
            if guarda {
                inf.guardas.push("guarda_rango_hypot: max(|a|,|b|) en [1e-150,1e150] -> sqrt(a*a+b*b); fuera (overflow/underflow/NaN/inf) fallback hypot(a,b)".into());
            }
            actual = reemplazar(&actual, &camino, barata);
            continue;
        }
        // 3) Composicion bidireccional: expansion + reformulacion.
        if let Some(nueva) = expandir_y_reformular(&actual, dom, &mut inf) {
            inf.pasos.push("expansion+reformulacion certificada".into());
            actual = nueva;
            continue;
        }
        break;
    }
    inf.coste_despues = coste(&actual);
    let st = bib.pool.engine_stats();
    inf.pool_nodos_vivos = st.nodes_live;
    inf.pool_intern_hits = st.intern_hits;
    inf.pool_gc_recolectados = bib.pool.stats.gc_recolectados;
    (actual, inf)
}

/// Codegen con CSE explicito: subarboles repetidos (tam>=3) se ligan
/// una vez con `let`. Sin esto, sqr(u)/inv(u) se expanden a u*u / 1/u
/// y la ganancia DAG desaparece en codigo nativo (LLVM ya hace CSE
/// sobre el original: medido, ver informe).
/// Conteo por internado sobre referencias: antes se clonaba cada
/// subarbol y se usaba mostrar() como clave String.
pub fn codigo_rust_cse(e: &Expr, var: &str) -> String {
    use super::extractor_rust::codigo_rust_expr;
    let mut subs: Vec<&Expr> = Vec::new();
    subarboles_ref(e, &mut subs);
    let mut internador = InternadorExpr::default();
    let mut entradas: Vec<(usize, &Expr)> = Vec::new();
    let mut pos: HashMap<u32, usize> = HashMap::new();
    for sub in subs {
        if sub.size() >= 3 {
            let id = internador.internar(sub);
            match pos.get(&id) {
                Some(&i) => entradas[i].0 += 1,
                None => {
                    pos.insert(id, entradas.len());
                    entradas.push((1, sub));
                }
            }
        }
    }
    let mut repetidos: Vec<&Expr> = entradas
        .into_iter()
        .filter(|(n, _)| *n >= 2)
        .map(|(_, e)| e)
        .collect();
    repetidos.sort_by_cached_key(|e| e.size());
    if repetidos.is_empty() {
        return codigo_rust_expr(e, var);
    }
    let mut cuerpo = codigo_rust_expr(e, var);
    let mut prefijo = "__hm_cse_".to_string();
    while cuerpo.contains(&prefijo) {
        prefijo.push('_');
    }
    let mut lets = String::new();
    for (i, sub) in repetidos.iter().enumerate() {
        let texto = codigo_rust_expr(sub, var);
        if cuerpo.matches(&texto).count() >= 2 {
            lets += &format!("let {prefijo}{i} = {texto}; ");
            cuerpo = cuerpo.replace(&texto, &format!("{prefijo}{i}"));
        }
    }
    if lets.is_empty() {
        codigo_rust_expr(e, var)
    } else {
        format!("{{ {lets}{cuerpo} }}")
    }
}

/// Empareja `patron` (clave de biblioteca) con `objetivo` salvo
/// renombrado biyectivo de variables. Constantes con semantica
/// mostrar() (-0 != 0, NaN unificado), operadores exactos.
fn match_alfa(
    patron: &Expr,
    objetivo: &Expr,
    mapa: &mut HashMap<u8, u8>,
    inverso: &mut HashSet<u8>,
) -> bool {
    match (patron, objetivo) {
        (Expr::Var(i), Expr::Var(j)) => match mapa.get(i) {
            Some(&m) => m == *j,
            None => {
                if inverso.contains(j) {
                    return false;
                }
                mapa.insert(*i, *j);
                inverso.insert(*j);
                true
            }
        },
        (Expr::Const(c), Expr::Const(d)) => {
            (c.is_nan() && d.is_nan()) || c.to_bits() == d.to_bits()
        }
        (Expr::Un(o1, a), Expr::Un(o2, b)) => o1 == o2 && match_alfa(a, b, mapa, inverso),
        (Expr::Bin(o1, a1, b1), Expr::Bin(o2, a2, b2)) => {
            o1 == o2 && match_alfa(a1, a2, mapa, inverso) && match_alfa(b1, b2, mapa, inverso)
        }
        _ => false,
    }
}
/// Sustituye variables segun `mapa`; None si alguna variable de la
/// expresion no esta en el mapa (lema con variable libre no
/// transferible sin riesgo de colision).
fn sustituir_vars(e: &Expr, mapa: &HashMap<u8, u8>) -> Option<Expr> {
    match e {
        Expr::Var(i) => mapa.get(i).map(|j| Expr::Var(*j)),
        Expr::Const(c) => Some(Expr::Const(*c)),
        Expr::Un(op, a) => Some(Expr::Un(*op, Box::new(sustituir_vars(a, mapa)?))),
        Expr::Bin(op, a, b) => Some(Expr::Bin(
            *op,
            Box::new(sustituir_vars(a, mapa)?),
            Box::new(sustituir_vars(b, mapa)?),
        )),
    }
}

/// Empareja el patron (clave de biblioteca, en forma normal) con el
/// objetivo permitiendo que cada variable del patron ligue una
/// subexpresion arbitraria, consistente si se repite.
fn match_sustitucion(patron: &Expr, objetivo: &Expr, mapa: &mut HashMap<u8, Expr>) -> bool {
    match patron {
        Expr::Var(i) => match mapa.get(i) {
            Some(prev) => expr_eq_mostrar(prev, objetivo),
            None => {
                mapa.insert(*i, objetivo.clone());
                true
            }
        },
        Expr::Const(c) => match objetivo {
            Expr::Const(d) => (c.is_nan() && d.is_nan()) || c.to_bits() == d.to_bits(),
            _ => false,
        },
        Expr::Un(o1, a) => match objetivo {
            Expr::Un(o2, b) => o1 == o2 && match_sustitucion(a, b, mapa),
            _ => false,
        },
        Expr::Bin(o1, a1, b1) => match objetivo {
            Expr::Bin(o2, a2, b2) => {
                o1 == o2 && match_sustitucion(a1, a2, mapa) && match_sustitucion(b1, b2, mapa)
            }
            _ => false,
        },
    }
}
fn sustituir_exprs(e: &Expr, mapa: &HashMap<u8, Expr>) -> Option<Expr> {
    match e {
        Expr::Var(i) => mapa.get(i).cloned(),
        Expr::Const(c) => Some(Expr::Const(*c)),
        Expr::Un(op, a) => Some(Expr::Un(*op, Box::new(sustituir_exprs(a, mapa)?))),
        Expr::Bin(op, a, b) => Some(Expr::Bin(
            *op,
            Box::new(sustituir_exprs(a, mapa)?),
            Box::new(sustituir_exprs(b, mapa)?),
        )),
    }
}
