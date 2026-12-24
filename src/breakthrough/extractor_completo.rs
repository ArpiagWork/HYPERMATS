//! APROX13: extraccion matematica COMPLETA desde Rust cientifico real.
//! Supera el cuello APROX12 (32/756 = 4,23 % univariantes x:f64 sin
//! instancia) ampliando la comprension, sin reconocedores por funcion,
//! repo o familia y sin soluciones aportadas por IA:
//! - funciones completas: indice de todas las `fn` con cuerpo del repo
//!   (nombre, parametros, retorno, archivo) y candidatas por retorno
//!   f64/f32 o por el patron comparable APROX12 `x: f64`;
//! - multiples variables: parametros numericos, campos `self.campo`,
//!   campos de parametros objeto e indices constantes se convierten en
//!   variables del DAG bajo contrato de dominio declarado por variable;
//! - dependencias: llamadas libres, de ruta y metodos `self.m()`/obj.m()
//!   se INLINEAN desde el indice del propio repo (sustitucion de
//!   parametros, limite de profundidad, deteccion de ciclos y de nodos);
//! - condiciones: if/else, else-if, match y retornos anticipados se
//!   conservan como nodos Sel(cond, a, b) cuando no son decidibles por
//!   intervalos sobre el contrato; si son decidibles se podan y cuentan;
//! - estructuras iterativas: for sobre rangos constantes (incl. .rev()),
//!   while decidible y loop se DESPLIEGAN con entorno simbolico
//!   (acumuladores, asignaciones compuestas, break/continue/return);
//! - metodos ampliados por identidad matematica exacta declarada
//!   (sinh/cosh/asinh/acosh/log2/log10/exp2/atan2/clamp/signum/mul_add),
//!   contados como expansiones: la identidad es exacta, el redondeo no
//!   es bit-identico al metodo original y asi se declara.
//! Abstencion con motivo en todo lo demas (bits, punteros, tuplas,
//! closures, macros no triviales, bucles no acotados, recursion...).
use super::extractor_rust::{tokenizar, Tok};
use super::real::{Bin, Expr, Un};
use super::simbolico::{coste as coste_expr, reformular};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug, PartialEq)]
pub enum Cond {
    Const(bool),
    Cmp(&'static str, A, A),
    And(Box<Cond>, Box<Cond>),
    Or(Box<Cond>, Box<Cond>),
    Not(Box<Cond>),
    EsNan(A),
    EsInf(A),
    EsFinito(A),
}
#[derive(Clone, Debug, PartialEq)]
pub enum A {
    Var(u8),
    Const(f64),
    Un(Un, Box<A>),
    Bin(Bin, Box<A>, Box<A>),
    Sel(Box<Cond>, Box<A>, Box<A>),
}
impl Cond {
    pub fn eval(&self, x: &[f64]) -> bool {
        match self {
            Cond::Const(b) => *b,
            Cond::Cmp(op, a, b) => {
                let (a, b) = (a.eval(x), b.eval(x));
                match *op {
                    "==" => a == b,
                    "!=" => a != b,
                    ">=" => a >= b,
                    "<=" => a <= b,
                    ">" => a > b,
                    _ => a < b,
                }
            }
            Cond::And(a, b) => a.eval(x) && b.eval(x),
            Cond::Or(a, b) => a.eval(x) || b.eval(x),
            Cond::Not(a) => !a.eval(x),
            Cond::EsNan(a) => a.eval(x).is_nan(),
            Cond::EsInf(a) => a.eval(x).is_infinite(),
            Cond::EsFinito(a) => a.eval(x).is_finite(),
        }
    }
    fn size(&self) -> usize {
        match self {
            Cond::Const(_) => 1,
            Cond::Cmp(_, a, b) => 1 + a.size() + b.size(),
            Cond::And(a, b) | Cond::Or(a, b) => 1 + a.size() + b.size(),
            Cond::Not(a) => 1 + a.size(),
            Cond::EsNan(a) | Cond::EsInf(a) | Cond::EsFinito(a) => 1 + a.size(),
        }
    }
    fn coste(&self) -> u64 {
        match self {
            Cond::Const(_) => 0,
            Cond::Cmp(_, a, b) => 1 + a.coste() + b.coste(),
            Cond::And(a, b) | Cond::Or(a, b) => 1 + a.coste() + b.coste(),
            Cond::Not(a) => 1 + a.coste(),
            Cond::EsNan(a) | Cond::EsInf(a) | Cond::EsFinito(a) => 1 + a.coste(),
        }
    }
    fn coste_cse_en(
        &self,
        vistos: &mut std::collections::HashSet<u32>,
        ids: &std::collections::HashMap<usize, u32>,
    ) -> u64 {
        match self {
            Cond::Const(_) => 0,
            Cond::Cmp(_, a, b) => 1 + a.coste_cse_en(vistos, ids) + b.coste_cse_en(vistos, ids),
            Cond::And(a, b) | Cond::Or(a, b) => {
                1 + a.coste_cse_en(vistos, ids) + b.coste_cse_en(vistos, ids)
            }
            Cond::Not(a) => 1 + a.coste_cse_en(vistos, ids),
            Cond::EsNan(a) | Cond::EsInf(a) | Cond::EsFinito(a) => 1 + a.coste_cse_en(vistos, ids),
        }
    }
    pub fn codigo(&self) -> String {
        self.codigo_mapa(None)
    }
    fn codigo_mapa(&self, mapa: Option<&std::collections::HashMap<usize, String>>) -> String {
        match self {
            Cond::Const(b) => b.to_string(),
            Cond::Cmp(op, a, b) => {
                format!("({} {} {})", a.codigo_mapa(mapa), op, b.codigo_mapa(mapa))
            }
            Cond::And(a, b) => format!("({} && {})", a.codigo_mapa(mapa), b.codigo_mapa(mapa)),
            Cond::Or(a, b) => format!("({} || {})", a.codigo_mapa(mapa), b.codigo_mapa(mapa)),
            Cond::Not(a) => format!("(!{})", a.codigo_mapa(mapa)),
            Cond::EsNan(a) => format!("({}).is_nan()", a.codigo_mapa(mapa)),
            Cond::EsInf(a) => format!("({}).is_infinite()", a.codigo_mapa(mapa)),
            Cond::EsFinito(a) => format!("({}).is_finite()", a.codigo_mapa(mapa)),
        }
    }
}
/// Internado estructural de A/Cond: id u32 por subarbol distinto,
/// clave (op, ids hijos) sin Strings. Igualdad = la del Debug que
/// se usaba como clave: Const por bits salvo NaN unificado
/// (-0.0 != 0.0; todo NaN imprime "NaN"). `ids` mapea puntero de
/// nodo -> id para reutilizar sin re-recorrer.
#[derive(Default)]
struct InternadorA {
    mapa: std::collections::HashMap<ClaveA, u32>,
    ids: std::collections::HashMap<usize, u32>,
}
#[derive(PartialEq, Eq, Hash)]
enum ClaveA {
    Var(u8),
    Const(u64),
    Un(Un, u32),
    Bin(Bin, u32, u32),
    Sel(u32, u32, u32),
    CondConst(bool),
    CondCmp(&'static str, u32, u32),
    CondAnd(u32, u32),
    CondOr(u32, u32),
    CondNot(u32),
    CondEsNan(u32),
    CondEsInf(u32),
    CondEsFinito(u32),
}
impl InternadorA {
    fn id_de(&mut self, clave: ClaveA) -> u32 {
        match self.mapa.get(&clave) {
            Some(&id) => id,
            None => {
                let id = self.mapa.len() as u32;
                self.mapa.insert(clave, id);
                id
            }
        }
    }
    fn internar(&mut self, a: &A) -> u32 {
        let clave = match a {
            A::Var(i) => ClaveA::Var(*i),
            A::Const(c) => ClaveA::Const(if c.is_nan() {
                f64::NAN.to_bits()
            } else {
                c.to_bits()
            }),
            A::Un(op, x) => {
                let ix = self.internar(x);
                ClaveA::Un(*op, ix)
            }
            A::Bin(op, x, y) => {
                let ix = self.internar(x);
                let iy = self.internar(y);
                ClaveA::Bin(*op, ix, iy)
            }
            A::Sel(c, x, y) => {
                let ic = self.internar_cond(c);
                let ix = self.internar(x);
                let iy = self.internar(y);
                ClaveA::Sel(ic, ix, iy)
            }
        };
        let id = self.id_de(clave);
        self.ids.insert(a as *const A as usize, id);
        id
    }
    fn internar_cond(&mut self, c: &Cond) -> u32 {
        let clave = match c {
            Cond::Const(b) => ClaveA::CondConst(*b),
            Cond::Cmp(op, a, b) => {
                let ia = self.internar(a);
                let ib = self.internar(b);
                ClaveA::CondCmp(op, ia, ib)
            }
            Cond::And(a, b) => {
                let ia = self.internar_cond(a);
                let ib = self.internar_cond(b);
                ClaveA::CondAnd(ia, ib)
            }
            Cond::Or(a, b) => {
                let ia = self.internar_cond(a);
                let ib = self.internar_cond(b);
                ClaveA::CondOr(ia, ib)
            }
            Cond::Not(a) => {
                let ia = self.internar_cond(a);
                ClaveA::CondNot(ia)
            }
            Cond::EsNan(a) => {
                let ia = self.internar(a);
                ClaveA::CondEsNan(ia)
            }
            Cond::EsInf(a) => {
                let ia = self.internar(a);
                ClaveA::CondEsInf(ia)
            }
            Cond::EsFinito(a) => {
                let ia = self.internar(a);
                ClaveA::CondEsFinito(ia)
            }
        };
        self.id_de(clave)
    }
}

impl A {
    pub fn eval(&self, x: &[f64]) -> f64 {
        // Directo, sin asignar un Expr::Const con Box por nodo y
        // evaluacion (validacion densa: 20.000 sondas x 2 arboles).
        // Mismo op.eval_f64 de real.rs: bit-identico.
        match self {
            A::Var(i) => x.get(*i as usize).copied().unwrap_or(f64::NAN),
            A::Const(c) => *c,
            A::Un(op, a) => op.eval_f64(a.eval(x)),
            A::Bin(op, a, b) => op.eval_f64(a.eval(x), b.eval(x)),
            A::Sel(c, a, b) => {
                if c.eval(x) {
                    a.eval(x)
                } else {
                    b.eval(x)
                }
            }
        }
    }
    pub fn size(&self) -> usize {
        match self {
            A::Var(_) | A::Const(_) => 1,
            A::Un(_, a) => 1 + a.size(),
            A::Bin(_, a, b) => 1 + a.size() + b.size(),
            A::Sel(c, a, b) => 1 + c.size() + a.size() + b.size(),
        }
    }
    pub fn coste(&self) -> u64 {
        match self {
            A::Var(_) | A::Const(_) => 0,
            A::Un(op, a) => {
                let c = match op {
                    Un::Neg | Un::Abs => 1,
                    Un::Inv | Un::Sqr => 2,
                    Un::Sqrt | Un::Cbrt => 4,
                    _ => 20,
                };
                c + a.coste()
            }
            A::Bin(op, a, b) => {
                let c = match op {
                    Bin::Add | Bin::Sub | Bin::Max | Bin::Min => 1,
                    Bin::Mul => 2,
                    Bin::Div => 4,
                    Bin::Hypot => 40, // libm cara (masiva2: 0,17-0,39x integral)
                    Bin::Pow | Bin::Beta | Bin::Atan2 => 25,
                };
                c + a.coste() + b.coste()
            }
            A::Sel(c, a, b) => 2 + c.coste() + a.coste().max(b.coste()),
        }
    }
    /// Coste con CSE estructural: un subarbol repetido se paga una
    /// vez (como hace LLVM con variables compartidas `let`). Sin
    /// esto el brazo original extraido infla coste y ganancia
    /// (masiva 420: kurbo 3,12x bench generado -> 1,75x integral).
    /// En Sel cada rama parte de los vistos de la condicion y se
    /// toma el maximo: compartir entre ramas no ahorra en ejecucion.
    pub fn coste_cse(&self) -> u64 {
        // Internado estructural O(n) con ids u32: antes cada nodo
        // Un/Bin formateaba format!("{self:?}") de TODO su subarbol
        // como clave String (O(n^2) caracteres y asignaciones).
        // La clave emula la igualdad Debug: -0.0 != 0.0, NaN == NaN.
        let mut internador = InternadorA::default();
        internador.internar(self);
        self.coste_cse_en(&mut std::collections::HashSet::new(), &internador.ids)
    }
    fn coste_cse_en(
        &self,
        vistos: &mut std::collections::HashSet<u32>,
        ids: &std::collections::HashMap<usize, u32>,
    ) -> u64 {
        match self {
            A::Var(_) | A::Const(_) => 0,
            A::Sel(c, a, b) => {
                let cc = c.coste_cse_en(vistos, ids);
                let (mut va, mut vb) = (vistos.clone(), vistos.clone());
                2 + cc
                    + a.coste_cse_en(&mut va, ids)
                        .max(b.coste_cse_en(&mut vb, ids))
            }
            A::Un(op, a) => {
                if !vistos.insert(ids[&(self as *const A as usize)]) {
                    return 0;
                }
                let c = match op {
                    Un::Neg | Un::Abs => 1,
                    Un::Inv | Un::Sqr => 2,
                    Un::Sqrt | Un::Cbrt => 4,
                    _ => 20,
                };
                c + a.coste_cse_en(vistos, ids)
            }
            A::Bin(op, a, b) => {
                if !vistos.insert(ids[&(self as *const A as usize)]) {
                    return 0;
                }
                let c = match op {
                    Bin::Add | Bin::Sub | Bin::Max | Bin::Min => 1,
                    Bin::Mul => 2,
                    Bin::Div => 4,
                    Bin::Hypot => 40,
                    Bin::Pow | Bin::Beta | Bin::Atan2 => 25,
                };
                c + a.coste_cse_en(vistos, ids) + b.coste_cse_en(vistos, ids)
            }
        }
    }
    /// Codegen con CSE explicito: subarboles repetidos de coste>=4
    /// se ligan con `let __cN` una sola vez, en orden creciente de
    /// tamano (el rhs solo usa ligaduras menores). Puro: sin efectos.
    pub fn codigo_cse(&self) -> String {
        // Internado O(n): antes contar() formateaba el Debug de cada
        // subarbol y clonaba el subarbol en cada nodo (or_insert
        // evalua su argumento siempre), y codigo_mapa reformateaba
        // el Debug de cada nodo para buscar en el mapa.
        let mut internador = InternadorA::default();
        internador.internar(self);
        // (conteo, size, coste, representante) por id, en orden de
        // primera aparicion postorden (antes: orden HashMap, no
        // determinista entre ejecuciones para empates de size).
        let mut entradas: Vec<(usize, usize, u64, &A)> = Vec::new();
        fn contar<'a>(
            a: &'a A,
            ids: &std::collections::HashMap<usize, u32>,
            entradas: &mut Vec<(usize, usize, u64, &'a A)>,
            pos: &mut std::collections::HashMap<u32, usize>,
        ) {
            match a {
                A::Un(_, x) => contar(x, ids, entradas, pos),
                A::Bin(_, x, y) => {
                    contar(x, ids, entradas, pos);
                    contar(y, ids, entradas, pos);
                }
                A::Sel(c, x, y) => {
                    contar_cond(c, ids, entradas, pos);
                    contar(x, ids, entradas, pos);
                    contar(y, ids, entradas, pos);
                }
                _ => {}
            }
            let id = ids[&(a as *const A as usize)];
            match pos.get(&id) {
                Some(&i) => entradas[i].0 += 1,
                None => {
                    pos.insert(id, entradas.len());
                    entradas.push((1, a.size(), a.coste(), a));
                }
            }
        }
        fn contar_cond<'a>(
            c: &'a Cond,
            ids: &std::collections::HashMap<usize, u32>,
            entradas: &mut Vec<(usize, usize, u64, &'a A)>,
            pos: &mut std::collections::HashMap<u32, usize>,
        ) {
            match c {
                Cond::Cmp(_, a, b) => {
                    contar(a, ids, entradas, pos);
                    contar(b, ids, entradas, pos);
                }
                Cond::And(a, b) | Cond::Or(a, b) => {
                    contar_cond(a, ids, entradas, pos);
                    contar_cond(b, ids, entradas, pos);
                }
                Cond::Not(a) => contar_cond(a, ids, entradas, pos),
                Cond::EsNan(a) | Cond::EsInf(a) | Cond::EsFinito(a) => {
                    contar(a, ids, entradas, pos)
                }
                Cond::Const(_) => {}
            }
        }
        let mut pos: std::collections::HashMap<u32, usize> = Default::default();
        contar(self, &internador.ids, &mut entradas, &mut pos);
        let mut cand: Vec<(usize, u32, &A)> = entradas
            .iter()
            .filter(|(n, _, coste, _)| *n >= 2 && *coste >= 4)
            .map(|(_, sz, _, a)| (*sz, internador.ids[&(*a as *const A as usize)], *a))
            .collect();
        cand.sort_by_key(|(sz, _, _)| *sz);
        if cand.is_empty() {
            return self.codigo();
        }
        // mapa puntero-de-nodo -> nombre __cN (solo nodos ligados;
        // todo nodo estructuralmente igual comparte nombre via id).
        // punteros por id, una pasada (antes se recorria todo el
        // mapa de ids por cada ligadura: O(candidatas x nodos)).
        let mut ptrs_por_id: std::collections::HashMap<u32, Vec<usize>> = Default::default();
        for (ptr, nid) in &internador.ids {
            ptrs_por_id.entry(*nid).or_default().push(*ptr);
        }
        let mut mapa: std::collections::HashMap<usize, String> = Default::default();
        let mut lets = String::new();
        for (i, (_, id, a)) in cand.iter().enumerate() {
            let nombre = format!("__c{i}");
            // rhs con las ligaduras menores ya en el mapa por puntero:
            // los subnodos del representante estan en internador.ids.
            let rhs = a.codigo_mapa(Some(&mapa));
            lets += &format!("let {nombre} = {rhs}; ");
            if let Some(ptrs) = ptrs_por_id.get(id) {
                for ptr in ptrs {
                    mapa.insert(*ptr, nombre.clone());
                }
            }
        }
        format!("{{ {lets}{} }}", self.codigo_mapa(Some(&mapa)))
    }
    pub fn a_expr(&self) -> Option<Expr> {
        match self {
            A::Var(i) => Some(Expr::Var(*i)),
            A::Const(c) => Some(Expr::Const(*c)),
            A::Un(op, a) => Some(Expr::Un(*op, Box::new(a.a_expr()?))),
            A::Bin(op, a, b) => Some(Expr::Bin(*op, Box::new(a.a_expr()?), Box::new(b.a_expr()?))),
            A::Sel(..) => None,
        }
    }
    pub fn desde_expr(e: &Expr) -> A {
        match e {
            Expr::Var(i) => A::Var(*i),
            Expr::Const(c) => A::Const(*c),
            Expr::Un(op, a) => A::Un(*op, Box::new(A::desde_expr(a))),
            Expr::Bin(op, a, b) => {
                A::Bin(*op, Box::new(A::desde_expr(a)), Box::new(A::desde_expr(b)))
            }
        }
    }
    pub fn contiene_sin_codegen(&self) -> bool {
        match self {
            A::Un(op, a) => {
                matches!(op, Un::Erf | Un::Erfc | Un::Lgamma | Un::Digamma | Un::Ncdf)
                    || a.contiene_sin_codegen()
            }
            A::Bin(op, a, b) => {
                *op == Bin::Beta || a.contiene_sin_codegen() || b.contiene_sin_codegen()
            }
            A::Sel(c, a, b) => {
                cond_sin_codegen(c) || a.contiene_sin_codegen() || b.contiene_sin_codegen()
            }
            _ => false,
        }
    }
    pub fn codigo(&self) -> String {
        self.codigo_mapa(None)
    }
    fn codigo_mapa(&self, mapa: Option<&std::collections::HashMap<usize, String>>) -> String {
        if let Some(m) = mapa {
            if let Some(n) = m.get(&(self as *const A as usize)) {
                return n.clone();
            }
        }
        match self {
            A::Var(i) => format!("v[{i}]"),
            A::Const(c) => {
                if c.is_finite() {
                    format!("{c:?}")
                } else if c.is_nan() {
                    "f64::NAN".into()
                } else if *c > 0.0 {
                    "f64::INFINITY".into()
                } else {
                    "f64::NEG_INFINITY".into()
                }
            }
            A::Un(op, a) => {
                let x = a.codigo_mapa(mapa);
                match op {
                    Un::Neg => format!("(-({x}))"),
                    Un::Inv => format!("(1.0 / ({x}))"),
                    Un::Sqr => format!("(({x}) * ({x}))"),
                    Un::Abs => format!("({x}).abs()"),
                    Un::Sqrt => format!("({x}).sqrt()"),
                    Un::Cbrt => format!("({x}).cbrt()"),
                    Un::Exp => format!("({x}).exp()"),
                    Un::Expm1 => format!("({x}).exp_m1()"),
                    Un::Log => format!("({x}).ln()"),
                    Un::Log1p => format!("({x}).ln_1p()"),
                    Un::Sin => format!("({x}).sin()"),
                    Un::Cos => format!("({x}).cos()"),
                    Un::Tan => format!("({x}).tan()"),
                    Un::Asin => format!("({x}).asin()"),
                    Un::Acos => format!("({x}).acos()"),
                    Un::Atan => format!("({x}).atan()"),
                    Un::Tanh => format!("({x}).tanh()"),
                    Un::Atanh => format!("({x}).atanh()"),
                    Un::Sinh => format!("({x}).sinh()"),
                    Un::Cosh => format!("({x}).cosh()"),
                    Un::Asinh => format!("({x}).asinh()"),
                    Un::Acosh => format!("({x}).acosh()"),
                    Un::Log2 => format!("({x}).log2()"),
                    Un::Log10 => format!("({x}).log10()"),
                    Un::Exp2 => format!("({x}).exp2()"),
                    _ => "f64::NAN".into(),
                }
            }
            A::Bin(op, a, b) => {
                let (x, y) = (a.codigo_mapa(mapa), b.codigo_mapa(mapa));
                match op {
                    Bin::Add => format!("(({x}) + ({y}))"),
                    Bin::Sub => format!("(({x}) - ({y}))"),
                    Bin::Mul => format!("(({x}) * ({y}))"),
                    Bin::Div => format!("(({x}) / ({y}))"),
                    Bin::Pow => format!("({x}).powf({y})"),
                    Bin::Hypot => format!("({x}).hypot({y})"),
                    Bin::Max => format!("({x}).max({y})"),
                    Bin::Min => format!("({x}).min({y})"),
                    Bin::Beta => "f64::NAN".into(),
                    Bin::Atan2 => format!("({x}).atan2({y})"),
                }
            }
            A::Sel(c, a, b) => format!(
                "(if {} {{ {} }} else {{ {} }})",
                c.codigo_mapa(mapa),
                a.codigo_mapa(mapa),
                b.codigo_mapa(mapa)
            ),
        }
    }
}
fn cond_sin_codegen(c: &Cond) -> bool {
    match c {
        Cond::Const(_) => false,
        Cond::Cmp(_, a, b) => a.contiene_sin_codegen() || b.contiene_sin_codegen(),
        Cond::And(a, b) | Cond::Or(a, b) => cond_sin_codegen(a) || cond_sin_codegen(b),
        Cond::Not(a) => cond_sin_codegen(a),
        Cond::EsNan(a) | Cond::EsInf(a) | Cond::EsFinito(a) => a.contiene_sin_codegen(),
    }
}
/// Reformulacion simbolica/estabilidad APROX9 sobre los subarboles sin
/// Sel; las ramas de cada Sel se reformulan por separado.
pub fn reformular_arbol(a: &A) -> A {
    if let Some(e) = a.a_expr() {
        let (r, _) = reformular(&e);
        return A::desde_expr(&r);
    }
    match a {
        A::Sel(c, x, y) => A::Sel(
            Box::new(reformular_cond(c)),
            Box::new(reformular_arbol(x)),
            Box::new(reformular_arbol(y)),
        ),
        A::Un(op, x) => A::Un(*op, Box::new(reformular_arbol(x))),
        A::Bin(op, x, y) => A::Bin(
            *op,
            Box::new(reformular_arbol(x)),
            Box::new(reformular_arbol(y)),
        ),
        otro => otro.clone(),
    }
}
fn reformular_cond(c: &Cond) -> Cond {
    match c {
        Cond::Cmp(op, a, b) => Cond::Cmp(op, reformular_arbol(a), reformular_arbol(b)),
        Cond::And(a, b) => Cond::And(Box::new(reformular_cond(a)), Box::new(reformular_cond(b))),
        Cond::Or(a, b) => Cond::Or(Box::new(reformular_cond(a)), Box::new(reformular_cond(b))),
        Cond::Not(a) => Cond::Not(Box::new(reformular_cond(a))),
        Cond::EsNan(a) => Cond::EsNan(reformular_arbol(a)),
        Cond::EsInf(a) => Cond::EsInf(reformular_arbol(a)),
        Cond::EsFinito(a) => Cond::EsFinito(reformular_arbol(a)),
        otro => otro.clone(),
    }
}
pub fn coste_expr_de(a: &A) -> Option<u64> {
    a.a_expr().map(|e| coste_expr(&e))
}

// ---------------- indice de funciones del repo ----------------
#[derive(Clone, Debug)]
pub struct FnDef {
    pub nombre: String,
    pub archivo: String,
    pub params: Vec<(String, String)>, // (nombre, tipo); self = ("self", tipo)
    pub retorno: String,
    pub cuerpo: Vec<Tok>,
    /// Parametros de tipo declarados (fn + impl/trait envolvente).
    pub genericos: Vec<String>,
    /// Cabecera del impl/trait envolvente ("" si fn libre).
    pub contexto: String,
    /// Clausula where de la fn ("" si no hay).
    pub cotas: String,
}
fn idents_tipo(s: &str) -> Vec<String> {
    s.split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .filter(|x| !x.is_empty() && !x.chars().next().unwrap().is_ascii_digit())
        .map(|x| x.to_string())
        .collect()
}
impl FnDef {
    pub fn es_univariante_x(&self) -> bool {
        self.params
            .iter()
            .any(|(n, t)| n == "x" && t.trim() == "f64")
    }
    /// Candidatura generica (mision 420): la puerta historica solo
    /// aceptaba retorno f64/f32 literal y descartaba el codigo
    /// cientifico generico (Self/T/T::Asociado/Tipo<T>), que era el
    /// cuello medido en APROX13/E2E (simba/wide/matrixmultiply ~0).
    /// Clases:
    /// - "literal": retorno f64/f32 (comportamiento historico).
    /// - "generica_escalar": retorno Self, un parametro de tipo, o
    ///   tipo asociado de Self/parametro (Self::RealField, T::Output).
    ///   Instanciable mecanicamente a f64; la extraccion y la
    ///   validacion densa deciden, con abstencion trazable.
    /// - "generica_compuesta": retorno Tipo<...generico...>, tupla de
    ///   Self/genericos u Option<Self>: NO es un escalar; solo entra
    ///   por proyeccion de componentes (extraer_componentes), nunca
    ///   como DAG escalar del todo.
    /// Sin reconocedores por repo/funcion: solo sintaxis de tipos y
    /// los genericos declarados en la propia firma/contexto.
    pub fn clase_candidatura(&self) -> Option<&'static str> {
        if self.retorno.contains("f64") || self.retorno.contains("f32") || self.es_univariante_x() {
            return Some("literal");
        }
        let r = self.retorno.trim();
        if r.is_empty() {
            return None;
        }
        let ids = idents_tipo(r);
        let es_gen = |x: &str| x == "Self" || self.genericos.iter().any(|g| g == x);
        if ids.len() == 1 && es_gen(&ids[0]) {
            return Some("generica_escalar");
        }
        // Self::Asociado / T::Asociado (sin mas genericos dentro)
        if ids.len() == 2 && es_gen(&ids[0]) && r.contains("::") && !r.contains('<') {
            return Some("generica_escalar");
        }
        if ids.iter().any(|x| es_gen(x)) {
            return Some("generica_compuesta");
        }
        None
    }
    pub fn es_candidata(&self) -> bool {
        matches!(
            self.clase_candidatura(),
            Some("literal") | Some("generica_escalar")
        )
    }
    /// Huella para deduplicar codigo generado por macros (glam:
    /// miles de copias del mismo cuerpo con distinto tipo concreto).
    pub fn huella(&self) -> u64 {
        use std::collections::hash_map::DefaultHasher;
        use std::hash::{Hash, Hasher};
        let mut h = DefaultHasher::new();
        self.nombre.hash(&mut h);
        self.retorno.hash(&mut h);
        for t in &self.cuerpo {
            match t {
                Tok::Id(s) => {
                    0u8.hash(&mut h);
                    s.hash(&mut h);
                }
                Tok::Num(v) => {
                    1u8.hash(&mut h);
                    v.to_bits().hash(&mut h);
                }
                Tok::Sym(s) => {
                    2u8.hash(&mut h);
                    s.hash(&mut h);
                }
            }
        }
        h.finish()
    }
    pub fn aridad(&self) -> usize {
        self.params.iter().filter(|(n, _)| n != "self").count()
    }
}
pub struct Indice {
    pub defs: Vec<FnDef>,
    por_nombre: HashMap<String, Vec<usize>>,
}
fn texto(toks: &[Tok]) -> String {
    toks.iter()
        .map(|t| match t {
            Tok::Id(s) => s.clone(),
            Tok::Num(v) => format!("{v}"),
            Tok::Sym(s) => s.clone(),
        })
        .collect::<Vec<_>>()
        .join(" ")
}
fn fin_bloque(t: &[Tok], ini: usize) -> Option<usize> {
    let mut prof = 0i32;
    for (i, tok) in t.iter().enumerate().skip(ini) {
        match tok {
            Tok::Sym(s) if s == "{" => prof += 1,
            Tok::Sym(s) if s == "}" => {
                prof -= 1;
                if prof == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}
/// Nombres de parametros de tipo del primer grupo <...> de una
/// cabecera (fn/impl/trait): `impl<T: Float, const N: usize>` -> [T].
fn genericos_de(toks: &[Tok]) -> Vec<String> {
    // todos los grupos <...> de nivel superior de la cabecera
    let mut out: Vec<String> = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        if toks[i] != Tok::Sym("<".into()) {
            i += 1;
            continue;
        }
        let mut prof = 0i32;
        let mut partes: Vec<Vec<Tok>> = vec![Vec::new()];
        while i < toks.len() {
            let tok = &toks[i];
            i += 1;
            match tok {
                Tok::Sym(s) if s == "<" => {
                    prof += 1;
                    if prof > 1 {
                        partes.last_mut().unwrap().push(tok.clone());
                    }
                }
                Tok::Sym(s) if s == ">" => {
                    prof -= 1;
                    if prof == 0 {
                        break;
                    }
                    partes.last_mut().unwrap().push(tok.clone());
                }
                Tok::Sym(s) if s == "," && prof == 1 => partes.push(Vec::new()),
                _ => partes.last_mut().unwrap().push(tok.clone()),
            }
        }
        for parte in partes {
            if let Some(Tok::Id(n)) = parte.first() {
                if n != "const"
                    && n.chars().next().unwrap().is_ascii_uppercase()
                    && !out.contains(n)
                {
                    out.push(n.clone());
                }
            }
        }
    }
    out
}
/// Contexto impl/trait envolvente por posicion de token: pila de
/// llaves; solo `impl`/`trait` en posicion de item (tras }/;/ { o
/// pub/unsafe) abre contexto, no el `impl Trait` de un parametro.
fn contextos(t: &[Tok]) -> Vec<String> {
    let mut out = vec![String::new(); t.len()];
    let mut pila: Vec<Option<String>> = Vec::new();
    let mut pendiente: Option<String> = None;
    for i in 0..t.len() {
        out[i] = pila
            .iter()
            .rev()
            .find_map(|x| x.clone())
            .unwrap_or_default();
        match &t[i] {
            Tok::Id(s) if (s == "impl" || s == "trait") && pendiente.is_none() => {
                let prev_ok = i == 0
                    || matches!(&t[i - 1],
                    Tok::Sym(x) if x == "}" || x == ";" || x == "{" || x == "]")
                    || matches!(&t[i - 1], Tok::Id(x)
                        if x == "pub" || x == "unsafe" || x == "default");
                if prev_ok {
                    // cabecera hasta { o ; de nivel 0
                    let mut prof = 0i32;
                    let mut k = i;
                    while k < t.len() {
                        match &t[k] {
                            Tok::Sym(x) if x == "<" || x == "(" || x == "[" => prof += 1,
                            Tok::Sym(x) if x == ">" || x == ")" || x == "]" => prof -= 1,
                            Tok::Sym(x) if (x == "{" || x == ";") && prof <= 0 => break,
                            _ => {}
                        }
                        k += 1;
                    }
                    if k < t.len() && t[k] == Tok::Sym("{".into()) {
                        pendiente = Some(texto(&t[i..k]));
                    }
                }
            }
            Tok::Sym(s) if s == "{" => pila.push(pendiente.take()),
            Tok::Sym(s) if s == "}" => {
                pila.pop();
            }
            _ => {}
        }
    }
    out
}
pub fn construir_indice(archivos: &[(String, String)]) -> Indice {
    let mut defs = Vec::new();
    for (archivo, fuente) in archivos {
        let t = tokenizar(fuente);
        let ctx = contextos(&t);
        let mut i = 0;
        while i + 1 < t.len() {
            if t[i] != Tok::Id("fn".into()) {
                i += 1;
                continue;
            }
            let nombre = match &t[i + 1] {
                Tok::Id(n) => n.clone(),
                _ => {
                    i += 1;
                    continue;
                }
            };
            let mut j = i + 2;
            let mut genericos_fn: Vec<String> = Vec::new();
            if j < t.len() && t[j] == Tok::Sym("<".into()) {
                let ini_g = j;
                let mut prof = 0i32;
                while j < t.len() {
                    match &t[j] {
                        Tok::Sym(s) if s == "<" => prof += 1,
                        Tok::Sym(s) if s == ">" => {
                            prof -= 1;
                            if prof == 0 {
                                j += 1;
                                break;
                            }
                        }
                        _ => {}
                    }
                    j += 1;
                }
                genericos_fn = genericos_de(&t[ini_g..j]);
            }
            if j >= t.len() || t[j] != Tok::Sym("(".into()) {
                i += 1;
                continue;
            }
            let ini_params = j;
            let mut prof = 0i32;
            while j < t.len() {
                match &t[j] {
                    Tok::Sym(s) if s == "(" => prof += 1,
                    Tok::Sym(s) if s == ")" => {
                        prof -= 1;
                        if prof == 0 {
                            break;
                        }
                    }
                    _ => {}
                }
                j += 1;
            }
            if j >= t.len() {
                break;
            }
            let params_toks = &t[ini_params + 1..j];
            j += 1;
            let mut retorno = String::new();
            if j + 1 < t.len() && t[j] == Tok::Sym("->".into()) {
                let ini = j + 1;
                let mut k = ini;
                let mut prof2 = 0i32;
                while k < t.len() {
                    match &t[k] {
                        Tok::Sym(s) if s == "(" || s == "[" || s == "<" => prof2 += 1,
                        Tok::Sym(s) if s == ")" || s == "]" || s == ">" => prof2 -= 1,
                        Tok::Sym(s) if (s == "{" || s == ";") && prof2 == 0 => break,
                        Tok::Id(s) if s == "where" && prof2 == 0 => break,
                        _ => {}
                    }
                    k += 1;
                }
                retorno = texto(&t[ini..k]);
                j = k;
            }
            // clausula where ... hasta { o ; (se conserva como cotas)
            let mut cotas = String::new();
            if j < t.len() && t[j] == Tok::Id("where".into()) {
                let ini_w = j;
                while j < t.len() && t[j] != Tok::Sym("{".into()) && t[j] != Tok::Sym(";".into()) {
                    j += 1;
                }
                cotas = texto(&t[ini_w..j]);
            }
            while j < t.len() && t[j] != Tok::Sym("{".into()) && t[j] != Tok::Sym(";".into()) {
                j += 1;
            }
            if j >= t.len() || t[j] == Tok::Sym(";".into()) {
                i = j + 1;
                continue;
            }
            let fin = match fin_bloque(&t, j) {
                Some(f) => f,
                None => break,
            };
            // parametros: split por comas de nivel 0
            let mut params = Vec::new();
            let mut partes: Vec<Vec<Tok>> = vec![Vec::new()];
            let mut prof3 = 0i32;
            for tok in params_toks {
                match tok {
                    Tok::Sym(s) if s == "(" || s == "[" || s == "<" => prof3 += 1,
                    Tok::Sym(s) if s == ")" || s == "]" || s == ">" => prof3 -= 1,
                    Tok::Sym(s) if s == "," && prof3 == 0 => {
                        partes.push(Vec::new());
                        continue;
                    }
                    _ => {}
                }
                partes.last_mut().unwrap().push(tok.clone());
            }
            for parte in partes {
                if parte.is_empty() {
                    continue;
                }
                if parte.iter().any(|x| *x == Tok::Id("self".into()))
                    && !parte.iter().any(|x| *x == Tok::Sym(":".into()))
                {
                    params.push(("self".to_string(), texto(&parte)));
                    continue;
                }
                if let Some(pos) = parte.iter().position(|x| *x == Tok::Sym(":".into())) {
                    let nombre_p = parte[..pos]
                        .iter()
                        .rev()
                        .find_map(|x| match x {
                            Tok::Id(s) if s != "mut" && s != "ref" => Some(s.clone()),
                            _ => None,
                        })
                        .unwrap_or_default();
                    params.push((nombre_p, texto(&parte[pos + 1..])));
                } else {
                    params.push((String::new(), texto(&parte)));
                }
            }
            let contexto = ctx.get(i).cloned().unwrap_or_default();
            let mut genericos = genericos_de(&tokenizar(&contexto));
            for g in genericos_fn {
                if !genericos.contains(&g) {
                    genericos.push(g);
                }
            }
            defs.push(FnDef {
                nombre,
                archivo: archivo.clone(),
                params,
                retorno,
                cuerpo: t[j..=fin].to_vec(),
                genericos,
                contexto,
                cotas,
            });
            i = fin + 1;
        }
    }
    let mut por_nombre: HashMap<String, Vec<usize>> = HashMap::new();
    for (i, d) in defs.iter().enumerate() {
        por_nombre.entry(d.nombre.clone()).or_default().push(i);
    }
    Indice { defs, por_nombre }
}

// ---------------- parser simbolico completo ----------------
pub struct ExtraccionCompleta {
    pub arbol: A,
    pub vars: Vec<String>,
    pub dominios: Vec<(f64, f64)>,
    pub nodos: usize,
    pub coste: u64,
    pub inlinings: usize,
    pub iteraciones_bucle: usize,
    pub sels: usize,
    pub ramas_podadas: usize,
    pub constantes_plegadas: usize,
    pub expansiones: usize,
    /// Componente proyectado (campo/compK) si el retorno compuesto
    /// se extrajo por componentes; None = valor escalar completo.
    pub componente: Option<String>,
    /// La funcion (o alguna inlineada) es aritmetica f32: el DAG
    /// f64 no modela el redondeo por operacion ni powi f32, asi
    /// que ninguna mejora/certificado sobre el es afirmable sin
    /// modelo de tipos. El motor la excluye de mejoras.
    pub es_f32: bool,
}
#[derive(Clone, PartialEq)]
enum Flujo {
    Normal,
    Retorno,
    Break,
    Continue,
}
struct Salida {
    valor: Option<A>,
    flujo: Flujo,
}
impl Salida {
    fn normal(v: Option<A>) -> Self {
        Salida {
            valor: v,
            flujo: Flujo::Normal,
        }
    }
}
struct P<'a> {
    t: Vec<Tok>,
    pos: usize,
    env: HashMap<String, A>,
    objetos: HashSet<String>,
    vars: Vec<String>,
    dominios: Vec<(f64, f64)>,
    var_idx: HashMap<String, u8>,
    indice: &'a Indice,
    archivo: String,
    self_base: Option<String>,
    pila: Vec<String>,
    inlinings: usize,
    iteraciones: usize,
    sels: usize,
    podadas: usize,
    plegadas: usize,
    expansiones: usize,
    proyeccion: Option<usize>,
    proyeccion_desde: usize,
    componente: Option<String>,
    compuesto: bool,
    genericos: HashSet<String>,
    toco_f32: bool,
    compuestos_desnudos: HashSet<String>,
    proyecciones: usize,
}
const DOM_F: (f64, f64) = (0.05, 0.95);
impl<'a> P<'a> {
    fn peek(&self) -> Option<&Tok> {
        self.t.get(self.pos)
    }
    fn peek2(&self, k: usize) -> Option<&Tok> {
        self.t.get(self.pos + k)
    }
    fn es_sym(&self, s: &str) -> bool {
        self.peek() == Some(&Tok::Sym(s.into()))
    }
    fn es_id(&self, s: &str) -> bool {
        self.peek() == Some(&Tok::Id(s.into()))
    }
    fn come_sym(&mut self, s: &str) -> bool {
        if self.es_sym(s) {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn come_id(&mut self, s: &str) -> bool {
        if self.es_id(s) {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn espera_sym(&mut self, s: &str) -> Result<(), String> {
        if self.come_sym(s) {
            Ok(())
        } else {
            Err(format!("se_esperaba_{s}_en_{:?}", self.peek()))
        }
    }
    fn ident(&mut self) -> Result<String, String> {
        match self.peek().cloned() {
            Some(Tok::Id(n)) => {
                self.pos += 1;
                Ok(n)
            }
            o => Err(format!("se_esperaba_ident_en_{o:?}")),
        }
    }
    /// Proyeccion de componente solo en la expresion final del cuerpo
    /// (tras el ultimo ; de nivel superior) o dentro de un inline que
    /// la produce (p. ej. from_polar -> new(r cos, r sin)); un
    /// constructor en un let intermedio no se proyecta.
    fn puede_proyectar(&self) -> bool {
        self.proyeccion.is_some() && (self.pila.len() > 1 || self.pos >= self.proyeccion_desde)
    }
    fn proyecta(&mut self, elems: Vec<(String, A)>) -> Result<A, String> {
        if self.proyecciones > 0 {
            return Err("proyeccion_anidada".into());
        }
        let k = self.proyeccion.unwrap();
        match elems.into_iter().nth(k) {
            Some((nombre, e)) => {
                self.proyecciones += 1;
                self.componente = Some(nombre);
                self.expansiones += 1;
                Ok(e)
            }
            None => Err("proyeccion_fuera_de_rango".into()),
        }
    }
    /// La primaria que empieza en `ini` y termina en self.pos es
    /// directamente el valor final del cuerpo (solo llaves,
    /// parentesis, `return` o `;` alrededor), no un operando,
    /// argumento ni elemento de tupla/struct. Solo entonces un
    /// `Self::one()` compuesto puede proyectarse a (1,0,..):
    /// anidado en aritmetica escalar de la componente k>0 es el
    /// escalar 1 (o abstencion si la cabeza es compuesta), nunca 0.
    /// Dentro de un inline (pila>1) la posicion en el llamante se
    /// desconoce: no es directo.
    fn es_valor_final_directo(&self, ini: usize) -> bool {
        if self.pila.len() > 1 {
            return false;
        }
        let mut i = ini;
        while i > 0 {
            match &self.t[i - 1] {
                Tok::Sym(s) if s == "{" || s == "(" || s == ";" => i -= 1,
                Tok::Id(s) if s == "return" => i -= 1,
                _ => return false,
            }
            // tras un ; o { de nivel superior ya no importa lo previo
            if matches!(&self.t[i], Tok::Sym(s) if s == ";" || s == "{") {
                break;
            }
        }
        self.t[self.pos..].iter().all(|t| {
            matches!(t,
            Tok::Sym(s) if s == "}" || s == ")" || s == ";")
        })
    }
    fn struct_literal_proyectado(&mut self) -> Result<A, String> {
        self.espera_sym("{")?;
        let mut elems = Vec::new();
        while !self.es_sym("}") {
            if self.come_sym("..") {
                return Err("struct_literal_update".into());
            }
            let campo = self.ident()?;
            let v = if self.come_sym(":") {
                self.expr()?
            } else if let Some(e) = self.env.get(&campo).cloned() {
                e
            } else {
                self.var_para(&campo, DOM_F)?
            };
            elems.push((campo, v));
            if !self.come_sym(",") {
                break;
            }
        }
        self.espera_sym("}")?;
        self.proyecta(elems)
    }
    fn var_para(&mut self, clave: &str, dom: (f64, f64)) -> Result<A, String> {
        if let Some(i) = self.var_idx.get(clave) {
            return Ok(A::Var(*i));
        }
        if self.vars.len() >= 64 {
            return Err("demasiadas_variables".into());
        }
        let i = self.vars.len() as u8;
        self.vars.push(clave.to_string());
        self.dominios.push(dom);
        self.var_idx.insert(clave.to_string(), i);
        Ok(A::Var(i))
    }
    fn mk_un(&mut self, op: Un, e: A) -> A {
        if let A::Const(c) = e {
            let v = A::Un(op, Box::new(A::Const(c))).eval(&[]);
            if v.is_finite() {
                self.plegadas += 1;
                return A::Const(v);
            }
        }
        if op == Un::Neg {
            if let A::Un(Un::Neg, inner) = &e {
                return (**inner).clone();
            }
        }
        A::Un(op, Box::new(e))
    }
    fn mk_bin(&mut self, op: Bin, a: A, b: A) -> A {
        if let (A::Const(x), A::Const(y)) = (&a, &b) {
            let v = A::Bin(op, Box::new(A::Const(*x)), Box::new(A::Const(*y))).eval(&[]);
            if v.is_finite() {
                self.plegadas += 1;
                return A::Const(v);
            }
        }
        match (op, &a, &b) {
            (Bin::Add, _, A::Const(c)) if *c == 0.0 => return a,
            (Bin::Add, A::Const(c), _) if *c == 0.0 => return b,
            (Bin::Mul, _, A::Const(c)) if *c == 1.0 => return a,
            (Bin::Mul, A::Const(c), _) if *c == 1.0 => return b,
            (Bin::Div, _, A::Const(c)) if *c == 1.0 => return a,
            _ => {}
        }
        A::Bin(op, Box::new(a), Box::new(b))
    }
    fn const_de(&self, e: &A) -> Option<f64> {
        if let A::Const(c) = e {
            Some(*c)
        } else {
            None
        }
    }
    // intervalos gruesos sobre el contrato (solo para podar decidibles)
    fn intervalo(&self, e: &A) -> (f64, f64) {
        const INF: f64 = f64::INFINITY;
        match e {
            A::Var(i) => self.dominios.get(*i as usize).copied().unwrap_or(DOM_F),
            A::Const(c) => (*c, *c),
            A::Sel(_, a, b) => {
                let (x, y) = (self.intervalo(a), self.intervalo(b));
                (x.0.min(y.0), x.1.max(y.1))
            }
            A::Un(op, a) => {
                let (lo, hi) = self.intervalo(a);
                match op {
                    Un::Neg => (-hi, -lo),
                    Un::Abs => {
                        if lo >= 0.0 {
                            (lo, hi)
                        } else if hi <= 0.0 {
                            (-hi, -lo)
                        } else {
                            (0.0, lo.abs().max(hi.abs()))
                        }
                    }
                    Un::Inv => {
                        if lo > 0.0 || hi < 0.0 {
                            (1.0 / hi, 1.0 / lo)
                        } else {
                            (-INF, INF)
                        }
                    }
                    Un::Sqr => {
                        let m = lo.abs().max(hi.abs());
                        (
                            if lo <= 0.0 && hi >= 0.0 {
                                0.0
                            } else {
                                lo.abs().min(hi.abs()).powi(2)
                            },
                            m * m,
                        )
                    }
                    Un::Sqrt => {
                        if hi < 0.0 {
                            (f64::NAN, f64::NAN)
                        } else {
                            (lo.max(0.0).sqrt(), hi.sqrt())
                        }
                    }
                    Un::Exp | Un::Expm1 => {
                        let f = |v: f64| if *op == Un::Exp { v.exp() } else { v.exp_m1() };
                        (f(lo), f(hi))
                    }
                    Un::Log | Un::Log1p => {
                        let d = if *op == Un::Log { 0.0 } else { -1.0 };
                        if hi <= d {
                            (f64::NAN, f64::NAN)
                        } else if lo <= d {
                            (-INF, (hi - d).ln())
                        } else {
                            ((lo - d).ln(), (hi - d).ln())
                        }
                    }
                    Un::Sin | Un::Cos => (-1.0, 1.0),
                    Un::Tanh => (lo.tanh(), hi.tanh()),
                    Un::Atan => (lo.atan(), hi.atan()),
                    Un::Asin => {
                        if lo >= -1.0 && hi <= 1.0 {
                            (lo.asin(), hi.asin())
                        } else {
                            (-INF, INF)
                        }
                    }
                    Un::Acos => {
                        if lo >= -1.0 && hi <= 1.0 {
                            (hi.acos(), lo.acos())
                        } else {
                            (-INF, INF)
                        }
                    }
                    _ => (-INF, INF),
                }
            }
            A::Bin(op, a, b) => {
                let (x, y) = (self.intervalo(a), self.intervalo(b));
                match op {
                    Bin::Add => (x.0 + y.0, x.1 + y.1),
                    Bin::Sub => (x.0 - y.1, x.1 - y.0),
                    Bin::Mul => {
                        let ps = [x.0 * y.0, x.0 * y.1, x.1 * y.0, x.1 * y.1];
                        (
                            ps.iter().cloned().fold(INF, f64::min),
                            ps.iter().cloned().fold(-INF, f64::max),
                        )
                    }
                    Bin::Div => {
                        if y.0 > 0.0 || y.1 < 0.0 {
                            let ps = [x.0 / y.0, x.0 / y.1, x.1 / y.0, x.1 / y.1];
                            (
                                ps.iter().cloned().fold(INF, f64::min),
                                ps.iter().cloned().fold(-INF, f64::max),
                            )
                        } else {
                            (-INF, INF)
                        }
                    }
                    Bin::Max => (x.0.max(y.0), x.1.max(y.1)),
                    Bin::Min => (x.0.min(y.0), x.1.min(y.1)),
                    Bin::Hypot => (
                        0.0,
                        x.0.abs().max(x.1.abs()).hypot(y.0.abs().max(y.1.abs())),
                    ),
                    _ => (-INF, INF),
                }
            }
        }
    }
    fn cond_decidible(&self, c: &Cond) -> Option<bool> {
        match c {
            Cond::Const(b) => Some(*b),
            Cond::And(a, b) => match (self.cond_decidible(a), self.cond_decidible(b)) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(true), Some(true)) => Some(true),
                _ => None,
            },
            Cond::Or(a, b) => match (self.cond_decidible(a), self.cond_decidible(b)) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(false), Some(false)) => Some(false),
                _ => None,
            },
            Cond::Not(a) => self.cond_decidible(a).map(|b| !b),
            Cond::EsFinito(a) => {
                let (lo, hi) = self.intervalo(a);
                if lo.is_finite() && hi.is_finite() {
                    Some(true)
                } else {
                    None
                }
            }
            Cond::EsNan(a) => {
                let (lo, hi) = self.intervalo(a);
                if lo.is_finite() && hi.is_finite() {
                    Some(false)
                } else {
                    None
                }
            }
            Cond::EsInf(a) => {
                let (lo, hi) = self.intervalo(a);
                if lo.is_finite() && hi.is_finite() {
                    Some(false)
                } else {
                    None
                }
            }
            Cond::Cmp(op, a, b) => {
                let (x, y) = (self.intervalo(a), self.intervalo(b));
                if x.0.is_nan() || y.0.is_nan() {
                    return None;
                }
                match *op {
                    ">" => {
                        if x.0 > y.1 {
                            Some(true)
                        } else if x.1 <= y.0 {
                            Some(false)
                        } else {
                            None
                        }
                    }
                    ">=" => {
                        if x.0 >= y.1 {
                            Some(true)
                        } else if x.1 < y.0 {
                            Some(false)
                        } else {
                            None
                        }
                    }
                    "<" => {
                        if x.1 < y.0 {
                            Some(true)
                        } else if x.0 >= y.1 {
                            Some(false)
                        } else {
                            None
                        }
                    }
                    "<=" => {
                        if x.1 <= y.0 {
                            Some(true)
                        } else if x.0 > y.1 {
                            Some(false)
                        } else {
                            None
                        }
                    }
                    "==" => {
                        if x.0 == x.1 && y.0 == y.1 {
                            Some(x.0 == y.0)
                        } else if x.1 < y.0 || y.1 < x.0 {
                            Some(false)
                        } else {
                            None
                        }
                    }
                    _ => {
                        if x.1 < y.0 || y.1 < x.0 {
                            Some(true)
                        } else if x.0 == x.1 && y.0 == y.1 {
                            Some(x.0 != y.0)
                        } else {
                            None
                        }
                    }
                }
            }
        }
    }
    fn mk_sel(&mut self, c: Cond, a: A, b: A) -> A {
        if let Some(v) = self.cond_decidible(&c) {
            self.podadas += 1;
            return if v { a } else { b };
        }
        if a == b {
            return a;
        }
        self.sels += 1;
        A::Sel(Box::new(c), Box::new(a), Box::new(b))
    }
    fn cond_de(&self, a: A) -> Cond {
        match a {
            A::Sel(c, x, y) if *x == A::Const(1.0) && *y == A::Const(0.0) => *c,
            A::Const(c) => Cond::Const(c != 0.0),
            otro => Cond::Cmp("!=", otro, A::Const(0.0)),
        }
    }
    // ---- expresiones ----
    fn expr(&mut self) -> Result<A, String> {
        self.expr_or()
    }
    fn expr_or(&mut self) -> Result<A, String> {
        let mut lhs = self.expr_and()?;
        while self.come_sym("||") {
            let rhs = self.expr_and()?;
            let c = Cond::Or(Box::new(self.cond_de(lhs)), Box::new(self.cond_de(rhs)));
            lhs = self.mk_sel(c, A::Const(1.0), A::Const(0.0));
        }
        Ok(lhs)
    }
    fn expr_and(&mut self) -> Result<A, String> {
        let mut lhs = self.expr_cmp()?;
        while self.come_sym("&&") {
            let rhs = self.expr_cmp()?;
            let c = Cond::And(Box::new(self.cond_de(lhs)), Box::new(self.cond_de(rhs)));
            lhs = self.mk_sel(c, A::Const(1.0), A::Const(0.0));
        }
        Ok(lhs)
    }
    fn expr_cmp(&mut self) -> Result<A, String> {
        let lhs = self.expr_nivel(0)?;
        let op: Option<&'static str> = match self.peek() {
            Some(Tok::Sym(s)) if s == "==" => Some("=="),
            Some(Tok::Sym(s)) if s == "!=" => Some("!="),
            Some(Tok::Sym(s)) if s == ">=" => Some(">="),
            Some(Tok::Sym(s)) if s == "<=" => Some("<="),
            Some(Tok::Sym(s)) if s == ">" => Some(">"),
            Some(Tok::Sym(s)) if s == "<" => Some("<"),
            _ => None,
        };
        match op {
            Some(op) => {
                self.pos += 1;
                let rhs = self.expr_nivel(0)?;
                Ok(self.mk_sel(Cond::Cmp(op, lhs, rhs), A::Const(1.0), A::Const(0.0)))
            }
            None => Ok(lhs),
        }
    }
    fn expr_nivel(&mut self, nivel: u8) -> Result<A, String> {
        let mut lhs = if nivel >= 2 {
            self.unaria()?
        } else {
            self.expr_nivel(nivel + 1)?
        };
        loop {
            let (op, n) = match self.peek() {
                Some(Tok::Sym(s)) if s == "+" => (Bin::Add, 0),
                Some(Tok::Sym(s)) if s == "-" => (Bin::Sub, 0),
                Some(Tok::Sym(s)) if s == "*" => (Bin::Mul, 1),
                Some(Tok::Sym(s)) if s == "/" => (Bin::Div, 1),
                Some(Tok::Sym(s)) if s == "%" => {
                    if nivel != 1 {
                        break;
                    }
                    self.pos += 1;
                    let rhs = self.expr_nivel(2)?;
                    // a % b = a - trunc(a/b)*b: sin trunc en el DAG, solo
                    // constante o abstencion honesta
                    match (self.const_de(&lhs), self.const_de(&rhs)) {
                        (Some(x), Some(y)) => {
                            lhs = A::Const(x % y);
                            continue;
                        }
                        _ => return Err("modulo_no_constante".into()),
                    }
                }
                _ => break,
            };
            if n != nivel {
                break;
            }
            self.pos += 1;
            let rhs = self.expr_nivel(nivel + 1)?;
            lhs = self.mk_bin(op, lhs, rhs);
        }
        Ok(lhs)
    }
    fn unaria(&mut self) -> Result<A, String> {
        if self.come_sym("-") {
            let e = self.unaria()?;
            return Ok(self.mk_un(Un::Neg, e));
        }
        if self.come_sym("+") || self.come_sym("&") || self.come_sym("*") {
            return self.unaria();
        }
        if self.come_sym("!") {
            let e = self.unaria()?;
            let c = Cond::Not(Box::new(self.cond_de(e)));
            return Ok(self.mk_sel(c, A::Const(1.0), A::Const(0.0)));
        }
        self.sufijo()
    }
    fn sufijo(&mut self) -> Result<A, String> {
        let (mut e, mut base) = self.primaria()?;
        loop {
            if self.es_id("as") {
                self.pos += 1;
                let destino = self.salta_tipo()?;
                // Solo `as f64` es identidad en el modelo f64
                // (ensanchamiento exacto). `as f32` redondea y
                // `as i32/usize/...` trunca: tratarlos como
                // identidad era semantica falsa.
                if destino != "f64" {
                    return Err(format!("cast_no_modelado_as_{destino}"));
                }
                self.expansiones += 1;
                continue;
            }
            if self.come_sym("?") {
                self.expansiones += 1;
                continue;
            }
            if self.es_sym("[") {
                self.pos += 1;
                let idx = self.expr()?;
                self.espera_sym("]")?;
                match (base.clone(), self.const_de(&idx)) {
                    (Some(b), Some(i)) => {
                        e = self.var_para(&format!("{b}[{}]", i as i64), DOM_F)?;
                        base = Some(format!("{b}[{}]", i as i64));
                    }
                    _ => return Err("indice_no_constante_o_sin_base".into()),
                }
                continue;
            }
            if !self.es_sym(".") {
                break;
            }
            match self.peek2(1).cloned() {
                Some(Tok::Id(m)) => {
                    if self.peek2(2) == Some(&Tok::Sym("(".into())) {
                        self.pos += 2;
                        let args = self.args()?;
                        e = self.aplicar_metodo(&m, e, base.clone(), args)?;
                        base = None;
                    } else {
                        self.pos += 2;
                        let clave = match &base {
                            Some(b) => format!("{b}.{m}"),
                            None => match &e {
                                A::Var(i) => {
                                    let v = &self.vars[*i as usize];
                                    // campo sobre componente ya escalar
                                    // (w.re tras proyectar w) seria una
                                    // variable inventada: abstencion
                                    if v.contains('.') {
                                        return Err(format!("campo_sobre_escalar_{m}"));
                                    }
                                    format!("{v}.{m}")
                                }
                                _ => return Err(format!("campo_sobre_expr_{m}")),
                            },
                        };
                        e = self.var_para(&clave, DOM_F)?;
                        base = Some(clave);
                    }
                }
                Some(Tok::Num(n)) => {
                    return Err(format!("campo_tupla_{n}"));
                }
                _ => break,
            }
        }
        Ok(e)
    }
    fn salta_tipo(&mut self) -> Result<String, String> {
        // tipo tras `as`: ruta / genericos simples; devuelve la cabeza
        let _ = self.come_sym("&");
        let cabeza = self.ident()?;
        while self.come_sym("::") {
            if self.come_sym("<") {
                self.salta_genericos()?;
            } else {
                let _ = self.ident()?;
            }
        }
        if self.come_sym("<") {
            self.salta_genericos()?;
        }
        Ok(cabeza)
    }
    fn salta_genericos(&mut self) -> Result<(), String> {
        let mut prof = 1i32;
        while prof > 0 {
            match self.peek() {
                Some(Tok::Sym(s)) if s == "<" => prof += 1,
                Some(Tok::Sym(s)) if s == ">" => prof -= 1,
                None => return Err("genericos_sin_cerrar".into()),
                _ => {}
            }
            self.pos += 1;
        }
        Ok(())
    }
    fn args(&mut self) -> Result<Vec<A>, String> {
        self.espera_sym("(")?;
        let mut args = Vec::new();
        if !self.es_sym(")") {
            loop {
                args.push(self.expr()?);
                if !self.come_sym(",") {
                    break;
                }
                if self.es_sym(")") {
                    break;
                }
            }
        }
        self.espera_sym(")")?;
        Ok(args)
    }
    fn primaria(&mut self) -> Result<(A, Option<String>), String> {
        match self.peek().cloned() {
            Some(Tok::Num(v)) => {
                self.pos += 1;
                Ok((A::Const(v), None))
            }
            Some(Tok::Sym(s)) if s == "(" => {
                self.pos += 1;
                if self.come_sym(")") {
                    return Err("tupla_vacia".into());
                }
                let e = self.expr()?;
                if !self.come_sym(",") {
                    self.espera_sym(")")?;
                    return Ok((e, None));
                }
                let mut elems = vec![("comp0".to_string(), e)];
                while !self.es_sym(")") {
                    let v = self.expr()?;
                    elems.push((format!("comp{}", elems.len()), v));
                    if !self.come_sym(",") {
                        break;
                    }
                }
                self.espera_sym(")")?;
                if self.puede_proyectar() {
                    Ok((self.proyecta(elems)?, None))
                } else {
                    Err("tupla_no_soportada".into())
                }
            }
            Some(Tok::Sym(s)) if s == "{" => {
                let sal = self.bloque()?;
                match sal.flujo {
                    Flujo::Normal | Flujo::Retorno => {
                        Ok((sal.valor.ok_or("bloque_sin_valor")?, None))
                    }
                    _ => Err("control_en_bloque_expr".into()),
                }
            }
            Some(Tok::Sym(s)) if s == "[" => {
                if !self.puede_proyectar() {
                    return Err("array_literal_no_soportado".into());
                }
                self.pos += 1;
                let mut elems = Vec::new();
                while !self.es_sym("]") {
                    let v = self.expr()?;
                    elems.push((format!("comp{}", elems.len()), v));
                    if !self.come_sym(",") {
                        break;
                    }
                }
                self.espera_sym("]")?;
                Ok((self.proyecta(elems)?, None))
            }
            Some(Tok::Sym(s)) if s == "|" => Err("closure_no_soportada".into()),
            Some(Tok::Id(nombre)) => {
                match nombre.as_str() {
                    "true" => {
                        self.pos += 1;
                        return Ok((A::Const(1.0), None));
                    }
                    "false" => {
                        self.pos += 1;
                        return Ok((A::Const(0.0), None));
                    }
                    "if" => {
                        let e = self.expr_if()?;
                        return Ok((e, None));
                    }
                    "match" => {
                        let e = self.expr_match()?;
                        return Ok((e, None));
                    }
                    "unsafe" => {
                        self.pos += 1;
                        let sal = self.bloque()?;
                        return Ok((sal.valor.ok_or("unsafe_sin_valor")?, None));
                    }
                    _ => {}
                }
                // ruta a::b::c
                let ini_ruta = self.pos;
                let mut ruta = vec![nombre.clone()];
                let mut p = self.pos;
                while self.t.get(p + 1) == Some(&Tok::Sym("::".into())) {
                    match self.t.get(p + 2) {
                        Some(Tok::Id(n)) => {
                            ruta.push(n.clone());
                            p += 2;
                        }
                        Some(Tok::Sym(s)) if s == "<" => break,
                        _ => break,
                    }
                }
                if ruta.len() > 1 {
                    self.pos = p + 1;
                    if self.come_sym("::") && self.come_sym("<") {
                        self.salta_genericos()?;
                    }
                    let ultimo = ruta.last().unwrap().clone();
                    if self.es_sym("(") {
                        let args = self.args()?;
                        // constructores escalares genericos: la cabeza
                        // es Self, un parametro de tipo o un float
                        let cabeza = &ruta[0];
                        let cabeza_escalar = cabeza == "Self"
                            || cabeza == "f64"
                            || cabeza == "f32"
                            || (cabeza.len() <= 3
                                && cabeza.chars().next().unwrap().is_ascii_uppercase());
                        if cabeza_escalar {
                            let cte = match (ultimo.as_str(), args.len()) {
                                ("one", 0) => Some(1.0),
                                ("zero", 0) => Some(0.0),
                                ("epsilon", 0) => Some(f64::EPSILON),
                                ("max_value", 0) => Some(f64::MAX),
                                ("min_value", 0) => Some(f64::MIN),
                                _ => None,
                            };
                            if let Some(c) = cte {
                                // Correccion audit-one (oxiproj): la
                                // proyeccion one=(1,0,..) solo vale si
                                // el propio one() compuesto es el
                                // valor final proyectado. Anidado en
                                // la aritmetica escalar de una
                                // componente, S::one() con S generico
                                // declarado (o f64/f32) es el escalar
                                // 1 siempre; Self::one()/cabeza no
                                // verificada en contexto compuesto se
                                // abstiene en vez de sustituir 0.
                                let cabeza_generica = cabeza == "f64"
                                    || cabeza == "f32"
                                    || self.genericos.contains(cabeza);
                                if self.compuesto && self.proyeccion.is_some() && !cabeza_generica {
                                    let k = self.proyeccion.unwrap();
                                    if k > 1
                                        && (ultimo == "one" || ultimo == "zero")
                                        && self.es_valor_final_directo(ini_ruta)
                                    {
                                        // one/zero compuesto modelado
                                        // como par (1,0)/(0,0): no hay
                                        // componente k>=2
                                        return Err("proyeccion_fuera_de_rango".into());
                                    }
                                    if ultimo == "zero" {
                                        // 0 en toda componente y en
                                        // posicion escalar: seguro
                                        if self.es_valor_final_directo(ini_ruta) {
                                            if self.proyecciones > 0 {
                                                return Err("proyeccion_anidada".into());
                                            }
                                            self.proyecciones += 1;
                                            self.componente = Some(format!("comp{k}"));
                                        }
                                        self.expansiones += 1;
                                        return Ok((A::Const(0.0), None));
                                    }
                                    if ultimo != "one" || !self.es_valor_final_directo(ini_ruta) {
                                        return Err(format!("one_generico_en_componente_{ultimo}"));
                                    }
                                    if self.proyecciones > 0 {
                                        return Err("proyeccion_anidada".into());
                                    }
                                    self.proyecciones += 1;
                                    self.componente = Some(format!("comp{k}"));
                                    self.expansiones += 1;
                                    let c = if k == 0 { 1.0 } else { 0.0 };
                                    return Ok((A::Const(c), None));
                                }
                                self.expansiones += 1;
                                return Ok((A::Const(c), None));
                            }
                            if ultimo == "from_real"
                                && args.len() == 1
                                && self.compuesto
                                && self.puede_proyectar()
                            {
                                let elems = vec![
                                    ("comp0".to_string(), args[0].clone()),
                                    ("comp1".to_string(), A::Const(0.0)),
                                ];
                                return Ok((self.proyecta(elems)?, None));
                            }
                            if matches!(ultimo.as_str(), "from" | "cast" | "convert" | "from_real")
                                && args.len() == 1
                            {
                                self.expansiones += 1;
                                return Ok((args[0].clone(), None));
                            }
                        }
                        if ultimo == "new" && args.len() == 1 {
                            self.expansiones += 1;
                            return Ok((args[0].clone(), None));
                        }
                        if ultimo == "new" && args.len() >= 2 {
                            if self.puede_proyectar() {
                                let elems = args
                                    .into_iter()
                                    .enumerate()
                                    .map(|(i, a)| (format!("comp{i}"), a))
                                    .collect();
                                return Ok((self.proyecta(elems)?, None));
                            }
                            return Err("constructor_compuesto_new".into());
                        }
                        let e = self.llamada(&ultimo, args, None, None)?;
                        return Ok((e, None));
                    }
                    if self.es_sym("{") && self.puede_proyectar() {
                        let e = self.struct_literal_proyectado()?;
                        return Ok((e, None));
                    }
                    return Ok((self.constante_ruta(&ultimo)?, None));
                }
                self.pos += 1;
                if nombre == "self" {
                    let base = self.self_base.clone().ok_or("self_sin_base")?;
                    // sufijo tratara .campo / .metodo() con base=self_base;
                    // valor marcador: var de la base si se usa desnudo
                    let e = self.var_para(&base, DOM_F)?;
                    return Ok((e, Some(base)));
                }
                if self.es_sym("!") {
                    return Err(format!("macro_en_expr_{nombre}"));
                }
                if self.es_sym("(") {
                    let args = self.args()?;
                    let e = self.llamada(&nombre, args, None, None)?;
                    return Ok((e, None));
                }
                if self.es_sym("{")
                    && !self.env.contains_key(&nombre)
                    && !self.objetos.contains(&nombre)
                {
                    if !self.puede_proyectar() {
                        return Err(format!("struct_literal_{nombre}"));
                    }
                    let e = self.struct_literal_proyectado()?;
                    return Ok((e, None));
                }
                if let Some(e) = self.env.get(&nombre).cloned() {
                    return Ok((e, Some(nombre)));
                }
                if self.objetos.contains(&nombre) {
                    let e = self.var_para(&nombre, DOM_F)?;
                    return Ok((e, Some(nombre)));
                }
                match self.constante_ruta(&nombre) {
                    Ok(c) => Ok((c, None)),
                    Err(_) => Err(format!("ident_desconocido_{nombre}")),
                }
            }
            o => Err(format!("primaria_no_soportada_{o:?}")),
        }
    }
    fn constante_ruta(&mut self, nombre: &str) -> Result<A, String> {
        use std::f64::consts::*;
        let v = match nombre {
            "PI" => PI,
            "E" => E,
            "TAU" => TAU,
            "INFINITY" => f64::INFINITY,
            "NEG_INFINITY" => f64::NEG_INFINITY,
            "NAN" => f64::NAN,
            "SQRT_2" => SQRT_2,
            "FRAC_1_SQRT_2" => FRAC_1_SQRT_2,
            "LN_2" => LN_2,
            "LN_10" => LN_10,
            "FRAC_PI_2" => FRAC_PI_2,
            "FRAC_PI_3" => FRAC_PI_3,
            "FRAC_PI_4" => FRAC_PI_4,
            "FRAC_PI_6" => FRAC_PI_6,
            "FRAC_PI_8" => FRAC_PI_8,
            "FRAC_1_PI" => FRAC_1_PI,
            "FRAC_2_PI" => FRAC_2_PI,
            "FRAC_2_SQRT_PI" => FRAC_2_SQRT_PI,
            "LOG2_E" => LOG2_E,
            "LOG10_E" => LOG10_E,
            "EPSILON" => f64::EPSILON,
            "MIN_POSITIVE" => f64::MIN_POSITIVE,
            "SQRT_2PI" => (2.0 * PI).sqrt(),
            "LN_SQRT_2PI" => (2.0 * PI).sqrt().ln(),
            "FRAC_1_SQRT_2PI" => 1.0 / (2.0 * PI).sqrt(),
            _ => return Err(format!("ruta_no_soportada_{nombre}")),
        };
        Ok(A::Const(v))
    }
    fn llamada(
        &mut self,
        nombre: &str,
        args: Vec<A>,
        receptor: Option<A>,
        receptor_nombre: Option<String>,
    ) -> Result<A, String> {
        if matches!(nombre, "Ok" | "Err" | "Some") && args.len() == 1 {
            self.expansiones += 1; // envoltorio identidad declarado
            return Ok(args[0].clone());
        }
        // atomos elementales: no inlinear su definicion de bits (libm)
        let elemental = matches!(
            nombre,
            "exp"
                | "ln"
                | "log"
                | "sqrt"
                | "sin"
                | "cos"
                | "tan"
                | "tanh"
                | "asin"
                | "acos"
                | "atan"
                | "abs"
                | "fabs"
                | "powf"
                | "pow"
                | "hypot"
                | "expm1"
                | "log1p"
                | "cbrt"
        );
        if !elemental {
            if let Ok(e) = self.inlinear(nombre, &args, receptor.clone(), receptor_nombre.clone()) {
                return Ok(e);
            }
        }
        self.llamada_matematica(nombre, args)
    }
    fn inlinear(
        &mut self,
        nombre: &str,
        args: &[A],
        receptor: Option<A>,
        receptor_nombre: Option<String>,
    ) -> Result<A, String> {
        let candidatos = self
            .indice
            .por_nombre
            .get(nombre)
            .ok_or_else(|| format!("llamada_no_soportada_{nombre}"))?;
        let mut elegidos: Vec<usize> = candidatos
            .iter()
            .cloned()
            .filter(|i| self.indice.defs[*i].aridad() == args.len())
            .collect();
        if elegidos.is_empty() {
            return Err(format!("llamada_aridad_{nombre}_{}", args.len()));
        }
        elegidos.sort_by_key(|i| self.indice.defs[*i].archivo != self.archivo);
        let def = self.indice.defs[elegidos[0]].clone();
        if def.retorno.contains("f32")
            || def.contexto.contains("for f32")
            || def.params.iter().any(|(_, t)| t.trim() == "f32")
        {
            self.toco_f32 = true;
        }
        let clave = format!("{}/{}", nombre, args.len());
        if self.pila.contains(&clave) {
            return Err(format!("recursion_{nombre}"));
        }
        if self.pila.len() >= 5 {
            return Err("profundidad_inline".into());
        }
        // guardar estado del llamante
        let (t_viejo, pos_viejo, env_viejo, obj_viejo, base_vieja, arch_viejo, gen_viejos) = (
            std::mem::replace(&mut self.t, def.cuerpo.clone()),
            self.pos,
            std::mem::take(&mut self.env),
            std::mem::take(&mut self.objetos),
            self.self_base.clone(),
            self.archivo.clone(),
            std::mem::replace(&mut self.genericos, def.genericos.iter().cloned().collect()),
        );
        self.pos = 0;
        self.archivo = def.archivo.clone();
        self.self_base = match (&receptor, &receptor_nombre) {
            (_, Some(n)) => Some(n.clone()),
            (Some(A::Var(i)), _) => Some(self.vars[*i as usize].clone()),
            (Some(_), _) => Some(format!("self_{nombre}")),
            _ => None,
        };
        let mut ai = 0;
        for (pn, pt) in &def.params {
            if pn == "self" {
                continue;
            }
            if pn.is_empty() {
                self.t = t_viejo;
                self.pos = pos_viejo;
                self.env = env_viejo;
                self.objetos = obj_viejo;
                self.self_base = base_vieja;
                self.archivo = arch_viejo;
                self.genericos = gen_viejos;
                return Err(format!("param_sin_nombre_{nombre}"));
            }
            if es_tipo_objeto(pt) {
                self.objetos.insert(pn.clone());
            }
            self.env.insert(pn.clone(), args[ai].clone());
            ai += 1;
        }
        self.pila.push(clave);
        let resultado = self.bloque();
        self.pila.pop();
        self.t = t_viejo;
        self.pos = pos_viejo;
        self.env = env_viejo;
        self.objetos = obj_viejo;
        self.self_base = base_vieja;
        self.archivo = arch_viejo;
        self.genericos = gen_viejos;
        let sal = resultado?;
        let valor = sal
            .valor
            .ok_or_else(|| format!("inline_sin_valor_{nombre}"))?;
        if valor.size() > 40000 {
            return Err("presupuesto_nodos_inline".into());
        }
        self.inlinings += 1;
        Ok(valor)
    }
    fn llamada_matematica(&mut self, nombre: &str, args: Vec<A>) -> Result<A, String> {
        use special::{Beta as SpecialBeta, Gamma as SpecialGamma};
        let un = |p: &mut Self, op: Un| -> Result<A, String> {
            if args.len() == 1 {
                Ok(p.mk_un(op, args[0].clone()))
            } else {
                Err(format!("aridad_{nombre}"))
            }
        };
        match nombre {
            "exp" => un(self, Un::Exp),
            "ln" | "log" => un(self, Un::Log),
            "sqrt" => un(self, Un::Sqrt),
            "abs" | "fabs" => un(self, Un::Abs),
            "sin" => un(self, Un::Sin),
            "cos" => un(self, Un::Cos),
            "tan" => un(self, Un::Tan),
            "tanh" => un(self, Un::Tanh),
            "atan" => un(self, Un::Atan),
            "asin" => un(self, Un::Asin),
            "acos" => un(self, Un::Acos),
            "expm1" => un(self, Un::Expm1),
            "log1p" => un(self, Un::Log1p),
            "cbrt" => un(self, Un::Cbrt),
            "erf" => un(self, Un::Erf),
            "erfc" => un(self, Un::Erfc),
            "ln_gamma" | "lgamma" => match self.const_de(&args[0]) {
                Some(c) if args.len() == 1 => {
                    self.plegadas += 1;
                    Ok(A::Const(SpecialGamma::ln_gamma(c).0))
                }
                _ => un(self, Un::Lgamma),
            },
            "gamma" => match self.const_de(&args[0]) {
                Some(c) if args.len() == 1 => {
                    self.plegadas += 1;
                    Ok(A::Const(SpecialGamma::gamma(c)))
                }
                _ => un(self, Un::Lgamma),
            },
            "digamma" => match self.const_de(&args[0]) {
                Some(c) if args.len() == 1 => {
                    self.plegadas += 1;
                    Ok(A::Const(c.digamma()))
                }
                _ => un(self, Un::Digamma),
            },
            "ln_beta" if args.len() == 2 => {
                match (self.const_de(&args[0]), self.const_de(&args[1])) {
                    (Some(a), Some(b)) => {
                        self.plegadas += 1;
                        Ok(A::Const(a.ln_beta(b)))
                    }
                    _ => Err("ln_beta_no_constante".into()),
                }
            }
            "sinh" => un(self, Un::Sinh),
            "cosh" => un(self, Un::Cosh),
            "asinh" => un(self, Un::Asinh),
            "acosh" => un(self, Un::Acosh),
            "log2" => un(self, Un::Log2),
            "log10" => un(self, Un::Log10),
            "exp2" => un(self, Un::Exp2),
            "atan2" if args.len() == 2 => {
                Ok(self.mk_bin(Bin::Atan2, args[0].clone(), args[1].clone()))
            }
            "powf" | "pow" if args.len() == 2 => {
                Ok(self.mk_bin(Bin::Pow, args[0].clone(), args[1].clone()))
            }
            "powi" if args.len() == 2 => self.powi(args[0].clone(), &args[1]),
            "hypot" if args.len() == 2 => {
                Ok(self.mk_bin(Bin::Hypot, args[0].clone(), args[1].clone()))
            }
            "max" | "fmax" if args.len() == 2 => {
                Ok(self.mk_bin(Bin::Max, args[0].clone(), args[1].clone()))
            }
            "min" | "fmin" if args.len() == 2 => {
                Ok(self.mk_bin(Bin::Min, args[0].clone(), args[1].clone()))
            }
            _ => Err(format!("llamada_no_soportada_{nombre}")),
        }
    }
    fn powi(&mut self, base: A, exp: &A) -> Result<A, String> {
        let n = match self.const_de(exp) {
            Some(c) if c.fract() == 0.0 && c.abs() <= 16.0 => c as i32,
            _ => return Err("powi_exponente_no_constante".into()),
        };
        self.expansiones += 1;
        if n == 0 {
            return Ok(A::Const(1.0));
        }
        // exponenciacion por cuadrados con Sqr/Mul (coste realista)
        let (mut r, mut b, mut k) = (None::<A>, base, n.unsigned_abs());
        while k > 0 {
            if k & 1 == 1 {
                r = Some(match r {
                    None => b.clone(),
                    Some(r) => self.mk_bin(Bin::Mul, r, b.clone()),
                });
            }
            k >>= 1;
            if k > 0 {
                b = self.mk_un(Un::Sqr, b);
            }
        }
        let r = r.unwrap();
        Ok(if n < 0 { self.mk_un(Un::Inv, r) } else { r })
    }
    fn aplicar_metodo(
        &mut self,
        m: &str,
        e: A,
        base: Option<String>,
        args: Vec<A>,
    ) -> Result<A, String> {
        // metodo sobre valor compuesto: solo vale si se inlinea su
        // definicion (y se proyecta); mapearlo a la funcion escalar
        // homonima seria semantica falsa (sqrt complejo != sqrt real)
        if self.compuesto
            && base
                .as_ref()
                .map(|b| self.compuestos_desnudos.contains(b))
                .unwrap_or(false)
            && !matches!(m, "clone" | "into" | "to_owned" | "copied")
        {
            return self
                .inlinear(m, &args, Some(e), base)
                .map_err(|_| format!("metodo_compuesto_{m}"));
        }
        let un = |p: &mut Self, op: Un| -> Result<A, String> {
            if args.is_empty() {
                Ok(p.mk_un(op, e.clone()))
            } else {
                Err(format!("aridad_{m}"))
            }
        };
        match m {
            "exp" => un(self, Un::Exp),
            "ln" => un(self, Un::Log),
            "sqrt" => un(self, Un::Sqrt),
            "abs" => un(self, Un::Abs),
            "sin" => un(self, Un::Sin),
            "cos" => un(self, Un::Cos),
            "tan" => un(self, Un::Tan),
            "tanh" => un(self, Un::Tanh),
            "atan" => un(self, Un::Atan),
            "asin" => un(self, Un::Asin),
            "acos" => un(self, Un::Acos),
            "exp_m1" => un(self, Un::Expm1),
            "ln_1p" => un(self, Un::Log1p),
            "cbrt" => un(self, Un::Cbrt),
            "recip" => un(self, Un::Inv),
            "atanh" => un(self, Un::Atanh),
            "clone" | "into" | "to_owned" | "copied" | "as_ref" => Ok(e),
            "powf" if args.len() == 1 => Ok(self.mk_bin(Bin::Pow, e, args[0].clone())),
            // powi(n) NO es powf(n): coste y semantica (base
            // negativa) son productos. Extraerlo como Pow inflaba
            // el original (image f32::powi(3) -> powf f64, masiva).
            "powi" if args.len() == 1 => self.powi(e, &args[0]),
            "hypot" if args.len() == 1 => Ok(self.mk_bin(Bin::Hypot, e, args[0].clone())),
            "max" if args.len() == 1 => Ok(self.mk_bin(Bin::Max, e, args[0].clone())),
            "min" if args.len() == 1 => Ok(self.mk_bin(Bin::Min, e, args[0].clone())),
            "mul_add" if args.len() == 2 => {
                self.expansiones += 1;
                let p = self.mk_bin(Bin::Mul, e, args[0].clone());
                Ok(self.mk_bin(Bin::Add, p, args[1].clone()))
            }
            "clamp" if args.len() == 2 => {
                self.expansiones += 1;
                let hi = self.mk_bin(Bin::Min, e, args[1].clone());
                Ok(self.mk_bin(Bin::Max, hi, args[0].clone()))
            }
            "sinh" => un(self, Un::Sinh),
            "cosh" => un(self, Un::Cosh),
            "asinh" => un(self, Un::Asinh),
            "acosh" => un(self, Un::Acosh),
            "log2" => un(self, Un::Log2),
            "log10" => un(self, Un::Log10),
            "exp2" => un(self, Un::Exp2),
            "log" if args.len() == 1 => {
                self.expansiones += 1;
                let a = self.mk_un(Un::Log, e);
                let b = self.mk_un(Un::Log, args[0].clone());
                Ok(self.mk_bin(Bin::Div, a, b))
            }
            // frentes8: atomo nativo; antes expansion Sel por
            // cuadrantes (a_expr=None: dirigida/certificacion
            // bloqueadas y coste inflado).
            "atan2" if args.len() == 1 => Ok(self.mk_bin(Bin::Atan2, e, args[0].clone())),
            "signum" if args.is_empty() => {
                self.expansiones += 1;
                let pos = self.mk_sel(
                    Cond::Cmp(">", e.clone(), A::Const(0.0)),
                    A::Const(1.0),
                    A::Const(-1.0),
                );
                Ok(self.mk_sel(Cond::Cmp("==", e, A::Const(0.0)), A::Const(0.0), pos))
            }
            "is_nan" if args.is_empty() => {
                Ok(self.mk_sel(Cond::EsNan(e), A::Const(1.0), A::Const(0.0)))
            }
            "is_infinite" if args.is_empty() => {
                Ok(self.mk_sel(Cond::EsInf(e), A::Const(1.0), A::Const(0.0)))
            }
            "is_finite" if args.is_empty() => {
                Ok(self.mk_sel(Cond::EsFinito(e), A::Const(1.0), A::Const(0.0)))
            }
            "len" if args.is_empty() => match &base {
                Some(b) => self.var_para(&format!("{b}.len"), (1.0, 8.0)),
                None => Err("len_sin_base".into()),
            },
            "is_empty" if args.is_empty() => match &base {
                Some(b) => {
                    let l = self.var_para(&format!("{b}.len"), (1.0, 8.0))?;
                    Ok(self.mk_sel(
                        Cond::Cmp("==", l, A::Const(0.0)),
                        A::Const(1.0),
                        A::Const(0.0),
                    ))
                }
                None => Err("is_empty_sin_base".into()),
            },
            _ => match self.inlinear(m, &args, Some(e), base.clone()) {
                Ok(v) => Ok(v),
                Err(_) if args.is_empty() && base.is_some() => {
                    // getter sin argumentos como variable del contrato
                    self.expansiones += 1;
                    self.var_para(&format!("{}.{}", base.unwrap(), m), DOM_F)
                }
                Err(_) => Err(format!("metodo_no_soportado_{m}")),
            },
        }
    }
    // ---- condiciones ----
    fn cond(&mut self) -> Result<Cond, String> {
        self.cond_or()
    }
    fn cond_or(&mut self) -> Result<Cond, String> {
        let mut v = self.cond_and()?;
        while self.come_sym("||") {
            let r = self.cond_and()?;
            v = Cond::Or(Box::new(v), Box::new(r));
        }
        Ok(v)
    }
    fn cond_and(&mut self) -> Result<Cond, String> {
        let mut v = self.cond_atomo()?;
        while self.come_sym("&&") {
            let r = self.cond_atomo()?;
            v = Cond::And(Box::new(v), Box::new(r));
        }
        Ok(v)
    }
    fn cond_atomo(&mut self) -> Result<Cond, String> {
        if self.come_sym("!") {
            return Ok(Cond::Not(Box::new(self.cond_atomo()?)));
        }
        if self.es_sym("(") {
            let guarda = self.pos;
            if let Ok(c) = self.intenta_contains() {
                return Ok(c);
            }
            self.pos = guarda;
        }
        if self.es_id("let") {
            return Err("if_let_no_soportado".into());
        }
        // operando aditivo + comparacion opcional (los parentesis y los
        // metodos is_* ya vienen como Sel desde la expresion)
        let lhs = self.expr_nivel(0)?;
        let op: Option<&'static str> = match self.peek() {
            Some(Tok::Sym(s)) if s == "==" => Some("=="),
            Some(Tok::Sym(s)) if s == "!=" => Some("!="),
            Some(Tok::Sym(s)) if s == ">=" => Some(">="),
            Some(Tok::Sym(s)) if s == "<=" => Some("<="),
            Some(Tok::Sym(s)) if s == ">" => Some(">"),
            Some(Tok::Sym(s)) if s == "<" => Some("<"),
            _ => None,
        };
        match op {
            Some(op) => {
                self.pos += 1;
                let rhs = self.expr_nivel(0)?;
                Ok(Cond::Cmp(op, lhs, rhs))
            }
            None => Ok(self.cond_de(lhs)),
        }
    }
    fn intenta_contains(&mut self) -> Result<Cond, String> {
        self.espera_sym("(")?;
        let lo = self.expr_nivel(0)?;
        let inclusivo = if self.come_sym("..=") {
            true
        } else if self.come_sym("..") {
            false
        } else {
            return Err("no_es_rango".into());
        };
        let hi = self.expr_nivel(0)?;
        self.espera_sym(")")?;
        self.espera_sym(".")?;
        if !self.come_id("contains") {
            return Err("no_es_contains".into());
        }
        self.espera_sym("(")?;
        let _ = self.come_sym("&");
        let v = self.expr()?;
        self.espera_sym(")")?;
        let c1 = Cond::Cmp(">=", v.clone(), lo);
        let c2 = Cond::Cmp(if inclusivo { "<=" } else { "<" }, v, hi);
        Ok(Cond::And(Box::new(c1), Box::new(c2)))
    }
    // ---- if / match como expresion ----
    fn expr_if(&mut self) -> Result<A, String> {
        self.pos += 1; // if
        let c = self.cond()?;
        let env0 = self.env.clone();
        let proy0 = self.proyecciones;
        let sal_a = self.bloque()?;
        let proy_a = self.proyecciones;
        self.proyecciones = proy0;
        let env_a = std::mem::replace(&mut self.env, env0);
        let (sal_b, env_b) = if self.come_id("else") {
            if self.es_id("if") {
                let e = self.expr_if()?;
                (Salida::normal(Some(e)), self.env.clone())
            } else {
                let s = self.bloque()?;
                let e = self.env.clone();
                (s, e)
            }
        } else {
            (Salida::normal(Some(A::Const(0.0))), self.env.clone())
        };
        self.proyecciones = proy_a.max(self.proyecciones);
        // fusion de entorno: Sel por variable distinta entre ramas
        let claves: HashSet<String> = env_a.keys().chain(env_b.keys()).cloned().collect();
        for k in claves {
            match (env_a.get(&k), env_b.get(&k)) {
                (Some(x), Some(y)) if x != y => {
                    let v = self.mk_sel(c.clone(), x.clone(), y.clone());
                    self.env.insert(k, v);
                }
                (Some(x), _) => {
                    self.env.insert(k, x.clone());
                }
                (_, Some(y)) => {
                    self.env.insert(k, y.clone());
                }
                _ => {}
            }
        }
        match (sal_a.flujo, sal_b.flujo) {
            (Flujo::Normal, Flujo::Normal) | (Flujo::Retorno, Flujo::Retorno) => {
                let a = sal_a.valor.ok_or("rama_if_sin_valor")?;
                let b = sal_b.valor.ok_or("rama_else_sin_valor")?;
                Ok(self.mk_sel(c, a, b))
            }
            _ => Err("control_mixto_en_if_expr".into()),
        }
    }
    fn expr_match(&mut self) -> Result<A, String> {
        self.pos += 1; // match
        let esc = self.expr_nivel(0)?;
        self.espera_sym("{")?;
        let mut brazos: Vec<(Option<Cond>, A)> = Vec::new();
        let proy_base = self.proyecciones;
        let mut proy_max = proy_base;
        while !self.es_sym("}") {
            if self.peek().is_none() {
                return Err("match_sin_cerrar".into());
            }
            // patron hasta => (con guarda opcional `if cond`)
            let ini = self.pos;
            let mut prof = 0i32;
            let mut flecha = None;
            let mut j = ini;
            while j < self.t.len() {
                match &self.t[j] {
                    Tok::Sym(s) if s == "(" || s == "[" || s == "{" => prof += 1,
                    Tok::Sym(s) if s == ")" || s == "]" || s == "}" => {
                        if prof == 0 {
                            break;
                        }
                        prof -= 1;
                    }
                    Tok::Sym(s) if s == "=>" && prof == 0 => {
                        flecha = Some(j);
                        break;
                    }
                    _ => {}
                }
                j += 1;
            }
            let flecha = flecha.ok_or("match_sin_flecha")?;
            let patron: Vec<Tok> = self.t[ini..flecha].to_vec();
            self.pos = flecha + 1;
            let (cond_pat, binding) = self.cond_patron(&patron, &esc)?;
            let env0 = self.env.clone();
            self.proyecciones = proy_base;
            if let Some(b) = binding {
                self.env.insert(b, esc.clone());
            }
            let valor = if self.es_sym("{") {
                let sal = self.bloque()?;
                if sal.flujo != Flujo::Normal {
                    return Err("control_en_match".into());
                }
                sal.valor.ok_or("brazo_match_sin_valor")?
            } else {
                self.expr()?
            };
            self.env = env0;
            brazos.push((cond_pat, valor));
            proy_max = proy_max.max(self.proyecciones);
            self.proyecciones = proy_base;
            let _ = self.come_sym(",");
        }
        self.espera_sym("}")?;
        self.proyecciones = proy_max;
        if brazos.is_empty() {
            return Err("match_vacio".into());
        }
        let mut resultado = brazos.pop().unwrap().1;
        while let Some((c, v)) = brazos.pop() {
            match c {
                Some(c) => resultado = self.mk_sel(c, v, resultado),
                None => resultado = v,
            }
        }
        Ok(resultado)
    }
    fn cond_patron(
        &mut self,
        patron: &[Tok],
        esc: &A,
    ) -> Result<(Option<Cond>, Option<String>), String> {
        // separa guarda `patron if cond`
        let mut patron = patron;
        let mut guarda: Option<Cond> = None;
        if let Some(pos) = patron.iter().position(|t| *t == Tok::Id("if".into())) {
            let (p, g) = patron.split_at(pos);
            let mut sub = P {
                t: g[1..].to_vec(),
                pos: 0,
                env: self.env.clone(),
                objetos: self.objetos.clone(),
                vars: self.vars.clone(),
                dominios: self.dominios.clone(),
                var_idx: self.var_idx.clone(),
                indice: self.indice,
                archivo: self.archivo.clone(),
                self_base: self.self_base.clone(),
                pila: self.pila.clone(),
                inlinings: 0,
                iteraciones: 0,
                sels: 0,
                podadas: 0,
                plegadas: 0,
                expansiones: 0,
                proyeccion: None,
                proyeccion_desde: usize::MAX,
                componente: None,
                compuesto: self.compuesto,
                genericos: self.genericos.clone(),
                toco_f32: self.toco_f32,
                compuestos_desnudos: self.compuestos_desnudos.clone(),
                proyecciones: 0,
            };
            guarda = Some(sub.cond()?);
            patron = p;
        }
        let combina = |c: Option<Cond>, g: Option<Cond>| match (c, g) {
            (Some(a), Some(b)) => Some(Cond::And(Box::new(a), Box::new(b))),
            (a, None) => a,
            (None, b) => b,
        };
        // alternativas con |
        if patron.iter().any(|t| *t == Tok::Sym("|".into())) {
            let mut conds = Vec::new();
            for parte in patron.split(|t| *t == Tok::Sym("|".into())) {
                let (c, _) = self.cond_patron(parte, esc)?;
                match c {
                    Some(c) => conds.push(c),
                    None => return Ok((None, None)),
                }
            }
            let mut it = conds.into_iter();
            let mut c = it.next().unwrap();
            for o in it {
                c = Cond::Or(Box::new(c), Box::new(o));
            }
            return Ok((combina(Some(c), guarda), None));
        }
        match patron {
            [Tok::Id(s)] if s == "_" => Ok((combina(None, guarda), None)),
            [Tok::Id(s)] if s == "true" => Ok((
                combina(Some(Cond::Cmp("==", esc.clone(), A::Const(1.0))), guarda),
                None,
            )),
            [Tok::Id(s)] if s == "false" => Ok((
                combina(Some(Cond::Cmp("==", esc.clone(), A::Const(0.0))), guarda),
                None,
            )),
            [Tok::Id(s)] if s == "None" => {
                Ok((combina(Some(Cond::EsNan(esc.clone())), guarda), None))
            }
            [Tok::Num(v)] => Ok((
                combina(Some(Cond::Cmp("==", esc.clone(), A::Const(*v))), guarda),
                None,
            )),
            [Tok::Sym(s), Tok::Num(v)] if s == "-" => Ok((
                combina(Some(Cond::Cmp("==", esc.clone(), A::Const(-*v))), guarda),
                None,
            )),
            [Tok::Num(a), Tok::Sym(s), Tok::Num(b)] if s == ".." || s == "..=" => {
                let c = Cond::And(
                    Box::new(Cond::Cmp(">=", esc.clone(), A::Const(*a))),
                    Box::new(Cond::Cmp(
                        if s == "..=" { "<=" } else { "<" },
                        esc.clone(),
                        A::Const(*b),
                    )),
                );
                Ok((combina(Some(c), guarda), None))
            }
            [Tok::Id(s), Tok::Sym(p), Tok::Id(b), Tok::Sym(q)]
                if (s == "Some" || s == "Ok") && p == "(" && q == ")" =>
            {
                Ok((
                    combina(Some(Cond::EsFinito(esc.clone())), guarda),
                    Some(b.clone()),
                ))
            }
            [Tok::Id(s)] => Ok((combina(None, guarda), Some(s.clone()))),
            _ => Err(format!("patron_no_soportado_{}", texto(patron))),
        }
    }
    // ---- bloques y sentencias ----
    fn bloque(&mut self) -> Result<Salida, String> {
        self.espera_sym("{")?;
        let sal = self.sentencias()?;
        self.espera_sym("}")?;
        Ok(sal)
    }
    fn salta_bloque(&mut self) -> Result<(), String> {
        self.espera_sym("{")?;
        let mut prof = 1i32;
        while prof > 0 {
            match self.peek() {
                Some(Tok::Sym(s)) if s == "{" => prof += 1,
                Some(Tok::Sym(s)) if s == "}" => prof -= 1,
                None => return Err("bloque_sin_cerrar".into()),
                _ => {}
            }
            self.pos += 1;
        }
        Ok(())
    }
    fn sentencias(&mut self) -> Result<Salida, String> {
        loop {
            if self.es_sym("}") || self.peek().is_none() {
                return Ok(Salida::normal(None));
            }
            if self.come_sym(";") {
                continue;
            }
            if self.es_id("let") || self.es_id("const") || self.es_id("static") {
                self.sentencia_let()?;
                continue;
            }
            if self.es_id("return") {
                self.pos += 1;
                if self.come_sym(";") || self.es_sym("}") {
                    return Ok(Salida {
                        valor: Some(A::Const(0.0)),
                        flujo: Flujo::Retorno,
                    });
                }
                let e = self.expr()?;
                let _ = self.come_sym(";");
                return Ok(Salida {
                    valor: Some(e),
                    flujo: Flujo::Retorno,
                });
            }
            if self.come_id("break") {
                // break [valor] ; (valor de loop: solo constante/ident)
                if !self.es_sym(";") && !self.es_sym("}") {
                    let e = self.expr()?;
                    let _ = self.come_sym(";");
                    return Ok(Salida {
                        valor: Some(e),
                        flujo: Flujo::Break,
                    });
                }
                let _ = self.come_sym(";");
                return Ok(Salida {
                    valor: None,
                    flujo: Flujo::Break,
                });
            }
            if self.come_id("continue") {
                let _ = self.come_sym(";");
                return Ok(Salida {
                    valor: None,
                    flujo: Flujo::Continue,
                });
            }
            if self.es_id("for") || self.es_id("while") || self.es_id("loop") {
                let sal = self.bucle()?;
                if sal.flujo == Flujo::Retorno {
                    return Ok(sal);
                }
                continue;
            }
            if self.es_id("if") {
                // if como sentencia o expresion final: expr_if fusiona
                // entorno y devuelve Sel; si sigue codigo, el valor se
                // descarta salvo retorno anticipado en ambas ramas
                let guarda_pos = self.pos;
                match self.expr_if() {
                    Ok(e) => {
                        if self.es_sym("}") || self.peek().is_none() {
                            return Ok(Salida::normal(Some(e)));
                        }
                        let _ = self.come_sym(";");
                        continue;
                    }
                    Err(m) => {
                        // reintento: if con retorno en una rama y resto
                        self.pos = guarda_pos;
                        if let Ok(sal) = self.if_con_retorno() {
                            return Ok(sal);
                        }
                        return Err(m);
                    }
                }
            }
            if self.es_id("match") {
                let e = self.expr_match()?;
                if self.es_sym("}") || self.peek().is_none() {
                    return Ok(Salida::normal(Some(e)));
                }
                let _ = self.come_sym(";");
                continue;
            }
            // macro como sentencia: nombre ! (...) ;
            if let (Some(Tok::Id(m)), Some(Tok::Sym(s))) =
                (self.peek().cloned(), self.peek2(1).cloned())
            {
                if s == "!" {
                    self.pos += 2;
                    self.salta_delimitado()?;
                    let _ = self.come_sym(";");
                    match m.as_str() {
                        "assert" | "debug_assert" | "assert_eq" | "assert_ne"
                        | "debug_assert_eq" | "debug_assert_ne" => continue,
                        "panic" | "unimplemented" | "todo" | "unreachable" => {
                            return Err(format!("macro_{m}"))
                        }
                        _ => return Err(format!("macro_no_soportada_{m}")),
                    }
                }
            }
            // asignacion: clave (.campo)? (=|+=|-=|*=|/=) expr ;
            if let Some(sal) = self.intenta_asignacion()? {
                let _ = sal;
                continue;
            }
            // expresion sentencia o final
            let e = self.expr()?;
            if self.come_sym(";") {
                continue;
            }
            return Ok(Salida::normal(Some(e)));
        }
    }
    fn salta_delimitado(&mut self) -> Result<(), String> {
        let (abre, cierra) = match self.peek() {
            Some(Tok::Sym(s)) if s == "(" => ("(", ")"),
            Some(Tok::Sym(s)) if s == "[" => ("[", "]"),
            Some(Tok::Sym(s)) if s == "{" => ("{", "}"),
            o => return Err(format!("macro_sin_delimitador_{o:?}")),
        };
        let mut prof = 0i32;
        loop {
            match self.peek() {
                Some(Tok::Sym(s)) if s == abre => prof += 1,
                Some(Tok::Sym(s)) if s == cierra => {
                    prof -= 1;
                    if prof == 0 {
                        self.pos += 1;
                        return Ok(());
                    }
                }
                None => return Err("delimitado_sin_cerrar".into()),
                _ => {}
            }
            self.pos += 1;
        }
    }
    fn sentencia_let(&mut self) -> Result<(), String> {
        self.pos += 1; // let/const/static
        let _ = self.come_sym("mut");
        if self.es_sym("(") {
            return Err("let_tupla_no_soportado".into());
        }
        let nombre = self.ident()?;
        if self.come_sym(":") {
            // tipo hasta '=' de nivel 0
            let mut prof = 0i32;
            while let Some(t) = self.peek() {
                match t {
                    Tok::Sym(s) if s == "=" && prof == 0 => break,
                    Tok::Sym(s) if s == "<" || s == "(" || s == "[" => prof += 1,
                    Tok::Sym(s) if s == ">" || s == ")" || s == "]" => prof -= 1,
                    _ => {}
                }
                self.pos += 1;
            }
        }
        self.espera_sym("=")?;
        let e = self.expr()?;
        if self.come_id("else") {
            // let-else con patron ident: la rama else no se toma
            self.salta_bloque()?;
        }
        self.espera_sym(";")?;
        if nombre != "_" {
            self.env.insert(nombre, e);
        }
        Ok(())
    }
    fn intenta_asignacion(&mut self) -> Result<Option<()>, String> {
        // patron: [*]? ident (.ident)* (=|+=|-=|*=|/=)
        let mut p = self.pos;
        if self.t.get(p) == Some(&Tok::Sym("*".into())) {
            p += 1;
        }
        let nombre = match self.t.get(p) {
            Some(Tok::Id(n)) => n.clone(),
            _ => return Ok(None),
        };
        if ["if", "match", "for", "while", "loop", "return", "let"].contains(&nombre.as_str()) {
            return Ok(None);
        }
        p += 1;
        let mut clave = nombre.clone();
        while self.t.get(p) == Some(&Tok::Sym(".".into())) {
            match self.t.get(p + 1) {
                Some(Tok::Id(c)) => {
                    clave = format!("{clave}.{c}");
                    p += 2;
                }
                _ => return Ok(None),
            }
        }
        let op = match self.t.get(p) {
            Some(Tok::Sym(s)) if s == "=" => None,
            Some(Tok::Sym(s)) if s == "+=" => Some(Bin::Add),
            Some(Tok::Sym(s)) if s == "-=" => Some(Bin::Sub),
            Some(Tok::Sym(s)) if s == "*=" => Some(Bin::Mul),
            Some(Tok::Sym(s)) if s == "/=" => Some(Bin::Div),
            _ => return Ok(None),
        };
        // no confundir == (token distinto) ni let
        self.pos = p + 1;
        let rhs = self.expr()?;
        self.espera_sym(";")?;
        let clave_env = if clave == "self" {
            self.self_base.clone().unwrap_or(clave)
        } else if let Some(resto) = clave.strip_prefix("self.") {
            match &self.self_base {
                Some(b) => format!("{b}.{resto}"),
                None => clave,
            }
        } else {
            clave
        };
        let valor = match op {
            None => rhs,
            Some(op) => {
                let viejo = match self.env.get(&clave_env).cloned() {
                    Some(v) => v,
                    None => self.var_para(&clave_env, DOM_F)?,
                };
                self.mk_bin(op, viejo, rhs)
            }
        };
        self.env.insert(clave_env, valor);
        Ok(Some(()))
    }
    fn if_con_retorno(&mut self) -> Result<Salida, String> {
        // if cond { return a; } resto  |  if cond { ... } else { return b; } resto
        self.pos += 1; // if
        let c = self.cond()?;
        let env0 = self.env.clone();
        let sal_a = self.bloque()?;
        let env_a = std::mem::replace(&mut self.env, env0.clone());
        let (sal_b, env_b, hay_else) = if self.come_id("else") {
            if self.es_id("if") {
                // else-if con retorno: recursion sobre el resto
                let sal = self.if_con_retorno()?;
                (sal, self.env.clone(), true)
            } else {
                let s = self.bloque()?;
                let e = self.env.clone();
                (s, e, true)
            }
        } else {
            (Salida::normal(None), env0.clone(), false)
        };
        let _ = hay_else;
        match (&sal_a.flujo, &sal_b.flujo) {
            (Flujo::Retorno, Flujo::Normal) => {
                self.env = env_b;
                let resto = self.sentencias()?;
                let rv = resto.valor.ok_or("resto_sin_valor")?;
                let a = sal_a.valor.ok_or("retorno_sin_valor")?;
                let v = self.mk_sel(c, a, rv);
                Ok(Salida {
                    valor: Some(v),
                    flujo: Flujo::Retorno,
                })
            }
            (Flujo::Normal, Flujo::Retorno) => {
                self.env = env_a;
                let resto = self.sentencias()?;
                let rv = resto.valor.ok_or("resto_sin_valor")?;
                let b = sal_b.valor.ok_or("retorno_sin_valor")?;
                let v = self.mk_sel(c, rv, b);
                Ok(Salida {
                    valor: Some(v),
                    flujo: Flujo::Retorno,
                })
            }
            _ => Err("if_con_retorno_no_aplica".into()),
        }
    }
    // ---- bucles desplegados ----
    fn bucle(&mut self) -> Result<Salida, String> {
        if self.come_id("for") {
            let _ = self.come_sym("mut");
            if self.es_sym("(") {
                return Err("for_tupla_no_soportado".into());
            }
            let var = self.ident()?;
            if !self.come_id("in") {
                return Err("for_sin_in".into());
            }
            // iterable: rango a..b / a..=b, (a..b).rev(), o expr constante
            let mut rev = false;
            let (lo, hi, inclusivo) = if self.es_sym("(") {
                let guarda = self.pos;
                self.pos += 1;
                match self.rango() {
                    Ok(r) => {
                        self.espera_sym(")")?;
                        if self.come_sym(".") {
                            if self.come_id("rev") {
                                self.espera_sym("(")?;
                                self.espera_sym(")")?;
                                rev = true;
                            } else {
                                return Err("iterable_metodo_no_soportado".into());
                            }
                        }
                        r
                    }
                    Err(_) => {
                        self.pos = guarda;
                        return Err("iterable_no_rango".into());
                    }
                }
            } else {
                self.rango()?
            };
            let (lo, hi) = match (self.const_de(&lo), self.const_de(&hi)) {
                (Some(a), Some(b)) => (a, b),
                _ => return Err("bucle_limites_no_constantes".into()),
            };
            let mut valores: Vec<f64> = Vec::new();
            let mut v = lo;
            while if inclusivo { v <= hi } else { v < hi } {
                valores.push(v);
                v += 1.0;
                if valores.len() > 128 {
                    return Err("bucle_largo".into());
                }
            }
            if rev {
                valores.reverse();
            }
            // cuerpo: tokens del bloque, re-ejecutado por iteracion
            if !self.es_sym("{") {
                return Err("for_sin_bloque".into());
            }
            let ini = self.pos;
            let fin = fin_bloque(&self.t, ini).ok_or("bloque_sin_cerrar")?;
            for valor in valores {
                self.iteraciones += 1;
                if var != "_" {
                    self.env.insert(var.clone(), A::Const(valor));
                }
                self.pos = ini;
                let sal = self.bloque()?;
                match sal.flujo {
                    Flujo::Normal | Flujo::Continue => {}
                    Flujo::Break => break,
                    Flujo::Retorno => {
                        self.pos = fin + 1;
                        return Ok(sal);
                    }
                }
            }
            self.pos = fin + 1;
            return Ok(Salida::normal(None));
        }
        if self.come_id("while") {
            if self.es_id("let") {
                return Err("while_let_no_soportado".into());
            }
            let ini_cond = self.pos;
            // localizar bloque: primer { de nivel 0 tras la condicion
            let mut prof = 0i32;
            let mut j = ini_cond;
            let ini_bloque = loop {
                match self.t.get(j) {
                    Some(Tok::Sym(s)) if s == "(" || s == "[" => prof += 1,
                    Some(Tok::Sym(s)) if s == ")" || s == "]" => prof -= 1,
                    Some(Tok::Sym(s)) if s == "{" && prof == 0 => break j,
                    None => return Err("while_sin_bloque".into()),
                    _ => {}
                }
                j += 1;
            };
            let fin = fin_bloque(&self.t, ini_bloque).ok_or("bloque_sin_cerrar")?;
            for _ in 0..128 {
                self.pos = ini_cond;
                let c = self.cond()?;
                match self.cond_decidible(&c) {
                    Some(false) => break,
                    Some(true) => {}
                    None => return Err("while_no_decidible".into()),
                }
                self.iteraciones += 1;
                self.pos = ini_bloque;
                let sal = self.bloque()?;
                match sal.flujo {
                    Flujo::Normal | Flujo::Continue => {}
                    Flujo::Break => break,
                    Flujo::Retorno => {
                        self.pos = fin + 1;
                        return Ok(sal);
                    }
                }
            }
            self.pos = fin + 1;
            return Ok(Salida::normal(None));
        }
        if self.come_id("loop") {
            if !self.es_sym("{") {
                return Err("loop_sin_bloque".into());
            }
            let ini = self.pos;
            let fin = fin_bloque(&self.t, ini).ok_or("bloque_sin_cerrar")?;
            for _ in 0..128 {
                self.iteraciones += 1;
                self.pos = ini;
                let sal = self.bloque()?;
                match sal.flujo {
                    Flujo::Normal | Flujo::Continue => {}
                    Flujo::Break => {
                        self.pos = fin + 1;
                        return Ok(Salida::normal(sal.valor));
                    }
                    Flujo::Retorno => {
                        self.pos = fin + 1;
                        return Ok(sal);
                    }
                }
            }
            return Err("loop_sin_break_acotado".into());
        }
        Err("bucle_no_reconocido".into())
    }
    fn rango(&mut self) -> Result<(A, A, bool), String> {
        let lo = if self.es_sym("..") || self.es_sym("..=") {
            A::Const(0.0)
        } else {
            self.expr_nivel(0)?
        };
        let inclusivo = if self.come_sym("..=") {
            true
        } else if self.come_sym("..") {
            false
        } else {
            return Err("no_es_rango".into());
        };
        let hi = self.expr_nivel(0)?;
        Ok((lo, hi, inclusivo))
    }
}
fn es_tipo_objeto(tipo: &str) -> bool {
    let t = tipo.trim();
    !(t.contains("f64")
        || t.contains("f32")
        || t.contains("usize")
        || t.contains("isize")
        || t.contains("u32")
        || t.contains("i32")
        || t.contains("u64")
        || t.contains("i64")
        || t.contains("bool")
        || t == "Self")
}
fn dominio_tipo(tipo: &str) -> (f64, f64) {
    if tipo.contains("usize")
        || tipo.contains("isize")
        || tipo.contains("u32")
        || tipo.contains("i32")
        || tipo.contains("u64")
        || tipo.contains("i64")
    {
        (1.0, 8.0)
    } else if tipo.contains("bool") {
        (0.0, 1.0)
    } else {
        DOM_F
    }
}
/// Contexto `impl ... for Tipo<...>` / `for Tipo` compuesto frente a
/// `for f64`/`for T` escalar o definicion de trait (abstracto).
fn contexto_compuesto(def: &FnDef) -> bool {
    if def.clase_candidatura() == Some("literal") {
        return false;
    }
    if def.clase_candidatura() == Some("generica_compuesta") {
        return true;
    }
    let ctx = &def.contexto;
    // impl inherente sobre tipo compuesto: impl<T> Par<T> / impl Par
    if ctx.starts_with("impl") && !ctx.contains(" for ") {
        let resto = ctx[4..].trim_start();
        let resto = if resto.starts_with('<') {
            // saltar el grupo de genericos de la cabecera
            let mut prof = 0i32;
            let mut fin = resto.len();
            for (i, c) in resto.char_indices() {
                match c {
                    '<' => prof += 1,
                    '>' => {
                        prof -= 1;
                        if prof == 0 {
                            fin = i + 1;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            resto[fin..].trim_start()
        } else {
            resto
        };
        let ids = idents_tipo(resto);
        if let Some(cabeza) = ids.first() {
            return cabeza != "f64"
                && cabeza != "f32"
                && !def.genericos.iter().any(|g| g == cabeza);
        }
    }
    if let Some(pos) = ctx.rfind(" for ") {
        let destino = ctx[pos + 5..].trim();
        let ids = idents_tipo(destino);
        if let Some(cabeza) = ids.first() {
            return cabeza != "f64"
                && cabeza != "f32"
                && !def.genericos.iter().any(|g| g == cabeza);
        }
    }
    false
}
/// Extrae una funcion completa del indice a DAG multivariante con Sel.
/// Contrato: cada variable libre (parametro numerico, campo, indice)
/// vive en su dominio declarado; fuera de el no se afirma nada.
pub fn extraer_completa(indice: &Indice, def: &FnDef) -> Result<ExtraccionCompleta, String> {
    if contexto_compuesto(def) {
        return Err("retorno_compuesto_usar_componentes".into());
    }
    extraer_con_proyeccion(indice, def, None)
}
/// Extraccion por componentes de un retorno compuesto (Self de un
/// tipo compuesto, Tipo<T>, tupla): cada componente es un DAG
/// escalar con su nombre de campo/compK. Si el cuerpo ya es escalar
/// devuelve un solo elemento con componente=None. Abstencion con el
/// motivo de la componente 0 si ninguna proyecta.
pub fn extraer_componentes(
    indice: &Indice,
    def: &FnDef,
) -> Result<Vec<ExtraccionCompleta>, String> {
    match extraer_completa(indice, def) {
        Ok(ex) if !contexto_compuesto(def) => return Ok(vec![ex]),
        Err(m) if !contexto_compuesto(def) => return Err(m),
        _ => {}
    }
    let mut out = Vec::new();
    let mut primer_err = String::new();
    for k in 0..8 {
        match extraer_con_proyeccion(indice, def, Some(k)) {
            Ok(ex) if ex.componente.is_some() => out.push(ex),
            Ok(ex) => {
                if out.is_empty() {
                    return Ok(vec![ex]);
                }
                break;
            }
            Err(m) => {
                if k == 0 {
                    primer_err = m.clone();
                }
                if m == "proyeccion_fuera_de_rango" {
                    break;
                }
                if out.is_empty() && k > 0 {
                    break;
                }
            }
        }
    }
    if out.is_empty() {
        Err(primer_err)
    } else {
        Ok(out)
    }
}
fn extraer_con_proyeccion(
    indice: &Indice,
    def: &FnDef,
    proyeccion: Option<usize>,
) -> Result<ExtraccionCompleta, String> {
    // expresion final: tras el ultimo ; de nivel superior del cuerpo
    let mut prof = 0i32;
    let mut desde = 1usize;
    for (i, tok) in def.cuerpo.iter().enumerate() {
        match tok {
            Tok::Sym(s) if s == "{" => prof += 1,
            Tok::Sym(s) if s == "}" => prof -= 1,
            Tok::Sym(s) if s == ";" && prof == 1 => desde = i + 1,
            _ => {}
        }
    }
    let mut p = P {
        t: def.cuerpo.clone(),
        pos: 0,
        env: HashMap::new(),
        objetos: HashSet::new(),
        vars: Vec::new(),
        dominios: Vec::new(),
        var_idx: HashMap::new(),
        indice,
        archivo: def.archivo.clone(),
        self_base: None,
        pila: vec![format!("{}/{}", def.nombre, def.aridad())],
        inlinings: 0,
        iteraciones: 0,
        sels: 0,
        podadas: 0,
        plegadas: 0,
        expansiones: 0,
        proyeccion,
        proyeccion_desde: desde,
        componente: None,
        compuesto: contexto_compuesto(def),
        genericos: def.genericos.iter().cloned().collect(),
        toco_f32: false,
        compuestos_desnudos: {
            let mut s: HashSet<String> = HashSet::new();
            if contexto_compuesto(def) {
                s.insert("self".to_string());
                for (nombre, tipo) in &def.params {
                    let t = tipo.trim();
                    if t == "Self" || t.contains('<') {
                        s.insert(nombre.clone());
                    }
                }
            }
            s
        },
        proyecciones: 0,
    };
    for (nombre, tipo) in &def.params {
        if nombre == "self" {
            p.self_base = Some("self".to_string());
            continue;
        }
        if nombre.is_empty() {
            return Err("param_sin_nombre".into());
        }
        if es_tipo_objeto(tipo) {
            p.objetos.insert(nombre.clone());
            // tambien como var desnuda por si se usa en aritmetica
            let v = p.var_para(nombre, DOM_F)?;
            p.env.insert(nombre.clone(), v);
        } else {
            let v = p.var_para(nombre, dominio_tipo(tipo))?;
            p.env.insert(nombre.clone(), v);
        }
    }
    let sal = p.bloque()?;
    let arbol = sal.valor.ok_or("funcion_sin_valor")?;
    if p.compuesto {
        // aritmetica sobre el valor compuesto desnudo (self*self
        // complejo, -i*ln(..)) no es aritmetica escalar: si alguna
        // variable compuesta desnuda sobrevive en el DAG, abstencion
        fn usadas(a: &A, out: &mut HashSet<u8>) {
            match a {
                A::Var(i) => {
                    out.insert(*i);
                }
                A::Const(_) => {}
                A::Un(_, x) => usadas(x, out),
                A::Bin(_, x, y) => {
                    usadas(x, out);
                    usadas(y, out);
                }
                A::Sel(c, x, y) => {
                    usadas_cond(c, out);
                    usadas(x, out);
                    usadas(y, out);
                }
            }
        }
        fn usadas_cond(c: &Cond, out: &mut HashSet<u8>) {
            match c {
                Cond::Const(_) => {}
                Cond::Cmp(_, a, b) => {
                    usadas(a, out);
                    usadas(b, out);
                }
                Cond::And(a, b) | Cond::Or(a, b) => {
                    usadas_cond(a, out);
                    usadas_cond(b, out);
                }
                Cond::Not(a) => usadas_cond(a, out),
                Cond::EsNan(a) | Cond::EsInf(a) | Cond::EsFinito(a) => usadas(a, out),
            }
        }
        let mut u = HashSet::new();
        usadas(&arbol, &mut u);
        if u.iter()
            .any(|i| p.compuestos_desnudos.contains(&p.vars[*i as usize]))
        {
            return Err("aritmetica_compuesta_desnuda".into());
        }
    }
    if arbol.size() > 60000 {
        return Err("presupuesto_nodos".into());
    }
    Ok(ExtraccionCompleta {
        nodos: arbol.size(),
        coste: arbol.coste(),
        arbol,
        vars: p.vars,
        dominios: p.dominios,
        inlinings: p.inlinings,
        iteraciones_bucle: p.iteraciones,
        sels: p.sels,
        ramas_podadas: p.podadas,
        constantes_plegadas: p.plegadas,
        expansiones: p.expansiones,
        componente: p.componente,
        es_f32: p.toco_f32
            || def.retorno.contains("f32")
            || def.contexto.contains("for f32")
            || def.params.iter().any(|(_, t)| t.trim() == "f32"),
    })
}
