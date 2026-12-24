//! APROX9: descubrimiento simbolico / reformulacion exacta /
//! estabilidad numerica sobre el DAG `Expr` que produce la extraccion
//! automatica de APROX8. Reglas GENERICAS de algebra y de funciones
//! elementales: ninguna conoce funcion, repo ni familia alguna; no hay
//! soluciones aportadas por IA, la expresion sale del fuente real y las
//! reglas solo la reescriben.
//!
//! Clases de regla:
//! - exacta (identidad matematica; el redondeo puede diferir en pocos
//!   ulp y se verifica por equivalencia densa en el ejemplo):
//!   powf(a,n) entero pequeno -> producto, powf(a,k+1/2) -> a^k*sqrt(a)
//!   (a<0: NaN en ambos lados), powf(a,-1) -> 1/a, exp(ln a) -> a
//!   (condicional a>0), ln(exp a) -> a, inv(inv a), neg(neg a),
//!   neutros *1/+0/-0//1, a/a -> 1 (condicional), (a/b)*b -> a y
//!   (a*b)/b -> a (condicionales), powf(exp a, c) -> exp(c*a),
//!   sqrt(a*a) -> |a|, ln(a*a) -> 2*ln|a| (condicional a!=0).
//! - estabilidad (misma funcion matematica, menos cancelacion /
//!   desbordamiento): ln(1+a) -> log1p(a), ln(1-a) -> log1p(-a),
//!   exp(a)-1 -> expm1(a), 1-exp(a) -> -expm1(a),
//!   sqrt(a*a+b*b) -> hypot(a,b).
//! Las reglas condicionales se cuentan aparte y su validez se comprueba
//! en el dominio declarado por equivalencia densa; fuera de el no se
//! afirma nada (el llamante conserva el original, como en APROX8).
use super::real::{Bin as BinOp, Expr, Un as UnOp};
use std::collections::BTreeMap;

#[derive(Default, Clone, Debug)]
pub struct InformeSimbolico {
    pub reglas: BTreeMap<&'static str, usize>,
    pub condicionales: usize,
    pub coste_antes: u64,
    pub coste_despues: u64,
    pub nodos_antes: usize,
    pub nodos_despues: usize,
    /// Subarboles repetidos (tam>=3) y nodos ahorrables por CSE exacto.
    pub cse_repetidos: usize,
    pub cse_ahorro_nodos: usize,
}

/// Coste relativo heuristico (unidades arbitrarias, solo para ordenar
/// candidatas; la seleccion final es por medicion nativa, APROX8).
pub fn coste(e: &Expr) -> u64 {
    match e {
        Expr::Var(_) | Expr::Const(_) => 0,
        Expr::Un(op, a) => {
            let c = match op {
                UnOp::Neg | UnOp::Abs => 1,
                UnOp::Inv | UnOp::Sqr => 2,
                UnOp::Sqrt | UnOp::Cbrt => 4,
                _ => 20, // exp/ln/trig/hiperbolicas/erf/lgamma...
            };
            c + coste(a)
        }
        Expr::Bin(op, a, b) => {
            let c = match op {
                BinOp::Add | BinOp::Sub | BinOp::Max | BinOp::Min => 1,
                BinOp::Mul => 2,
                BinOp::Div => 4,
                BinOp::Hypot => 40, // libm cara: medida 2,6-5,9x mas lenta que sqrt(a*a+b*b) (masiva2)
                BinOp::Pow | BinOp::Beta | BinOp::Atan2 => 25,
            };
            c + coste(a) + coste(b)
        }
    }
}

fn es_const(e: &Expr, v: f64) -> bool {
    matches!(e, Expr::Const(c) if *c == v)
}

fn cadena_mul(a: &Expr, n: u32) -> Expr {
    let mut r = a.clone();
    for _ in 1..n {
        r = Expr::Bin(BinOp::Mul, Box::new(r), Box::new(a.clone()));
    }
    r
}

struct Motor {
    reglas: BTreeMap<&'static str, usize>,
    condicionales: usize,
}
impl Motor {
    fn cuenta(&mut self, nombre: &'static str, condicional: bool) {
        *self.reglas.entry(nombre).or_insert(0) += 1;
        if condicional {
            self.condicionales += 1;
        }
    }
    fn paso(&mut self, e: &Expr) -> Expr {
        // bottom-up
        let e = match e {
            Expr::Un(op, a) => Expr::Un(*op, Box::new(self.paso(a))),
            Expr::Bin(op, a, b) => Expr::Bin(*op, Box::new(self.paso(a)), Box::new(self.paso(b))),
            otro => otro.clone(),
        };
        self.regla(&e).unwrap_or(e)
    }
    fn regla(&mut self, e: &Expr) -> Option<Expr> {
        use BinOp::*;
        use Expr::*;
        use UnOp::*;
        match e {
            Un(Neg, a) if matches!(**a, Un(Neg, _)) => {
                self.cuenta("neg_neg", false);
                if let Un(Neg, inner) = &**a {
                    Some((**inner).clone())
                } else {
                    None
                }
            }
            Un(Inv, a) if matches!(**a, Un(Inv, _)) => {
                self.cuenta("inv_inv", false);
                if let Un(Inv, inner) = &**a {
                    Some((**inner).clone())
                } else {
                    None
                }
            }
            Un(Exp, a) if matches!(**a, Un(Log, _)) => {
                self.cuenta("exp_ln", true);
                if let Un(Log, inner) = &**a {
                    Some((**inner).clone())
                } else {
                    None
                }
            }
            Un(Log, a) if matches!(**a, Un(Exp, _)) => {
                self.cuenta("ln_exp", false);
                if let Un(Exp, inner) = &**a {
                    Some((**inner).clone())
                } else {
                    None
                }
            }
            // frentes8: pares inversos de los atomos nativos
            // (misma clase convencional que exp_ln/ln_exp).
            Un(Sinh, a) if matches!(**a, Un(Asinh, _)) => {
                self.cuenta("sinh_asinh", false);
                if let Un(Asinh, inner) = &**a {
                    Some((**inner).clone())
                } else {
                    None
                }
            }
            Un(Asinh, a) if matches!(**a, Un(Sinh, _)) => {
                self.cuenta("asinh_sinh", false);
                if let Un(Sinh, inner) = &**a {
                    Some((**inner).clone())
                } else {
                    None
                }
            }
            Un(Cosh, a) if matches!(**a, Un(Acosh, _)) => {
                self.cuenta("cosh_acosh", true);
                if let Un(Acosh, inner) = &**a {
                    Some((**inner).clone())
                } else {
                    None
                }
            }
            Un(Acosh, a) if matches!(**a, Un(Cosh, _)) => {
                self.cuenta("acosh_cosh_abs", false);
                if let Un(Cosh, inner) = &**a {
                    Some(Un(Abs, inner.clone()))
                } else {
                    None
                }
            }
            Un(Log2, a) if matches!(**a, Un(Exp2, _)) => {
                self.cuenta("log2_exp2", false);
                if let Un(Exp2, inner) = &**a {
                    Some((**inner).clone())
                } else {
                    None
                }
            }
            Un(Exp2, a) if matches!(**a, Un(Log2, _)) => {
                self.cuenta("exp2_log2", true);
                if let Un(Log2, inner) = &**a {
                    Some((**inner).clone())
                } else {
                    None
                }
            }
            // estabilidad: ln(1+a), ln(1-a)
            Un(Log, a) => match &**a {
                Bin(Add, u, v) if es_const(u, 1.0) => {
                    self.cuenta("ln_1p_a_log1p", false);
                    Some(Un(Log1p, v.clone()))
                }
                Bin(Add, u, v) if es_const(v, 1.0) => {
                    self.cuenta("ln_1p_a_log1p", false);
                    Some(Un(Log1p, u.clone()))
                }
                Bin(Sub, u, v) if es_const(u, 1.0) => {
                    self.cuenta("ln_1m_a_log1p", false);
                    Some(Un(Log1p, Box::new(Un(Neg, v.clone()))))
                }
                Bin(Mul, u, v) if u == v => {
                    self.cuenta("ln_cuadrado", true);
                    Some(Bin(
                        Mul,
                        Box::new(Const(2.0)),
                        Box::new(Un(Log, Box::new(Un(Abs, u.clone())))),
                    ))
                }
                Un(Sqr, u) => {
                    self.cuenta("ln_cuadrado", true);
                    Some(Bin(
                        Mul,
                        Box::new(Const(2.0)),
                        Box::new(Un(Log, Box::new(Un(Abs, u.clone())))),
                    ))
                }
                _ => None,
            },
            Un(Sqrt, a) => match &**a {
                Bin(Mul, u, v) if u == v => {
                    self.cuenta("sqrt_cuadrado_abs", false);
                    Some(Un(Abs, u.clone()))
                }
                Un(Sqr, u) => {
                    self.cuenta("sqrt_cuadrado_abs", false);
                    Some(Un(Abs, u.clone()))
                }
                Bin(Add, u, v) => {
                    // sqrt(a*a + b*b) -> hypot(a,b): sin desbordamiento
                    let cuad = |e: &Expr| -> Option<Expr> {
                        match e {
                            Bin(Mul, p, q) if p == q => Some((**p).clone()),
                            Un(Sqr, p) => Some((**p).clone()),
                            _ => None,
                        }
                    };
                    match (cuad(u), cuad(v)) {
                        (Some(p), Some(q)) => {
                            self.cuenta("sqrt_suma_cuadrados_hypot", false);
                            Some(Bin(Hypot, Box::new(p), Box::new(q)))
                        }
                        _ => None,
                    }
                }
                _ => None,
            },
            Bin(Pow, a, b) => {
                if let Const(c) = **b {
                    if c == 0.0 {
                        self.cuenta("pow_cero", true);
                        return Some(Const(1.0));
                    }
                    if c == 1.0 {
                        self.cuenta("pow_uno", false);
                        return Some((**a).clone());
                    }
                    if c == -1.0 {
                        self.cuenta("pow_menos_uno_inv", false);
                        return Some(Un(Inv, a.clone()));
                    }
                    if c == -0.5 {
                        self.cuenta("pow_menos_medio_inv_sqrt", false);
                        return Some(Un(Inv, Box::new(Un(Sqrt, a.clone()))));
                    }
                    if c.fract() == 0.0 && (2.0..=8.0).contains(&c) {
                        self.cuenta("pow_entero_producto", false);
                        return Some(cadena_mul(a, c as u32));
                    }
                    if c.fract() == 0.0 && (-8.0..=-2.0).contains(&c) {
                        self.cuenta("pow_entero_negativo", false);
                        return Some(Un(Inv, Box::new(cadena_mul(a, (-c) as u32))));
                    }
                    let k = c - 0.5;
                    if k.fract() == 0.0 && (0.0..=7.0).contains(&k) {
                        // a^(k+1/2) = a^k * sqrt(a); a<0 -> NaN en ambos
                        self.cuenta("pow_semientero_sqrt", false);
                        let raiz = Un(Sqrt, a.clone());
                        return Some(if k == 0.0 {
                            raiz
                        } else {
                            Bin(Mul, Box::new(cadena_mul(a, k as u32)), Box::new(raiz))
                        });
                    }
                }
                if let Un(Exp, u) = &**a {
                    if let Const(c) = **b {
                        self.cuenta("pow_exp_escala", true);
                        return Some(Un(Exp, Box::new(Bin(Mul, Box::new(Const(c)), u.clone()))));
                    }
                }
                None
            }
            Bin(Mul, a, b) if es_const(b, 1.0) => {
                self.cuenta("neutro_mul", false);
                Some((**a).clone())
            }
            Bin(Mul, a, b) if es_const(a, 1.0) => {
                self.cuenta("neutro_mul", false);
                Some((**b).clone())
            }
            Bin(Add, a, b) if es_const(b, 0.0) => {
                self.cuenta("neutro_add", false);
                Some((**a).clone())
            }
            Bin(Add, a, b) if es_const(a, 0.0) => {
                self.cuenta("neutro_add", false);
                Some((**b).clone())
            }
            Bin(Sub, a, b) if es_const(b, 0.0) => {
                self.cuenta("neutro_sub", false);
                Some((**a).clone())
            }
            // estabilidad: exp(a)-1 y 1-exp(a)
            Bin(Sub, a, b) if es_const(b, 1.0) && matches!(**a, Un(Exp, _)) => {
                self.cuenta("exp_menos_uno_expm1", false);
                if let Un(Exp, u) = &**a {
                    Some(Un(Expm1, u.clone()))
                } else {
                    None
                }
            }
            Bin(Sub, a, b) if es_const(a, 1.0) && matches!(**b, Un(Exp, _)) => {
                self.cuenta("uno_menos_exp_expm1", false);
                if let Un(Exp, u) = &**b {
                    Some(Un(Neg, Box::new(Un(Expm1, u.clone()))))
                } else {
                    None
                }
            }
            Bin(Div, a, b) if es_const(b, 1.0) => {
                self.cuenta("neutro_div", false);
                Some((**a).clone())
            }
            Bin(Div, a, b) if a == b => {
                self.cuenta("a_entre_a", true);
                Some(Const(1.0))
            }
            Bin(Mul, a, b) => match &**a {
                Bin(Div, u, v) if v == b => {
                    self.cuenta("div_mul_cancela", true);
                    Some((**u).clone())
                }
                _ => match &**b {
                    Bin(Div, u, v) if v == a => {
                        self.cuenta("div_mul_cancela", true);
                        Some((**u).clone())
                    }
                    _ => None,
                },
            },
            Bin(Div, a, b) => match &**a {
                Bin(Mul, u, v) if v == b => {
                    self.cuenta("mul_div_cancela", true);
                    Some((**u).clone())
                }
                Bin(Mul, u, v) if u == b => {
                    self.cuenta("mul_div_cancela", true);
                    Some((**v).clone())
                }
                _ => None,
            },
            _ => None,
        }
    }
}

fn cse(e: &Expr) -> (usize, usize) {
    // Internado estructural O(n): antes se clonaba cada subarbol
    // tam>=3 y se comparaba contra todos (O(n^2) comparaciones de
    // arboles). La clave emula PartialEq de Expr: -0.0 == 0.0 y
    // NaN != NaN (cada NaN es clase unica, nunca repetida).
    #[derive(PartialEq, Eq, Hash)]
    enum Clave {
        Var(u8),
        Const(u64),
        Un(UnOp, u32),
        Bin(BinOp, u32, u32),
    }
    fn clave_const(c: f64) -> u64 {
        if c == 0.0 {
            0
        } else {
            c.to_bits()
        }
    }
    // (id, size); conteo solo de nodos tam>=3, como antes.
    fn internar(
        e: &Expr,
        mapa: &mut std::collections::HashMap<Clave, u32>,
        conteo: &mut Vec<(usize, usize)>, // por id: (ocurrencias tam>=3, size)
        siguiente_unico: &mut u32,
    ) -> (u32, usize) {
        let (clave, size) = match e {
            Expr::Var(i) => (Clave::Var(*i), 1),
            Expr::Const(c) => {
                if c.is_nan() {
                    // NaN != NaN: id unico no internado.
                    let id = *siguiente_unico;
                    *siguiente_unico += 1;
                    conteo.push((0, 1));
                    return (id, 1);
                }
                (Clave::Const(clave_const(*c)), 1)
            }
            Expr::Un(op, a) => {
                let (ia, sa) = internar(a, mapa, conteo, siguiente_unico);
                (Clave::Un(*op, ia), 1 + sa)
            }
            Expr::Bin(op, a, b) => {
                let (ia, sa) = internar(a, mapa, conteo, siguiente_unico);
                let (ib, sb) = internar(b, mapa, conteo, siguiente_unico);
                (Clave::Bin(*op, ia, ib), 1 + sa + sb)
            }
        };
        let id = match mapa.get(&clave) {
            Some(&id) => id,
            None => {
                let id = *siguiente_unico;
                *siguiente_unico += 1;
                mapa.insert(clave, id);
                conteo.push((0, size));
                id
            }
        };
        if size >= 3 {
            conteo[id as usize].0 += 1;
        }
        (id, size)
    }
    let mut mapa = std::collections::HashMap::new();
    let mut conteo: Vec<(usize, usize)> = Vec::new();
    let mut siguiente_unico = 0u32;
    internar(e, &mut mapa, &mut conteo, &mut siguiente_unico);
    let mut repetidos = 0;
    let mut ahorro = 0;
    for &(n, size) in &conteo {
        if n > 1 {
            repetidos += 1;
            ahorro += (n - 1) * (size - 1);
        }
    }
    (repetidos, ahorro)
}

/// Aplica las reglas hasta punto fijo (max 8 pasadas) y devuelve la
/// expresion reformulada con su informe. No acepta ni certifica nada:
/// la equivalencia se verifica fuera (densa / certificado nivel A).
pub fn reformular(e: &Expr) -> (Expr, InformeSimbolico) {
    let mut motor = Motor {
        reglas: BTreeMap::new(),
        condicionales: 0,
    };
    let mut actual = e.clone();
    for _ in 0..8 {
        let siguiente = motor.paso(&actual);
        if siguiente == actual {
            break;
        }
        actual = siguiente;
    }
    let (cse_repetidos, cse_ahorro_nodos) = cse(&actual);
    let informe = InformeSimbolico {
        reglas: motor.reglas,
        condicionales: motor.condicionales,
        coste_antes: coste(e),
        coste_despues: coste(&actual),
        nodos_antes: e.size(),
        nodos_despues: actual.size(),
        cse_repetidos,
        cse_ahorro_nodos,
    };
    (actual, informe)
}
