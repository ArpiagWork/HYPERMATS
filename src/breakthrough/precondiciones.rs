//! AUDITORIA 0.2.1: DESHABILITADO como certificacion. El encierro
//! hypot usa el minimo de extremos (excluye el 0 interior), la rama
//! pow fraccionario negativo intercambia cotas, faltan obligaciones
//! (log2/log10/acosh/...), y el supuesto libm <=4 ulp no esta
//! garantizado. `certificar_precondiciones` devuelve toda obligacion
//! como `inconclusa`; nunca habilita una transformacion.
//!
//! APROX10: certificacion intervalar de PRECONDICIONES matematicas y
//! numericas de las transformaciones (simbólicas exactas/estabilidad y
//! aproximacion) sobre el dominio declarado [a,b].
//!
//! Cada nodo del DAG genera obligaciones de dominio:
//!   ln(u): u>0   log1p(u): u>-1   sqrt(u): u>=0   1/u, v/u: u!=0
//!   u^c (c no entero): u>0 (u>=0 si c>0)   u^c (c<0 o c=0): u!=0
//!   u^v general: u>0   exp(u): u<=700 (sin desbordamiento)
//!   asin/acos(u): |u|<=1   atanh(u): |u|<1   resultado finito.
//! Una obligacion se CERTIFICA si el encierro intervalar (redondeo
//! hacia fuera, elementales ensanchadas 4 ulp: mismo supuesto libm
//! declarado del certificado nivel A) de su subexpresion, subdividiendo
//! [a,b] adaptativamente, satisface el predicado en todo subintervalo.
//! Si un encierro viola el predicado con certeza: REFUTADA. Si la
//! subdivision agota presupuesto sin decidir: INCONCLUSA (no se aplica
//! la transformacion que la necesite). Sin muestras: es una cota de
//! rango, no una rejilla de puntos.
//!
//! Uso en el flujo unificado: las reglas condicionales de `simbolico`
//! (exp(ln u)=u, a/a=1, (a/b)*b=a, ln(u*u)=2 ln|u|, u^0=1...) solo son
//! identidades bajo esas obligaciones; si TODAS las obligaciones del
//! DAG original y del reformulado certifican en [a,b], la
//! reformulacion es identidad matematica en el dominio (el redondeo
//! f64 puede diferir en pocos ulp: eso se mide, no se certifica aqui).
//! Fuera de [a,b] no se afirma nada: el llamante conserva el original.
//! Generico: ninguna rama conoce repo, funcion ni familia. Solo Rust.
use super::real::{Bin, Expr, Un};

#[derive(Clone, Copy, Debug)]
pub struct Encierro {
    pub lo: f64,
    pub hi: f64,
}
fn dn(x: f64) -> f64 {
    x.next_down()
}
fn up(x: f64) -> f64 {
    x.next_up()
}
fn ensancha(x: f64, ulps: u32) -> Encierro {
    // 4 ulp en unidades de espaciado de la binada (APROX4).
    let e = if x == 0.0 || !x.is_finite() {
        f64::from_bits(1)
    } else {
        let ex = ((x.abs().to_bits() >> 52) & 0x7ff) as i32 - 1023;
        if ex < -1022 {
            f64::from_bits(1)
        } else {
            f64::from_bits(((ex - 52 + 1023) as u64) << 52)
        }
    };
    let d = up(ulps as f64 * e);
    Encierro {
        lo: dn(x - d),
        hi: up(x + d),
    }
}
impl Encierro {
    fn pt(x: f64) -> Self {
        Self { lo: x, hi: x }
    }
    fn ok(self) -> bool {
        self.lo.is_finite() && self.hi.is_finite() && self.lo <= self.hi
    }
    fn add(self, o: Self) -> Self {
        Self {
            lo: dn(self.lo + o.lo),
            hi: up(self.hi + o.hi),
        }
    }
    fn sub(self, o: Self) -> Self {
        Self {
            lo: dn(self.lo - o.hi),
            hi: up(self.hi - o.lo),
        }
    }
    fn neg(self) -> Self {
        Self {
            lo: -self.hi,
            hi: -self.lo,
        }
    }
    fn mul(self, o: Self) -> Self {
        let p = [
            self.lo * o.lo,
            self.lo * o.hi,
            self.hi * o.lo,
            self.hi * o.hi,
        ];
        Self {
            lo: dn(p.iter().cloned().fold(f64::INFINITY, f64::min)),
            hi: up(p.iter().cloned().fold(f64::NEG_INFINITY, f64::max)),
        }
    }
    fn div(self, o: Self) -> Option<Self> {
        if o.lo <= 0.0 && o.hi >= 0.0 {
            return None;
        }
        Some(self.mul(Self {
            lo: dn(1.0 / o.hi),
            hi: up(1.0 / o.lo),
        }))
    }
    fn mono(self, f: fn(f64) -> f64) -> Self {
        Self {
            lo: ensancha(f(self.lo), 4).lo,
            hi: ensancha(f(self.hi), 4).hi,
        }
    }
    fn lip1(self, f: fn(f64) -> f64) -> Self {
        let mid = self.lo / 2.0 + self.hi / 2.0;
        let hw = up((mid - self.lo).max(self.hi - mid));
        let c = ensancha(f(mid), 4);
        Self {
            lo: dn(c.lo - hw),
            hi: up(c.hi + hw),
        }
    }
}

/// Encierro de rango de `e` sobre x en [a,b]; None si alguna operacion
/// no es encajable (division por intervalo con 0, ln de no positivo,
/// atomo sin semantica aqui: erf/lgamma/...).
pub fn encierro(e: &Expr, a: f64, b: f64) -> Option<Encierro> {
    match e {
        Expr::Var(0) => Some(Encierro { lo: a, hi: b }),
        Expr::Var(_) => None,
        Expr::Const(c) => Some(Encierro::pt(*c)),
        Expr::Un(op, u) => {
            let v = encierro(u, a, b)?;
            let r = match op {
                Un::Neg => v.neg(),
                Un::Abs => {
                    if v.lo >= 0.0 {
                        v
                    } else if v.hi <= 0.0 {
                        v.neg()
                    } else {
                        Encierro {
                            lo: 0.0,
                            hi: v.lo.abs().max(v.hi.abs()),
                        }
                    }
                }
                Un::Inv => Encierro::pt(1.0).div(v)?,
                Un::Sqr => v.mul(v),
                Un::Sqrt => {
                    if v.hi < 0.0 {
                        return None;
                    }
                    Encierro {
                        lo: dn(v.lo.max(0.0).sqrt()),
                        hi: up(v.hi.sqrt()),
                    }
                }
                Un::Cbrt => v.mono(f64::cbrt),
                Un::Exp => v.mono(f64::exp),
                Un::Expm1 => v.mono(f64::exp_m1),
                Un::Log => {
                    if v.hi <= 0.0 {
                        return None;
                    }
                    Encierro {
                        lo: if v.lo > 0.0 {
                            ensancha(v.lo.ln(), 4).lo
                        } else {
                            f64::NEG_INFINITY
                        },
                        hi: ensancha(v.hi.ln(), 4).hi,
                    }
                }
                Un::Log1p => {
                    if v.hi <= -1.0 {
                        return None;
                    }
                    Encierro {
                        lo: if v.lo > -1.0 {
                            ensancha(v.lo.ln_1p(), 4).lo
                        } else {
                            f64::NEG_INFINITY
                        },
                        hi: ensancha(v.hi.ln_1p(), 4).hi,
                    }
                }
                Un::Sin => v.lip1(f64::sin),
                Un::Cos => v.lip1(f64::cos),
                Un::Tan => {
                    // Solo si el intervalo cabe en una rama (-pi/2, pi/2).
                    let h = std::f64::consts::FRAC_PI_2;
                    if v.lo <= -h || v.hi >= h {
                        return None;
                    }
                    v.mono(f64::tan)
                }
                Un::Asin => {
                    if v.lo < -1.0 || v.hi > 1.0 {
                        return None;
                    }
                    v.mono(f64::asin)
                }
                Un::Acos => {
                    if v.lo < -1.0 || v.hi > 1.0 {
                        return None;
                    }
                    Encierro {
                        lo: ensancha(v.hi.acos(), 4).lo,
                        hi: ensancha(v.lo.acos(), 4).hi,
                    }
                }
                Un::Atan => v.mono(f64::atan),
                Un::Tanh => v.mono(f64::tanh),
                Un::Atanh => {
                    if v.lo <= -1.0 || v.hi >= 1.0 {
                        return None;
                    }
                    v.mono(f64::atanh)
                }
                Un::Sinh => v.mono(f64::sinh),
                Un::Cosh => Encierro {
                    lo: dn(if v.lo <= 0.0 && v.hi >= 0.0 {
                        1.0
                    } else {
                        v.lo.cosh().min(v.hi.cosh())
                    }),
                    hi: up(v.lo.cosh().max(v.hi.cosh())),
                },
                Un::Asinh => v.mono(f64::asinh),
                Un::Acosh => {
                    if v.lo < 1.0 {
                        return None;
                    }
                    v.mono(f64::acosh)
                }
                Un::Log2 => {
                    if v.hi <= 0.0 {
                        return None;
                    }
                    Encierro {
                        lo: if v.lo > 0.0 {
                            ensancha(v.lo.log2(), 4).lo
                        } else {
                            f64::NEG_INFINITY
                        },
                        hi: ensancha(v.hi.log2(), 4).hi,
                    }
                }
                Un::Log10 => {
                    if v.hi <= 0.0 {
                        return None;
                    }
                    Encierro {
                        lo: if v.lo > 0.0 {
                            ensancha(v.lo.log10(), 4).lo
                        } else {
                            f64::NEG_INFINITY
                        },
                        hi: ensancha(v.hi.log10(), 4).hi,
                    }
                }
                Un::Exp2 => v.mono(f64::exp2),
                Un::Erf | Un::Erfc | Un::Lgamma | Un::Digamma | Un::Ncdf => return None,
            };
            if r.lo.is_nan() || r.hi.is_nan() {
                None
            } else {
                Some(r)
            }
        }
        Expr::Bin(op, u, w) => {
            let (x, y) = (encierro(u, a, b)?, encierro(w, a, b)?);
            let r = match op {
                Bin::Add => x.add(y),
                Bin::Sub => x.sub(y),
                Bin::Mul => x.mul(y),
                Bin::Div => x.div(y)?,
                Bin::Max => Encierro {
                    lo: x.lo.max(y.lo),
                    hi: x.hi.max(y.hi),
                },
                Bin::Min => Encierro {
                    lo: x.lo.min(y.lo),
                    hi: x.hi.min(y.hi),
                },
                Bin::Hypot => Encierro {
                    lo: dn(x.lo.abs().min(x.hi.abs()).hypot(y.lo.abs().min(y.hi.abs()))),
                    hi: up(x.lo.abs().max(x.hi.abs()).hypot(y.lo.abs().max(y.hi.abs()))),
                },
                Bin::Beta => return None,
                Bin::Atan2 => Encierro {
                    lo: dn(-std::f64::consts::PI),
                    hi: up(std::f64::consts::PI),
                },
                Bin::Pow => {
                    if let Expr::Const(c) = **w {
                        if c == 0.0 {
                            Encierro::pt(1.0)
                        } else if c.fract() == 0.0 && c.abs() <= 16.0 {
                            let mut p = Encierro::pt(1.0);
                            for _ in 0..c.abs() as u32 {
                                p = p.mul(x);
                            }
                            if c < 0.0 {
                                Encierro::pt(1.0).div(p)?
                            } else {
                                p
                            }
                        } else {
                            if x.hi < 0.0 || (x.lo < 0.0 && c < 0.0) {
                                return None;
                            }
                            let lo = if x.lo <= 0.0 {
                                0.0
                            } else {
                                ensancha(x.lo.powf(c), 4).lo
                            };
                            let hi = ensancha(x.hi.max(0.0).powf(c), 4).hi;
                            if c >= 0.0 {
                                Encierro { lo, hi }
                            } else {
                                Encierro {
                                    lo: ensancha(x.hi.powf(c), 4).lo,
                                    hi,
                                }
                            }
                        }
                    } else {
                        if x.lo <= 0.0 {
                            return None;
                        }
                        // u^v = exp(v ln u) con encierros.
                        let lnu = Encierro {
                            lo: ensancha(x.lo.ln(), 4).lo,
                            hi: ensancha(x.hi.ln(), 4).hi,
                        };
                        y.mul(lnu).mono(f64::exp)
                    }
                }
            };
            if r.lo.is_nan() || r.hi.is_nan() {
                None
            } else {
                Some(r)
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Predicado {
    Positivo,
    NoNegativo,
    NoCero,
    MayorQueMenosUno,
    MenorIgual700,
    AbsMenorIgualUno,
    AbsMenorUno,
    Finito,
}
impl Predicado {
    fn cumple(self, e: Encierro) -> bool {
        match self {
            Self::Positivo => e.lo > 0.0,
            Self::NoNegativo => e.lo >= 0.0,
            Self::NoCero => e.lo > 0.0 || e.hi < 0.0,
            Self::MayorQueMenosUno => e.lo > -1.0,
            Self::MenorIgual700 => e.hi <= 700.0,
            Self::AbsMenorIgualUno => e.lo >= -1.0 && e.hi <= 1.0,
            Self::AbsMenorUno => e.lo > -1.0 && e.hi < 1.0,
            Self::Finito => e.ok(),
        }
    }
    fn viola(self, e: Encierro) -> bool {
        match self {
            Self::Positivo => e.hi <= 0.0,
            Self::NoNegativo => e.hi < 0.0,
            Self::NoCero => e.lo == 0.0 && e.hi == 0.0,
            Self::MayorQueMenosUno => e.hi <= -1.0,
            Self::MenorIgual700 => e.lo > 700.0,
            Self::AbsMenorIgualUno => e.hi < -1.0 || e.lo > 1.0,
            Self::AbsMenorUno => e.hi <= -1.0 || e.lo >= 1.0,
            Self::Finito => !e.ok() && e.lo == e.hi,
        }
    }
    pub fn nombre(self) -> &'static str {
        match self {
            Self::Positivo => "u>0",
            Self::NoNegativo => "u>=0",
            Self::NoCero => "u!=0",
            Self::MayorQueMenosUno => "u>-1",
            Self::MenorIgual700 => "u<=700",
            Self::AbsMenorIgualUno => "|u|<=1",
            Self::AbsMenorUno => "|u|<1",
            Self::Finito => "finito",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Obligacion {
    pub origen: &'static str,
    pub predicado: Predicado,
    pub subexpr: Expr,
    pub estado: &'static str, // certificada | refutada | inconclusa
    pub subintervalos: usize,
    pub margen: f64, // distancia minima del encierro a la frontera
}

fn recolectar(e: &Expr, out: &mut Vec<(&'static str, Predicado, Expr)>) {
    match e {
        Expr::Un(op, u) => {
            let p = match op {
                Un::Log => Some(("ln", Predicado::Positivo)),
                Un::Log1p => Some(("log1p", Predicado::MayorQueMenosUno)),
                Un::Sqrt => Some(("sqrt", Predicado::NoNegativo)),
                Un::Inv => Some(("inv", Predicado::NoCero)),
                Un::Exp | Un::Expm1 => Some(("exp", Predicado::MenorIgual700)),
                Un::Asin | Un::Acos => Some(("asin/acos", Predicado::AbsMenorIgualUno)),
                Un::Atanh => Some(("atanh", Predicado::AbsMenorUno)),
                _ => None,
            };
            if let Some((o, pr)) = p {
                out.push((o, pr, (**u).clone()));
            }
            recolectar(u, out);
        }
        Expr::Bin(op, u, w) => {
            match op {
                Bin::Div => out.push(("div", Predicado::NoCero, (**w).clone())),
                Bin::Pow => {
                    if let Expr::Const(c) = **w {
                        if c == 0.0 || c < 0.0 {
                            out.push(("pow", Predicado::NoCero, (**u).clone()));
                        }
                        if c.fract() != 0.0 {
                            out.push((
                                "pow",
                                if c > 0.0 {
                                    Predicado::NoNegativo
                                } else {
                                    Predicado::Positivo
                                },
                                (**u).clone(),
                            ));
                        }
                    } else {
                        out.push(("pow", Predicado::Positivo, (**u).clone()));
                    }
                }
                _ => {}
            }
            recolectar(u, out);
            recolectar(w, out);
        }
        _ => {}
    }
}

fn margen(p: Predicado, e: Encierro) -> f64 {
    match p {
        Predicado::Positivo | Predicado::NoNegativo => e.lo,
        Predicado::NoCero => {
            if e.lo > 0.0 {
                e.lo
            } else {
                -e.hi
            }
        }
        Predicado::MayorQueMenosUno => e.lo + 1.0,
        Predicado::MenorIgual700 => 700.0 - e.hi,
        Predicado::AbsMenorIgualUno | Predicado::AbsMenorUno => (e.lo + 1.0).min(1.0 - e.hi),
        Predicado::Finito => f64::INFINITY,
    }
}

/// DESHABILITADO en 0.2.1: devuelve las obligaciones recolectadas
/// siempre como inconclusas (ver cabecera del modulo).
pub fn certificar_precondiciones(e: &Expr, a: f64, b: f64) -> Vec<Obligacion> {
    certificar_precondiciones_experimental(e, a, b)
        .into_iter()
        .map(|mut o| {
            o.estado = "inconclusa";
            o.margen = 0.0;
            o
        })
        .collect()
}
#[allow(dead_code)]
fn certificar_precondiciones_experimental(e: &Expr, a: f64, b: f64) -> Vec<Obligacion> {
    let mut lista = Vec::new();
    recolectar(e, &mut lista);
    lista.push(("resultado", Predicado::Finito, e.clone()));
    // Deduplicar obligaciones identicas (mismo predicado y subexpresion).
    let mut unicas: Vec<(&'static str, Predicado, Expr)> = Vec::new();
    for o in lista {
        if !unicas.iter().any(|x| x.1 == o.1 && x.2 == o.2) {
            unicas.push(o);
        }
    }
    unicas
        .into_iter()
        .map(|(origen, predicado, sub)| {
            let mut pila = vec![(a, b)];
            let (mut estado, mut n, mut mg) = ("certificada", 0usize, f64::INFINITY);
            while let Some((u, v)) = pila.pop() {
                n += 1;
                if n > 20_000 {
                    if estado == "certificada" {
                        estado = "inconclusa";
                    }
                    break;
                }
                match encierro(&sub, u, v) {
                    Some(enc) if predicado.cumple(enc) => {
                        mg = mg.min(margen(predicado, enc));
                    }
                    Some(enc) if predicado.viola(enc) => {
                        estado = "refutada";
                        break;
                    }
                    _ => {
                        // Hoja inconclusa: se marca pero se sigue buscando
                        // una refutacion en el resto (el orden LIFO hacia
                        // la frontera ocultaba el lado que viola).
                        if v - u <= (b - a) / 65_536.0 {
                            if estado == "certificada" {
                                estado = "inconclusa";
                            }
                            continue;
                        }
                        let m = u / 2.0 + v / 2.0;
                        pila.push((u, m));
                        pila.push((m, v));
                    }
                }
            }
            Obligacion {
                origen,
                predicado,
                subexpr: sub,
                estado,
                subintervalos: n,
                margen: mg,
            }
        })
        .collect()
}

pub fn todas_certificadas(obs: &[Obligacion]) -> bool {
    obs.iter().all(|o| o.estado == "certificada")
}
