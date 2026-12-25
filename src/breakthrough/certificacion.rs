//! AUDITORIA 0.2.1: los certificadores de este modulo estan
//! DESHABILITADOS como prueba. La forma normal contiene reescrituras
//! no exactas en f64/reales (log2=log/LN_2 con LN_2 aproximado,
//! cancelacion x*x^-1 sin obligacion x!=0, plegado de constantes con
//! redondeo, PSD con tolerancia, encierro hypot con minimo de extremos
//! que excluye el 0 interior) y la via epsilon usa derivada atan2 con
//! signo incorrecto, cotas sin redondeo hacia fuera y un supuesto libm
//! <=4 ulp que Rust/la plataforma no garantizan. Por tanto
//! `certificar_exacta`, `certificar_epsilon` y `certificar` siempre
//! devuelven `inconclusa`; el codigo anterior queda privado como
//! heuristica experimental y nunca acepta una candidata.
//!
//! APROX11: certificacion rigurosa de identidades descubiertas por
//! sintesis (APROX10: verificacion empirica en caja 33x33, NO prueba) y
//! selector automatico entre alternativas.
//!
//! Dos vias, ninguna usa muestras como garantia:
//! 1. EXACTA por forma normal: ambas caras se reducen con un sistema de
//!    reescritura SOUND (axiomas algebraicos/exp/log/potencia/trig
//!    definicionales listados en `normalizar`) a una forma canonica
//!    (suma de monomios sobre atomos, distribucion acotada, exponentes
//!    racionales combinados, exp(u)exp(v)=exp(u+v), log/exp inversas).
//!    Si las formas coinciden Y toda obligacion de dominio generada
//!    (base>0 para potencia no entera/combinacion, argumento log>0,
//!    denominador!=0, sqrt>=0) se certifica por encierro intervalar
//!    con subdivision sobre la caja, la identidad es exacta en la caja
//!    (salvo redondeo f64 de evaluacion, pocos ulp: se declara, no se
//!    afirma igualdad bit a bit). Si una obligacion no certifica:
//!    INCONCLUSA, nunca exacta.
//! 2. EPSILON intervalar (valor medio): cota rigurosa de
//!    sup|cara-barata| en la caja por subdivision adaptativa: en cada
//!    celda, |D(x)| <= |D(centro)|_encerrado + sum_i sup|dD/dxi|*semiancho_i
//!    con gradiente encerrado por AD intervalar (redondeo hacia fuera,
//!    elementales ensanchadas 4 ulp: supuesto libm declarado, como el
//!    nivel A). El certificado es la cota B alcanzada; acepta solo si
//!    B<=tol. Un punto con |D| encerrado > tol REFUTA. Presupuesto
//!    agotado => inconclusa con la mejor cota, no aceptada.
//! Selector: entre precálculo/reformulación/identidad/estabilidad/
//! aproximación elige minimo coste total uso*ns+setup sujeto a
//! certificado y cota_error<=tol; empate (<1%) prefiere menor error;
//! histeresis 3% frente al incumbente (frontera gamma APROX10
//! 1,99/2,01x no debe oscilar). Generico, solo Rust.
use super::real::{Bin, Expr, Un};
use std::cmp::Ordering;
use std::fmt::Write as _;

// ---------- intervalos ----------
#[derive(Clone, Copy, Debug)]
pub struct Iv {
    pub lo: f64,
    pub hi: f64,
}
fn dn(x: f64) -> f64 {
    x.next_down()
}
fn up(x: f64) -> f64 {
    x.next_up()
}
impl Iv {
    fn pt(x: f64) -> Self {
        Self { lo: x, hi: x }
    }
    fn nuevo(a: f64, b: f64) -> Self {
        Self {
            lo: a.min(b),
            hi: a.max(b),
        }
    }
    fn todo() -> Self {
        Self {
            lo: f64::NEG_INFINITY,
            hi: f64::INFINITY,
        }
    }
    fn ok(self) -> bool {
        self.lo.is_finite() && self.hi.is_finite()
    }
    fn sup_abs(self) -> f64 {
        self.lo.abs().max(self.hi.abs())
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
    fn ensancha(self, ulps: u32) -> Self {
        // 4 ulp en espaciado de binada
        let m = self.sup_abs();
        if !m.is_finite() {
            return self;
        }
        let e = if m == 0.0 {
            f64::from_bits(1)
        } else {
            let ex = ((m.to_bits() >> 52) & 0x7ff) as i32 - 1023;
            if ex < -1022 {
                f64::from_bits(1)
            } else {
                f64::from_bits(((ex - 52 + 1023) as u64) << 52)
            }
        };
        Self {
            lo: dn(self.lo - ulps as f64 * e),
            hi: up(self.hi + ulps as f64 * e),
        }
    }
    fn mono(self, f: fn(f64) -> f64) -> Self {
        Self {
            lo: f(self.lo),
            hi: f(self.hi),
        }
        .ensancha(4)
    }
    fn mono_dec(self, f: fn(f64) -> f64) -> Self {
        Self {
            lo: f(self.hi),
            hi: f(self.lo),
        }
        .ensancha(4)
    }
    fn lip1(self, f: fn(f64) -> f64) -> Self {
        let mid = self.lo / 2.0 + self.hi / 2.0;
        let hw = up((mid - self.lo).max(self.hi - mid));
        let c = Iv::pt(f(mid)).ensancha(4);
        Self {
            lo: dn(c.lo - hw),
            hi: up(c.hi + hw),
        }
    }
}
#[inline(always)]
fn iv_un(op: Un, v: Iv) -> Option<Iv> {
    use Un::*;
    Some(match op {
        Neg => v.neg(),
        Abs => {
            if v.lo >= 0.0 {
                v
            } else if v.hi <= 0.0 {
                v.neg()
            } else {
                Iv {
                    lo: 0.0,
                    hi: v.sup_abs(),
                }
            }
        }
        Inv => Iv::pt(1.0).div(v)?,
        Sqr => v.mul(v),
        Sqrt => {
            if v.hi < 0.0 {
                return None;
            }
            Iv {
                lo: dn(v.lo.max(0.0).sqrt()),
                hi: up(v.hi.sqrt()),
            }
        }
        Cbrt => v.mono(f64::cbrt),
        Exp => v.mono(f64::exp),
        Expm1 => v.mono(f64::exp_m1),
        Log => {
            if v.lo <= 0.0 {
                return None;
            }
            v.mono(f64::ln)
        }
        Log1p => {
            if v.lo <= -1.0 {
                return None;
            }
            v.mono(f64::ln_1p)
        }
        Sin => v.lip1(f64::sin),
        Cos => v.lip1(f64::cos),
        Tan => {
            let h = std::f64::consts::FRAC_PI_2;
            if v.lo <= -h || v.hi >= h {
                return None;
            }
            v.mono(f64::tan)
        }
        Asin => {
            if v.lo < -1.0 || v.hi > 1.0 {
                return None;
            }
            v.mono(f64::asin)
        }
        Acos => {
            if v.lo < -1.0 || v.hi > 1.0 {
                return None;
            }
            v.mono_dec(f64::acos)
        }
        Atan => v.mono(f64::atan),
        Tanh => v.mono(f64::tanh),
        Atanh => {
            if v.lo <= -1.0 || v.hi >= 1.0 {
                return None;
            }
            v.mono(f64::atanh)
        }
        Sinh => v.mono(f64::sinh),
        Cosh => {
            let m = if v.lo <= 0.0 && v.hi >= 0.0 {
                1.0
            } else {
                v.lo.cosh().min(v.hi.cosh())
            };
            Iv {
                lo: dn(m),
                hi: up(v.lo.cosh().max(v.hi.cosh())),
            }
        }
        Asinh => v.mono(f64::asinh),
        Acosh => {
            if v.lo < 1.0 {
                return None;
            }
            v.mono(f64::acosh)
        }
        Log2 => {
            if v.lo <= 0.0 {
                return None;
            }
            v.mono(f64::log2)
        }
        Log10 => {
            if v.lo <= 0.0 {
                return None;
            }
            v.mono(f64::log10)
        }
        Exp2 => v.mono(f64::exp2),
        Erf | Erfc | Lgamma | Digamma | Ncdf => return None,
    })
}
#[inline(always)]
fn iv_bin(op: Bin, x: Iv, y: Iv) -> Option<Iv> {
    use Bin::*;
    Some(match op {
        Add => x.add(y),
        Sub => x.sub(y),
        Mul => x.mul(y),
        Div => x.div(y)?,
        Max => Iv {
            lo: x.lo.max(y.lo),
            hi: x.hi.max(y.hi),
        },
        Min => Iv {
            lo: x.lo.min(y.lo),
            hi: x.hi.min(y.hi),
        },
        Hypot => Iv {
            lo: dn(x.lo.abs().min(x.hi.abs()).hypot(y.lo.abs().min(y.hi.abs()))),
            hi: up(x.sup_abs().hypot(y.sup_abs())),
        },
        Beta => return None,
        Atan2 => Iv {
            lo: dn(-std::f64::consts::PI),
            hi: up(std::f64::consts::PI),
        },
        Pow => {
            // x^y=exp(y ln x), x>0; entero via producto si y punto entero
            if y.lo == y.hi && y.lo.fract() == 0.0 && y.lo.abs() <= 16.0 {
                let mut p = Iv::pt(1.0);
                for _ in 0..y.lo.abs() as u32 {
                    p = p.mul(x)
                }
                if y.lo < 0.0 {
                    Iv::pt(1.0).div(p)?
                } else {
                    p
                }
            } else if y.lo == y.hi && x.lo >= 0.0 {
                // exponente constante, base>=0: monotona segun signo
                if y.lo >= 0.0 {
                    Iv {
                        lo: x.lo.powf(y.lo),
                        hi: x.hi.powf(y.lo),
                    }
                    .ensancha(4)
                } else if x.lo > 0.0 {
                    Iv {
                        lo: x.hi.powf(y.lo),
                        hi: x.lo.powf(y.lo),
                    }
                    .ensancha(4)
                } else {
                    return None;
                }
            } else {
                if x.lo <= 0.0 {
                    return None;
                }
                y.mul(x.mono(f64::ln)).mono(f64::exp)
            }
        }
    })
}
/// Encierro de rango de e con a en caja.0, b en caja.1.
#[inline(always)]
pub fn encierro2(e: &Expr, caja: ((f64, f64), (f64, f64))) -> Option<Iv> {
    match e {
        Expr::Var(0) => Some(Iv::nuevo(caja.0 .0, caja.0 .1)),
        Expr::Var(1) => Some(Iv::nuevo(caja.1 .0, caja.1 .1)),
        Expr::Var(_) => None,
        Expr::Const(c) => Some(Iv::pt(*c)),
        Expr::Un(op, u) => iv_un(*op, encierro2(u, caja)?),
        Expr::Bin(op, u, w) => iv_bin(*op, encierro2(u, caja)?, encierro2(w, caja)?),
    }
}

// ---------- AD intervalar (valor + gradiente) ----------
#[derive(Clone, Copy)]
struct Jet {
    v: Iv,
    g: [Iv; 2],
}
impl Jet {
    fn pt(x: f64) -> Self {
        Self {
            v: Iv::pt(x),
            g: [Iv::pt(0.0); 2],
        }
    }
    fn add(self, o: Self) -> Self {
        Self {
            v: self.v.add(o.v),
            g: [self.g[0].add(o.g[0]), self.g[1].add(o.g[1])],
        }
    }
    fn sub(self, o: Self) -> Self {
        Self {
            v: self.v.sub(o.v),
            g: [self.g[0].sub(o.g[0]), self.g[1].sub(o.g[1])],
        }
    }
    fn mul(self, o: Self) -> Self {
        Self {
            v: self.v.mul(o.v),
            g: [
                self.g[0].mul(o.v).add(o.g[0].mul(self.v)),
                self.g[1].mul(o.v).add(o.g[1].mul(self.v)),
            ],
        }
    }
}
#[inline(always)]
fn jet_un(op: Un, u: Jet) -> Option<Jet> {
    use Un::*;
    let (v, d): (Iv, Iv) = match op {
        // d = derivada respecto al argumento, encerrada
        Neg => (u.v.neg(), Iv::pt(-1.0)),
        Abs => (
            iv_un(op, u.v)?,
            if u.v.lo > 0.0 {
                Iv::pt(1.0)
            } else if u.v.hi < 0.0 {
                Iv::pt(-1.0)
            } else {
                Iv::nuevo(-1.0, 1.0)
            },
        ),
        Inv => (Iv::pt(1.0).div(u.v)?, Iv::pt(-1.0).div(u.v.mul(u.v))?),
        Sqr => (u.v.mul(u.v), Iv::pt(2.0).mul(u.v)),
        Sqrt => {
            let s = iv_un(op, u.v)?;
            if s.lo <= 0.0 {
                return None;
            }
            (s, Iv::pt(0.5).div(s)?)
        }
        Cbrt => {
            let c = iv_un(op, u.v)?;
            (c, Iv::pt(1.0 / 3.0).div(c.mul(c))?)
        }
        Exp => {
            let e = u.v.mono(f64::exp);
            (e, e)
        }
        Expm1 => {
            let e = u.v.mono(f64::exp);
            (u.v.mono(f64::exp_m1), e)
        }
        Log => (iv_un(op, u.v)?, Iv::pt(1.0).div(u.v)?),
        Log1p => (iv_un(op, u.v)?, Iv::pt(1.0).div(Iv::pt(1.0).add(u.v))?),
        Sin => (u.v.lip1(f64::sin), u.v.lip1(f64::cos)),
        Cos => (u.v.lip1(f64::cos), u.v.lip1(f64::sin).neg()),
        Tan => {
            let t = iv_un(op, u.v)?;
            (t, Iv::pt(1.0).add(t.mul(t)))
        }
        Asin => (
            iv_un(op, u.v)?,
            Iv::pt(1.0).div(iv_un(Sqrt, Iv::pt(1.0).sub(u.v.mul(u.v)))?)?,
        ),
        Acos => (
            iv_un(op, u.v)?,
            Iv::pt(-1.0).div(iv_un(Sqrt, Iv::pt(1.0).sub(u.v.mul(u.v)))?)?,
        ),
        Atan => (
            u.v.mono(f64::atan),
            Iv::pt(1.0).div(Iv::pt(1.0).add(u.v.mul(u.v)))?,
        ),
        Tanh => {
            let t = u.v.mono(f64::tanh);
            (t, Iv::pt(1.0).sub(t.mul(t)))
        }
        Atanh => (
            iv_un(op, u.v)?,
            Iv::pt(1.0).div(Iv::pt(1.0).sub(u.v.mul(u.v)))?,
        ),
        Sinh => (u.v.mono(f64::sinh), iv_un(Cosh, u.v)?),
        Cosh => (iv_un(op, u.v)?, u.v.mono(f64::sinh)),
        Asinh => (
            u.v.mono(f64::asinh),
            Iv::pt(1.0).div(iv_un(Sqrt, Iv::pt(1.0).add(u.v.mul(u.v)))?)?,
        ),
        Acosh => (
            iv_un(op, u.v)?,
            Iv::pt(1.0).div(iv_un(Sqrt, u.v.mul(u.v).sub(Iv::pt(1.0)))?)?,
        ),
        Log2 => (
            iv_un(op, u.v)?,
            Iv::pt(1.0 / std::f64::consts::LN_2).div(u.v)?,
        ),
        Log10 => (
            iv_un(op, u.v)?,
            Iv::pt(1.0 / std::f64::consts::LN_10).div(u.v)?,
        ),
        Exp2 => {
            let e = u.v.mono(f64::exp2);
            (e, e.mul(Iv::pt(std::f64::consts::LN_2)))
        }
        Erf | Erfc | Lgamma | Digamma | Ncdf => return None,
    };
    Some(Jet {
        v,
        g: [u.g[0].mul(d), u.g[1].mul(d)],
    })
}
#[inline(always)]
fn jet(e: &Expr, caja: ((f64, f64), (f64, f64))) -> Option<Jet> {
    match e {
        Expr::Var(0) => Some(Jet {
            v: Iv::nuevo(caja.0 .0, caja.0 .1),
            g: [Iv::pt(1.0), Iv::pt(0.0)],
        }),
        Expr::Var(1) => Some(Jet {
            v: Iv::nuevo(caja.1 .0, caja.1 .1),
            g: [Iv::pt(0.0), Iv::pt(1.0)],
        }),
        Expr::Var(_) => None,
        Expr::Const(c) => Some(Jet::pt(*c)),
        Expr::Un(op, u) => jet_un(*op, jet(u, caja)?),
        Expr::Bin(op, u, w) => {
            let (x, y) = (jet(u, caja)?, jet(w, caja)?);
            use Bin::*;
            Some(match op {
                Add => x.add(y),
                Sub => x.sub(y),
                Mul => x.mul(y),
                Div => {
                    let inv = jet_un(Un::Inv, y)?;
                    x.mul(inv)
                }
                Pow => {
                    // exp(y ln x) via jet compuesto (x>0) o entero
                    if let Expr::Const(c) = **w {
                        if c.fract() == 0.0 && c.abs() <= 16.0 {
                            let mut p = Jet::pt(1.0);
                            for _ in 0..c.abs() as u32 {
                                p = p.mul(x)
                            }
                            if c < 0.0 {
                                jet_un(Un::Inv, p)?
                            } else {
                                p
                            }
                        } else {
                            jet_un(Un::Exp, jet_un(Un::Log, x)?.mul(Jet::pt(c)))?
                        }
                    } else {
                        jet_un(Un::Exp, y.mul(jet_un(Un::Log, x)?))?
                    }
                }
                Hypot => {
                    let h = iv_bin(Hypot, x.v, y.v)?;
                    if h.lo <= 0.0 {
                        return None;
                    }
                    Jet {
                        v: h,
                        g: [
                            x.g[0].mul(x.v).add(y.g[0].mul(y.v)).div(h)?,
                            x.g[1].mul(x.v).add(y.g[1].mul(y.v)).div(h)?,
                        ],
                    }
                }
                Atan2 => {
                    let den = x.v.mul(x.v).add(y.v.mul(y.v));
                    if den.lo <= 0.0 {
                        return None;
                    }
                    Jet {
                        v: iv_bin(Atan2, x.v, y.v)?,
                        g: [
                            y.v.mul(x.g[0]).sub(x.v.mul(y.g[0])).div(den)?,
                            y.v.mul(x.g[1]).sub(x.v.mul(y.g[1])).div(den)?,
                        ],
                    }
                }
                Max | Min | Beta => return None,
            })
        }
    }
}

#[derive(Clone, Debug)]
pub struct Certificado {
    pub estado: &'static str, // exacta | epsilon | refutada | inconclusa
    pub cota: f64,            // sup|cara-barata| encerrado (0 si exacta matematica)
    pub celdas: usize,
    pub obligaciones: usize,
    pub obligaciones_certificadas: usize,
    pub detalle: String,
}

/// DESHABILITADO en 0.2.1: no es una prueba (ver cabecera del modulo).
/// Siempre inconclusa; nunca acepta ni refuta.
pub fn certificar_epsilon(
    _cara: &Expr,
    _barata: &Expr,
    _caja: ((f64, f64), (f64, f64)),
    _tol: f64,
    _presupuesto_celdas: usize,
) -> Certificado {
    Certificado {
        estado: "inconclusa",
        cota: f64::INFINITY,
        celdas: 0,
        obligaciones: 0,
        obligaciones_certificadas: 0,
        detalle: "certificador_epsilon_deshabilitado_0_2_1_no_garantizado".into(),
    }
}

/// Heuristica experimental anterior. NO usar como certificado.
#[allow(dead_code)]
fn certificar_epsilon_experimental(
    cara: &Expr,
    barata: &Expr,
    caja: ((f64, f64), (f64, f64)),
    tol: f64,
    presupuesto_celdas: usize,
) -> Certificado {
    let dif = Expr::Bin(Bin::Sub, Box::new(cara.clone()), Box::new(barata.clone()));
    // cinta solo si dif grande: en expresiones pequenas la recursion
    // directa gano en medicion local (exacta_oblig/epsilon, ventana 1)
    let cinta = if dif.size() > 16 {
        Some(aplanar(&dif))
    } else {
        None
    };
    let mut buf_iv: Vec<Option<Iv>> = Vec::new();
    let mut buf_jet: Vec<Option<Jet>> = Vec::new();
    // refutacion puntual encerrada en rejilla gruesa de centros
    for i in 0..=8 {
        for j in 0..=8 {
            let a = caja.0 .0 + (caja.0 .1 - caja.0 .0) * i as f64 / 8.0;
            let b = caja.1 .0 + (caja.1 .1 - caja.1 .0) * j as f64 / 8.0;
            if let Some(v) = match &cinta {
                Some(ct) => ct.encierro(((a, a), (b, b)), &mut buf_iv),
                None => encierro2(&dif, ((a, a), (b, b))),
            } {
                if v.lo > tol || v.hi < -tol {
                    return Certificado {
                        estado: "refutada",
                        cota: v.lo.abs().min(v.hi.abs()),
                        celdas: 0,
                        obligaciones: 0,
                        obligaciones_certificadas: 0,
                        detalle: format!("punto ({a:.4},{b:.4}) |D| encerrado > tol"),
                    };
                }
            }
        }
    }
    let mut pila = vec![caja];
    let mut celdas = 0usize;
    let mut cota = 0.0f64;
    while let Some(c) = pila.pop() {
        celdas += 1;
        let centro = ((c.0 .0 + c.0 .1) / 2.0, (c.1 .0 + c.1 .1) / 2.0);
        let dc = match match &cinta {
            Some(ct) => ct.encierro(((centro.0, centro.0), (centro.1, centro.1)), &mut buf_iv),
            None => encierro2(&dif, ((centro.0, centro.0), (centro.1, centro.1))),
        } {
            Some(v) => v,
            None => {
                return Certificado {
                    estado: "inconclusa",
                    cota: f64::INFINITY,
                    celdas,
                    obligaciones: 0,
                    obligaciones_certificadas: 0,
                    detalle: "diferencia no encajable en centro".into(),
                }
            }
        };
        let j = match match &cinta {
            Some(ct) => jet_cinta(ct, c, &mut buf_jet),
            None => jet(&dif, c),
        } {
            Some(j) => j,
            None => {
                return Certificado {
                    estado: "inconclusa",
                    cota: f64::INFINITY,
                    celdas,
                    obligaciones: 0,
                    obligaciones_certificadas: 0,
                    detalle: "gradiente no encajable".into(),
                }
            }
        };
        let b = dc.sup_abs()
            + j.g[0].sup_abs() * (c.0 .1 - c.0 .0) / 2.0
            + j.g[1].sup_abs() * (c.1 .1 - c.1 .0) / 2.0;
        if b <= tol {
            cota = cota.max(b);
            continue;
        }
        if celdas + pila.len() >= presupuesto_celdas {
            // cota honesta: max entre celdas cerradas y esta sin cerrar (y resto sin procesar no acotado por b)
            return Certificado {
                estado: "inconclusa",
                cota: b.max(cota),
                celdas,
                obligaciones: 0,
                obligaciones_certificadas: 0,
                detalle: format!("presupuesto agotado; cota celda abierta {b:.3e}"),
            };
        }
        // partir dimension de mayor contribucion
        let ca = j.g[0].sup_abs() * (c.0 .1 - c.0 .0);
        let cb = j.g[1].sup_abs() * (c.1 .1 - c.1 .0);
        if ca >= cb {
            let m = (c.0 .0 + c.0 .1) / 2.0;
            pila.push(((c.0 .0, m), c.1));
            pila.push(((m, c.0 .1), c.1));
        } else {
            let m = (c.1 .0 + c.1 .1) / 2.0;
            pila.push((c.0, (c.1 .0, m)));
            pila.push((c.0, (m, c.1 .1)));
        }
    }
    Certificado {
        estado: "epsilon",
        cota,
        celdas,
        obligaciones: 0,
        obligaciones_certificadas: 0,
        detalle: "valor medio intervalar".into(),
    }
}

// ---------- forma normal exacta ----------
#[derive(Default)]
struct Obligaciones {
    lista: Vec<(Expr, &'static str)>,
} // expr, predicado >0|>=0|!=0
impl Obligaciones {
    fn pide(&mut self, e: &Expr, p: &'static str) {
        if !self.lista.iter().any(|(x, q)| x == e && *q == p) {
            self.lista.push((e.clone(), p))
        }
    }
}

/// Igualdad de la antigua clave `format!("{e:?}")`: estructural,
/// Const por bits salvo NaN unificado (-0 != 0; todo NaN imprime
/// "NaN"). Sin asignar Strings por subarbol .
fn eq_clave(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Var(i), Expr::Var(j)) => i == j,
        (Expr::Const(c), Expr::Const(d)) => {
            (c.is_nan() && d.is_nan()) || c.to_bits() == d.to_bits()
        }
        (Expr::Un(o, x), Expr::Un(p, y)) => o == p && eq_clave(x, y),
        (Expr::Bin(o, x1, y1), Expr::Bin(p, x2, y2)) => {
            o == p && eq_clave(x1, x2) && eq_clave(y1, y2)
        }
        _ => false,
    }
}
/// Orden lexicografico exacto de `format!("{e:?}")` sin formatear
/// el arbol: variante por primera letra (Bin<Const<Un<Var), nombre
/// de operador, hijos recursivos. Solo Const/Var (hojas) se
/// formatean, en buffer de pila, porque su orden Debug es textual
/// (p. ej. Const(10.0)<Const(2.0), Var(12)<Var(2) no: ')'<'2').
/// La codificacion Debug es libre de prefijos entre arboles
/// distintos salvo NaN, asi que el orden recursivo = orden String.
fn cmp_clave(a: &Expr, b: &Expr) -> Ordering {
    fn rango(e: &Expr) -> u8 {
        match e {
            Expr::Bin(..) => 0,
            Expr::Const(_) => 1,
            Expr::Un(..) => 2,
            Expr::Var(_) => 3,
        }
    }
    fn nombre_un(op: Un) -> &'static str {
        use Un::*;
        match op {
            Neg => "Neg",
            Abs => "Abs",
            Inv => "Inv",
            Sqr => "Sqr",
            Sqrt => "Sqrt",
            Cbrt => "Cbrt",
            Exp => "Exp",
            Expm1 => "Expm1",
            Log => "Log",
            Log1p => "Log1p",
            Sin => "Sin",
            Cos => "Cos",
            Tan => "Tan",
            Asin => "Asin",
            Acos => "Acos",
            Atan => "Atan",
            Tanh => "Tanh",
            Atanh => "Atanh",
            Erf => "Erf",
            Erfc => "Erfc",
            Lgamma => "Lgamma",
            Digamma => "Digamma",
            Ncdf => "Ncdf",
            Sinh => "Sinh",
            Cosh => "Cosh",
            Asinh => "Asinh",
            Acosh => "Acosh",
            Log2 => "Log2",
            Log10 => "Log10",
            Exp2 => "Exp2",
        }
    }
    fn nombre_bin(op: Bin) -> &'static str {
        use Bin::*;
        match op {
            Add => "Add",
            Sub => "Sub",
            Mul => "Mul",
            Div => "Div",
            Max => "Max",
            Min => "Min",
            Beta => "Beta",
            Pow => "Pow",
            Hypot => "Hypot",
            Atan2 => "Atan2",
        }
    }
    // Hoja Debug en pila: "Const(<f64:?>)" / "Var(<u8>)", <= 40 bytes.
    fn hoja(e: &Expr, buf: &mut [u8; 48]) -> usize {
        struct W<'a> {
            buf: &'a mut [u8; 48],
            n: usize,
        }
        impl std::fmt::Write for W<'_> {
            fn write_str(&mut self, s: &str) -> std::fmt::Result {
                self.buf[self.n..self.n + s.len()].copy_from_slice(s.as_bytes());
                self.n += s.len();
                Ok(())
            }
        }
        let mut w = W { buf, n: 0 };
        match e {
            Expr::Const(c) => {
                let _ = write!(w, "Const({c:?})");
            }
            Expr::Var(i) => {
                let _ = write!(w, "Var({i})");
            }
            _ => unreachable!(),
        }
        w.n
    }
    let (ra, rb) = (rango(a), rango(b));
    if ra != rb {
        return ra.cmp(&rb);
    }
    match (a, b) {
        (Expr::Const(_), Expr::Const(_)) | (Expr::Var(_), Expr::Var(_)) => {
            let (mut ba, mut bb) = ([0u8; 48], [0u8; 48]);
            let (na, nb) = (hoja(a, &mut ba), hoja(b, &mut bb));
            ba[..na].cmp(&bb[..nb])
        }
        (Expr::Un(o, x), Expr::Un(p, y)) => nombre_un(*o)
            .cmp(nombre_un(*p))
            .then_with(|| cmp_clave(x, y)),
        (Expr::Bin(o, x1, y1), Expr::Bin(p, x2, y2)) => nombre_bin(*o)
            .cmp(nombre_bin(*p))
            .then_with(|| cmp_clave(x1, x2))
            .then_with(|| cmp_clave(y1, y2)),
        _ => Ordering::Equal,
    }
}
fn es_const(e: &Expr) -> Option<f64> {
    if let Expr::Const(c) = e {
        Some(*c)
    } else {
        None
    }
}
fn un(op: Un, a: Expr) -> Expr {
    Expr::Un(op, Box::new(a))
}
fn bin(op: Bin, a: Expr, b: Expr) -> Expr {
    Expr::Bin(op, Box::new(a), Box::new(b))
}

/// Suma canonica: aplana, combina terminos semejantes (coef*base).
/// Antes BTreeMap<String,_> con clave Debug de cada base y sort
/// por clave String formateada; ahora busqueda lineal estructural
/// (pocos terminos) + orden cmp_clave identico al de la String.
/// Salida Expr identica bit a bit (verificado A/B).
fn mk_add(terminos: Vec<Expr>) -> Expr {
    let mut mapa: Vec<(f64, Expr)> = Vec::new();
    let mut k = 0.0;
    fn aplana(e: Expr, out: &mut Vec<Expr>) {
        match e {
            Expr::Bin(Bin::Add, a, b) => {
                aplana(*a, out);
                aplana(*b, out)
            }
            _ => out.push(e),
        }
    }
    let mut planos = Vec::with_capacity(terminos.len());
    for t in terminos {
        aplana(t, &mut planos)
    }
    for t in planos {
        if let Some(c) = es_const(&t) {
            k += c;
            continue;
        }
        // Coeficiente canonico: extrae TODOS los factores constantes
        // del producto, no solo el izquierdo. Sin esto, el mismo
        // termino llegaba como 2*((-1*v0)*v2) (via sqr+add) y como
        // (-2*v0)*v2 (via hypot) y las clases no coincidian: la
        // candidata sqrt(sqr(dx)+sqr(dy)) no era clase objetivo y la
        // cuota de nivel la descartaba (regresion hypot_dx_dy).
        fn extrae_coef(e: &Expr) -> (f64, Expr) {
            match e {
                Expr::Const(c) => (*c, Expr::Const(1.0)),
                Expr::Bin(Bin::Mul, a, b) => {
                    let (ca, ba) = extrae_coef(a);
                    let (cb, bb) = extrae_coef(b);
                    let base = match (es_const(&ba), es_const(&bb)) {
                        (Some(1.0), _) => bb,
                        (_, Some(1.0)) => ba,
                        _ => bin(Bin::Mul, ba, bb),
                    };
                    (ca * cb, base)
                }
                _ => (1.0, e.clone()),
            }
        }
        let (coef, base) = extrae_coef(&t);
        match mapa.iter_mut().find(|(_, b)| eq_clave(b, &base)) {
            Some(ent) => ent.0 += coef,
            None => mapa.push((coef, base)),
        }
    }
    let mut out: Vec<Expr> = Vec::with_capacity(mapa.len() + 1);
    for (coef, base) in mapa {
        if coef == 0.0 {
            continue;
        }
        out.push(if coef == 1.0 {
            base
        } else {
            bin(Bin::Mul, Expr::Const(coef), base)
        })
    }
    if k != 0.0 || out.is_empty() {
        out.push(Expr::Const(k))
    }
    out.sort_by(cmp_clave);
    let mut it = out.into_iter();
    let primero = it.next().unwrap();
    it.fold(primero, |a, b| bin(Bin::Add, a, b))
}
/// Producto canonico: coef * prod base^exp_racional, exp combinados,
/// distribucion sobre suma acotada (<=8 terminos resultantes).
fn mk_mul(factores: Vec<Expr>, ob: &mut Obligaciones) -> Expr {
    // distribucion si algun factor es suma y el resto es monomio simple
    fn terminos(e: &Expr) -> Vec<Expr> {
        match e {
            Expr::Bin(Bin::Add, a, b) => {
                let mut v = terminos(a);
                v.extend(terminos(b));
                v
            }
            _ => vec![e.clone()],
        }
    }
    if factores
        .iter()
        .any(|f| matches!(f, Expr::Bin(Bin::Add, _, _)))
    {
        let mut acc = vec![Expr::Const(1.0)];
        for f in &factores {
            let ts = terminos(f);
            let mut nuevo = Vec::new();
            for a in &acc {
                for t in &ts {
                    nuevo.push(mk_mul(vec![a.clone(), t.clone()], ob));
                    if nuevo.len() > 24 {
                        break;
                    }
                }
            }
            acc = nuevo;
            if acc.len() > 24 {
                break;
            }
        }
        if acc.len() <= 24 {
            return mk_add(acc);
        }
    }
    let mut coef = 1.0f64;
    let mut pot: Vec<(Expr, f64)> = Vec::new(); // base -> exponente (lineal, sin Strings)
    let mut exps: Vec<Expr> = Vec::new(); // argumentos de exp()
    fn aplana(e: Expr, out: &mut Vec<Expr>) {
        match e {
            Expr::Bin(Bin::Mul, a, b) => {
                aplana(*a, out);
                aplana(*b, out)
            }
            _ => out.push(e),
        }
    }
    let mut planos = Vec::new();
    for f in factores {
        aplana(f, &mut planos)
    }
    for f in planos {
        match f {
            Expr::Const(c) => coef *= c,
            Expr::Un(Un::Exp, u) => exps.push(*u),
            Expr::Bin(Bin::Pow, base, e) if es_const(&e).is_some() && es_const(&base).is_some() => {
                coef *= es_const(&base).unwrap().powf(es_const(&e).unwrap());
            }
            Expr::Bin(Bin::Pow, base, e) if es_const(&e).is_some() => {
                let c = es_const(&e).unwrap();
                if c < 0.0 {
                    // x^-1 en x=0 es inf/NaN al multiplicar: exige !=0
                    // (fraccionario negativo exige >0).
                    ob.pide(&base, if c.fract() != 0.0 { ">0" } else { "!=0" })
                } else if c.fract() != 0.0 {
                    ob.pide(&base, ">=0")
                }
                match pot.iter_mut().find(|(b, _)| eq_clave(b, &base)) {
                    Some(ent) => ent.1 += c,
                    None => pot.push((*base, c)),
                }
            }
            Expr::Un(Un::Sqrt, u) => {
                ob.pide(&u, ">=0");
                match pot.iter_mut().find(|(b, _)| eq_clave(b, &u)) {
                    Some(ent) => ent.1 += 0.5,
                    None => pot.push((*u, 0.5)),
                }
            }
            Expr::Un(Un::Inv, u) => {
                ob.pide(&u, "!=0");
                match pot.iter_mut().find(|(b, _)| eq_clave(b, &u)) {
                    Some(ent) => ent.1 -= 1.0,
                    None => pot.push((*u, -1.0)),
                }
            }
            otra => match pot.iter_mut().find(|(b, _)| eq_clave(b, &otra)) {
                Some(ent) => ent.1 += 1.0,
                None => pot.push((otra, 1.0)),
            },
        }
    }
    if coef == 0.0 {
        return Expr::Const(0.0);
    }
    let mut out: Vec<Expr> = Vec::new();
    if coef != 1.0 {
        out.push(Expr::Const(coef))
    }
    for (base, e) in pot {
        if e == 0.0 {
            continue;
        }
        out.push(if e == 1.0 {
            base
        } else {
            bin(Bin::Pow, base, Expr::Const(e))
        })
    }
    if !exps.is_empty() {
        let suma = mk_add(exps);
        if es_const(&suma) != Some(0.0) {
            out.push(un(Un::Exp, suma))
        }
    }
    if out.is_empty() {
        return Expr::Const(1.0);
    }
    out.sort_by(cmp_clave);
    let mut it = out.into_iter();
    let primero = it.next().unwrap();
    it.fold(primero, |a, b| bin(Bin::Mul, a, b))
}

fn contiene_log(e: &Expr) -> bool {
    match e {
        Expr::Un(Un::Log, _) => true,
        Expr::Un(_, a) => contiene_log(a),
        Expr::Bin(_, a, b) => contiene_log(a) || contiene_log(b),
        _ => false,
    }
}
/// Forma normal heuristica (auditoria/depuracion). NO es una prueba:
/// contiene reescrituras no exactas; ver cabecera del modulo.
pub fn forma_normal(e: &Expr) -> Expr {
    let mut ob = Obligaciones::default();
    normalizar(e, &mut ob)
}
/// forma_normal(Un(op,a)) reutilizando v=forma_normal(a) ya
/// calculada (niveles de la dirigida: el hijo ya se normalizo al
/// generarse; renormalizar su cono por candidata era el cuello).
/// Identica a forma_normal(&Un(op,a)): mismo codigo, obligaciones
/// descartadas como en forma_normal.
pub fn forma_normal_un(op: Un, v: Expr) -> Expr {
    let mut ob = Obligaciones::default();
    normalizar_un(op, v, &mut ob)
}
/// Idem para Bin(op,a,b) con x=forma_normal(a), y=forma_normal(b).
pub fn forma_normal_bin(op: Bin, x: Expr, y: Expr) -> Expr {
    let mut ob = Obligaciones::default();
    normalizar_bin(op, x, y, &mut ob)
}
fn normalizar(e: &Expr, ob: &mut Obligaciones) -> Expr {
    match e {
        Expr::Var(_) | Expr::Const(_) => e.clone(),
        Expr::Un(op, u) => {
            let v = normalizar(u, ob);
            normalizar_un(*op, v, ob)
        }
        Expr::Bin(op, u, w) => {
            let (x, y) = (normalizar(u, ob), normalizar(w, ob));
            normalizar_bin(*op, x, y, ob)
        }
    }
}
fn normalizar_un(op: Un, v: Expr, ob: &mut Obligaciones) -> Expr {
    use Un::*;
    match op {
        Neg => mk_mul(vec![Expr::Const(-1.0), v], ob),
        Sqr => mk_mul(vec![v.clone(), v], ob),
        Inv => {
            if let Some(c) = es_const(&v) {
                Expr::Const(1.0 / c)
            } else {
                mk_mul(vec![bin(Bin::Pow, v, Expr::Const(-1.0))], ob)
            }
        }
        Sqrt => normalizar(&bin(Bin::Pow, v, Expr::Const(0.5)), ob),
        Exp => {
            // exp(log u)=u (u>0); exp(k*log u)=u^k (u>0)
            match &v {
                Expr::Un(Log, w) => {
                    ob.pide(w, ">0");
                    (**w).clone()
                }
                Expr::Bin(Bin::Mul, a, b) if es_const(a).is_some() => {
                    if let Expr::Un(Log, w) = &**b {
                        ob.pide(w, ">0");
                        mk_mul(
                            vec![bin(
                                Bin::Pow,
                                (**w).clone(),
                                Expr::Const(es_const(a).unwrap()),
                            )],
                            ob,
                        )
                    } else {
                        un(Exp, v)
                    }
                }
                _ => un(Exp, v),
            }
        }
        Log => {
            match &v {
                Expr::Un(Exp, w) => (**w).clone(), // log(exp u)=u
                Expr::Bin(Bin::Pow, base, exp_) if es_const(exp_).is_none() => {
                    // log(x^y)=y*log(x), x>0
                    ob.pide(base, ">0");
                    mk_mul(
                        vec![(**exp_).clone(), normalizar(&un(Log, (**base).clone()), ob)],
                        ob,
                    )
                }
                Expr::Bin(Bin::Pow, base, c) if es_const(c).is_some() => {
                    ob.pide(base, ">0");
                    mk_mul(
                        vec![
                            Expr::Const(es_const(c).unwrap()),
                            normalizar(&un(Log, (**base).clone()), ob),
                        ],
                        ob,
                    )
                }
                Expr::Bin(Bin::Mul, a, b) => {
                    ob.pide(a, ">0");
                    ob.pide(b, ">0");
                    mk_add(vec![
                        normalizar(&un(Log, (**a).clone()), ob),
                        normalizar(&un(Log, (**b).clone()), ob),
                    ])
                }
                _ => {
                    ob.pide(&v, ">0");
                    un(Log, v)
                }
            }
        }
        Tan => {
            // definicion tan=sin/cos, cos!=0
            ob.pide(&un(Cos, v.clone()), "!=0");
            mk_mul(
                vec![
                    un(Sin, v.clone()),
                    bin(Bin::Pow, un(Cos, v), Expr::Const(-1.0)),
                ],
                ob,
            )
        }
        Tanh if contiene_log(&v) => {
            // definicion (exp(2u)-1)/(exp(2u)+1)
            let e2 = normalizar(&un(Exp, mk_mul(vec![Expr::Const(2.0), v], ob)), ob);
            let num = mk_add(vec![e2.clone(), Expr::Const(-1.0)]);
            let den = mk_add(vec![e2, Expr::Const(1.0)]);
            ob.pide(&den, "!=0");
            mk_mul(vec![num, bin(Bin::Pow, den, Expr::Const(-1.0))], ob)
        }
        Abs => {
            if let Some(c) = es_const(&v) {
                Expr::Const(c.abs())
            } else {
                un(Abs, v)
            }
        }
        // frentes8: atomos nativos se normalizan por su definicion
        // exacta (mismo arbol que la expansion del extractor 0.1.2):
        // la forma normal comun certifica sinh(x)=(exp x-exp -x)/2,
        // log2(x)=log(x)/ln2, etc. sin reglas por funcion en la
        // sintesis: la candidata la genera el motor y el certificado
        // exacto decide.
        Sinh => normalizar(
            &bin(
                Bin::Div,
                bin(Bin::Sub, un(Exp, v.clone()), un(Exp, un(Neg, v))),
                Expr::Const(2.0),
            ),
            ob,
        ),
        Cosh => normalizar(
            &bin(
                Bin::Div,
                bin(Bin::Add, un(Exp, v.clone()), un(Exp, un(Neg, v))),
                Expr::Const(2.0),
            ),
            ob,
        ),
        Asinh => normalizar(
            &un(
                Log,
                bin(
                    Bin::Add,
                    v.clone(),
                    un(
                        Sqrt,
                        bin(Bin::Add, bin(Bin::Mul, v.clone(), v), Expr::Const(1.0)),
                    ),
                ),
            ),
            ob,
        ),
        Acosh => {
            ob.pide(&mk_add(vec![v.clone(), Expr::Const(-1.0)]), ">=0");
            normalizar(
                &un(
                    Log,
                    bin(
                        Bin::Add,
                        v.clone(),
                        un(
                            Sqrt,
                            bin(Bin::Sub, bin(Bin::Mul, v.clone(), v), Expr::Const(1.0)),
                        ),
                    ),
                ),
                ob,
            )
        }
        Log2 => normalizar(
            &bin(Bin::Div, un(Log, v), Expr::Const(std::f64::consts::LN_2)),
            ob,
        ),
        Log10 => normalizar(
            &bin(Bin::Div, un(Log, v), Expr::Const(std::f64::consts::LN_10)),
            ob,
        ),
        Exp2 => normalizar(
            &un(Exp, bin(Bin::Mul, v, Expr::Const(std::f64::consts::LN_2))),
            ob,
        ),
        _ => un(op, v),
    }
}
fn normalizar_bin(op: Bin, x: Expr, y: Expr, ob: &mut Obligaciones) -> Expr {
    use Bin::*;
    match op {
        Add => mk_add(vec![x, y]),
        Sub => mk_add(vec![x, mk_mul(vec![Expr::Const(-1.0), y], ob)]),
        Mul => mk_mul(vec![x, y], ob),
        Div => {
            ob.pide(&y, "!=0");
            mk_mul(vec![x, bin(Bin::Pow, y, Expr::Const(-1.0))], ob)
        }
        Pow => {
            match (&x, es_const(&y)) {
                (_, Some(0.0)) => {
                    ob.pide(&x, "!=0");
                    Expr::Const(1.0)
                }
                (_, Some(1.0)) => x,
                (Expr::Un(Un::Exp, arg), _) =>
                // (exp u)^v = exp(u v)
                {
                    normalizar(&un(Un::Exp, mk_mul(vec![(**arg).clone(), y], ob)), ob)
                }
                (Expr::Bin(Bin::Mul, m1, m2), Some(d)) => {
                    // (x*y)^d = x^d y^d (x,y>0 si d no entero; entero siempre)
                    if d.fract() != 0.0 {
                        ob.pide(m1, ">0");
                        ob.pide(m2, ">0")
                    }
                    mk_mul(
                        vec![
                            normalizar(&bin(Pow, (**m1).clone(), Expr::Const(d)), ob),
                            normalizar(&bin(Pow, (**m2).clone(), Expr::Const(d)), ob),
                        ],
                        ob,
                    )
                }
                (Expr::Un(Un::Abs, base), Some(d)) if d.fract() == 0.0 && (d as i64) % 2 == 0 => {
                    normalizar(&bin(Pow, (**base).clone(), Expr::Const(d)), ob)
                }
                (Expr::Bin(Bin::Pow, base, exp_interior), _) => {
                    // (x^y)^z = x^(y*z), x>0
                    ob.pide(base, ">0");
                    let prod = mk_mul(vec![(**exp_interior).clone(), y.clone()], ob);
                    normalizar(&bin(Pow, (**base).clone(), prod), ob)
                }
                (Expr::Bin(Bin::Pow, base, c), Some(d)) if es_const(c).is_some() => {
                    ob.pide(base, ">0");
                    mk_mul(
                        vec![bin(
                            Bin::Pow,
                            (**base).clone(),
                            Expr::Const(es_const(c).unwrap() * d),
                        )],
                        ob,
                    )
                }
                (_, Some(c)) => mk_mul(vec![bin(Bin::Pow, x, Expr::Const(c))], ob),
                _ => {
                    ob.pide(&x, ">0");
                    bin(Pow, x, y)
                }
            }
        }
        Hypot => normalizar(
            &un(
                Un::Sqrt,
                mk_add(vec![
                    mk_mul(vec![x.clone(), x], ob),
                    mk_mul(vec![y.clone(), y], ob),
                ]),
            ),
            ob,
        ),
        _ => bin(op, x, y),
    }
}

/// Descarga estructural de e>=0 sin intervalos: cuadrados, abs,
/// hypot, exp, sumas/productos de no-negativos y polinomios
/// cuadraticos con forma PSD (suma de cuadrados expandida, p. ej.
/// (x2-x0)^2+(y2-y1)^2 expandido: el encierro intervalar no puede
/// probar >=0 por dependencia, y la caja 2D no cubre Var>=2).
fn es_no_negativo(e: &Expr) -> bool {
    match e {
        Expr::Const(c) => *c >= 0.0,
        Expr::Un(Un::Sqr | Un::Abs | Un::Exp | Un::Sqrt, _) => true,
        Expr::Bin(Bin::Hypot, _, _) => true,
        Expr::Bin(Bin::Add, a, b) => (es_no_negativo(a) && es_no_negativo(b)) || psd_cuadratico(e),
        Expr::Bin(Bin::Mul, a, b) => es_no_negativo(a) && es_no_negativo(b),
        Expr::Bin(Bin::Pow, a, b) => {
            matches!(&**b,Expr::Const(c) if c.fract()==0.0&&(*c as i64)%2==0&&*c>0.0)
        }
        _ => psd_cuadratico(e),
    }
}
fn psd_cuadratico(e: &Expr) -> bool {
    // terminos de la suma expandida
    fn terminos(e: &Expr, out: &mut Vec<Expr>) {
        match e {
            Expr::Bin(Bin::Add, a, b) => {
                terminos(a, out);
                terminos(b, out)
            }
            _ => out.push(e.clone()),
        }
    }
    let mut ts = Vec::new();
    terminos(e, &mut ts);
    if ts.len() < 2 {
        return false;
    }
    let mut atomos: Vec<Expr> = Vec::new();
    let mut idx = |k: &Expr, atomos: &mut Vec<Expr>| -> usize {
        if let Some(i) = atomos.iter().position(|x| eq_clave(x, k)) {
            i
        } else {
            atomos.push(k.clone());
            atomos.len() - 1
        }
    };
    // (coef, i, j) con i<=j indices de atomo; i=j=usize::MAX constante
    let mut entradas: Vec<(f64, usize, usize)> = Vec::new();
    for t in &ts {
        // aplanar producto: coef constante x factores
        fn factores(e: &Expr, out: &mut Vec<Expr>) {
            match e {
                Expr::Bin(Bin::Mul, a, b) => {
                    factores(a, out);
                    factores(b, out)
                }
                _ => out.push(e.clone()),
            }
        }
        let mut fs = Vec::new();
        factores(t, &mut fs);
        let mut coef = 1.0f64;
        let mut resto: Vec<Expr> = Vec::new();
        for f in fs {
            if let Some(c) = es_const(&f) {
                coef *= c
            } else {
                resto.push(f)
            }
        }
        match resto.len() {
            0 => entradas.push((coef, usize::MAX, usize::MAX)),
            1 => match &resto[0] {
                Expr::Bin(Bin::Pow, a, b) if es_const(b) == Some(2.0) => {
                    let i = idx(a, &mut atomos);
                    entradas.push((coef, i, i));
                }
                Expr::Un(Un::Sqr, a) => {
                    let i = idx(a, &mut atomos);
                    entradas.push((coef, i, i));
                }
                base => {
                    let i = idx(base, &mut atomos);
                    entradas.push((coef, i, usize::MAX));
                }
            },
            2 => {
                let i = idx(&resto[0], &mut atomos);
                let j = idx(&resto[1], &mut atomos);
                entradas.push((coef, i.min(j), i.max(j)));
            }
            _ => return false,
        }
    }
    if std::env::var("HM_DEBUG_PSD").is_ok() {
        eprintln!("psd atomos={atomos:?} entradas={entradas:?}");
    }
    let n = atomos.len();
    if n == 0 || n > 12 {
        return false;
    }
    // matriz aumentada (n+1)x(n+1): [Q b/2; b^T/2 c]
    let m = n + 1;
    let mut q = vec![vec![0.0f64; m]; m];
    for (coef, i, j) in entradas {
        match (i, j) {
            (usize::MAX, usize::MAX) => q[n][n] += coef,
            (i, usize::MAX) => {
                q[i][n] += coef / 2.0;
                q[n][i] += coef / 2.0;
            }
            (i, j) if i == j => q[i][i] += coef,
            (i, j) => {
                q[i][j] += coef / 2.0;
                q[j][i] += coef / 2.0;
            }
        }
    }
    // PSD por eliminacion simetrica con pivote diagonal maximo
    let escala = q
        .iter()
        .flatten()
        .fold(0.0f64, |a, x| a.max(x.abs()))
        .max(1.0);
    let _ = escala;
    let tol = 0.0; // sin tolerancia: -1e-12 no es >=0 (MiniSol)
    let mut viva: Vec<usize> = (0..m).collect();
    while !viva.is_empty() {
        let (pos, &piv) = viva
            .iter()
            .enumerate()
            .max_by(|a, b| q[*a.1][*a.1].partial_cmp(&q[*b.1][*b.1]).unwrap())
            .unwrap();
        let d = q[piv][piv];
        if d < -tol {
            return false;
        }
        if d <= tol {
            // bloque restante debe ser ~0 para ser PSD
            return viva
                .iter()
                .all(|&i| viva.iter().all(|&j| q[i][j].abs() <= tol));
        }
        viva.remove(pos);
        for &i in &viva {
            for &j in &viva {
                q[i][j] -= q[i][piv] * q[piv][j] / d;
            }
        }
    }
    true
}
fn encierro_dom(e: &Expr, dom: (f64, f64)) -> Option<Iv> {
    match e {
        Expr::Var(_) => Some(Iv::nuevo(dom.0, dom.1)),
        Expr::Const(c) => Some(Iv::pt(*c)),
        Expr::Un(op, u) => iv_un(*op, encierro_dom(u, dom)?),
        Expr::Bin(op, u, w) => iv_bin(*op, encierro_dom(u, dom)?, encierro_dom(w, dom)?),
    }
}
fn tiene_var_alta(e: &Expr) -> bool {
    match e {
        Expr::Var(i) => *i >= 2,
        Expr::Un(_, a) => tiene_var_alta(a),
        Expr::Bin(_, a, b) => tiene_var_alta(a) || tiene_var_alta(b),
        _ => false,
    }
}
fn obligacion_certificada(e: &Expr, pred: &str, caja: ((f64, f64), (f64, f64)), prof: u32) -> bool {
    if pred == ">=0" && es_no_negativo(e) {
        return true;
    }
    let cinta = if e.size() > 9 { Some(aplanar(e)) } else { None };
    let mut buf_iv: Vec<Option<Iv>> = Vec::new();
    if tiene_var_alta(e) {
        // caja 2D insuficiente: encierro con todas las variables en
        // caja.0 (dominio comun de la dirigida multivariante)
        return match match &cinta {
            Some(ct) => ct.encierro_dom(caja.0, &mut buf_iv),
            None => encierro_dom(e, caja.0),
        } {
            Some(v) => match pred {
                ">0" => v.lo > 0.0,
                ">=0" => v.lo >= 0.0,
                "!=0" => v.lo > 0.0 || v.hi < 0.0,
                _ => false,
            },
            None => false,
        };
    }
    // subdivision: certifica si todo subencierro cumple; refuta si alguno viola con certeza
    fn subdiv<F: FnMut(((f64, f64), (f64, f64))) -> Option<Iv>>(
        caja: ((f64, f64), (f64, f64)),
        pred: &str,
        prof: u32,
        mut enc: F,
    ) -> bool {
        let mut pila = vec![caja];
        let mut n = 0usize;
        while let Some(c) = pila.pop() {
            n += 1;
            if n > 20000 {
                return false;
            }
            match enc(c) {
                None => {
                    // no encajable: subdividir o rendirse
                    if prof == 0 || (c.0 .1 - c.0 .0) < 1e-9 {
                        return false;
                    }
                    let (m1, m2) = ((c.0 .0 + c.0 .1) / 2.0, (c.1 .0 + c.1 .1) / 2.0);
                    pila.push(((c.0 .0, m1), (c.1 .0, m2)));
                    pila.push(((m1, c.0 .1), (c.1 .0, m2)));
                    pila.push(((c.0 .0, m1), (m2, c.1 .1)));
                    pila.push(((m1, c.0 .1), (m2, c.1 .1)));
                }
                Some(v) => {
                    let cumple = match pred {
                        ">0" => v.lo > 0.0,
                        ">=0" => v.lo >= 0.0,
                        "!=0" => v.lo > 0.0 || v.hi < 0.0,
                        _ => false,
                    };
                    if cumple {
                        continue;
                    }
                    let viola = match pred {
                        ">0" => v.hi <= 0.0,
                        ">=0" => v.hi < 0.0,
                        "!=0" => v.lo == 0.0 && v.hi == 0.0,
                        _ => false,
                    };
                    if viola || (c.0 .1 - c.0 .0) < 1e-12 {
                        return false;
                    }
                    let (m1, m2) = ((c.0 .0 + c.0 .1) / 2.0, (c.1 .0 + c.1 .1) / 2.0);
                    pila.push(((c.0 .0, m1), (c.1 .0, m2)));
                    pila.push(((m1, c.0 .1), (c.1 .0, m2)));
                    pila.push(((c.0 .0, m1), (m2, c.1 .1)));
                    pila.push(((m1, c.0 .1), (m2, c.1 .1)));
                }
            }
        }
        true
    }
    match &cinta {
        Some(ct) => subdiv(caja, pred, prof, |c| ct.encierro(c, &mut buf_iv)),
        None => subdiv(caja, pred, prof, |c| encierro2(e, c)),
    }
}

/// Igualdad estructural bit-exacta (Const por bits: -0.0 != 0.0 aqui,
/// a diferencia de PartialEq; la forma normal distingue ambos via
/// clave Debug, asi que la cache exige esta igualdad).
fn expr_bits_eq(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Var(i), Expr::Var(j)) => i == j,
        (Expr::Const(x), Expr::Const(y)) => x.to_bits() == y.to_bits(),
        (Expr::Un(o1, u), Expr::Un(o2, w)) => o1 == o2 && expr_bits_eq(u, w),
        (Expr::Bin(o1, u1, w1), Expr::Bin(o2, u2, w2)) => {
            o1 == o2 && expr_bits_eq(u1, u2) && expr_bits_eq(w1, w2)
        }
        _ => false,
    }
}
/// Cache de una entrada de la cara: en la ruta real
/// (certificar_supervivientes/expandir_y_reformular) la misma cara se
/// certifica contra hasta 25 candidatas y cada llamada renormalizaba
/// la cara y recertificaba sus obligaciones. Se cachean forma normal,
/// obligaciones de la cara y su resultado por caja; la barata se
/// normaliza siempre y las obligaciones nuevas se certifican siempre.
/// Orden, totales, conteo certificado y detalle identicos a sin cache.
/// Memoria acotada: una cara (<=4096 nodos) por hilo.
struct CaraCache {
    cara: Expr,
    normal: Expr,
    obligaciones: Vec<(Expr, &'static str)>,
    caja_bits: [u64; 4],
    resultados: Vec<Option<bool>>,
}
thread_local! {
static CARA_CACHE:std::cell::RefCell<Option<CaraCache>>=
  const{std::cell::RefCell::new(None)};}

fn caja_bits(caja: ((f64, f64), (f64, f64))) -> [u64; 4] {
    [
        caja.0 .0.to_bits(),
        caja.0 .1.to_bits(),
        caja.1 .0.to_bits(),
        caja.1 .1.to_bits(),
    ]
}

/// DESHABILITADO en 0.2.1: no es una prueba (ver cabecera del modulo).
/// Siempre inconclusa; nunca acepta una identidad.
pub fn certificar_exacta(
    _cara: &Expr,
    _barata: &Expr,
    _caja: ((f64, f64), (f64, f64)),
) -> Certificado {
    Certificado {
        estado: "inconclusa",
        cota: f64::INFINITY,
        celdas: 0,
        obligaciones: 0,
        obligaciones_certificadas: 0,
        detalle: "certificador_exacto_deshabilitado_0_2_1_no_garantizado".into(),
    }
}

/// Heuristica experimental anterior. NO usar como certificado.
#[allow(dead_code)]
fn certificar_exacta_experimental(
    cara: &Expr,
    barata: &Expr,
    caja: ((f64, f64), (f64, f64)),
) -> Certificado {
    // La forma normal combina coeficientes en f64: con constantes
    // >=2^53 la suma pierde enteros (1e16+1-1e16=0 en f64, =1 real).
    // Sin aritmetica exacta, abstenerse (inconclusa), no certificar.
    fn const_insegura(e: &Expr) -> bool {
        match e {
            Expr::Const(c) => !c.is_finite() || c.abs() >= 9007199254740992.0,
            Expr::Var(_) => false,
            Expr::Un(_, a) => const_insegura(a),
            Expr::Bin(_, a, b) => const_insegura(a) || const_insegura(b),
        }
    }
    if const_insegura(cara) || const_insegura(barata) {
        return Certificado {
            estado: "inconclusa",
            cota: f64::INFINITY,
            celdas: 0,
            obligaciones: 0,
            obligaciones_certificadas: 0,
            detalle: "constante >=2^53 o no finita: forma normal f64 no exacta".into(),
        };
    }
    // recuperar/crear la entrada de la cara (take: sin borrow durante
    // el calculo; un panico solo pierde la cache)
    let mut entrada = CARA_CACHE
        .with(|c| c.borrow_mut().take())
        .filter(|e| expr_bits_eq(&e.cara, cara));
    let mut ob = Obligaciones::default();
    let (nc, n_cara) = match &entrada {
        Some(e) => {
            ob.lista = e.obligaciones.clone();
            (e.normal.clone(), e.obligaciones.len())
        }
        None => {
            let nc = normalizar(cara, &mut ob);
            let n = ob.lista.len();
            if cara.size() <= 4096 {
                entrada = Some(CaraCache {
                    cara: cara.clone(),
                    normal: nc.clone(),
                    obligaciones: ob.lista.clone(),
                    caja_bits: caja_bits(caja),
                    resultados: vec![None; n],
                });
            }
            (nc, n)
        }
    };
    let nb = normalizar(barata, &mut ob);
    let total = ob.lista.len();
    let guardar = |entrada: Option<CaraCache>| {
        if entrada.is_some() {
            CARA_CACHE.with(|c| *c.borrow_mut() = entrada);
        }
    };
    if nc != nb {
        guardar(entrada);
        return Certificado {
            estado: "inconclusa",
            cota: f64::INFINITY,
            celdas: 0,
            obligaciones: total,
            obligaciones_certificadas: 0,
            detalle: "formas normales distintas".into(),
        };
    }
    if let Some(e) = &mut entrada {
        if e.caja_bits != caja_bits(caja) {
            e.caja_bits = caja_bits(caja);
            e.resultados = vec![None; n_cara];
        }
    }
    let mut cert = 0usize;
    for (idx, (e, p)) in ob.lista.iter().enumerate() {
        let ok = if idx < n_cara {
            match entrada.as_mut().and_then(|en| en.resultados[idx]) {
                Some(r) => r,
                None => {
                    let r = obligacion_certificada(e, p, caja, 1);
                    if let Some(en) = &mut entrada {
                        en.resultados[idx] = Some(r);
                    }
                    r
                }
            }
        } else {
            obligacion_certificada(e, p, caja, 1)
        };
        if ok {
            cert += 1
        } else {
            guardar(entrada);
            return Certificado {
                estado: "inconclusa",
                cota: f64::INFINITY,
                celdas: 0,
                obligaciones: total,
                obligaciones_certificadas: cert,
                detalle: format!("obligacion {p} no certificada en caja"),
            };
        }
    }
    guardar(entrada);
    Certificado {
        estado: "exacta",
        cota: 0.0,
        celdas: 0,
        obligaciones: total,
        obligaciones_certificadas: cert,
        detalle: "forma normal comun + obligaciones intervalares".into(),
    }
}

/// DESHABILITADO en 0.2.1: ambas vias devuelven inconclusa.
pub fn certificar(
    cara: &Expr,
    barata: &Expr,
    caja: ((f64, f64), (f64, f64)),
    tol: f64,
    presupuesto_celdas: usize,
) -> Certificado {
    let ex = certificar_exacta(cara, barata, caja);
    if ex.estado == "exacta" {
        return ex;
    }
    let ep = certificar_epsilon(cara, barata, caja, tol, presupuesto_celdas);
    if ep.estado == "epsilon" || ep.estado == "refutada" {
        return Certificado {
            obligaciones: ex.obligaciones,
            obligaciones_certificadas: ex.obligaciones_certificadas,
            ..ep
        };
    }
    Certificado {
        detalle: format!("exacta: {}; epsilon: {}", ex.detalle, ep.detalle),
        ..ep
    }
}

// ---------- selector entre alternativas ----------
#[derive(Clone, Debug)]
pub struct Alternativa {
    pub nombre: String,
    pub tipo: &'static str, // original|precalculo|reformulacion|identidad|estabilidad|aproximacion
    pub ns_por_eval: f64,   // medido contra nativo compilado, no interprete
    pub setup_ns: f64,      // descubrimiento+certificacion amortizable
    pub cota_error: f64,    // 0 = exacta; INF = sin certificado
    pub certificado: bool,
    pub memoria_bytes: usize,
}
#[derive(Clone, Debug)]
pub struct Eleccion {
    pub elegida: Option<String>,
    pub motivo: String,
    pub coste_total_ns: f64,
    pub rechazadas: Vec<(String, String)>,
}
/// Elige minimo coste total sujeto a certificado y cota<=tol.
/// Empate <1%: menor cota de error. Histeresis: el incumbente se
/// conserva si esta a <3% del mejor (evita oscilacion en frontera).
pub fn seleccionar(alts: &[Alternativa], uso: u64, tol: f64, incumbente: Option<&str>) -> Eleccion {
    let mut rechazadas = Vec::new();
    let mut viables: Vec<(&Alternativa, f64)> = Vec::new();
    for a in alts {
        if !a.certificado {
            rechazadas.push((a.nombre.clone(), "sin certificado".into()));
            continue;
        }
        if !(a.cota_error <= tol) {
            rechazadas.push((
                a.nombre.clone(),
                format!("cota {:.3e} > tol {:.3e}", a.cota_error, tol),
            ));
            continue;
        }
        if !(a.ns_por_eval > 0.0 && a.ns_por_eval.is_finite()) {
            rechazadas.push((a.nombre.clone(), "ns no medido".into()));
            continue;
        }
        viables.push((a, a.setup_ns + uso as f64 * a.ns_por_eval));
    }
    if viables.is_empty() {
        return Eleccion {
            elegida: None,
            motivo: "ninguna viable: conservar original".into(),
            coste_total_ns: f64::INFINITY,
            rechazadas,
        };
    }
    viables.sort_by(|x, y| x.1.partial_cmp(&y.1).unwrap());
    let (mejor, coste) = viables[0];
    // empate tecnico: dentro del 1% preferir menor error (exacta > aprox)
    let mut elegido = (mejor, coste);
    for (a, c) in &viables[1..] {
        if *c <= coste * 1.01 && a.cota_error < elegido.0.cota_error {
            elegido = (a, *c)
        }
    }
    if let Some(inc) = incumbente {
        if let Some((a, c)) = viables.iter().find(|(a, _)| a.nombre == inc) {
            if *c <= elegido.1 * 1.03 && a.nombre != elegido.0.nombre {
                return Eleccion {
                    elegida: Some(a.nombre.clone()),
                    motivo: format!(
                        "histeresis: incumbente a {:.2}% del mejor (<3%)",
                        100.0 * (c / elegido.1 - 1.0)
                    ),
                    coste_total_ns: *c,
                    rechazadas,
                };
            }
        }
    }
    Eleccion {
        elegida: Some(elegido.0.nombre.clone()),
        motivo: format!(
            "minimo coste total uso={uso} tipo={} cota={:.3e}",
            elegido.0.tipo, elegido.0.cota_error
        ),
        coste_total_ns: elegido.1,
        rechazadas,
    }
}

#[cfg(test)]
mod tests_normalizacion {
    use super::*;
    fn exprs() -> Vec<Expr> {
        let atomos = vec![
            Expr::Var(0),
            Expr::Var(1),
            Expr::Var(2),
            Expr::Var(12),
            Expr::Const(0.0),
            Expr::Const(-0.0),
            Expr::Const(1.0),
            Expr::Const(2.0),
            Expr::Const(10.0),
            Expr::Const(-1.5),
            Expr::Const(1e-7),
            Expr::Const(1e20),
            Expr::Const(f64::NAN),
            Expr::Const(f64::INFINITY),
            Expr::Const(f64::NEG_INFINITY),
            Expr::Const(0.30000000000000004),
        ];
        let mut out = atomos.clone();
        for op in [
            Un::Neg,
            Un::Exp,
            Un::Expm1,
            Un::Log,
            Un::Log1p,
            Un::Sin,
            Un::Sqrt,
            Un::Sqr,
            Un::Tan,
            Un::Tanh,
            Un::Abs,
            Un::Inv,
        ] {
            for a in &atomos {
                out.push(un(op, a.clone()));
            }
        }
        for op in [
            Bin::Add,
            Bin::Sub,
            Bin::Mul,
            Bin::Div,
            Bin::Pow,
            Bin::Hypot,
            Bin::Max,
            Bin::Min,
            Bin::Beta,
        ] {
            for a in &atomos {
                for b in &atomos {
                    out.push(bin(op, a.clone(), b.clone()));
                }
            }
        }
        // Nivel 3 determinista (muestreo por paso primo).
        let base = out.clone();
        for (i, a) in base.iter().enumerate().step_by(37) {
            let b = &base[(i * 91 + 13) % base.len()];
            out.push(bin(Bin::Add, a.clone(), b.clone()));
            out.push(bin(Bin::Mul, a.clone(), b.clone()));
            out.push(un(Un::Exp, a.clone()));
        }
        out
    }
    #[test]
    fn cmp_clave_es_orden_debug() {
        let es = exprs();
        for a in &es {
            for b in &es {
                let esperado = format!("{a:?}").cmp(&format!("{b:?}"));
                assert_eq!(cmp_clave(a, b), esperado, "{a:?} vs {b:?}");
                assert_eq!(
                    eq_clave(a, b),
                    esperado == Ordering::Equal,
                    "eq {a:?} vs {b:?}"
                );
            }
        }
    }
    #[test]
    fn forma_normal_desde_hijos_igual_que_completa() {
        let es = exprs();
        for (i, a) in es.iter().enumerate() {
            let b = &es[(i * 57 + 5) % es.len()];
            for op in [
                Un::Neg,
                Un::Sqrt,
                Un::Exp,
                Un::Log,
                Un::Tan,
                Un::Tanh,
                Un::Sqr,
                Un::Inv,
                Un::Abs,
                Un::Sin,
            ] {
                let completa = forma_normal(&un(op, a.clone()));
                let desde = forma_normal_un(op, forma_normal(a));
                assert!(
                    eq_clave(&completa, &desde),
                    "un {op:?} {a:?}: {completa:?} vs {desde:?}"
                );
            }
            for op in [
                Bin::Add,
                Bin::Sub,
                Bin::Mul,
                Bin::Div,
                Bin::Pow,
                Bin::Hypot,
                Bin::Max,
                Bin::Min,
            ] {
                let completa = forma_normal(&bin(op, a.clone(), b.clone()));
                let desde = forma_normal_bin(op, forma_normal(a), forma_normal(b));
                assert!(
                    eq_clave(&completa, &desde),
                    "bin {op:?} {a:?} {b:?}: {completa:?} vs {desde:?}"
                );
            }
        }
    }
}

// ---------- cinta aplanada (misma aritmetica, sin recursion por celda) ----------
// certificar_epsilon/obligacion_certificada evaluaban encierro2/jet
// recursivos sobre el arbol en cada celda de subdivision (y la rejilla
// de refutacion 81 veces). La cinta postorden se construye una vez y se
// evalua iterativamente con buffers reutilizados: mismas operaciones
// intervalares en el mismo orden por nodo => resultados bit-identicos.
#[derive(Clone, Copy)]
enum Nodo {
    Var(u8),
    Const(f64),
    Un(Un, usize),
    Bin(Bin, usize, usize),
}
struct Cinta {
    nodos: Vec<Nodo>,
}
fn aplanar(e: &Expr) -> Cinta {
    fn rec(e: &Expr, out: &mut Vec<Nodo>) -> usize {
        match e {
            Expr::Var(i) => {
                out.push(Nodo::Var(*i));
                out.len() - 1
            }
            Expr::Const(c) => {
                out.push(Nodo::Const(*c));
                out.len() - 1
            }
            Expr::Un(op, u) => {
                let i = rec(u, out);
                out.push(Nodo::Un(*op, i));
                out.len() - 1
            }
            Expr::Bin(op, u, w) => {
                let i = rec(u, out);
                let j = rec(w, out);
                out.push(Nodo::Bin(*op, i, j));
                out.len() - 1
            }
        }
    }
    let mut nodos = Vec::new();
    rec(e, &mut nodos);
    Cinta { nodos }
}
impl Cinta {
    fn encierro(&self, caja: ((f64, f64), (f64, f64)), buf: &mut Vec<Option<Iv>>) -> Option<Iv> {
        if buf.len() < self.nodos.len() {
            buf.resize(self.nodos.len(), None);
        }
        for (k, n) in self.nodos.iter().enumerate() {
            buf[k] = match *n {
                Nodo::Var(0) => Some(Iv::nuevo(caja.0 .0, caja.0 .1)),
                Nodo::Var(1) => Some(Iv::nuevo(caja.1 .0, caja.1 .1)),
                Nodo::Var(_) => None,
                Nodo::Const(c) => Some(Iv::pt(c)),
                Nodo::Un(op, i) => match buf[i] {
                    Some(v) => iv_un(op, v),
                    None => None,
                },
                Nodo::Bin(op, i, j) => match (buf[i], buf[j]) {
                    (Some(x), Some(y)) => iv_bin(op, x, y),
                    _ => None,
                },
            };
        }
        buf[self.nodos.len() - 1]
    }
    fn encierro_dom(&self, dom: (f64, f64), buf: &mut Vec<Option<Iv>>) -> Option<Iv> {
        if buf.len() < self.nodos.len() {
            buf.resize(self.nodos.len(), None);
        }
        for (k, n) in self.nodos.iter().enumerate() {
            buf[k] = match *n {
                Nodo::Var(_) => Some(Iv::nuevo(dom.0, dom.1)),
                Nodo::Const(c) => Some(Iv::pt(c)),
                Nodo::Un(op, i) => match buf[i] {
                    Some(v) => iv_un(op, v),
                    None => None,
                },
                Nodo::Bin(op, i, j) => match (buf[i], buf[j]) {
                    (Some(x), Some(y)) => iv_bin(op, x, y),
                    _ => None,
                },
            };
        }
        buf[self.nodos.len() - 1]
    }
}

fn jet_cinta(
    cinta: &Cinta,
    caja: ((f64, f64), (f64, f64)),
    buf: &mut Vec<Option<Jet>>,
) -> Option<Jet> {
    if buf.len() < cinta.nodos.len() {
        buf.resize(cinta.nodos.len(), None);
    }
    for (k, n) in cinta.nodos.iter().enumerate() {
        buf[k] = match *n {
            Nodo::Var(0) => Some(Jet {
                v: Iv::nuevo(caja.0 .0, caja.0 .1),
                g: [Iv::pt(1.0), Iv::pt(0.0)],
            }),
            Nodo::Var(1) => Some(Jet {
                v: Iv::nuevo(caja.1 .0, caja.1 .1),
                g: [Iv::pt(0.0), Iv::pt(1.0)],
            }),
            Nodo::Var(_) => None,
            Nodo::Const(c) => Some(Jet::pt(c)),
            Nodo::Un(op, i) => match buf[i] {
                Some(u) => jet_un(op, u),
                None => None,
            },
            Nodo::Bin(op, i, j) => {
                let (x, y) = match (buf[i], buf[j]) {
                    (Some(x), Some(y)) => (x, y),
                    _ => {
                        buf[k] = None;
                        continue;
                    }
                };
                use Bin::*;
                match op {
                    Add => Some(x.add(y)),
                    Sub => Some(x.sub(y)),
                    Mul => Some(x.mul(y)),
                    Div => match jet_un(Un::Inv, y) {
                        Some(inv) => Some(x.mul(inv)),
                        None => None,
                    },
                    Pow => {
                        if let Nodo::Const(c) = cinta.nodos[j] {
                            if c.fract() == 0.0 && c.abs() <= 16.0 {
                                let mut p = Jet::pt(1.0);
                                for _ in 0..c.abs() as u32 {
                                    p = p.mul(x)
                                }
                                if c < 0.0 {
                                    jet_un(Un::Inv, p)
                                } else {
                                    Some(p)
                                }
                            } else {
                                match jet_un(Un::Log, x) {
                                    Some(l) => jet_un(Un::Exp, l.mul(Jet::pt(c))),
                                    None => None,
                                }
                            }
                        } else {
                            match jet_un(Un::Log, x) {
                                Some(l) => jet_un(Un::Exp, y.mul(l)),
                                None => None,
                            }
                        }
                    }
                    Hypot => {
                        let h = iv_bin(Hypot, x.v, y.v);
                        match h {
                            Some(h) if h.lo > 0.0 => {
                                match (
                                    x.g[0].mul(x.v).add(y.g[0].mul(y.v)).div(h),
                                    x.g[1].mul(x.v).add(y.g[1].mul(y.v)).div(h),
                                ) {
                                    (Some(g0), Some(g1)) => Some(Jet { v: h, g: [g0, g1] }),
                                    _ => None,
                                }
                            }
                            _ => None,
                        }
                    }
                    Atan2 => {
                        let den = x.v.mul(x.v).add(y.v.mul(y.v));
                        if den.lo <= 0.0 {
                            None
                        } else {
                            match (
                                y.v.mul(x.g[0]).sub(x.v.mul(y.g[0])).div(den),
                                y.v.mul(x.g[1]).sub(x.v.mul(y.g[1])).div(den),
                            ) {
                                (Some(g0), Some(g1)) => Some(Jet {
                                    v: iv_bin(Atan2, x.v, y.v).unwrap(),
                                    g: [g0, g1],
                                }),
                                _ => None,
                            }
                        }
                    }
                    Max | Min | Beta => None,
                }
            }
        };
    }
    buf[cinta.nodos.len() - 1]
}

#[cfg(test)]
mod tests_cinta {
    use super::*;
    fn v(i: u8) -> Expr {
        Expr::Var(i)
    }
    fn c(x: f64) -> Expr {
        Expr::Const(x)
    }
    fn un(o: Un, a: Expr) -> Expr {
        Expr::Un(o, Box::new(a))
    }
    fn bin(o: Bin, a: Expr, b: Expr) -> Expr {
        Expr::Bin(o, Box::new(a), Box::new(b))
    }
    #[test]
    fn cinta_bit_identica_a_recursion() {
        let exprs = vec![
            bin(
                Bin::Sub,
                un(Un::Sin, bin(Bin::Add, v(0), v(1))),
                bin(
                    Bin::Add,
                    bin(Bin::Mul, un(Un::Sin, v(0)), un(Un::Cos, v(1))),
                    bin(Bin::Mul, un(Un::Cos, v(0)), un(Un::Sin, v(1))),
                ),
            ),
            bin(Bin::Pow, bin(Bin::Add, un(Un::Sqr, v(0)), c(0.3)), c(1.5)),
            bin(Bin::Pow, bin(Bin::Add, v(0), c(1.0)), v(1)),
            bin(Bin::Hypot, v(0), bin(Bin::Mul, c(2.0), v(1))),
            un(
                Un::Log,
                bin(Bin::Add, un(Un::Sqr, bin(Bin::Sub, v(0), v(1))), c(0.05)),
            ),
            bin(Bin::Div, un(Un::Exp, v(0)), bin(Bin::Add, v(1), c(2.0))),
            bin(Bin::Pow, bin(Bin::Add, v(0), c(2.0)), c(-2.0)),
            un(Un::Tan, bin(Bin::Mul, c(0.5), v(0))),
        ];
        for e in &exprs {
            let cinta = aplanar(e);
            for caja in [
                ((0.1, 0.9), (0.1, 0.9)),
                ((-0.5, 0.25), (0.3, 0.31)),
                ((0.4, 0.4), (0.6, 0.6)),
            ] {
                let mut buf = Vec::new();
                let a = encierro2(e, caja);
                let b = cinta.encierro(caja, &mut buf);
                match (a, b) {
                    (None, None) => {}
                    (Some(x), Some(y)) => assert_eq!(
                        (x.lo.to_bits(), x.hi.to_bits()),
                        (y.lo.to_bits(), y.hi.to_bits())
                    ),
                    _ => panic!("encierro difiere"),
                }
                let mut bufj = Vec::new();
                let a = jet(e, caja);
                let b = jet_cinta(&cinta, caja, &mut bufj);
                match (a, b) {
                    (None, None) => {}
                    (Some(x), Some(y)) => {
                        assert_eq!(
                            (x.v.lo.to_bits(), x.v.hi.to_bits()),
                            (y.v.lo.to_bits(), y.v.hi.to_bits())
                        );
                        for k in 0..2 {
                            assert_eq!(
                                (x.g[k].lo.to_bits(), x.g[k].hi.to_bits()),
                                (y.g[k].lo.to_bits(), y.g[k].hi.to_bits())
                            );
                        }
                    }
                    _ => panic!("jet difiere"),
                }
            }
        }
    }
    #[test]
    fn cache_cara_no_cambia_resultado() {
        // misma cara contra candidatas exactas y distintas, dos cajas:
        // resultado identico a la primera llamada (sin cache) en cada caso
        let base = bin(Bin::Add, un(Un::Sqr, bin(Bin::Sub, v(0), v(1))), c(0.05));
        let cara = un(Un::Exp, un(Un::Log, base.clone()));
        for caja in [
            ((0.1, 0.9), (0.1, 0.9)),
            ((0.2, 0.8), (0.2, 0.8)),
            ((0.1, 0.9), (0.1, 0.9)),
        ] {
            for cand in [
                base.clone(),
                bin(Bin::Mul, base.clone(), c(1.0)),
                bin(Bin::Add, base.clone(), c(0.001)),
            ] {
                let r1 = certificar_exacta(&cara, &cand, caja);
                let r2 = certificar_exacta(&cara, &cand, caja);
                assert_eq!(r1.estado, r2.estado);
                assert_eq!(r1.obligaciones, r2.obligaciones);
                assert_eq!(r1.obligaciones_certificadas, r2.obligaciones_certificadas);
                assert_eq!(r1.detalle, r2.detalle);
            }
        }
    }
}
