//! APROX4: unificacion en el nucleo efectivo de los tres frentes de
//! APROXIMACION 3: extraccion matematica (familia serie recurrente +
//! Newton implicito, sin reconocedor por funcion), busqueda guiada por
//! cotas (propuesta Lobatto anidada, sin rejilla) y certificacion
//! intervalar (Taylor-model; la propuesta nunca acepta). Las correcciones
//! de redondeo viven en aproximacion_intervalos (widen en unidades
//! s=2^(e-52), lip1 con hw=max, Clenshaw por segmento, err_conv dinamico).
//! Opt-in HM_CON_APROX_CERT=1 para el detector; evaluador intacto.
use super::aproximacion::{AproximacionCertificada, Segmento};
use super::aproximacion_intervalos::{
    certificar_aproximacion_expr, cota_redondeo_clenshaw_segmento, max_var, CertificadoIntervalar,
    DecisionFlujo,
};
use super::real::Expr;
#[cfg(test)]
use super::real::Un;
use super::real::{Bin, Un as UnOp};
use std::collections::HashMap;

#[derive(Clone, Debug)]
pub struct SegmentoGuiado {
    pub a: f64,
    pub b: f64,
    pub coef: Vec<f64>,
    pub est: f64,
}
pub struct Propuesta {
    pub segmentos: Vec<SegmentoGuiado>,
    pub sondas: u64,
    pub cache_hits: u64,
}
struct Buscador<'f, F: Fn(f64) -> f64> {
    f: &'f F,
    cache: HashMap<u64, f64>,
    sondas: u64,
    hits: u64,
}
impl<'f, F: Fn(f64) -> f64> Buscador<'f, F> {
    fn eval(&mut self, x: f64) -> f64 {
        if let Some(v) = self.cache.get(&x.to_bits()) {
            self.hits += 1;
            return *v;
        }
        let v = (self.f)(x);
        self.sondas += 1;
        self.cache.insert(x.to_bits(), v);
        v
    }
    fn coef(&mut self, a: f64, b: f64, n: usize) -> Vec<f64> {
        let (mid, half) = ((a + b) / 2.0, (b - a) / 2.0);
        let vals: Vec<f64> = (0..=n)
            .map(|j| self.eval(mid + half * (std::f64::consts::PI * j as f64 / n as f64).cos()))
            .collect();
        let p = |j: usize| if j == 0 || j == n { 2.0 } else { 1.0 };
        (0..=n)
            .map(|k| {
                2.0 / (n as f64 * p(k))
                    * (0..=n)
                        .map(|j| {
                            vals[j] / p(j)
                                * (std::f64::consts::PI * (j * k) as f64 / n as f64).cos()
                        })
                        .sum::<f64>()
            })
            .collect()
    }
    fn segmento(
        &mut self,
        a: f64,
        b: f64,
        tol_abs: f64,
        tol_rel: f64,
        prof: u32,
        out: &mut Vec<SegmentoGuiado>,
    ) -> bool {
        let mut prev_cola = f64::INFINITY;
        for &n in &[4usize, 8, 16] {
            let coef = self.coef(a, b, n);
            if coef.iter().any(|c| !c.is_finite()) {
                return false;
            }
            let escala = tol_abs + tol_rel * coef.iter().map(|c| c.abs()).sum::<f64>();
            let cola: f64 = coef[n - 2..=n].iter().map(|c| c.abs()).sum();
            let tail2 = coef[n].abs().max(coef[n - 1].abs());
            let prev2 = coef[n - 2].abs().max(coef[n - 3].abs());
            let r = if prev2 > 0.0 {
                (tail2 / prev2).sqrt().min(0.99)
            } else {
                0.0
            };
            let trunc = (tail2 * r / (1.0 - r)).max(0.1 * tail2);
            let est = trunc + cota_redondeo_clenshaw_segmento(&coef, a, b);
            if est <= 0.05 * escala {
                let mut m = n;
                while m > 1 && coef[m].abs() <= 0.001 * escala {
                    m -= 1;
                }
                out.push(SegmentoGuiado {
                    a,
                    b,
                    coef: coef[..=m].to_vec(),
                    est,
                });
                return true;
            }
            if n == 8 && prof > 0 && cola > 0.25 * prev_cola && cola > 100.0 * escala {
                break;
            }
            prev_cola = cola;
        }
        if prof == 0 {
            return false;
        }
        let m = (a + b) / 2.0;
        self.segmento(a, m, tol_abs, tol_rel, prof - 1, out)
            && self.segmento(m, b, tol_abs, tol_rel, prof - 1, out)
    }
}
pub fn proponer_guiado<F: Fn(f64) -> f64>(
    f: &F,
    a: f64,
    b: f64,
    tol_abs: f64,
    tol_rel: f64,
    max_segmentos: usize,
) -> Option<Propuesta> {
    if !(a < b) {
        return None;
    }
    let prof = (max_segmentos.max(1) as f64).log2().floor() as u32;
    let mut bus = Buscador {
        f,
        cache: HashMap::new(),
        sondas: 0,
        hits: 0,
    };
    let mut segmentos = Vec::new();
    if bus.segmento(a, b, tol_abs, tol_rel, prof, &mut segmentos) {
        Some(Propuesta {
            segmentos,
            sondas: bus.sondas,
            cache_hits: bus.hits,
        })
    } else {
        None
    }
}
pub fn eval_segmento_guiado(seg: &SegmentoGuiado, x: f64) -> f64 {
    let t = (2.0 * x - seg.a - seg.b) / (seg.b - seg.a);
    let (mut b1, mut b2) = (0.0f64, 0.0f64);
    for k in (1..seg.coef.len()).rev() {
        let tmp = 2.0 * t * b1 - b2 + seg.coef[k];
        b2 = b1;
        b1 = tmp;
    }
    t * b1 - b2 + seg.coef[0]
}

#[derive(Clone, Copy, Debug)]
struct Iv {
    lo: f64,
    hi: f64,
}
fn dn(x: f64) -> f64 {
    if x > 0.0 {
        f64::from_bits(x.to_bits() - 1)
    } else if x < 0.0 {
        f64::from_bits(x.to_bits() + 1)
    } else {
        -f64::MIN_POSITIVE
    }
}
fn up(x: f64) -> f64 {
    if x > 0.0 {
        f64::from_bits(x.to_bits() + 1)
    } else if x < 0.0 {
        f64::from_bits(x.to_bits() - 1)
    } else {
        f64::MIN_POSITIVE
    }
}
fn widen(x: f64, n: u64) -> Iv {
    // APROX4: unidades s=2^(e-52), no pasos
    let e = if x == 0.0 || !x.is_finite() {
        -1074
    } else {
        ((x.abs().to_bits() >> 52) & 0x7ff) as i32 - 1075
    };
    let s = if e < -1074 {
        f64::from_bits(1)
    } else {
        f64::from_bits(((e + 1023) as u64) << 52)
    };
    let d = up(n as f64 * s);
    Iv {
        lo: dn(x - d),
        hi: up(x + d),
    }
}
impl Iv {
    fn pt(x: f64) -> Self {
        Iv { lo: x, hi: x }
    }
    fn add(self, o: Self) -> Self {
        Iv {
            lo: dn(self.lo + o.lo),
            hi: up(self.hi + o.hi),
        }
    }
    fn sub(self, o: Self) -> Self {
        Iv {
            lo: dn(self.lo - o.hi),
            hi: up(self.hi - o.lo),
        }
    }
    fn mul(self, o: Self) -> Self {
        let v = [
            self.lo * o.lo,
            self.lo * o.hi,
            self.hi * o.lo,
            self.hi * o.hi,
        ];
        Iv {
            lo: dn(v.iter().cloned().fold(f64::INFINITY, f64::min)),
            hi: up(v.iter().cloned().fold(f64::NEG_INFINITY, f64::max)),
        }
    }
    fn div(self, o: Self) -> Self {
        assert!(o.lo > 0.0 || o.hi < 0.0);
        self.mul(Iv {
            lo: dn(1.0 / o.hi),
            hi: up(1.0 / o.lo),
        })
    }
    fn ln(self) -> Self {
        assert!(self.lo > 0.0);
        Iv {
            lo: widen(self.lo.ln(), 4).lo,
            hi: widen(self.hi.ln(), 4).hi,
        }
    }
    fn exp(self) -> Self {
        Iv {
            lo: widen(self.lo.exp(), 4).lo,
            hi: widen(self.hi.exp(), 4).hi,
        }
    }
    fn sup_abs(self) -> f64 {
        self.lo.abs().max(self.hi.abs())
    }
    fn hull(self, o: Self) -> Self {
        Iv {
            lo: self.lo.min(o.lo),
            hi: self.hi.max(o.hi),
        }
    }
}

/// I(x;p,q) encerrada ejecutando la serie AS63 extraída en intervalos,
/// con cola geométrica rigurosa tras la fase psq (ratio -> pbase<1).
fn inc_beta_iv(x: Iv, p0: f64, q0: f64, lnb: Iv) -> Iv {
    let thr = p0 / (p0 + q0);
    if x.lo < thr && x.hi > thr {
        return inc_beta_iv(Iv { lo: x.lo, hi: thr }, p0, q0, lnb).hull(inc_beta_iv(
            Iv { lo: thr, hi: x.hi },
            p0,
            q0,
            lnb,
        ));
    }
    let flip = p0 < (p0 + q0) * x.lo;
    let (p, q) = if flip { (q0, p0) } else { (p0, q0) };
    let (pbase, qbase) = if flip {
        (Iv::pt(1.0).sub(x), x)
    } else {
        (x, Iv::pt(1.0).sub(x))
    };
    // ns puede ser incierto en un entero: envolver ambas posibilidades
    let nsf = Iv::pt(q).add(qbase.mul(Iv::pt(p + q)));
    let mut out: Option<Iv> = None;
    for ns0 in (nsf.lo.floor() as i64)..=(nsf.hi.floor() as i64) {
        let r = serie(p, q, pbase, qbase, ns0, lnb);
        out = Some(match out {
            None => r,
            Some(o) => o.hull(r),
        });
    }
    let a = out.unwrap();
    if flip {
        Iv::pt(1.0).sub(a)
    } else {
        a
    }
}

fn serie(p: f64, q: f64, pbase: Iv, qbase: Iv, ns0: i64, lnb: Iv) -> Iv {
    let mut psq = p + q;
    let mut ns = ns0;
    let mut rx = if ns == 0 { pbase } else { pbase.div(qbase) };
    let mut term = Iv::pt(1.0);
    let mut sum = Iv::pt(1.0);
    let mut temp = Iv::pt(q - 1.0);
    let mut ai = 1.0f64;
    for _ in 0..10000 {
        term = term.mul(temp).mul(rx).div(Iv::pt(p + ai));
        sum = sum.add(term);
        ai += 1.0;
        ns -= 1;
        if ns > 0 {
            temp = Iv::pt(q - ai);
        } else if ns == 0 {
            temp = Iv::pt(q - ai);
            rx = pbase;
        } else {
            temp = Iv::pt(psq);
            psq += 1.0;
        }
        if ns < 0 {
            // factores futuros: temp_k*rx/(p+ai_k), temp_k/ai_k -> 1
            let ratio_now = (psq / (p + ai)).max(1.0);
            let r = ratio_now * rx.hi.abs().max(rx.lo.abs());
            if r < 0.999 {
                let tail = term.sup_abs() * r / (1.0 - r);
                if tail < 1e-17 {
                    sum = sum.add(Iv {
                        lo: -tail,
                        hi: tail,
                    });
                    break;
                }
            }
        }
    }
    let pref = Iv::pt(p)
        .mul(pbase.ln())
        .add(Iv::pt(q - 1.0).mul(qbase.ln()))
        .sub(lnb)
        .exp()
        .div(Iv::pt(p));
    sum.mul(pref)
}

/// pdf extraída del factor Newton: adj=(I-a)*exp(lnb+(1-p)lnx+(1-q)ln(1-x))
/// => I'(x)=exp(-lnb+(p-1)lnx+(q-1)ln(1-x)).
fn pdf_iv(x: Iv, p: f64, q: f64, lnb: Iv) -> Iv {
    Iv::pt(p - 1.0)
        .mul(x.ln())
        .add(Iv::pt(q - 1.0).mul(Iv::pt(1.0).sub(x).ln()))
        .sub(lnb)
        .exp()
}

fn clenshaw_iv(coef: &[f64], a: f64, b: f64, x: Iv) -> Iv {
    let t = Iv::pt(2.0).mul(x).sub(Iv::pt(a + b)).div(Iv::pt(b - a));
    let (mut b1, mut b2) = (Iv::pt(0.0), Iv::pt(0.0));
    for k in (1..coef.len()).rev() {
        let tmp = Iv::pt(2.0).mul(t).mul(b1).sub(b2).add(Iv::pt(coef[k]));
        b2 = b1;
        b1 = tmp;
    }
    t.mul(b1).sub(b2).add(Iv::pt(coef[0]))
}
fn deriv_coef(coef: &[f64], a: f64, b: f64) -> Vec<f64> {
    // derivada Chebyshev en t, escalada dt/dx=2/(b-a)
    let n = coef.len() - 1;
    if n == 0 {
        return vec![0.0];
    }
    let mut d = vec![0.0; n];
    let mut c_next = 0.0;
    let mut c_next2 = 0.0;
    for k in (1..=n).rev() {
        let v = 2.0 * k as f64 * coef[k] + c_next2;
        if k - 1 >= 1 {
            d[k - 1] = v;
        } else {
            d[0] = v / 2.0;
        }
        c_next2 = c_next;
        c_next = v;
    }
    let s = 2.0 / (b - a);
    d.iter().map(|v| v * s).collect()
}

type Jet = Vec<Iv>;
fn jet_mul(a: &Jet, b: &Jet) -> Jet {
    let n = a.len();
    let mut c = vec![Iv::pt(0.0); n];
    for i in 0..n {
        for j in 0..n - i {
            c[i + j] = c[i + j].add(a[i].mul(b[j]));
        }
    }
    c
}
fn jet_exp(a: &Jet) -> Jet {
    let n = a.len();
    let mut c = vec![Iv::pt(0.0); n];
    c[0] = a[0].exp();
    for k in 1..n {
        let mut s = Iv::pt(0.0);
        for j in 1..=k {
            s = s.add(Iv::pt(j as f64).mul(a[j]).mul(c[k - j]));
        }
        c[k] = s.div(Iv::pt(k as f64));
    }
    c
}
fn deriv_n(coef: &[f64], a: f64, b: f64, n: usize) -> Vec<f64> {
    let mut c = coef.to_vec();
    for _ in 0..n {
        c = deriv_coef(&c, a, b);
    }
    c
}
fn fact(n: usize) -> f64 {
    (1..=n).map(|i| i as f64).product()
}

pub struct CertBeta {
    ok: bool,
    nodos: u64,
    ratio_max: f64,
}
fn certificar_seg(
    seg: &SegmentoGuiado,
    lo: f64,
    hi: f64,
    p: f64,
    q: f64,
    lnb: Iv,
    tol_abs: f64,
    tol_rel: f64,
    depth: u32,
    cert: &mut CertBeta,
) {
    cert.nodos += 1;
    if cert.nodos > 30000 {
        cert.ok = false;
        return;
    }
    let a_iv = Iv { lo, hi };
    let dc = deriv_coef(&seg.coef, seg.a, seg.b);
    let ddc = deriv_coef(&dc, seg.a, seg.b);
    let a0c = 0.5 * (lo + hi);
    let h_iv = a_iv.sub(Iv::pt(a0c));
    let ddp_range = clenshaw_iv(&ddc, seg.a, seg.b, a_iv);
    let dp_range = clenshaw_iv(&dc, seg.a, seg.b, Iv::pt(a0c)).add(ddp_range.mul(h_iv));
    let p_range = clenshaw_iv(&seg.coef, seg.a, seg.b, Iv::pt(a0c)).add(dp_range.mul(h_iv));
    let delta = (tol_abs + tol_rel * p_range.lo.abs().min(p_range.hi.abs())) / (1.0 + tol_rel);
    let tubo = Iv {
        lo: p_range.lo - delta,
        hi: p_range.hi + delta,
    };
    if tubo.lo <= 0.0 || tubo.hi >= 1.0 || p_range.lo <= 0.0 || p_range.hi >= 1.0 {
        if depth < 40 {
            subdiv(seg, lo, hi, p, q, lnb, tol_abs, tol_rel, depth, cert);
        } else {
            cert.ok = false;
        }
        return;
    }
    let m = pdf_iv(tubo, p, q, lnb).lo;
    // Jet residual orden 4 en el centro + resto acotado (Faà di Bruno crudo)
    let a0 = 0.5 * (lo + hi);
    let h = 0.5 * (hi - lo);
    let p0 = clenshaw_iv(&seg.coef, seg.a, seg.b, Iv::pt(a0));
    let mut p_jet: Jet = (0..5)
        .map(|k| {
            clenshaw_iv(
                &deriv_n(&seg.coef, seg.a, seg.b, k),
                seg.a,
                seg.b,
                Iv::pt(a0),
            )
            .div(Iv::pt(fact(k)))
        })
        .collect();
    p_jet[0] = p0;
    let dp_jet: Jet = (0..5)
        .map(|k| {
            clenshaw_iv(
                &deriv_n(&seg.coef, seg.a, seg.b, k + 1),
                seg.a,
                seg.b,
                Iv::pt(a0),
            )
            .div(Iv::pt(fact(k)))
        })
        .collect();
    let l_jet = |x: Iv| -> Jet {
        (0..5)
            .map(|k| {
                if k == 0 {
                    Iv::pt(p - 1.0)
                        .mul(x.ln())
                        .add(Iv::pt(q - 1.0).mul(Iv::pt(1.0).sub(x).ln()))
                        .sub(lnb)
                } else {
                    let sgn = if k % 2 == 1 { 1.0 } else { -1.0 };
                    let t1 = Iv::pt((p - 1.0) * sgn / k as f64)
                        .div((0..k).fold(Iv::pt(1.0), |acc, _| acc.mul(x)));
                    let omx = Iv::pt(1.0).sub(x);
                    let t2 = Iv::pt((q - 1.0) / k as f64)
                        .div((0..k).fold(Iv::pt(1.0), |acc, _| acc.mul(omx)));
                    t1.sub(t2)
                }
            })
            .collect()
    };
    // pdf(p(a)) jet: L(p(a)) por composición vía exp de jet en a:
    // coeficientes de L∘p usando derivadas de L en p0 y jet de p-p0
    let lp = l_jet(p0);
    let mut dp0 = p_jet.clone();
    dp0[0] = Iv::pt(0.0);
    let mut lcomp = vec![Iv::pt(0.0); 5];
    lcomp[0] = lp[0];
    let mut pot = vec![Iv::pt(0.0); 5];
    pot[0] = Iv::pt(1.0);
    for k in 1..5 {
        pot = jet_mul(&pot, &dp0);
        // L^(k)(p0)/k! = lp[k]  (lp ya es coeficiente Taylor)
        for i in 0..5 {
            lcomp[i] = lcomp[i].add(lp[k].mul(pot[i]));
        }
    }
    let pdf_p = jet_exp(&lcomp);
    let rp_jet = jet_mul(&pdf_p, &dp_jet);
    let mut r_jet = vec![Iv::pt(0.0); 5];
    r_jet[0] = inc_beta_iv(p0, p, q, lnb).sub(Iv::pt(a0));
    for k in 1..5 {
        r_jet[k] = rp_jet[k - 1].div(Iv::pt(k as f64));
    }
    r_jet[1] = r_jet[1].sub(Iv::pt(1.0));
    let h_iv = Iv { lo: -h, hi: h };
    let mut r = Iv::pt(0.0);
    let mut hp = Iv::pt(1.0);
    for k in 0..5 {
        r = r.add(r_jet[k].mul(hp));
        hp = hp.mul(h_iv);
    }
    // resto: |(r')_4| h^5 /5 con cotas crudas sup|p^(k)| y L sobre tubo
    let pk: Vec<f64> = (0..6)
        .map(|k| coef_norm(&deriv_n(&seg.coef, seg.a, seg.b, k)))
        .collect();
    let p_jet_b: Jet = (0..5)
        .map(|k| {
            let v = pk[k] / fact(k);
            Iv { lo: -v, hi: v }
        })
        .collect();
    let dp_jet_b: Jet = (0..5)
        .map(|k| {
            let v = pk[k + 1] / fact(k);
            Iv { lo: -v, hi: v }
        })
        .collect();
    let lp_b = l_jet(tubo);
    let mut dp0_b = p_jet_b.clone();
    dp0_b[0] = Iv::pt(0.0);
    let mut lcomp_b = vec![Iv::pt(0.0); 5];
    lcomp_b[0] = lp_b[0];
    let mut pot_b = vec![Iv::pt(0.0); 5];
    pot_b[0] = Iv::pt(1.0);
    for k in 1..5 {
        pot_b = jet_mul(&pot_b, &dp0_b);
        for i in 0..5 {
            lcomp_b[i] = lcomp_b[i].add(lp_b[k].mul(pot_b[i]));
        }
    }
    let rp_b = jet_mul(&jet_exp(&lcomp_b), &dp_jet_b);
    let resto = rp_b[4].sup_abs() * h.powi(5) / 5.0;
    r = r.add(Iv {
        lo: -resto,
        hi: resto,
    });
    // redondeo Clenshaw ejecutado: cota gamma simple con margen
    let red =
        super::aproximacion_intervalos::cota_redondeo_clenshaw_segmento(&seg.coef, seg.a, seg.b); // APROX4
    let ratio = (r.sup_abs() / m + red) / delta;
    if ratio <= 1.0 {
        cert.ratio_max = cert.ratio_max.max(ratio);
    } else if depth < 40 {
        subdiv(seg, lo, hi, p, q, lnb, tol_abs, tol_rel, depth, cert);
    } else {
        cert.ok = false;
    }
}
fn coef_norm(c: &[f64]) -> f64 {
    c.iter().map(|v| v.abs()).sum()
}
fn subdiv(
    seg: &SegmentoGuiado,
    lo: f64,
    hi: f64,
    p: f64,
    q: f64,
    lnb: Iv,
    ta: f64,
    tr: f64,
    depth: u32,
    cert: &mut CertBeta,
) {
    let mid = 0.5 * (lo + hi);
    certificar_seg(seg, lo, mid, p, q, lnb, ta, tr, depth + 1, cert);
    certificar_seg(seg, mid, hi, p, q, lnb, ta, tr, depth + 1, cert);
}

pub fn extraer_serie_newton(fuente: &str) -> Result<Vec<&'static str>, String> {
    let patrones: Vec<(&str, &str)> = vec![
        ("serie_recurrente", "term = term * temp * rx / (p + ai)"),
        (
            "prefactor",
            "(p * pbase.ln() + (q - 1.0) * qbase.ln() - ln_beta).exp() / p",
        ),
        ("simetria_flip", "if flip"),
        ("residuo_newton", "y = x.inc_beta(p, q, ln_beta)"),
        (
            "factor_derivada",
            "(ln_beta + (1.0 - p) * x.ln() + (1.0 - q) * (1.0 - x).ln()).exp()",
        ),
        ("ln_beta_def", "self.ln_gamma().0 + other.ln_gamma().0"),
    ];
    let mut hallados = Vec::new();
    for (nombre, pat) in patrones {
        if fuente.contains(pat) {
            hallados.push(nombre);
        } else {
            return Err(format!("patron ausente: {nombre}"));
        }
    }
    Ok(hallados)
}

/// Propuesta guiada -> AproximacionCertificada (contrato = tol pedida).
pub fn proponer_guiado_aprox<F: Fn(f64) -> f64>(
    f: &F,
    a: f64,
    b: f64,
    tol_abs: f64,
    tol_rel: f64,
    max_segmentos: usize,
) -> Option<AproximacionCertificada> {
    let p = proponer_guiado(f, a, b, tol_abs, tol_rel, max_segmentos)?;
    Some(AproximacionCertificada {
        a,
        b,
        tol_abs,
        tol_rel,
        sondas: p.sondas,
        segmentos: p
            .segmentos
            .iter()
            .map(|s| Segmento {
                a: s.a,
                b: s.b,
                coef: s.coef.clone(),
                err_rejilla: s.est,
                cota: s.est,
            })
            .collect(),
    })
}

/// Flujo unificado DAG: propuesta guiada (sondas ~100x menos que rejilla)
/// + aceptacion solo por certificado intervalar. Reintenta con tol de
/// propuesta mas estricta si el certificado rechaza; sondas acumuladas.
pub fn descubrir_expr_unificado(
    expr: &Expr,
    a: f64,
    b: f64,
    tol_abs: f64,
    tol_rel: f64,
    ulp_libm: u32,
    max_segmentos: usize,
    max_nodos: usize,
) -> (Option<AproximacionCertificada>, CertificadoIntervalar, u64) {
    let mut sondas = 0u64;
    let mut nodos_restantes = max_nodos; // APROX6: presupuesto TOTAL, no por reintento
    let mut ultimo = certificar_aproximacion_expr(
        expr,
        &AproximacionCertificada {
            a,
            b,
            segmentos: vec![],
            tol_abs,
            tol_rel,
            sondas: 0,
        },
        ulp_libm,
        0,
    );
    for factor in [1.0f64, 0.1, 0.01] {
        if let Some(mut ap) = proponer_guiado_aprox(
            &|x| expr.eval_f64(&[x]),
            a,
            b,
            tol_abs * factor,
            tol_rel * factor,
            max_segmentos,
        ) {
            sondas += ap.sondas;
            ap.tol_abs = tol_abs;
            ap.tol_rel = tol_rel;
            if nodos_restantes == 0 {
                break;
            }
            let cert = certificar_aproximacion_expr(expr, &ap, ulp_libm, nodos_restantes);
            nodos_restantes = nodos_restantes.saturating_sub(cert.nodos);
            if cert.acepta {
                return (Some(ap), cert, sondas);
            }
            ultimo = cert;
        }
    }
    (None, ultimo, sondas)
}

/// Beta inversa (familia serie+Newton extraida del fuente): propuesta
/// GUIADA sobre el original suministrado + certificacion residuo->error.
/// ln_beta y su encierro son contrato declarado (condicional: ln_gamma
/// sin cota propia; libm ensanchado 4 unidades s). Sin extraccion
/// exitosa del fuente no hay certificacion (abstencion).
pub struct ResultadoBeta {
    pub aprox: Option<AproximacionCertificada>,
    pub cert_ok: bool,
    pub nodos: u64,
    pub ratio_max: f64,
    pub sondas: u64,
    pub motivo: &'static str,
}
pub fn descubrir_beta_inversa_guiada<F: Fn(f64) -> f64>(
    original: &F,
    fuente: &str,
    p: f64,
    q: f64,
    ln_beta: f64,
    a: f64,
    b: f64,
    tol_rel: f64,
) -> ResultadoBeta {
    let mut r = ResultadoBeta {
        aprox: None,
        cert_ok: false,
        nodos: 0,
        ratio_max: f64::INFINITY,
        sondas: 0,
        motivo: "beta_inversa_deshabilitada_0_2_1_no_garantizada",
    };
    // 0.2.1: el residuo->error usa cotas sin redondeo hacia fuera en
    // varios pasos (delta, tubo, resto, ratio) y un ln_beta supuesto
    // +-2e-15 sin garantia; no se acepta como prueba.
    let _ = (original, fuente, p, q, ln_beta, a, b, tol_rel);
    return r;
    if extraer_serie_newton(fuente).is_err() {
        r.motivo = "extraccion_abstencion";
        return r;
    }
    let (tol_abs, lnb) = (
        tol_rel * 1e-3,
        Iv {
            lo: ln_beta - 2e-15,
            hi: ln_beta + 2e-15,
        },
    );
    for factor in [1.0f64, 0.1, 0.01] {
        let prop = match proponer_guiado(original, a, b, tol_abs * factor, tol_rel * factor, 256) {
            Some(v) => v,
            None => continue,
        };
        r.sondas += prop.sondas;
        let mut cert = CertBeta {
            ok: true,
            nodos: 0,
            ratio_max: 0.0,
        };
        for seg in &prop.segmentos {
            certificar_seg(seg, seg.a, seg.b, p, q, lnb, tol_abs, tol_rel, 0, &mut cert);
        }
        r.nodos = cert.nodos;
        r.ratio_max = cert.ratio_max;
        if cert.ok {
            r.cert_ok = true;
            r.motivo = "aceptada_nivel_a_condicional_guiada";
            r.aprox = Some(AproximacionCertificada {
                a,
                b,
                tol_abs,
                tol_rel,
                sondas: r.sondas,
                segmentos: prop
                    .segmentos
                    .iter()
                    .map(|s| Segmento {
                        a: s.a,
                        b: s.b,
                        coef: s.coef.clone(),
                        err_rejilla: s.est,
                        cota: s.est,
                    })
                    .collect(),
            });
            return r;
        }
    }
    r.motivo = "certificado_rechaza_o_sin_propuesta";
    r
}

/// Inversa puntual derivada de la serie extraida (Newton sobre el
/// encierro intervalar): referencia interna, NO el original nativo.
pub fn inv_serie_newton_punto(a: f64, p: f64, q: f64, ln_beta: f64) -> f64 {
    let lnb = Iv {
        lo: ln_beta - 2e-15,
        hi: ln_beta + 2e-15,
    };
    let (mut lo, mut hi) = (1e-12f64, 1.0 - 1e-12);
    for _ in 0..200 {
        let mid = 0.5 * (lo + hi);
        let iv = inc_beta_iv(Iv::pt(mid), p, q, lnb);
        if 0.5 * (iv.lo + iv.hi) < a {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

// ---------- Detector efectivo unificado (APROX5) ----------
// El detector con puerta usa AHORA la propuesta guiada (antes rejilla en
// detectar_expr_riguroso): finitud -> pre-chequeo jet -> perfilado ->
// rentabilidad RELATIVA sin sondas (APROX10: nodos pagables por
// uso x coste local >= 1000; sin umbral absoluto de ns, que en medicion local
// rechazaba mejoras reales de APROX9) -> propuesta guiada -> nivel A
// intervalar -> speedup >=2x -> amortizacion. Generico sobre cualquier
// DAG univariante; sin reconocedores por funcion. Caja negra: abstencion
// (certificar_caja_negra), nunca certificado por muestras.
fn jet_soportado(e: &Expr) -> bool {
    match e {
        Expr::Var(_) | Expr::Const(_) => true,
        Expr::Un(op, x) => {
            matches!(
                op,
                UnOp::Neg
                    | UnOp::Abs
                    | UnOp::Inv
                    | UnOp::Sqr
                    | UnOp::Sqrt
                    | UnOp::Exp
                    | UnOp::Expm1
                    | UnOp::Log
                    | UnOp::Log1p
                    | UnOp::Sin
                    | UnOp::Cos
                    | UnOp::Tan
                    | UnOp::Atan
                    | UnOp::Tanh
                    | UnOp::Sinh
                    | UnOp::Cosh
                    | UnOp::Asinh
                    | UnOp::Acosh
                    | UnOp::Log2
                    | UnOp::Log10
                    | UnOp::Exp2
            ) && jet_soportado(x)
        }
        Expr::Bin(op, x, y) => {
            !matches!(op, Bin::Beta | Bin::Atan2) && jet_soportado(x) && jet_soportado(y)
        }
    }
}
pub fn detectar_expr_unificado(
    expr: &Expr,
    a: f64,
    b: f64,
    tol_abs: f64,
    tol_rel: f64,
    uso_esperado: u64,
    ulp_libm: u32,
) -> (Option<AproximacionCertificada>, DecisionFlujo) {
    detectar_expr_con_tope(
        expr,
        a,
        b,
        tol_abs,
        tol_rel,
        uso_esperado,
        ulp_libm,
        usize::MAX,
    )
}
/// APROX7: tope duro de nodos por candidata (presupuesto global del
/// flujo de repos). Sin el, detectar_autonomo solo comprobaba
/// restante==0 y una candidata improductiva sobrepasaba el global
/// (medido: global 5.000 -> 36.144 nodos). El tope efectivo es
/// min(presupuesto_nodos(orig,uso), tope).
fn detectar_expr_con_tope(
    expr: &Expr,
    a: f64,
    b: f64,
    tol_abs: f64,
    tol_rel: f64,
    uso_esperado: u64,
    ulp_libm: u32,
    tope_nodos: usize,
) -> (Option<AproximacionCertificada>, DecisionFlujo) {
    let mut d = DecisionFlujo {
        aceptada: false,
        motivo: "sin_evaluar",
        orig_ns: 0.0,
        aprox_ns: 0.0,
        speedup: 0.0,
        sondas_propuesta: 0,
        nodos_certificacion: 0,
        cota_rel_max: f64::INFINITY,
        setup_ms: 0.0,
        amortizacion_evals: f64::INFINITY,
        memoria_bytes: 0,
        segmentos: 0,
        coeficientes: 0,
        ulp_libm_supuesto: ulp_libm,
    };
    if !super::aproximacion::activado() {
        d.motivo = "opt_in_apagado";
        return (None, d);
    }
    if max_var(expr) > 0 {
        d.motivo = "multivariante_no_soportada";
        return (None, d);
    }
    if !jet_soportado(expr) {
        d.motivo = "jet_no_soportado_sin_sondas";
        return (None, d);
    }
    for i in 0..=256 {
        if !expr.eval_f64(&[a + (b - a) * i as f64 / 256.0]).is_finite() {
            d.motivo = "no_finita_en_dominio";
            return (None, d);
        }
    }
    d.orig_ns = super::aproximacion::coste_analitico_expr(expr);
    if !super::aproximacion::rentable_sin_sondas(d.orig_ns, uso_esperado) {
        d.motivo = "no_rentable_relativo_sin_sondas";
        return (None, d);
    }
    let t0 = std::time::Instant::now();
    let (ap, cert, sondas) = descubrir_expr_unificado(
        expr,
        a,
        b,
        tol_abs,
        tol_rel,
        ulp_libm,
        256,
        presupuesto_nodos(d.orig_ns, uso_esperado).min(tope_nodos),
    );
    d.setup_ms = t0.elapsed().as_secs_f64() * 1e3;
    d.sondas_propuesta = sondas;
    d.nodos_certificacion = cert.nodos;
    d.cota_rel_max = cert.cota_rel_max;
    let ap = match ap {
        Some(v) if cert.acepta => v,
        _ => {
            d.motivo = cert.motivo;
            return (None, d);
        }
    };
    d.segmentos = ap.segmentos.len();
    d.coeficientes = ap.coeficientes();
    d.memoria_bytes = d.coeficientes * 8 + d.segmentos * 32;
    d.aprox_ns = super::aproximacion::coste_analitico_aprox(&ap);
    let (sp, amort, rechazo) = super::aproximacion::puerta_determinista(
        d.orig_ns,
        d.aprox_ns,
        super::aproximacion::trabajo_setup(d.sondas_propuesta, d.nodos_certificacion, d.orig_ns),
        uso_esperado,
    );
    d.speedup = sp;
    d.amortizacion_evals = amort;
    if let Some(m) = rechazo {
        d.motivo = m;
        return (None, d);
    }
    d.aceptada = true;
    d.motivo = "aceptada_nivel_a_guiada";
    (Some(ap), d)
}
/// APROX6 limite automatico de coste improductivo: nodos de certificacion
/// que el ahorro esperado puede pagar. Coste/nodo medido APROX5:
/// 400.001 nodos = 27,2 s => ~68 us/nodo; se usa 70 us conservador.
/// Ahorro por eval estimado orig/2 (puerta speedup>=2). Techo duro 60.000
/// (antes 400.000 por reintento, hasta 1,2M); suelo 2.000 para no matar
/// candidatas baratas de certificar. Sin uso declarado: techo duro.
pub fn presupuesto_nodos(orig_ns: f64, uso_esperado: u64) -> usize {
    if uso_esperado == 0 {
        return 60_000;
    }
    let pagables = (uso_esperado as f64 * orig_ns * 0.5 / 70_000.0) as usize;
    pagables.clamp(2_000, 60_000)
}
fn decision_vacia(motivo: &'static str, ulp_libm: u32) -> DecisionFlujo {
    DecisionFlujo {
        aceptada: false,
        motivo,
        orig_ns: 0.0,
        aprox_ns: 0.0,
        speedup: 0.0,
        sondas_propuesta: 0,
        nodos_certificacion: 0,
        cota_rel_max: f64::INFINITY,
        setup_ms: 0.0,
        amortizacion_evals: f64::INFINITY,
        memoria_bytes: 0,
        segmentos: 0,
        coeficientes: 0,
        ulp_libm_supuesto: ulp_libm,
    }
}
/// APROX6 flujo autonomo: el descubridor recibe candidatas sin orden y
/// las procesa por beneficio esperado (orig_ns x uso) descendente bajo un
/// presupuesto global de nodos; agotado este, el resto se abstiene con
/// 0 sondas (motivo presupuesto_global_agotado), sin quemar busqueda.
/// El nombre sigue siendo solo etiqueta: orden y puerta son genericos.
pub fn detectar_autonomo(
    candidatas: &[(&str, Expr, f64, f64)],
    tol: f64,
    uso_esperado: u64,
    ulp_libm: u32,
    presupuesto_global_nodos: usize,
) -> Vec<(String, Option<AproximacionCertificada>, DecisionFlujo)> {
    let mut orden: Vec<usize> = (0..candidatas.len()).collect();
    // perfilado barato previo solo para ordenar (sin sondas de propuesta)
    // Orden determinista por coste analitico (antes perfilar por reloj:
    // el orden, y con el quien consumia el presupuesto global, variaba).
    let coste: Vec<f64> = candidatas
        .iter()
        .map(|(_, e, _, _)| {
            if max_var(e) == 0 && jet_soportado(e) {
                super::aproximacion::coste_analitico_expr(e)
            } else {
                0.0
            }
        })
        .collect();
    orden.sort_by(|&i, &j| {
        coste[j]
            .partial_cmp(&coste[i])
            .unwrap_or(std::cmp::Ordering::Equal)
            .then(i.cmp(&j))
    });
    let mut restante = presupuesto_global_nodos;
    let mut salida: Vec<Option<(String, Option<AproximacionCertificada>, DecisionFlujo)>> =
        (0..candidatas.len()).map(|_| None).collect();
    for i in orden {
        let (n, e, a, b) = &candidatas[i];
        if restante == 0 {
            salida[i] = Some((
                n.to_string(),
                None,
                decision_vacia("presupuesto_global_agotado_sin_sondas", ulp_libm),
            ));
            continue;
        }
        let (ap, d) = detectar_expr_con_tope(e, *a, *b, tol, tol, uso_esperado, ulp_libm, restante);
        restante = restante.saturating_sub(d.nodos_certificacion);
        salida[i] = Some((n.to_string(), ap, d));
    }
    salida.into_iter().map(|v| v.unwrap()).collect()
}
/// Lote generico: misma puerta para cada candidata (nombre solo etiqueta).
pub fn detectar_lote(
    candidatas: &[(&str, Expr, f64, f64)],
    tol: f64,
    uso_esperado: u64,
    ulp_libm: u32,
) -> Vec<(String, Option<AproximacionCertificada>, DecisionFlujo)> {
    candidatas
        .iter()
        .map(|(n, e, a, b)| {
            let (ap, d) = detectar_expr_unificado(e, *a, *b, tol, tol, uso_esperado, ulp_libm);
            (n.to_string(), ap, d)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exp_guiado_certifica_con_pocas_sondas() {
        let e = Expr::Un(Un::Exp, Box::new(Expr::Var(0)));
        let (ap, cert, sondas) =
            descubrir_expr_unificado(&e, -1.0, 1.0, 1e-12, 1e-12, 2, 64, 200_000);
        // 0.2.1: nivel A deshabilitado; propuesta sin aceptacion.
        assert!(ap.is_none() && !cert.acepta, "sondas={sondas}");
    }
    #[test]
    fn detector_jet_no_soportado_sin_sondas() {
        std::env::set_var("HM_CON_APROX_CERT", "1");
        let e = Expr::Un(Un::Erf, Box::new(Expr::Var(0)));
        let (ap, d) = detectar_expr_unificado(&e, -1.0, 1.0, 1e-10, 1e-10, 10_000_000, 2);
        assert!(
            ap.is_none() && d.sondas_propuesta == 0 && d.motivo == "jet_no_soportado_sin_sondas"
        );
    }
    #[test]
    fn extraccion_sin_patrones_se_abstiene() {
        assert!(extraer_serie_newton("fn nada() {}").is_err());
    }
}
