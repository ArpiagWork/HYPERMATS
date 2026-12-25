//! AUDITORIA 0.2.1: la aceptacion nivel A esta DESHABILITADA.
//! El jet usa constantes f64 aproximadas como si fueran exactas
//! (log2/log10 via 1/LN_2 y 1/LN_10, exp2 via LN_2), varias cotas de
//! redondeo/conversion suman sin redondeo hacia fuera en todos los
//! pasos, y la ruta real pasaba ulp_libm=4 sin garantia de plataforma
//! (Rust no garantiza ulp de libm). Sin una auditoria formal completa
//! no es un teorema: `certificar_segmento_expr` siempre rechaza y
//! ninguna aproximacion se acepta por esta via. El codigo anterior
//! queda privado como experimento.
//!
//! Certificación rigurosa (nivel A) de aproximaciones de Chebyshev.
//!
//! Sustituye, como criterio de *aceptación*, al certificado experimental
//! rejilla+Lipschitz estimado de `aproximacion::descubrir`, que no es una
//! cota (contraejemplo del pico gaussiano y refutación en StudentsT de
//! APROXIMACIÓN). Aquí `descubrir` solo *propone* coeficientes; la
//! aceptación exige el Taylor-model intervalar de este módulo.
//!
//! Método, por segmento y subintervalo [u,v] (extremos doble-doble exactos
//! al subdividir), m punto f64 del subintervalo, r = p - f:
//!   |r(x)| <= |r(m)| + sum_{k=1..4} |r_k(m)| R^k
//!             + sup_{xi en [u,v]} |r_5(xi)| R^5 + redondeo_Clenshaw,
//! R = max(m-u, v-m), r_k = r^(k)/k!. r(m) por Bernstein (de Casteljau,
//! combinaciones convexas: el ancho no explota como en Clenshaw
//! intervalar), r_k(m) por desplazamiento Taylor del polinomio menos jet
//! AD intervalar puntual de f, r_5 por fórmula Taylor intervalar menos
//! jet AD de f sobre el intervalo. Aceptación solo si
//!   cota <= tol_abs + tol_rel * inf|f([u,v])|
//! (suficiente para todo x del subintervalo, tolerancia mixta correcta).
//! Si no, subdivisión; presupuesto agotado o jet no finito => abstención.
//!
//! Supuestos explícitos (sin ellos no hay teorema):
//! - `ulp_libm`: las elementales de libm usadas en el jet (exp/log/sin/
//!   cos/atan/tanh) yerran <= `ulp_libm` ulp en esta plataforma. Rust no
//!   lo garantiza; el llamante lo declara y queda registrado en el
//!   resultado. sqrt es IEEE correctamente redondeada.
//! - La semántica certificada es la matemática del DAG `Expr`, no el
//!   error propio de evaluarlo en f64 (eso es otro contrato).
//! - Caja negra pura: NO certificable con muestras finitas. Este módulo
//!   se abstiene (`certificar_caja_negra`); special/statrs como caja
//!   negra quedan nivel experimental hasta tener su DAG o una cota de
//!   Lipschitz demostrada externamente. Funciones implícitas (solvers)
//!   tampoco: necesitan jet implícito/Krawczyk (frente separado).
//!
//! Cota de redondeo de Clenshaw ejecutado (lema): con u=2^-53, |t|<=1,
//! B_k = sum_{j>=k} (j-k+1)|c_j| acota |b_k| (pues |U_m(t)|<=m+1), el
//! error local del paso k es <= 4u(2B_{k+1}+B_{k+2}+|c_k|) (tres
//! redondeos con factores (1+u) absorbidos) y se propaga al resultado
//! multiplicado por |U_{k-1}(t)| <= k. El error en t calculado,
//! |t_hat-t| <= 16u, aporta 16u * sum k^2|c_k| (|T_k'|<=k^2). Todo se
//! suma con redondeo hacia arriba y un factor de margen 2.
//!
//! Conversión Chebyshev->monomio/Bernstein en doble-doble: error DD por
//! operación <= 2^-100 por magnitudes operandas, <5000 operaciones,
//! magnitudes intermedias <= 2^(n+3) sum|c|; se ensancha cada coeficiente
//! en 1e-21*sum|c|, holgadamente por encima de esa cota para n<=16.

use super::aproximacion::{descubrir, AproximacionCertificada};
use super::real::{Bin, Expr, Un};

// ---------- Intervalo con redondeo hacia fuera ----------
#[derive(Clone, Copy, Debug)]
pub struct Intervalo {
    pub lo: f64,
    pub hi: f64,
}
fn dn(x: f64) -> f64 {
    x.next_down()
}
fn up(x: f64) -> f64 {
    x.next_up()
}
// APROX4 (redondeo formalizado): supuesto |libm-exacto| <= k*s con
// s=2^(e-52), 2^e<=|computado|<2^(e+1). El widen por pasos heredado no
// cubria hacia abajo en frontera de binada (next_down(1)=1-2^-53 pero
// 1 ulp de [1,2) es 2^-52). El supuesto sigue siendo de plataforma.
fn espaciado_binada(x: f64) -> f64 {
    if x == 0.0 || !x.is_finite() {
        return f64::from_bits(1);
    }
    let e = ((x.abs().to_bits() >> 52) & 0x7ff) as i32 - 1023;
    if e < -1022 {
        f64::from_bits(1)
    } else {
        f64::from_bits(((e - 52 + 1023) as u64) << 52)
    }
}
fn widen(x: f64, ulps: u32) -> Intervalo {
    let d = up(ulps as f64 * espaciado_binada(x));
    Intervalo {
        lo: dn(x - d),
        hi: up(x + d),
    }
}
type I = Intervalo;
impl I {
    fn pt(x: f64) -> I {
        I { lo: x, hi: x }
    }
    fn add(self, o: I) -> I {
        I {
            lo: dn(self.lo + o.lo),
            hi: up(self.hi + o.hi),
        }
    }
    fn sub(self, o: I) -> I {
        I {
            lo: dn(self.lo - o.hi),
            hi: up(self.hi - o.lo),
        }
    }
    fn neg(self) -> I {
        I {
            lo: -self.hi,
            hi: -self.lo,
        }
    }
    fn mul(self, o: I) -> I {
        let p = [
            self.lo * o.lo,
            self.lo * o.hi,
            self.hi * o.lo,
            self.hi * o.hi,
        ];
        I {
            lo: dn(p.iter().cloned().fold(f64::INFINITY, f64::min)),
            hi: up(p.iter().cloned().fold(f64::NEG_INFINITY, f64::max)),
        }
    }
    fn div(self, o: I) -> Option<I> {
        if o.lo <= 0.0 && o.hi >= 0.0 {
            return None;
        }
        Some(self.mul(I {
            lo: dn(1.0 / o.hi),
            hi: up(1.0 / o.lo),
        }))
    }
    fn sup_abs(self) -> f64 {
        self.lo.abs().max(self.hi.abs())
    }
    fn inf_abs(self) -> f64 {
        if self.lo <= 0.0 && self.hi >= 0.0 {
            0.0
        } else {
            self.lo.abs().min(self.hi.abs())
        }
    }
    fn ok(self) -> bool {
        self.lo.is_finite() && self.hi.is_finite() && self.lo <= self.hi
    }
    // Rango de elemental monótona creciente con error libm <= ulp.
    fn mono(self, f: fn(f64) -> f64, ulp: u32) -> I {
        I {
            lo: widen(f(self.lo), ulp).lo,
            hi: widen(f(self.hi), ulp).hi,
        }
    }
    // Rango de elemental 1-Lipschitz: valor en el centro +- semiancho.
    fn lip1(self, f: fn(f64) -> f64, ulp: u32) -> I {
        let mid = self.lo / 2.0 + self.hi / 2.0;
        let hw = up((mid - self.lo).max(self.hi - mid)); // APROX4: mid puede redondear a un extremo
        let c = widen(f(mid), ulp);
        I {
            lo: dn(c.lo - hw),
            hi: up(c.hi + hw),
        }
    }
}

// ---------- Doble-doble (conversiones y extremos exactos) ----------
#[derive(Clone, Copy)]
struct DD {
    hi: f64,
    lo: f64,
}
impl DD {
    fn f(x: f64) -> DD {
        DD { hi: x, lo: 0.0 }
    }
    fn norm(hi: f64, lo: f64) -> DD {
        let s = hi + lo;
        DD {
            hi: s,
            lo: lo - (s - hi),
        }
    }
    fn add(self, o: DD) -> DD {
        let s = self.hi + o.hi;
        let bb = s - self.hi;
        let e = (self.hi - (s - bb)) + (o.hi - bb) + self.lo + o.lo;
        DD::norm(s, e)
    }
    fn mul(self, o: DD) -> DD {
        let p = self.hi * o.hi;
        let e = self.hi.mul_add(o.hi, -p) + self.hi * o.lo + self.lo * o.hi;
        DD::norm(p, e)
    }
    fn div(self, o: DD) -> DD {
        let q1 = self.hi / o.hi;
        let r = self.add(o.mul(DD::f(-q1)));
        let q2 = r.hi / o.hi;
        DD::norm(q1, q2)
    }
    fn a_intervalo(self, err: f64) -> I {
        let c = self.hi + self.lo;
        let mut r = widen(c, 4);
        r.lo = dn(r.lo - err - c.abs() * 1e-28);
        r.hi = up(r.hi + err + c.abs() * 1e-28);
        r
    }
}
fn binom(n: usize, k: usize) -> f64 {
    let (mut r, k) = (1.0f64, k.min(n - k));
    for i in 0..k {
        r = r * (n - i) as f64 / (i + 1) as f64;
    }
    r
}
fn mono_dd(coef: &[f64]) -> Vec<DD> {
    let n = coef.len() - 1;
    let mut mono = vec![DD::f(0.0); n + 1];
    let (mut t0, mut t1) = (vec![DD::f(1.0)], vec![DD::f(0.0), DD::f(1.0)]);
    for k in 0..=n {
        let tk = if k == 0 { &t0 } else { &t1 };
        for (j, c) in tk.iter().enumerate() {
            mono[j] = mono[j].add(DD::f(coef[k]).mul(*c));
        }
        if k >= 1 && k < n {
            let mut t2 = vec![DD::f(0.0); k + 2];
            for j in 0..t1.len() {
                t2[j + 1] = t2[j + 1].add(DD::f(2.0).mul(t1[j]));
            }
            for j in 0..t0.len() {
                t2[j] = t2[j].add(DD::f(-1.0).mul(t0[j]));
            }
            t0 = t1;
            t1 = t2;
        }
    }
    mono
}
// APROX4: cota dinamica que sigue magnitudes de operandos DD
// (la heredada 1e-21*sum|c| no estaba justificada ante cancelacion).
fn binom_conv(n: usize, k: usize) -> f64 {
    binom(n, k)
}
fn err_conv(coef: &[f64]) -> f64 {
    let n = coef.len() - 1;
    let mut t0 = vec![1.0f64];
    let mut t1 = vec![0.0, 1.0];
    let mut mono_mag = vec![0.0f64; n + 1];
    let mut s = 0.0f64;
    for k in 0..=n {
        let tk = if k == 0 { &t0 } else { &t1 };
        for (j, c) in tk.iter().enumerate() {
            let prod = up(coef[k].abs() * c.abs());
            s = up(s + prod + mono_mag[j]);
            mono_mag[j] = up(mono_mag[j] + prod);
        }
        if k >= 1 && k < n {
            let mut t2 = vec![0.0; k + 2];
            for j in 0..t1.len() {
                t2[j + 1] += 2.0 * t1[j].abs();
            }
            for j in 0..t0.len() {
                t2[j] += t0[j].abs();
            }
            t0 = t1;
            t1 = t2;
        }
    }
    let mut mt_mag = vec![0.0f64; n + 1];
    for j in 0..=n {
        for i in 0..=j {
            let prod = up(mono_mag[j] * binom_conv(j, i) * 2f64.powi(i as i32));
            s = up(s + prod + mt_mag[i]);
            mt_mag[i] = up(mt_mag[i] + prod);
        }
    }
    for i in 0..=n {
        let mut acc = 0.0f64;
        for j in 0..=i {
            let prod = up(mt_mag[j] * (binom_conv(i, j) / binom_conv(n, j)));
            s = up(s + prod + acc + mt_mag[j]);
            acc = up(acc + prod);
        }
    }
    up(s * 2f64.powi(-98))
}

fn cheb_a_bernstein(coef: &[f64]) -> Vec<I> {
    // mono_dd/err_conv se calculaban aqui y otra vez en el llamante
    cheb_a_bernstein_con(coef, &mono_dd(coef), err_conv(coef))
}
fn cheb_a_bernstein_con(coef: &[f64], mono: &[DD], err: f64) -> Vec<I> {
    let n = coef.len() - 1;
    let mut mt = vec![DD::f(0.0); n + 1];
    for j in 0..=n {
        for i in 0..=j {
            let c = binom(j, i) * 2f64.powi(i as i32) * if (j - i) % 2 == 0 { 1.0 } else { -1.0 };
            mt[i] = mt[i].add(mono[j].mul(DD::f(c)));
        }
    }
    (0..=n)
        .map(|i| {
            let mut acc = DD::f(0.0);
            for j in 0..=i {
                let frac = DD::f(binom(i, j)).div(DD::f(binom(n, j)));
                acc = acc.add(mt[j].mul(frac));
            }
            acc.a_intervalo(err)
        })
        .collect()
}
fn de_casteljau_mitad(c: &[I]) -> (Vec<I>, Vec<I>) {
    // in-place: antes un Vec nuevo por nivel; misma aritmetica/orden
    let n = c.len() - 1;
    let mut nivel = c.to_vec();
    let (mut izq, mut der) = (Vec::with_capacity(n + 1), Vec::with_capacity(n + 1));
    izq.push(c[0]);
    der.push(c[n]);
    let mut len = n + 1;
    for _ in 0..n {
        for i in 0..len - 1 {
            nivel[i] = nivel[i].add(nivel[i + 1]).mul(I::pt(0.5));
        }
        len -= 1;
        izq.push(nivel[0]);
        der.push(nivel[len - 1]);
    }
    der.reverse();
    (izq, der)
}
fn bernstein_eval(c: &[I], t: I) -> I {
    let mut nivel = c.to_vec();
    let uno_menos = I::pt(1.0).sub(t);
    let mut len = nivel.len();
    while len > 1 {
        for i in 0..len - 1 {
            nivel[i] = uno_menos.mul(nivel[i]).add(t.mul(nivel[i + 1]));
        }
        len -= 1;
    }
    nivel[0]
}
const U_SEG: f64 = f64::EPSILON / 2.0;
pub fn error_t_segmento(a: f64, b: f64) -> f64 {
    let (m, w) = (a.abs().max(b.abs()), b - a);
    if !(w > 0.0) || !m.is_finite() {
        return f64::INFINITY;
    }
    up(2.0 * (U_SEG * (3.0 * m / w + 2.0) + 3.0 * U_SEG))
}
pub fn cota_redondeo_clenshaw_segmento(coef: &[f64], a: f64, b: f64) -> f64 {
    let n = coef.len() - 1;
    let e_t = error_t_segmento(a, b);
    let q = 1.0f64.max(1.0 + e_t);
    let bnd = |k: usize| -> f64 {
        (k..=n)
            .map(|j| up((j - k + 1) as f64 * coef[j].abs() * q.powi((j - k) as i32)))
            .sum()
    };
    let mut total = 0.0f64;
    for k in 1..=n {
        let local = 4.0 * U_SEG * (2.0 * bnd(k + 1) + bnd(k + 2) + coef[k].abs());
        total = up(total + up(k as f64 * q.powi((k - 1) as i32) * local));
    }
    let deriv: f64 = (0..=n)
        .map(|k| (k * k) as f64 * coef[k].abs() * q.powi(k.saturating_sub(1) as i32))
        .sum();
    total = up(total + up(e_t * deriv));
    total = up(total + up(4.0 * U_SEG * (bnd(1) + bnd(2) + coef[0].abs())));
    up(2.0 * total)
}

/// Cota heredada (segmento [-1,1] implicito); preferir la de segmento.
pub fn cota_redondeo_clenshaw(coef: &[f64]) -> f64 {
    let n = coef.len() - 1;
    let u = f64::EPSILON / 2.0;
    let b = |k: usize| -> f64 { (k..=n).map(|j| (j - k + 1) as f64 * coef[j].abs()).sum() };
    let mut total = 0.0f64;
    for k in 1..=n {
        let local = 4.0 * u * (2.0 * b(k + 1) + b(k + 2) + coef[k].abs());
        total = up(total + up(k as f64 * local));
    }
    let deriv: f64 = (0..=n).map(|k| (k * k) as f64 * coef[k].abs()).sum();
    total = up(total + up(16.0 * u * deriv));
    total = up(total + up(4.0 * u * (b(1) + b(2) + coef[0].abs())));
    up(2.0 * total)
}

// ---------- Jet AD intervalar orden 5 sobre Expr ----------
#[derive(Clone, Copy)]
struct Jet {
    a: [I; 6],
}
impl Jet {
    fn var(x: I) -> Jet {
        let mut a = [I::pt(0.0); 6];
        a[0] = x;
        a[1] = I::pt(1.0);
        Jet { a }
    }
    fn cst(c: f64) -> Jet {
        let mut a = [I::pt(0.0); 6];
        a[0] = I::pt(c);
        Jet { a }
    }
    fn add(self, o: Jet) -> Jet {
        let mut a = [I::pt(0.0); 6];
        for k in 0..6 {
            a[k] = self.a[k].add(o.a[k]);
        }
        Jet { a }
    }
    fn sub(self, o: Jet) -> Jet {
        let mut a = [I::pt(0.0); 6];
        for k in 0..6 {
            a[k] = self.a[k].sub(o.a[k]);
        }
        Jet { a }
    }
    fn neg(self) -> Jet {
        let mut a = [I::pt(0.0); 6];
        for k in 0..6 {
            a[k] = self.a[k].neg();
        }
        Jet { a }
    }
    fn mul(self, o: Jet) -> Jet {
        let mut a = [I::pt(0.0); 6];
        for k in 0..6 {
            let mut acc = I::pt(0.0);
            for i in 0..=k {
                acc = acc.add(self.a[i].mul(o.a[k - i]));
            }
            a[k] = acc;
        }
        Jet { a }
    }
    fn div(self, o: Jet) -> Option<Jet> {
        if o.a[0].lo <= 0.0 && o.a[0].hi >= 0.0 {
            return None;
        }
        let mut a = [I::pt(0.0); 6];
        for k in 0..6 {
            let mut acc = self.a[k];
            for i in 0..k {
                acc = acc.sub(a[i].mul(o.a[k - i]));
            }
            a[k] = acc.div(o.a[0])?;
        }
        Some(Jet { a })
    }
    fn escala(self, c: f64) -> Jet {
        self.mul(Jet::cst(c))
    }
    // y' = phi'(a) a' con recurrencias normalizadas a_k = f^(k)/k!.
    fn exp(self, ulp: u32) -> Jet {
        let mut a = [I::pt(0.0); 6];
        a[0] = self.a[0].mono(f64::exp, ulp);
        for k in 1..6 {
            let mut acc = I::pt(0.0);
            for i in 1..=k {
                acc = acc.add(I::pt(i as f64).mul(self.a[i]).mul(a[k - i]));
            }
            a[k] = acc.div(I::pt(k as f64)).unwrap();
        }
        Jet { a }
    }
    fn log(self, ulp: u32) -> Option<Jet> {
        if self.a[0].lo <= 0.0 {
            return None;
        }
        // y' = a'/a : jet derivada de a es ((k+1) a_{k+1})
        let mut da = [I::pt(0.0); 6];
        for k in 0..5 {
            da[k] = I::pt((k + 1) as f64).mul(self.a[k + 1]);
        }
        let d = Jet { a: da }.div(self)?;
        let mut a = [I::pt(0.0); 6];
        a[0] = self.a[0].mono(f64::ln, ulp);
        for k in 1..6 {
            a[k] = d.a[k - 1].div(I::pt(k as f64)).unwrap();
        }
        Some(Jet { a })
    }
    fn sin_cos(self, ulp: u32) -> (Jet, Jet) {
        let (mut s, mut c) = ([I::pt(0.0); 6], [I::pt(0.0); 6]);
        s[0] = self.a[0].lip1(f64::sin, ulp);
        c[0] = self.a[0].lip1(f64::cos, ulp);
        for k in 1..6 {
            let (mut as_, mut ac) = (I::pt(0.0), I::pt(0.0));
            for i in 1..=k {
                let w = I::pt(i as f64).mul(self.a[i]);
                as_ = as_.add(w.mul(c[k - i]));
                ac = ac.add(w.mul(s[k - i]));
            }
            s[k] = as_.div(I::pt(k as f64)).unwrap();
            c[k] = ac.neg().div(I::pt(k as f64)).unwrap();
        }
        (Jet { a: s }, Jet { a: c })
    }
    fn sqrt(self) -> Option<Jet> {
        if self.a[0].lo < 0.0 {
            return None;
        }
        let mut a = [I::pt(0.0); 6];
        a[0] = self.a[0].mono(f64::sqrt, 1);
        if a[0].lo <= 0.0 {
            return None;
        } // derivada no acotada en 0
        for k in 1..6 {
            let mut acc = self.a[k];
            for i in 1..k {
                acc = acc.sub(a[i].mul(a[k - i]));
            }
            a[k] = acc.div(I::pt(2.0).mul(a[0]))?;
        }
        Some(Jet { a })
    }
    fn atan(self, ulp: u32) -> Option<Jet> {
        let d = Jet::cst(1.0).div(Jet::cst(1.0).add(self.mul(self)))?;
        let mut a = [I::pt(0.0); 6];
        a[0] = self.a[0].lip1(f64::atan, ulp);
        for k in 1..6 {
            a[k] = d.a[k - 1].div(I::pt(k as f64)).unwrap();
        }
        Some(Jet { a })
    }
    fn tanh(self, ulp: u32) -> Jet {
        let mut a = [I::pt(0.0); 6];
        a[0] = self.a[0].lip1(f64::tanh, ulp);
        // y' = (1-y^2) a' : k y_k = sum_i (delta - (y*y)_{k-i}) i a_i... vía
        // coeficientes: (y')_{k-1} = ((1-y^2) * a')_{k-1}
        for k in 1..6 {
            let mut acc = I::pt(0.0);
            for i in 1..=k {
                // coeficiente de (1-y^2) en orden k-i
                let mut q = if k - i == 0 { I::pt(1.0) } else { I::pt(0.0) };
                for j in 0..=(k - i) {
                    q = q.sub(a[j].mul(a[k - i - j]));
                }
                acc = acc.add(q.mul(I::pt(i as f64)).mul(self.a[i]));
            }
            a[k] = acc.div(I::pt(k as f64)).unwrap();
        }
        Jet { a }
    }
    fn ok(self) -> bool {
        self.a.iter().all(|i| i.ok())
    }
}

fn jet_expr(e: &Expr, x: I, ulp: u32) -> Option<Jet> {
    let j = match e {
        Expr::Var(0) => Jet::var(x),
        Expr::Var(_) => return None,
        Expr::Const(c) => {
            if !c.is_finite() {
                return None;
            }
            Jet::cst(*c)
        }
        Expr::Un(op, a) => {
            let ja = jet_expr(a, x, ulp)?;
            match op {
                Un::Neg => ja.neg(),
                Un::Abs => {
                    if ja.a[0].lo >= 0.0 {
                        ja
                    } else if ja.a[0].hi <= 0.0 {
                        ja.neg()
                    } else {
                        return None;
                    }
                }
                Un::Inv => Jet::cst(1.0).div(ja)?,
                Un::Sqr => ja.mul(ja),
                Un::Sqrt => ja.sqrt()?,
                Un::Exp => ja.exp(ulp),
                Un::Expm1 => ja.exp(ulp).sub(Jet::cst(1.0)),
                Un::Log => ja.log(ulp)?,
                Un::Log1p => ja.add(Jet::cst(1.0)).log(ulp)?,
                Un::Sin => ja.sin_cos(ulp).0,
                Un::Cos => ja.sin_cos(ulp).1,
                Un::Tan => {
                    let (s, c) = ja.sin_cos(ulp);
                    s.div(c)?
                }
                Un::Atan => ja.atan(ulp)?,
                Un::Tanh => ja.tanh(ulp),
                // frentes8: atomos nativos via su definicion exacta
                // con jets ya garantizados (aritmetica intervalar
                // sound; la cota puede ser mas ancha que un jet
                // nativo, nunca mas estrecha que lo verdadero).
                Un::Sinh => ja.exp(ulp).sub(ja.neg().exp(ulp)).escala(0.5),
                Un::Cosh => ja.exp(ulp).add(ja.neg().exp(ulp)).escala(0.5),
                Un::Asinh => ja.add(ja.mul(ja).add(Jet::cst(1.0)).sqrt()?).log(ulp)?,
                Un::Acosh => ja.add(ja.mul(ja).sub(Jet::cst(1.0)).sqrt()?).log(ulp)?,
                Un::Log2 => ja.log(ulp)?.escala(1.0 / std::f64::consts::LN_2),
                Un::Log10 => ja.log(ulp)?.escala(1.0 / std::f64::consts::LN_10),
                Un::Exp2 => ja.escala(std::f64::consts::LN_2).exp(ulp),
                // Sin extensión intervalar implementada: abstención,
                // nunca aproximación forzada ni certificado falso.
                _ => return None,
            }
        }
        Expr::Bin(op, a, b) => {
            let (ja, jb) = (jet_expr(a, x, ulp)?, jet_expr(b, x, ulp)?);
            match op {
                Bin::Add => ja.add(jb),
                Bin::Sub => ja.sub(jb),
                Bin::Mul => ja.mul(jb),
                Bin::Div => ja.div(jb)?,
                Bin::Max => {
                    if ja.a[0].lo >= jb.a[0].hi {
                        ja
                    } else if jb.a[0].lo >= ja.a[0].hi {
                        jb
                    } else {
                        return None;
                    }
                }
                Bin::Min => {
                    if ja.a[0].hi <= jb.a[0].lo {
                        ja
                    } else if jb.a[0].hi <= ja.a[0].lo {
                        jb
                    } else {
                        return None;
                    }
                }
                Bin::Hypot => ja.mul(ja).add(jb.mul(jb)).sqrt()?,
                Bin::Pow => {
                    if let Expr::Const(c) = **b {
                        if c == c.trunc() && c.abs() <= 16.0 {
                            let mut r = Jet::cst(1.0);
                            for _ in 0..(c.abs() as usize) {
                                r = r.mul(ja);
                            }
                            if c < 0.0 {
                                Jet::cst(1.0).div(r)?
                            } else {
                                r
                            }
                        } else if ja.a[0].lo > 0.0 {
                            ja.log(ulp)?.escala(c).exp(ulp)
                        } else {
                            return None;
                        }
                    } else if ja.a[0].lo > 0.0 {
                        jb.mul(ja.log(ulp)?).exp(ulp)
                    } else {
                        return None;
                    }
                }
                Bin::Beta | Bin::Atan2 => return None,
            }
        }
    };
    if j.ok() {
        Some(j)
    } else {
        None
    }
}

// Cinta aplanada del DAG: jet_expr recursivo por nodo y subintervalo
// (2 jets por celda: intervalo y puntual). Misma aritmetica Jet por
// nodo en el mismo orden => cotas bit-identicas; buffers reutilizados.
#[derive(Clone, Copy)]
enum NodoJet {
    Var(u8),
    Const(f64),
    Un(Un, usize),
    Bin(Bin, usize, usize),
}
struct CintaJet {
    nodos: Vec<NodoJet>,
}
fn aplanar_jet(e: &Expr) -> CintaJet {
    fn rec(e: &Expr, out: &mut Vec<NodoJet>) -> usize {
        match e {
            Expr::Var(i) => {
                out.push(NodoJet::Var(*i));
                out.len() - 1
            }
            Expr::Const(c) => {
                out.push(NodoJet::Const(*c));
                out.len() - 1
            }
            Expr::Un(op, a) => {
                let i = rec(a, out);
                out.push(NodoJet::Un(*op, i));
                out.len() - 1
            }
            Expr::Bin(op, a, b) => {
                let i = rec(a, out);
                let j = rec(b, out);
                out.push(NodoJet::Bin(*op, i, j));
                out.len() - 1
            }
        }
    }
    let mut nodos = Vec::new();
    rec(e, &mut nodos);
    CintaJet { nodos }
}
impl CintaJet {
    fn jet(&self, x: I, ulp: u32, buf: &mut Vec<Option<Jet>>) -> Option<Jet> {
        if buf.len() < self.nodos.len() {
            buf.resize(self.nodos.len(), None);
        }
        for (k, n) in self.nodos.iter().enumerate() {
            let j = match *n {
                NodoJet::Var(0) => Some(Jet::var(x)),
                NodoJet::Var(_) => None,
                NodoJet::Const(c) => {
                    if c.is_finite() {
                        Some(Jet::cst(c))
                    } else {
                        None
                    }
                }
                NodoJet::Un(op, i) => match buf[i] {
                    None => None,
                    Some(ja) => match op {
                        Un::Neg => Some(ja.neg()),
                        Un::Abs => {
                            if ja.a[0].lo >= 0.0 {
                                Some(ja)
                            } else if ja.a[0].hi <= 0.0 {
                                Some(ja.neg())
                            } else {
                                None
                            }
                        }
                        Un::Inv => Jet::cst(1.0).div(ja),
                        Un::Sqr => Some(ja.mul(ja)),
                        Un::Sqrt => ja.sqrt(),
                        Un::Exp => Some(ja.exp(ulp)),
                        Un::Expm1 => Some(ja.exp(ulp).sub(Jet::cst(1.0))),
                        Un::Log => ja.log(ulp),
                        Un::Log1p => ja.add(Jet::cst(1.0)).log(ulp),
                        Un::Sin => Some(ja.sin_cos(ulp).0),
                        Un::Cos => Some(ja.sin_cos(ulp).1),
                        Un::Tan => {
                            let (sn, cs) = ja.sin_cos(ulp);
                            sn.div(cs)
                        }
                        Un::Atan => ja.atan(ulp),
                        Un::Tanh => Some(ja.tanh(ulp)),
                        Un::Sinh => Some(ja.exp(ulp).sub(ja.neg().exp(ulp)).escala(0.5)),
                        Un::Cosh => Some(ja.exp(ulp).add(ja.neg().exp(ulp)).escala(0.5)),
                        Un::Asinh => match ja.mul(ja).add(Jet::cst(1.0)).sqrt() {
                            Some(r) => ja.add(r).log(ulp),
                            None => None,
                        },
                        Un::Acosh => match ja.mul(ja).sub(Jet::cst(1.0)).sqrt() {
                            Some(r) => ja.add(r).log(ulp),
                            None => None,
                        },
                        Un::Log2 => ja.log(ulp).map(|j| j.escala(1.0 / std::f64::consts::LN_2)),
                        Un::Log10 => ja.log(ulp).map(|j| j.escala(1.0 / std::f64::consts::LN_10)),
                        Un::Exp2 => Some(ja.escala(std::f64::consts::LN_2).exp(ulp)),
                        _ => None,
                    },
                },
                NodoJet::Bin(op, i, jj) => match (buf[i], buf[jj]) {
                    (Some(ja), Some(jb)) => match op {
                        Bin::Add => Some(ja.add(jb)),
                        Bin::Sub => Some(ja.sub(jb)),
                        Bin::Mul => Some(ja.mul(jb)),
                        Bin::Div => ja.div(jb),
                        Bin::Max => {
                            if ja.a[0].lo >= jb.a[0].hi {
                                Some(ja)
                            } else if jb.a[0].lo >= ja.a[0].hi {
                                Some(jb)
                            } else {
                                None
                            }
                        }
                        Bin::Min => {
                            if ja.a[0].hi <= jb.a[0].lo {
                                Some(ja)
                            } else if jb.a[0].hi <= ja.a[0].lo {
                                Some(jb)
                            } else {
                                None
                            }
                        }
                        Bin::Hypot => ja.mul(ja).add(jb.mul(jb)).sqrt(),
                        Bin::Pow => {
                            if let NodoJet::Const(c) = self.nodos[jj] {
                                if c == c.trunc() && c.abs() <= 16.0 {
                                    let mut r = Jet::cst(1.0);
                                    for _ in 0..(c.abs() as usize) {
                                        r = r.mul(ja);
                                    }
                                    if c < 0.0 {
                                        Jet::cst(1.0).div(r)
                                    } else {
                                        Some(r)
                                    }
                                } else if ja.a[0].lo > 0.0 {
                                    match ja.log(ulp) {
                                        Some(l) => Some(l.escala(c).exp(ulp)),
                                        None => None,
                                    }
                                } else {
                                    None
                                }
                            } else if ja.a[0].lo > 0.0 {
                                match ja.log(ulp) {
                                    Some(l) => Some(jb.mul(l).exp(ulp)),
                                    None => None,
                                }
                            } else {
                                None
                            }
                        }
                        Bin::Beta | Bin::Atan2 => None,
                    },
                    _ => None,
                },
            };
            buf[k] = match j {
                Some(j) if j.ok() => Some(j),
                _ => None,
            };
        }
        buf[self.nodos.len() - 1]
    }
}

// ---------- Certificador ----------
#[derive(Clone, Debug)]
pub struct CertificadoIntervalar {
    pub acepta: bool,
    pub motivo: &'static str,
    /// Máxima cota/límite entre subintervalos aceptados (<=1 si acepta).
    pub cota_rel_max: f64,
    pub nodos: usize,
    pub ulp_libm_supuesto: u32,
}
fn rechazo(motivo: &'static str, nodos: usize, ulp: u32) -> CertificadoIntervalar {
    CertificadoIntervalar {
        acepta: false,
        motivo,
        cota_rel_max: f64::INFINITY,
        nodos,
        ulp_libm_supuesto: ulp,
    }
}
fn add_up(a: f64, b: f64) -> f64 {
    up(a + b)
}
fn mul_up(a: f64, b: f64) -> f64 {
    up(a * b)
}
#[allow(dead_code)] // referencia: radio_pow precomputado lo sustituye
fn pow_up(a: f64, k: usize) -> f64 {
    let mut r = 1.0;
    for _ in 0..k {
        r = mul_up(r, a);
    }
    r
}

/// DESHABILITADO en 0.2.1: siempre rechaza (ver cabecera del modulo).
pub fn certificar_segmento_expr(
    _expr: &Expr,
    _coef: &[f64],
    _a: f64,
    _b: f64,
    _tol_abs: f64,
    _tol_rel: f64,
    _ulp_libm: u32,
    _max_nodos: usize,
) -> CertificadoIntervalar {
    rechazo("nivel_a_deshabilitado_0_2_1_no_garantizado", 0, _ulp_libm)
}

/// Experimento anterior. NO usar como certificado.
#[allow(dead_code)]
fn certificar_segmento_expr_experimental(
    expr: &Expr,
    coef: &[f64],
    a: f64,
    b: f64,
    tol_abs: f64,
    tol_rel: f64,
    ulp_libm: u32,
    max_nodos: usize,
) -> CertificadoIntervalar {
    if coef.is_empty() || coef.len() > 17 || !(a < b) || tol_abs < 0.0 || tol_rel < 0.0 {
        return rechazo("entrada_invalida", 0, ulp_libm);
    }
    let n = coef.len() - 1;
    let mono = mono_dd(coef);
    let err = err_conv(coef);
    let bern = cheb_a_bernstein_con(coef, &mono, err);
    // cinta solo si el DAG es grande; en DAG pequeno la recursion
    // directa es comparable o mejor (medido en certificacion)
    let cinta = if expr.size() > 8 {
        Some(aplanar_jet(expr))
    } else {
        None
    };
    let mut buf_jet: Vec<Option<Jet>> = Vec::new();
    // binom(j,k) precomputado una vez (mismos valores f64 que binom())
    let binom_tab: Vec<Vec<f64>> = (0..=n)
        .map(|j| (0..=5.min(j)).map(|k| binom(j, k)).collect())
        .collect();
    let mono_i: Vec<I> = mono.iter().map(|d| d.a_intervalo(err)).collect();
    let red = cota_redondeo_clenshaw_segmento(coef, a, b); // APROX4
                                                           // alpha = 2/(b-a) intervalar (t = alpha*(x-m) + beta_m)
    let denom = I::pt(b).sub(I::pt(a));
    let alpha = match I::pt(2.0).div(denom) {
        Some(v) => v,
        None => return rechazo("segmento_degenerado", 0, ulp_libm),
    };
    let mut pila: Vec<(DD, DD, Vec<I>)> = vec![(DD::f(a), DD::f(b), bern)];
    let (mut cota_rel_max, mut nodos) = (0.0f64, 0usize);
    while let Some((u, v, bp)) = pila.pop() {
        nodos += 1;
        if nodos > max_nodos {
            return rechazo("presupuesto_nodos", nodos, ulp_libm);
        }
        let x = I {
            lo: dn(u.hi + u.lo),
            hi: up(v.hi + v.lo),
        };
        let m_dd = u.add(v).mul(DD::f(0.5));
        let m = m_dd.hi + m_dd.lo;
        let ancho = v.add(u.mul(DD::f(-1.0)));
        let subdividir = |pila: &mut Vec<(DD, DD, Vec<I>)>| {
            let (b1, b2) = de_casteljau_mitad(&bp);
            pila.push((u, m_dd, b1));
            pila.push((m_dd, v, b2));
        };
        let fj = match match &cinta {
            Some(ct) => ct.jet(x, ulp_libm, &mut buf_jet),
            None => jet_expr(expr, x, ulp_libm),
        } {
            Some(j) => j,
            None => {
                if ancho.hi < 1e-13 * (1.0 + u.hi.abs()) {
                    return rechazo("jet_no_finito_o_no_soportado", nodos, ulp_libm);
                }
                subdividir(&mut pila);
                continue;
            }
        };
        let fm = match match &cinta {
            Some(ct) => ct.jet(I::pt(m), ulp_libm, &mut buf_jet),
            None => jet_expr(expr, I::pt(m), ulp_libm),
        } {
            Some(j) => j,
            None => return rechazo("jet_puntual_no_soportado", nodos, ulp_libm),
        };
        // r(m): Bernstein en s=(m-u)/(v-u) (DD) menos f(m) jet puntual.
        let s = DD::f(m).add(u.mul(DD::f(-1.0))).div(ancho).a_intervalo(0.0);
        let r_m = bernstein_eval(&bp, s).sub(fm.a[0]);
        // R = max(m-u, v-m) hacia arriba.
        let r_izq = DD::f(m).add(u.mul(DD::f(-1.0)));
        let r_der = v.add(DD::f(-m));
        let radio = up((r_izq.hi + r_izq.lo).max(r_der.hi + r_der.lo));
        // beta = t(m) = (2m-a-b)/(b-a) intervalar.
        let beta = match I::pt(2.0 * m).sub(I::pt(a)).sub(I::pt(b)).div(denom) {
            Some(vv) => vv,
            None => return rechazo("segmento_degenerado", nodos, ulp_libm),
        };
        let mut cota = add_up(r_m.sup_abs(), red);
        // Potencias precomputadas por celda: misma secuencia de mul
        // intervalar que recalcularlas por (j,k) => valores identicos.
        let mut alpha_pow = [I::pt(1.0); 6];
        for k in 1..6 {
            alpha_pow[k] = alpha_pow[k - 1].mul(alpha);
        }
        let mut beta_pow = [I::pt(1.0); 18];
        for k in 1..18 {
            beta_pow[k] = beta_pow[k - 1].mul(beta);
        }
        let mut radio_pow = [1.0f64; 6];
        for k in 1..6 {
            radio_pow[k] = mul_up(radio_pow[k - 1], radio);
        }
        // r_k(m), k=1..4: desplazamiento Taylor del polinomio menos jet f.
        for k in 1..=4usize {
            // tambien k>n: derivadas de f no omitibles (MiniSol)
            let mut bk = I::pt(0.0);
            for j in k..=n {
                bk = bk.add(
                    mono_i[j]
                        .mul(I::pt(binom_tab[j][k]))
                        .mul(alpha_pow[k])
                        .mul(beta_pow[j - k]),
                );
            }
            cota = add_up(cota, mul_up(bk.sub(fm.a[k]).sup_abs(), radio_pow[k]));
        }
        // Resto: sup |r_5(xi)|, xi en [u,v].
        let xi_m = I {
            lo: dn(u.hi + u.lo - m),
            hi: up(v.hi + v.lo - m),
        };
        let t_xi = alpha.mul(xi_m).add(beta);
        let mut p5 = I::pt(0.0);
        let mut t_pow = [I::pt(1.0); 13];
        for k in 1..13 {
            t_pow[k] = t_pow[k - 1].mul(t_xi);
        }
        for j in 5..=n {
            p5 = p5.add(
                mono_i[j]
                    .mul(I::pt(binom_tab[j][5]))
                    .mul(alpha_pow[5])
                    .mul(t_pow[j - 5]),
            );
        }
        cota = add_up(cota, mul_up(p5.sub(fj.a[5]).sup_abs(), radio_pow[5]));
        // Límite con redondeo hacia abajo (suficiente para todo x).
        let limite = dn(tol_abs + dn(tol_rel * fj.a[0].inf_abs()));
        if limite > 0.0 && cota <= limite {
            cota_rel_max = cota_rel_max.max(up(cota / limite));
        } else if ancho.hi < 1e-15 * (1.0 + u.hi.abs()) {
            return rechazo("cota_no_alcanza_tolerancia", nodos, ulp_libm);
        } else {
            subdividir(&mut pila);
        }
    }
    CertificadoIntervalar {
        acepta: true,
        motivo: "aceptada_intervalar_experimental_no_prueba",
        cota_rel_max,
        nodos,
        ulp_libm_supuesto: ulp_libm,
    }
}

/// Certifica todos los segmentos de una aproximación propuesta.
pub fn certificar_aproximacion_expr(
    expr: &Expr,
    ap: &AproximacionCertificada,
    ulp_libm: u32,
    max_nodos: usize,
) -> CertificadoIntervalar {
    let (mut cota_rel_max, mut nodos) = (0.0f64, 0usize);
    for seg in &ap.segmentos {
        let c = certificar_segmento_expr(
            expr,
            &seg.coef,
            seg.a,
            seg.b,
            ap.tol_abs,
            ap.tol_rel,
            ulp_libm,
            max_nodos.saturating_sub(nodos),
        );
        nodos += c.nodos;
        if !c.acepta {
            return CertificadoIntervalar { nodos, ..c };
        }
        cota_rel_max = cota_rel_max.max(c.cota_rel_max);
    }
    CertificadoIntervalar {
        acepta: true,
        motivo: "aceptada_intervalar_experimental_no_prueba",
        cota_rel_max,
        nodos,
        ulp_libm_supuesto: ulp_libm,
    }
}

/// Caja negra: imposible certificar con muestras finitas. Abstención
/// explícita para eliminar la certificación falsa del nivel experimental.
pub fn certificar_caja_negra() -> CertificadoIntervalar {
    rechazo(
        "caja_negra_no_certificable_sin_dag_ni_lipschitz_demostrada",
        0,
        0,
    )
}

pub(crate) fn max_var(e: &Expr) -> i32 {
    match e {
        Expr::Var(i) => *i as i32,
        Expr::Const(_) => -1,
        Expr::Un(_, x) => max_var(x),
        Expr::Bin(_, x, y) => max_var(x).max(max_var(y)),
    }
}

/// Flujo efectivo: la propuesta experimental (rejilla) propone con
/// tolerancias cada vez más estrictas; solo acepta el certificado
/// intervalar. Devuelve también las sondas de propuesta consumidas.
pub fn descubrir_expr_riguroso(
    expr: &Expr,
    a: f64,
    b: f64,
    tol_abs: f64,
    tol_rel: f64,
    ulp_libm: u32,
    max_segmentos: usize,
    max_nodos: usize,
) -> (Option<AproximacionCertificada>, CertificadoIntervalar, u64) {
    if max_var(expr) > 0 {
        return (None, rechazo("multivariante_no_soportada", 0, ulp_libm), 0);
    }
    let mut sondas = 0u64;
    let mut ultimo = rechazo("sin_propuesta", 0, ulp_libm);
    for factor in [1.0f64, 0.1, 0.01, 0.001] {
        let propuesta = descubrir(
            |x| expr.eval_f64(&[x]),
            a,
            b,
            tol_abs * factor,
            tol_rel * factor,
            max_segmentos,
        );
        let mut ap = match propuesta {
            Some(v) => v,
            None => continue,
        };
        sondas += ap.sondas;
        // El contrato certificado es la tolerancia pedida, no la de propuesta.
        ap.tol_abs = tol_abs;
        ap.tol_rel = tol_rel;
        let cert = certificar_aproximacion_expr(expr, &ap, ulp_libm, max_nodos);
        if cert.acepta {
            return (Some(ap), cert, sondas);
        }
        ultimo = cert;
    }
    (None, ultimo, sondas)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn var() -> Expr {
        Expr::Var(0)
    }
    #[test]
    fn exp_certifica_riguroso() {
        // 0.2.1: nivel A deshabilitado; debe abstenerse siempre.
        let e = Expr::Un(Un::Exp, Box::new(var()));
        let (ap, cert, _) = descubrir_expr_riguroso(&e, -1.0, 1.0, 1e-12, 1e-12, 2, 64, 200_000);
        assert!(ap.is_none() && !cert.acepta);
        assert_eq!(cert.motivo, "nivel_a_deshabilitado_0_2_1_no_garantizado");
    }
    #[test]
    fn pico_no_se_certifica_con_propuesta_de_exp() {
        // f = exp(x) + 1e-6 exp(-((x-0.0005)/1e-5)^2): la propuesta para
        // exp sola debe ser RECHAZADA contra este DAG (error real 1e-6).
        let z = Expr::Bin(
            Bin::Mul,
            Box::new(Expr::Bin(
                Bin::Sub,
                Box::new(var()),
                Box::new(Expr::Const(0.0005)),
            )),
            Box::new(Expr::Const(1.0 / 1e-5)),
        );
        let pico = Expr::Bin(
            Bin::Add,
            Box::new(Expr::Un(Un::Exp, Box::new(var()))),
            Box::new(Expr::Bin(
                Bin::Mul,
                Box::new(Expr::Const(1e-6)),
                Box::new(Expr::Un(
                    Un::Exp,
                    Box::new(Expr::Un(Un::Neg, Box::new(Expr::Un(Un::Sqr, Box::new(z))))),
                )),
            )),
        );
        let propuesta = descubrir(|x: f64| x.exp(), -1.0, 1.0, 1e-10, 1e-10, 64).unwrap();
        let cert = certificar_aproximacion_expr(&pico, &propuesta, 2, 20_000);
        assert!(!cert.acepta);
    }
    #[test]
    fn cinta_jet_bit_identica_a_recursion() {
        let v = Expr::Var(0);
        let c = |x: f64| Expr::Const(x);
        let un = |o: Un, a: Expr| Expr::Un(o, Box::new(a));
        let bin = |o: Bin, a: Expr, b: Expr| Expr::Bin(o, Box::new(a), Box::new(b));
        let exprs = vec![
            un(
                Un::Exp,
                bin(Bin::Add, un(Un::Sin, v.clone()), un(Un::Sqr, v.clone())),
            ),
            bin(Bin::Pow, bin(Bin::Add, v.clone(), c(2.0)), c(1.5)),
            bin(Bin::Pow, bin(Bin::Add, v.clone(), c(2.0)), c(-2.0)),
            bin(Bin::Hypot, v.clone(), c(0.5)),
            un(Un::Log, bin(Bin::Add, un(Un::Sqr, v.clone()), c(0.3))),
            un(Un::Tan, bin(Bin::Mul, c(0.5), v.clone())),
            bin(
                Bin::Div,
                un(Un::Exp, v.clone()),
                bin(Bin::Add, v.clone(), c(2.0)),
            ),
        ];
        for e in &exprs {
            let cinta = aplanar_jet(e);
            for x in [
                I { lo: -0.9, hi: 0.7 },
                I::pt(0.25),
                I { lo: 0.1, hi: 0.11 },
            ] {
                let mut buf = Vec::new();
                let a = jet_expr(e, x, 2);
                let b = cinta.jet(x, 2, &mut buf);
                match (a, b) {
                    (None, None) => {}
                    (Some(p), Some(q)) => {
                        for k in 0..6 {
                            assert_eq!(
                                (p.a[k].lo.to_bits(), p.a[k].hi.to_bits()),
                                (q.a[k].lo.to_bits(), q.a[k].hi.to_bits())
                            );
                        }
                    }
                    _ => panic!("jet cinta difiere de recursion"),
                }
            }
        }
    }
    #[test]
    fn caja_negra_se_abstiene() {
        assert!(!certificar_caja_negra().acepta);
    }
}

// ---------- Flujo efectivo (APROX3) ----------
// Detector conectado: perfilado -> propuesta experimental -> SOLO acepta
// certificado intervalar nivel A -> speedup medido -> amortizacion.
// La propuesta rejilla+Lipschitz nunca acepta por si sola.
#[derive(Clone, Debug)]
pub struct DecisionFlujo {
    pub aceptada: bool,
    pub motivo: &'static str,
    pub orig_ns: f64,
    pub aprox_ns: f64,
    pub speedup: f64,
    pub sondas_propuesta: u64,
    pub nodos_certificacion: usize,
    pub cota_rel_max: f64,
    pub setup_ms: f64,
    pub amortizacion_evals: f64,
    pub memoria_bytes: usize,
    pub segmentos: usize,
    pub coeficientes: usize,
    pub ulp_libm_supuesto: u32,
}
pub fn detectar_expr_riguroso(
    expr: &Expr,
    a: f64,
    b: f64,
    tol_abs: f64,
    tol_rel: f64,
    uso_esperado: u64,
    ulp_libm: u32,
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
    let (ap, cert, sondas) =
        descubrir_expr_riguroso(expr, a, b, tol_abs, tol_rel, ulp_libm, 256, 400_000);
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
    d.motivo = "aceptada_intervalar_experimental_no_prueba";
    (Some(ap), d)
}
