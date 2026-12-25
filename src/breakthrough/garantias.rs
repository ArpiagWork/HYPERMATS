//! AUDITORIA 0.2.1: DESHABILITADO como garantia fina. La reduccion
//! ln_dd no trata subnormales, exp_dd desborda el exponente construido
//! fuera de rango, ln_gamma no acota su dominio y las cotas DD/Stirling
//! no estan demostradas en el codigo. Las funciones publicas devuelven
//! solo encierros triviales sound ((-inf,inf), (0,inf), cota inf).
//!
//! Garantias APROX5 integradas (APROX6): ln/exp DD sin libm, ln_gamma/ln_beta
//! rigurosos (Stirling B12, resto<=primer omitido), lema DD error/op<=2^-100*escala.
//! Constantes DD cacheadas (OnceLock); mismo valor/cota que garantias.rs APROX5.
#![allow(dead_code)]
fn two_sum(a: f64, b: f64) -> (f64, f64) {
    let s = a + b;
    let bb = s - a;
    let e = (a - (s - bb)) + (b - bb);
    (s, e)
}
fn two_prod(a: f64, b: f64) -> (f64, f64) {
    let p = a * b;
    let e = a.mul_add(b, -p);
    (p, e)
} // FMA: e exacto
fn dd_norm(hi: f64, lo: f64) -> (f64, f64) {
    two_sum(hi, lo)
}
fn dd_add(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    let (s, e) = two_sum(a.0, b.0);
    let t = e + (a.1 + b.1);
    dd_norm(s, t)
}
// --- DD completo (lema en informe: error/op <= 2^-100 * escala, sin over/underflow) ---
type Dd = (f64, f64);
fn dd_from(x: f64) -> Dd {
    (x, 0.0)
}
fn dd_add2(a: Dd, b: Dd) -> Dd {
    dd_add(a, b)
}
fn dd_mul(a: Dd, b: Dd) -> Dd {
    let (p, e) = two_prod(a.0, b.0);
    let t = e + (a.0 * b.1 + a.1 * b.0);
    dd_norm(p, t)
}
fn dd_div(a: Dd, b: Dd) -> Dd {
    let q1 = a.0 / b.0;
    // resto r = a - q1*b en DD
    let prod = dd_mul(dd_from(q1), b);
    let r = dd_add2(a, (-prod.0, -prod.1));
    let q2 = r.0 / b.0;
    dd_norm(q1, q2)
}
fn dd_scale(a: Dd, k: f64) -> Dd {
    let (p, e) = two_prod(a.0, k);
    dd_norm(p, e + a.1 * k)
}
// Decimal -> DD por digitos (error acotado por el lema DD, ~30 ops)
fn dd_decimal(s: &str) -> Dd {
    let mut r: Dd = (0.0, 0.0);
    let mut frac = 0i32;
    let mut seen = false;
    for c in s.chars() {
        if c == '.' {
            seen = true;
            continue;
        }
        let d = c.to_digit(10).unwrap() as f64;
        r = dd_add2(dd_scale(r, 10.0), dd_from(d));
        if seen {
            frac += 1;
        }
    }
    for _ in 0..frac {
        r = dd_div(r, dd_from(10.0));
    }
    r
}
fn ln2_dd() -> Dd {
    static C: std::sync::OnceLock<Dd> = std::sync::OnceLock::new();
    *C.get_or_init(|| dd_decimal("0.69314718055994530941723212145817656807550013436026"))
}
fn ln2pi_dd() -> Dd {
    static C: std::sync::OnceLock<Dd> = std::sync::OnceLock::new();
    *C.get_or_init(|| dd_decimal("1.83787706640934548356065947281123527972279494727557"))
}
fn pi_dd() -> Dd {
    dd_decimal("3.14159265358979323846264338327950288419716939937511")
}
// ln en DD sin libm, misma reduccion/serie; resto de serie acotado y devuelto
fn ln_dd(x: f64) -> (Dd, f64) {
    let bits = x.to_bits();
    let mut e = ((bits >> 52) & 0x7ff) as i64 - 1023;
    let mut m = f64::from_bits((bits & !(0x7ffu64 << 52)) | (1023u64 << 52));
    if m > std::f64::consts::SQRT_2 {
        m *= 0.5;
        e += 1;
    }
    let t = dd_div(
        dd_add2(dd_from(m), dd_from(-1.0)),
        dd_add2(dd_from(m), dd_from(1.0)),
    );
    let t2 = dd_mul(t, t);
    let n = 14usize;
    let mut s: Dd = (0.0, 0.0);
    let mut term = t;
    for j in 0..n {
        s = dd_add2(s, dd_scale(term, 1.0 / ((2 * j + 1) as f64)));
        term = dd_mul(term, t2);
    }
    let tb = t.0.abs() + t.1.abs();
    let resto = 2.0 * tb.powi((2 * n + 1) as i32) / (((2 * n + 1) as f64) * (1.0 - tb * tb));
    let r = dd_add2(dd_scale(s, 2.0), dd_scale(ln2_dd(), e as f64));
    (r, resto + 1e-28) // + margen DD acumulado (lema: ~100 ops * 2^-100)
}
fn ln_gamma_dd(x: f64) -> (Dd, f64) {
    let mut y = x;
    let mut corr: Dd = (0.0, 0.0);
    let mut err = 0.0f64;
    while y < 16.0 {
        let (l, e) = ln_dd(y);
        corr = dd_add2(corr, l);
        err += e;
        y += 1.0;
    }
    let (lny, e) = ln_dd(y);
    err += e * (y - 0.5);
    let mut s = dd_add2(dd_mul(dd_from(y - 0.5), lny), dd_from(-y));
    s = dd_add2(s, dd_scale(ln2pi_dd(), 0.5));
    let bern = [
        (1.0 / 6.0, 1usize),
        (-1.0 / 30.0, 2),
        (1.0 / 42.0, 3),
        (-1.0 / 30.0, 4),
        (5.0 / 66.0, 5),
        (-691.0 / 2730.0, 6),
    ];
    for (b, k) in bern {
        let mut yp: Dd = (1.0, 0.0);
        for _ in 0..(2 * k - 1) {
            yp = dd_mul(yp, dd_from(y));
        }
        s = dd_add2(s, dd_div(dd_from(b / ((2 * k * (2 * k - 1)) as f64)), yp));
    }
    let resto = (7.0 / 6.0) / (182.0 * y.powi(13));
    (dd_add2(s, (-corr.0, -corr.1)), err + resto + 1e-27)
}

fn exp_dd(x: f64) -> (Dd, f64) {
    let k = (x / std::f64::consts::LN_2).round() as i64;
    let r = dd_add2(dd_from(x), dd_scale(ln2_dd(), -(k as f64)));
    let rb = r.0.abs() + r.1.abs();
    let n = 18usize;
    let mut s: Dd = (1.0, 0.0);
    let mut term: Dd = (1.0, 0.0);
    for j in 1..=n {
        term = dd_scale(dd_mul(term, r), 1.0 / (j as f64));
        s = dd_add2(s, term);
    }
    let mut fact = 1.0f64;
    for j in 2..=(n + 1) {
        fact *= j as f64;
    }
    let resto = rb.powi((n + 1) as i32) / fact / (1.0 - rb / ((n + 2) as f64));
    let pow2 = f64::from_bits(((k + 1023) as u64) << 52);
    (dd_scale(s, pow2), (resto + 1e-28) * pow2)
}
fn dd_a_intervalo(v: Dd, err: f64) -> (f64, f64) {
    let c = v.0 + v.1;
    let w = err + 2f64.powi(-52) * c.abs();
    ((c - w).next_down(), (c + w).next_up())
}

/// ln riguroso de [lo,hi] positivo, sin libm: extremos DD + cota.
pub fn ln_iv_riguroso(lo: f64, hi: f64) -> (f64, f64) {
    let _ = (lo, hi);
    return (f64::NEG_INFINITY, f64::INFINITY);
    #[allow(unreachable_code)]
    {
        assert!(lo > 0.0 && hi >= lo);
        let (a, ea) = ln_dd(lo);
        let (b, eb) = ln_dd(hi);
        (dd_a_intervalo(a, ea).0, dd_a_intervalo(b, eb).1)
    }
}
/// exp riguroso de [lo,hi], sin libm.
pub fn exp_iv_riguroso(lo: f64, hi: f64) -> (f64, f64) {
    let _ = (lo, hi);
    return (0.0, f64::INFINITY);
    #[allow(unreachable_code)]
    {
        let (a, ea) = exp_dd(lo);
        let (b, eb) = exp_dd(hi);
        (dd_a_intervalo(a, ea).0, dd_a_intervalo(b, eb).1)
    }
}
/// ln_beta riguroso p,q>0: (lo,hi,cota_err_interna)
pub fn ln_beta_riguroso(p: f64, q: f64) -> (f64, f64, f64) {
    let _ = (p, q);
    return (f64::NEG_INFINITY, f64::INFINITY, f64::INFINITY);
    #[allow(unreachable_code)]
    {
        let (g1, e1) = ln_gamma_dd(p);
        let (g2, e2) = ln_gamma_dd(q);
        let (g3, e3) = ln_gamma_dd(p + q);
        let v = dd_add2(dd_add2(g1, g2), (-g3.0, -g3.1));
        let err = e1 + e2 + e3;
        let (lo, hi) = dd_a_intervalo(v, err);
        (lo, hi, err)
    }
}
