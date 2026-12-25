//! Propuesta experimental de aproximacion (opt-in `HM_CON_APROX_CERT=1`).
//! AUDITORIA 0.2.1: la rejilla+Lipschitz estimado NO es un certificado
//! (una cota de Lipschitz estimada desde muestras no acota entre
//! muestras; contraejemplo del pico estrecho). `descubrir` solo propone
//! coeficientes; el nombre historico `AproximacionCertificada` no debe
//! leerse como prueba, y `detectar_expr` ya no acepta por esta via.
//!
//! Mecanismo no trivial frente a LLVM: el motor descubre, solo desde
//! sondas del código original (caja negra), una aproximación de Chebyshev
//! adaptativa por segmentos que sustituye evaluaciones trascendentes o
//! iterativas caras en un dominio declarado. Ninguna fórmula ni coeficiente
//! lo aporta una IA: coeficientes, grado y segmentación salen del ajuste y
//! del certificado. Fuera del dominio el llamante debe usar el original
//! (`eval_or`). Contrato de precisión separado: nunca es equivalencia
//! exacta; solo se acepta si el certificado (rejilla densa + término de
//! Lipschitz del residuo) cumple la tolerancia pedida, y si no, abstención.

#[derive(Clone, Debug)]
pub struct Segmento {
    pub a: f64,
    pub b: f64,
    pub coef: Vec<f64>, // base de Chebyshev en [a,b]
    pub err_rejilla: f64,
    pub cota: f64, // err_rejilla + 2*L*h/2 (L estimada del residuo)
}

#[derive(Clone, Debug)]
pub struct AproximacionCertificada {
    pub a: f64,
    pub b: f64,
    pub segmentos: Vec<Segmento>,
    pub tol_abs: f64,
    pub tol_rel: f64,
    pub sondas: u64,
}

pub fn activado() -> bool {
    std::env::var("HM_CON_APROX_CERT")
        .map(|v| v == "1")
        .unwrap_or(false)
}

fn coef_chebyshev<F: Fn(f64) -> f64>(
    f: &F,
    a: f64,
    b: f64,
    n: usize,
    sondas: &mut u64,
) -> Vec<f64> {
    let (mid, half) = ((a + b) / 2.0, (b - a) / 2.0);
    let mut vals = Vec::with_capacity(n + 1);
    for j in 0..=n {
        let t = (std::f64::consts::PI * j as f64 / n as f64).cos();
        vals.push(f(mid + half * t));
        *sondas += 1;
    }
    let p = |j: usize| if j == 0 || j == n { 2.0 } else { 1.0 };
    (0..=n)
        .map(|k| {
            let s: f64 = (0..=n)
                .map(|j| vals[j] / p(j) * (std::f64::consts::PI * (j * k) as f64 / n as f64).cos())
                .sum();
            2.0 / (n as f64 * p(k)) * s
        })
        .collect()
}

fn eval_coef(coef: &[f64], a: f64, b: f64, x: f64) -> f64 {
    let t = (2.0 * x - a - b) / (b - a);
    // Clenshaw
    let (mut b1, mut b2) = (0.0f64, 0.0f64);
    for k in (1..coef.len()).rev() {
        let tmp = 2.0 * t * b1 - b2 + coef[k];
        b2 = b1;
        b1 = tmp;
    }
    t * b1 - b2 + coef[0]
}

fn certificar<F: Fn(f64) -> f64>(
    f: &F,
    a: f64,
    b: f64,
    coef: &[f64],
    tol_abs: f64,
    tol_rel: f64,
    sondas: &mut u64,
) -> Option<(f64, f64)> {
    const M: usize = 2000;
    let h = (b - a) / M as f64;
    let (mut err_max, mut lip, mut prev) = (0.0f64, 0.0f64, None::<f64>);
    for i in 0..=M {
        let x = a + h * i as f64;
        let y = f(x);
        *sondas += 1;
        if !y.is_finite() {
            return None;
        }
        let r = eval_coef(coef, a, b, x) - y;
        let tol = tol_abs + tol_rel * y.abs();
        err_max = err_max.max(r.abs() / tol); // en unidades de tolerancia
        if let Some(pr) = prev {
            lip = lip.max((r - pr).abs() / h / tol);
        }
        prev = Some(r);
    }
    // Cota entre puntos de rejilla: residuo <= err + L*h/2, con L inflada x2
    // por ser estimada. Todo en unidades de tolerancia; aceptar si <= 1.
    let cota = err_max + 2.0 * lip * h / 2.0;
    if cota <= 1.0 {
        Some((err_max, cota))
    } else {
        None
    }
}

fn descubrir_segmento<F: Fn(f64) -> f64>(
    f: &F,
    a: f64,
    b: f64,
    tol_abs: f64,
    tol_rel: f64,
    profundidad: u32,
    sondas: &mut u64,
) -> Option<Vec<Segmento>> {
    for &n in &[4usize, 6, 8, 10, 12, 16] {
        let coef = coef_chebyshev(f, a, b, n, sondas);
        if coef.iter().any(|c| !c.is_finite()) {
            return None;
        }
        if let Some((err, cota)) = certificar(f, a, b, &coef, tol_abs, tol_rel, sondas) {
            return Some(vec![Segmento {
                a,
                b,
                coef,
                err_rejilla: err,
                cota,
            }]);
        }
    }
    if profundidad == 0 {
        return None; // abstención: no forzar la aproximación
    }
    let m = (a + b) / 2.0;
    let mut izq = descubrir_segmento(f, a, m, tol_abs, tol_rel, profundidad - 1, sondas)?;
    let der = descubrir_segmento(f, m, b, tol_abs, tol_rel, profundidad - 1, sondas)?;
    izq.extend(der);
    Some(izq)
}

/// Descubre la aproximación o se abstiene (`None`). `max_segmentos` acota
/// la memoria (profundidad = log2). El coste de descubrimiento (sondas del
/// original) queda registrado para amortización honesta.
pub fn descubrir<F: Fn(f64) -> f64>(
    f: F,
    a: f64,
    b: f64,
    tol_abs: f64,
    tol_rel: f64,
    max_segmentos: usize,
) -> Option<AproximacionCertificada> {
    if !(a < b) || tol_abs < 0.0 || tol_rel < 0.0 || (tol_abs == 0.0 && tol_rel == 0.0) {
        return None;
    }
    let profundidad = (max_segmentos.max(1) as f64).log2().floor() as u32;
    let mut sondas = 0u64;
    let segmentos = descubrir_segmento(&f, a, b, tol_abs, tol_rel, profundidad, &mut sondas)?;
    Some(AproximacionCertificada {
        a,
        b,
        segmentos,
        tol_abs,
        tol_rel,
        sondas,
    })
}

impl AproximacionCertificada {
    #[inline]
    pub fn eval(&self, x: f64) -> Option<f64> {
        if self.segmentos.len() == 1 {
            let seg = &self.segmentos[0];
            return if (seg.a..=seg.b).contains(&x) {
                Some(eval_coef(&seg.coef, seg.a, seg.b, x))
            } else {
                None
            };
        }
        if !(self.a..=self.b).contains(&x) {
            return None;
        }
        let seg = self
            .segmentos
            .binary_search_by(|s| {
                if x < s.a {
                    std::cmp::Ordering::Greater
                } else if x > s.b {
                    std::cmp::Ordering::Less
                } else {
                    std::cmp::Ordering::Equal
                }
            })
            .ok()
            .map(|i| &self.segmentos[i])?;
        Some(eval_coef(&seg.coef, seg.a, seg.b, x))
    }
    /// Evaluación por lotes: 4 cadenas de Clenshaw entrelazadas para ILP/
    /// autovectorización (régimen de lotes por lotes). Devuelve false si
    /// algún punto cae fuera del dominio (el llamante usa el original).
    pub fn eval_lote(&self, xs: &[f64], out: &mut [f64]) -> bool {
        if xs.len() != out.len() {
            return false;
        }
        let mut i = 0;
        while i + 4 <= xs.len() {
            let mut seg = [None; 4];
            for k in 0..4 {
                let x = xs[i + k];
                if !(self.a..=self.b).contains(&x) {
                    return false;
                }
                seg[k] = self.segmentos.iter().find(|s| (s.a..=s.b).contains(&x));
                if seg[k].is_none() {
                    return false;
                }
            }
            let maxn = seg.iter().map(|s| s.unwrap().coef.len()).max().unwrap();
            let (mut b1, mut b2, mut t) = ([0.0; 4], [0.0; 4], [0.0; 4]);
            for k in 0..4 {
                let s = seg[k].unwrap();
                t[k] = (2.0 * xs[i + k] - s.a - s.b) / (s.b - s.a);
            }
            for j in (1..maxn).rev() {
                for k in 0..4 {
                    let c = seg[k].unwrap().coef.get(j).copied().unwrap_or(0.0);
                    let tmp = 2.0 * t[k] * b1[k] - b2[k] + c;
                    b2[k] = b1[k];
                    b1[k] = tmp;
                }
            }
            for k in 0..4 {
                out[i + k] = t[k] * b1[k] - b2[k] + seg[k].unwrap().coef[0];
            }
            i += 4;
        }
        while i < xs.len() {
            match self.eval(xs[i]) {
                Some(v) => out[i] = v,
                None => return false,
            }
            i += 1;
        }
        true
    }
    pub fn eval_or<F: Fn(f64) -> f64>(&self, x: f64, original: F) -> f64 {
        self.eval(x).unwrap_or_else(|| original(x))
    }
    pub fn coeficientes(&self) -> usize {
        self.segmentos.iter().map(|s| s.coef.len()).sum()
    }
    pub fn cota_max(&self) -> f64 {
        self.segmentos.iter().map(|s| s.cota).fold(0.0, f64::max)
    }
}

// ===== Modelo de coste analitico determinista (frentes8) =====
// Sustituye las puertas por reloj (perfilar_ns/Instant, umbral speedup
// medido 2,0x) que hacian la aceptacion no reproducible cerca del
// umbral: la misma candidata se aceptaba o rechazaba segun carga,
// temperatura y maquina (visto en alfars-finmath/actuarial-core,
// frentes7). Ahora TODA decision de aceptacion/rentabilidad/
// amortizacion/presupuesto/orden es funcion pura de (Expr, dominio,
// tol, uso_esperado, aproximacion descubierta): mismos bits de
// entrada => misma decision en cualquier maquina y corrida.
// El reloj queda SOLO como telemetria informativa (setup_ms), nunca
// entra en una puerta.
//
// Unidades: "unidades analiticas" calibradas ~ns de evaluacion del
// interprete Expr en x86-64 (destino declarado historico de la
// puerta). Constantes fijas versionadas: cambiarlas cambia la
// trayectoria de forma explicita y auditable, no por ruido.
// Coste por nodo: overhead interprete + coste op libm tipico.
pub fn coste_analitico_expr(e: &super::real::Expr) -> f64 {
    use super::real::{Bin, Expr, Un};
    match e {
        Expr::Var(_) | Expr::Const(_) => 2.0,
        Expr::Un(op, x) => {
            let c = match op {
                Un::Neg | Un::Abs => 1.0,
                Un::Sqr => 2.0,
                Un::Inv | Un::Sqrt => 6.0,
                Un::Cbrt => 25.0,
                Un::Exp | Un::Expm1 => 22.0,
                Un::Log | Un::Log1p => 24.0,
                Un::Sin | Un::Cos => 26.0,
                Un::Tan => 32.0,
                Un::Asin | Un::Acos | Un::Atan => 30.0,
                Un::Tanh | Un::Atanh => 28.0,
                Un::Erf | Un::Erfc | Un::Lgamma | Un::Digamma | Un::Ncdf => 45.0,
                Un::Sinh | Un::Cosh | Un::Asinh | Un::Acosh => 20.0,
                Un::Log2 | Un::Log10 | Un::Exp2 => 25.0,
            };
            8.0 + c + coste_analitico_expr(x)
        }
        Expr::Bin(op, x, y) => {
            let c = match op {
                Bin::Add | Bin::Sub | Bin::Mul | Bin::Max | Bin::Min => 2.0,
                Bin::Div => 7.0,
                Bin::Hypot => 28.0,
                Bin::Pow => 50.0,
                Bin::Beta => 90.0,
                Bin::Atan2 => 25.0,
            };
            8.0 + c + coste_analitico_expr(x) + coste_analitico_expr(y)
        }
    }
}
/// Coste analitico de evaluar la aproximacion: busqueda de segmento
/// (binaria, log2) + Clenshaw (2 flops/coef, cadena dependiente).
/// Grado = max coef por segmento (peor caso, determinista).
pub fn coste_analitico_aprox(ap: &AproximacionCertificada) -> f64 {
    let seg = ap.segmentos.len().max(1);
    let grado = ap.segmentos.iter().map(|s| s.coef.len()).max().unwrap_or(0);
    let busqueda = if seg == 1 {
        2.0
    } else {
        3.0 * (seg as f64).log2().ceil()
    };
    6.0 + busqueda + 1.5 * grado as f64
}
/// Trabajo de setup determinista (unidades analiticas): sondas del
/// original + nodos de certificacion intervalar. Sustituye
/// setup_ms*1e6 en la amortizacion. Coste/nodo: constante calibrada
/// (antes 70 us medidos APROX5; en unidades ~ns: 70_000).
pub const COSTE_NODO_CERT: f64 = 70_000.0;
pub fn trabajo_setup(sondas: u64, nodos_cert: usize, coste_orig: f64) -> f64 {
    sondas as f64 * coste_orig + nodos_cert as f64 * COSTE_NODO_CERT
}
/// Puerta de aceptacion reproducible: speedup analitico >= 2 y
/// amortizacion determinista dentro del uso esperado.
/// Devuelve (speedup, amortizacion_evals, motivo_rechazo).
pub fn puerta_determinista(
    coste_orig: f64,
    coste_aprox: f64,
    setup: f64,
    uso_esperado: u64,
) -> (f64, f64, Option<&'static str>) {
    let speedup = coste_orig / coste_aprox.max(1e-9);
    if speedup < 2.0 {
        return (
            speedup,
            f64::INFINITY,
            Some("speedup_analitico_insuficiente"),
        );
    }
    let amort = setup / (coste_orig - coste_aprox).max(1e-9);
    if uso_esperado > 0 && amort > uso_esperado as f64 {
        return (speedup, amort, Some("no_amortiza_en_uso_esperado"));
    }
    (speedup, amort, None)
}
/// Rentabilidad previa sin sondas, determinista: nodos pagables por
/// uso x coste analitico (misma formula APROX10, sin reloj).
pub fn rentable_sin_sondas(coste_orig: f64, uso_esperado: u64) -> bool {
    if uso_esperado == 0 {
        return true;
    }
    uso_esperado as f64 * coste_orig * 0.5 / COSTE_NODO_CERT >= 1000.0
}

// ===== Integracion en el descubridor efectivo (2026-12-23) =====
// Deteccion automatica: el descubridor no debe intentar aproximar todo.
// Perfilado medido del original en el dominio declarado; si ya es barato
// (libm suelta, ~<80 ns) se abstiene SIN gastar sondas de descubrimiento.
// Si es caro, descubre, mide la aproximacion y solo acepta con speedup
// >=2x medido y amortizacion dentro del uso esperado declarado.
// Certificado: el de `descubrir` (rejilla+Lipschitz estimado), NO prueba
// formal; la decision lo expone como cota_max para auditoria.
#[derive(Clone, Debug)]
pub struct DecisionAprox {
    pub aceptada: bool,
    pub motivo: &'static str,
    pub orig_ns: f64,
    pub aprox_ns: f64,
    pub speedup: f64,
    pub sondas: u64,
    pub setup_ms: f64,
    pub amortizacion_evals: f64,
    pub memoria_bytes: usize,
    pub cota_max: f64,
    pub segmentos: usize,
    pub coeficientes: usize,
}
pub fn detectar<F: Fn(f64) -> f64>(
    f: F,
    a: f64,
    b: f64,
    tol_abs: f64,
    tol_rel: f64,
    uso_esperado: u64,
) -> (Option<AproximacionCertificada>, DecisionAprox) {
    // Caja negra sin Expr: sin coste analitico no hay puerta
    // reproducible; abstencion declarada (antes: reloj). Usar
    // detectar_expr con la expresion para la ruta determinista.
    let _ = (a, b, tol_abs, tol_rel, uso_esperado);
    (
        None,
        DecisionAprox {
            aceptada: false,
            motivo: "caja_negra_sin_coste_analitico",
            orig_ns: 0.0,
            aprox_ns: 0.0,
            speedup: 0.0,
            sondas: 0,
            setup_ms: 0.0,
            amortizacion_evals: f64::INFINITY,
            memoria_bytes: 0,
            cota_max: 0.0,
            segmentos: 0,
            coeficientes: 0,
        },
    )
}
fn detectar_con_coste<F: Fn(f64) -> f64>(
    f: F,
    coste_orig: f64,
    a: f64,
    b: f64,
    tol_abs: f64,
    tol_rel: f64,
    uso_esperado: u64,
) -> (Option<AproximacionCertificada>, DecisionAprox) {
    let mut d = DecisionAprox {
        aceptada: false,
        motivo: "sin_evaluar",
        orig_ns: 0.0,
        aprox_ns: 0.0,
        speedup: 0.0,
        sondas: 0,
        setup_ms: 0.0,
        amortizacion_evals: f64::INFINITY,
        memoria_bytes: 0,
        cota_max: 0.0,
        segmentos: 0,
        coeficientes: 0,
    };
    if !activado() {
        d.motivo = "opt_in_apagado";
        return (None, d);
    }
    // 0.2.1: rejilla+Lipschitz estimado no garantiza nada entre
    // muestras; la aceptacion experimental queda deshabilitada.
    let _ = (f, coste_orig, a, b, tol_abs, tol_rel, uso_esperado);
    d.motivo = "experimental_rejilla_lipschitz_deshabilitado_0_2_1_no_es_prueba";
    return (None, d);
    #[allow(unreachable_code)]
    {
        // Finitud en el dominio: singularidad => abstencion sin descubrir.
        for i in 0..=256 {
            if !f(a + (b - a) * i as f64 / 256.0).is_finite() {
                d.motivo = "no_finita_en_dominio";
                return (None, d);
            }
        }
        d.orig_ns = coste_orig; // unidades analiticas deterministas (frentes8)
        if !rentable_sin_sondas(coste_orig, uso_esperado) {
            d.motivo = "no_rentable_relativo_sin_sondas";
            return (None, d);
        }
        let t0 = std::time::Instant::now();
        let ap = descubrir(&f, a, b, tol_abs, tol_rel, 64);
        d.setup_ms = t0.elapsed().as_secs_f64() * 1e3;
        let ap = match ap {
            Some(v) => v,
            None => {
                d.motivo = "sin_certificado";
                return (None, d);
            }
        };
        d.sondas = ap.sondas;
        d.cota_max = ap.cota_max();
        d.segmentos = ap.segmentos.len();
        d.coeficientes = ap.coeficientes();
        d.memoria_bytes = d.coeficientes * 8 + d.segmentos * 32;
        d.aprox_ns = coste_analitico_aprox(&ap);
        let (sp, amort, rechazo) = puerta_determinista(
            d.orig_ns,
            d.aprox_ns,
            trabajo_setup(d.sondas, 0, d.orig_ns),
            uso_esperado,
        );
        d.speedup = sp;
        d.amortizacion_evals = amort;
        if let Some(m) = rechazo {
            d.motivo = m;
            return (None, d);
        }
        d.aceptada = true;
        d.motivo = "aceptada_experimental_no_certificada_nivel_c";
        (Some(ap), d)
    }
}
/// Entrada desde el descubridor: Expr univariante (solo Var(0)) con dominio
/// declarado. Multivariante => abstencion declarada, nunca aproximacion
/// parcial silenciosa. El coste medido incluye el interprete Expr, por lo
/// que la decision es valida para ese destino de ejecucion, no para codigo
/// nativo equivalente (declarado en el informe).
pub fn detectar_expr(
    expr: &super::real::Expr,
    a: f64,
    b: f64,
    tol_abs: f64,
    tol_rel: f64,
    uso_esperado: u64,
) -> (Option<AproximacionCertificada>, DecisionAprox) {
    fn max_var(e: &super::real::Expr) -> i32 {
        match e {
            super::real::Expr::Var(i) => *i as i32,
            super::real::Expr::Const(_) => -1,
            super::real::Expr::Un(_, x) => max_var(x),
            super::real::Expr::Bin(_, x, y) => max_var(x).max(max_var(y)),
        }
    }
    if max_var(expr) > 0 {
        let (_, mut d) = detectar(|_| 0.0, a, b, tol_abs, tol_rel, 0);
        d.motivo = "multivariante_no_soportada";
        return (None, d);
    }
    detectar_con_coste(
        |x| expr.eval_f64(&[x]),
        coste_analitico_expr(expr),
        a,
        b,
        tol_abs,
        tol_rel,
        uso_esperado,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn descubre_propuesta_experimental() {
        let ap = descubrir(|x: f64| (x).exp(), -1.0, 1.0, 1e-13, 1e-13, 4).unwrap();
        assert!((ap.eval(0.3).unwrap() - 0.3f64.exp()).abs() < 1e-12);
        assert!(ap.eval(2.0).is_none());
    }
    #[test]
    fn se_abstiene_con_singularidad() {
        assert!(descubrir(|x: f64| 1.0 / x, -1.0, 1.0, 1e-10, 1e-10, 16).is_none());
    }
}
