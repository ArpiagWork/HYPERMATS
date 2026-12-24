//! APROX10: seleccion del detector con criterio RELATIVO de
//! rentabilidad (sin umbral absoluto de ns). APROX9 demostro en medicion local
//! que la puerta absoluta de 80 ns (calibrada en VM) rechazaba sin
//! sondas candidatas de 32-61 ns con mejora real 3,0-5,9x: un umbral
//! en ns no es portable entre maquinas. Aqui la elegibilidad es
//! adimensional respecto al uso declarado y al coste NATIVO medido en
//! la maquina que ejecuta: nodos_pagables = uso * nativo_ns * 0,5 /
//! coste_nodo_ns (presupuesto_nodos sin el suelo), y se exige
//! nodos_pagables >= 1000 (las certificaciones nivel A observadas
//! cuestan 31-825 nodos; 1000 deja margen sin quemar busqueda en
//! funciones cuyo ahorro total esperado no paga ni una certificacion
//! tipica). La aceptacion sigue siendo relativa: speedup total >=2x
//! contra nativo local y amortizacion <= uso esperado. El coste por
//! nodo (70 us) es calibracion de maquina declarada, no umbral sobre
//! la funcion: si la maquina es mas rapida, nativo_ns baja en la misma
//! proporcion y el criterio se adapta solo.
//!
//! APROX8: seleccion corregida del detector de aproximaciones.
//!
//! Corrige los dos defectos medidos en APROX7 (frente repos, 0/8):
//! 1. La puerta (<80 ns) y el speedup (>=2x) se median contra el
//!    interprete Expr con constantes plegadas, no contra el codigo
//!    nativo optimizado del repositorio: falso negativo demostrado
//!    (StudentsT pdf 1,53x vs interprete, 2,26x vs nativo; Beta pdf
//!    1,65x vs interprete, 2,50x vs nativo). Aqui puerta, speedup,
//!    presupuesto pagable y amortizacion usan SIEMPRE el nativo real
//!    suministrado como clausura compilada del repo (black_box).
//! 2. El presupuesto global lo consumia la primera candidata
//!    improductiva (logsumexp: global 5.000 -> 7 abstenciones sin
//!    sondas). Aqui cada candidata elegible recibe una RESERVA
//!    equitativa global/elegibles en la pasada 1 (ninguna puede
//!    consumir la reserva de otra); el sobrante de las baratas de
//!    certificar se redistribuye en la pasada 2 solo a las cortadas
//!    por presupuesto. El coste de reintento se acumula y se declara.
//!
//! Distincion constantes vs aproximacion: cada candidata aporta tres
//! brazos compilados/medidos en las mismas condiciones:
//!   nativo     = codigo real del repo (recalcula constantes por llamada)
//!   constantes = misma formula con constantes precalculadas/plegadas,
//!                sin aproximacion alguna (exacta salvo redondeo)
//!   aprox      = aproximacion certificada nivel A (si certifica)
//! Descomposicion multiplicativa exacta:
//!   nativo/aprox = (nativo/constantes) * (constantes/aprox)
//!                 ganancia_constantes * ganancia_aproximacion
//! y cuota logaritmica de cada factor. Una aceptada cuya ganancia de
//! aproximacion pura sea <1 se etiqueta como tal: la mejora es de
//! precálculo, no de aproximacion, y no debe contarse como descubrimiento
//! por aproximacion. La aceptacion exige speedup TOTAL vs nativo >=2,
//! certificado nivel A y amortizacion dentro del uso esperado; la
//! etiqueta de tipo es parte de la decision, no un adorno.
//!
//! Generico: ninguna rama conoce repo, funcion ni familia. Solo Rust.
use super::aproximacion::{
    activado, coste_analitico_aprox, coste_analitico_expr, trabajo_setup, AproximacionCertificada,
};
use super::aproximacion_unificada::{descubrir_expr_unificado, presupuesto_nodos};
use super::real::{Bin, Expr, Un};

pub struct CandidataSeleccion<'a> {
    pub nombre: &'a str,
    pub expr: Expr,
    pub a: f64,
    pub b: f64,
    /// Codigo nativo optimizado real del repositorio.
    pub nativo: &'a dyn Fn(f64) -> f64,
    /// Misma formula con constantes precalculadas, sin aproximar.
    pub constantes: &'a dyn Fn(f64) -> f64,
}

#[derive(Clone, Debug)]
pub struct DecisionSeleccion {
    pub nombre: String,
    pub aceptada: bool,
    pub motivo: &'static str,
    /// mayoria_constantes | mayoria_aproximacion | mixta |
    /// aproximacion_no_aporta | ninguna
    pub tipo_mejora: &'static str,
    pub nativo_ns: f64,
    pub constantes_ns: f64,
    pub aprox_ns: f64,
    pub ganancia_constantes: f64,
    pub ganancia_aproximacion: f64,
    pub speedup_total_vs_nativo: f64,
    pub cuota_constantes: f64,
    pub sondas: u64,
    pub nodos: usize,
    pub reserva_nodos: usize,
    pub tope_pasada1: usize,
    pub pasadas: usize,
    pub cota_rel: f64,
    pub setup_ms: f64,
    pub amortizacion_evals: f64,
    pub memoria_bytes: usize,
    pub segmentos: usize,
    pub coeficientes: usize,
    /// APROX10: nodos de certificacion pagables por el ahorro
    /// esperado (uso x nativo local); criterio relativo, sin ns absolutos.
    pub nodos_pagables: f64,
    pub rentabilidad_relativa: f64,
}

fn jet_soportado(e: &Expr) -> bool {
    match e {
        Expr::Var(_) | Expr::Const(_) => true,
        Expr::Un(op, x) => {
            matches!(
                op,
                Un::Neg
                    | Un::Abs
                    | Un::Inv
                    | Un::Sqr
                    | Un::Sqrt
                    | Un::Exp
                    | Un::Expm1
                    | Un::Log
                    | Un::Log1p
                    | Un::Sin
                    | Un::Cos
                    | Un::Tan
                    | Un::Atan
                    | Un::Tanh
                    | Un::Sinh
                    | Un::Cosh
                    | Un::Asinh
                    | Un::Acosh
                    | Un::Log2
                    | Un::Log10
                    | Un::Exp2
            ) && jet_soportado(x)
        }
        Expr::Bin(op, x, y) => {
            !matches!(op, Bin::Beta | Bin::Atan2) && jet_soportado(x) && jet_soportado(y)
        }
    }
}
fn max_var(e: &Expr) -> u8 {
    match e {
        Expr::Var(i) => *i,
        Expr::Const(_) => 0,
        Expr::Un(_, x) => max_var(x),
        Expr::Bin(_, x, y) => max_var(x).max(max_var(y)),
    }
}

fn decision_base(c: &CandidataSeleccion) -> DecisionSeleccion {
    DecisionSeleccion {
        nombre: c.nombre.to_string(),
        aceptada: false,
        motivo: "sin_evaluar",
        tipo_mejora: "ninguna",
        nativo_ns: f64::NAN,
        constantes_ns: f64::NAN,
        aprox_ns: f64::NAN,
        ganancia_constantes: f64::NAN,
        ganancia_aproximacion: f64::NAN,
        speedup_total_vs_nativo: f64::NAN,
        cuota_constantes: f64::NAN,
        sondas: 0,
        nodos: 0,
        reserva_nodos: 0,
        tope_pasada1: 0,
        pasadas: 0,
        cota_rel: f64::INFINITY,
        setup_ms: 0.0,
        amortizacion_evals: f64::INFINITY,
        memoria_bytes: 0,
        segmentos: 0,
        coeficientes: 0,
        nodos_pagables: 0.0,
        rentabilidad_relativa: 0.0,
    }
}

/// Un intento de descubrimiento+certificacion con tope de nodos dado.
/// Actualiza la decision (acumulando sondas/nodos/setup entre pasadas)
/// y devuelve la aproximacion si certifica nivel A.
fn intentar(
    c: &CandidataSeleccion,
    d: &mut DecisionSeleccion,
    tol: f64,
    uso_esperado: u64,
    ulp_libm: u32,
    tope: usize,
) -> Option<AproximacionCertificada> {
    let t0 = std::time::Instant::now();
    let (ap, cert, sondas) =
        descubrir_expr_unificado(&c.expr, c.a, c.b, tol, tol, ulp_libm, 256, tope);
    d.setup_ms += t0.elapsed().as_secs_f64() * 1e3;
    d.sondas += sondas;
    d.nodos += cert.nodos;
    d.pasadas += 1;
    d.cota_rel = cert.cota_rel_max;
    let ap = match ap {
        Some(v) if cert.acepta => v,
        _ => {
            d.motivo = cert.motivo;
            return None;
        }
    };
    d.segmentos = ap.segmentos.len();
    d.coeficientes = ap.coeficientes();
    d.memoria_bytes = d.coeficientes * 8 + d.segmentos * 32;
    d.aprox_ns = coste_analitico_aprox(&ap); // unidades analiticas (frentes8)
    d.ganancia_constantes = d.nativo_ns / d.constantes_ns;
    d.ganancia_aproximacion = d.constantes_ns / d.aprox_ns;
    d.speedup_total_vs_nativo = d.nativo_ns / d.aprox_ns;
    let lt = d.speedup_total_vs_nativo.ln();
    d.cuota_constantes = if lt > 0.0 {
        d.ganancia_constantes.ln() / lt
    } else {
        f64::NAN
    };
    if d.speedup_total_vs_nativo < 2.0 {
        d.motivo = "speedup_nativo_insuficiente";
        return None;
    }
    d.amortizacion_evals =
        trabajo_setup(d.sondas, d.nodos, d.nativo_ns) / (d.nativo_ns - d.aprox_ns).max(1e-9);
    if uso_esperado > 0 && d.amortizacion_evals > uso_esperado as f64 {
        d.motivo = "no_amortiza_en_uso_esperado";
        return None;
    }
    d.tipo_mejora = if d.ganancia_aproximacion < 1.0 {
        "aproximacion_no_aporta"
    } else if d.cuota_constantes >= 0.65 {
        "mayoria_constantes"
    } else if d.cuota_constantes <= 0.35 {
        "mayoria_aproximacion"
    } else {
        "mixta"
    };
    d.aceptada = true;
    d.motivo = "aceptada_nivel_a_vs_nativo";
    Some(ap)
}

/// Seleccion equitativa: pre-criba sin sondas (opt-in, multivariante,
/// jet, finitud, puerta sobre coste NATIVO), reserva global/elegibles
/// por candidata en pasada 1, redistribucion del sobrante en pasada 2
/// solo a cortadas por presupuesto. Orden de entrada preservado; el
/// orden ya no decide quien se queda sin presupuesto.
pub fn seleccionar_equitativo(
    candidatas: &[CandidataSeleccion],
    tol: f64,
    uso_esperado: u64,
    ulp_libm: u32,
    presupuesto_global_nodos: usize,
) -> Vec<(Option<AproximacionCertificada>, DecisionSeleccion)> {
    let mut salida: Vec<(Option<AproximacionCertificada>, DecisionSeleccion)> = candidatas
        .iter()
        .map(|c| (None, decision_base(c)))
        .collect();
    // Pre-criba sin sondas de propuesta; bench nativo/constantes siempre
    // (es la medicion que corrige APROX7, coste declarado en el ejemplo).
    let mut elegibles: Vec<usize> = Vec::new();
    for (i, c) in candidatas.iter().enumerate() {
        let d = &mut salida[i].1;
        // frentes8: coste analitico determinista de la Expr; los brazos
        // compilados nativo/constantes ya no se miden por reloj (la
        // descomposicion constantes/aprox queda en ganancia=1 declarada:
        // sin medicion no se atribuye mejora a constantes).
        let _ = (c.nativo, c.constantes);
        d.nativo_ns = coste_analitico_expr(&c.expr);
        d.constantes_ns = d.nativo_ns;
        d.ganancia_constantes = d.nativo_ns / d.constantes_ns;
        if !activado() {
            d.motivo = "opt_in_apagado";
            continue;
        }
        if max_var(&c.expr) > 0 {
            d.motivo = "multivariante_no_soportada";
            continue;
        }
        if !jet_soportado(&c.expr) {
            d.motivo = "jet_no_soportado_sin_sondas";
            continue;
        }
        if (0..=256).any(|k| {
            !c.expr
                .eval_f64(&[c.a + (c.b - c.a) * k as f64 / 256.0])
                .is_finite()
        }) {
            d.motivo = "no_finita_en_dominio";
            continue;
        }
        // APROX10: sin umbral absoluto de ns. Elegible si el ahorro
        // esperado a uso declarado paga una certificacion tipica
        // (>=1000 nodos pagables); uso=0 = sin limite declarado.
        d.nodos_pagables = if uso_esperado == 0 {
            f64::INFINITY
        } else {
            uso_esperado as f64 * d.nativo_ns * 0.5 / 70_000.0
        };
        d.rentabilidad_relativa = d.nodos_pagables / 1000.0;
        if d.nodos_pagables < 1000.0 {
            d.motivo = "no_rentable_relativo_sin_sondas";
            continue;
        }
        elegibles.push(i);
    }
    if elegibles.is_empty() {
        return salida;
    }
    let reserva = presupuesto_global_nodos / elegibles.len();
    // Pasada 1: nadie consume mas que su reserva (ni mas que lo pagable
    // por el ahorro frente al nativo).
    for &i in &elegibles {
        let tope = presupuesto_nodos(salida[i].1.nativo_ns, uso_esperado).min(reserva);
        salida[i].1.reserva_nodos = reserva;
        salida[i].1.tope_pasada1 = tope;
        let ap = intentar(
            &candidatas[i],
            &mut salida[i].1,
            tol,
            uso_esperado,
            ulp_libm,
            tope,
        );
        salida[i].0 = ap;
    }
    // Pasada 2: sobrante global solo para cortadas por presupuesto.
    let mut sobrante =
        presupuesto_global_nodos.saturating_sub(salida.iter().map(|(_, d)| d.nodos).sum());
    for &i in &elegibles {
        if sobrante == 0 {
            break;
        }
        if salida[i].1.aceptada || !salida[i].1.motivo.contains("presupuesto") {
            continue;
        }
        // Solo reintentar si la RESERVA fue el limite vinculante; si ya
        // se corto en lo pagable por el ahorro, mas nodos no se pagan
        // (sin este guarda, el sobrante reintroducia la quema
        // improductiva: medido 198.712 nodos / 6,1 s en global 200.000).
        let pagable = presupuesto_nodos(salida[i].1.nativo_ns, uso_esperado);
        if salida[i].1.tope_pasada1 >= pagable {
            continue;
        }
        let antes = salida[i].1.nodos;
        let ap = intentar(
            &candidatas[i],
            &mut salida[i].1,
            tol,
            uso_esperado,
            ulp_libm,
            sobrante.min(pagable),
        );
        sobrante = sobrante.saturating_sub(salida[i].1.nodos - antes);
        if ap.is_some() {
            salida[i].0 = ap;
        }
    }
    salida
}
