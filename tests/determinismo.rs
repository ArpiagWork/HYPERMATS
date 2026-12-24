//! Regresión frentes8: la aceptación de aproximaciones era no
//! determinista (puerta speedup>=2 medida por reloj; la misma
//! candidata se aceptaba/rechazaba según carga/máquina, visto en
//! alfars-finmath norm_pdf y actuarial-core softplus en frentes7).
//! Ahora la decisión es función pura de la entrada: repetir debe
//! dar bits idénticos en todos los campos de decisión (setup_ms es
//! telemetría y queda fuera a propósito).
use hypermats_motor::breakthrough::aproximacion::{
    coste_analitico_aprox, coste_analitico_expr, puerta_determinista, rentable_sin_sondas,
    AproximacionCertificada, Segmento,
};
use hypermats_motor::breakthrough::aproximacion_unificada::{
    detectar_autonomo, detectar_expr_unificado,
};
use hypermats_motor::breakthrough::real::{Bin, Expr, Un};

fn v() -> Expr {
    Expr::Var(0)
}
fn un(o: Un, e: Expr) -> Expr {
    Expr::Un(o, Box::new(e))
}
fn bin(o: Bin, a: Expr, b: Expr) -> Expr {
    Expr::Bin(o, Box::new(a), Box::new(b))
}
fn c(x: f64) -> Expr {
    Expr::Const(x)
}

fn huella(e: &Expr, a: f64, b: f64) -> (bool, &'static str, u64, u64, u64, u64, usize, usize) {
    let (_, d) = detectar_expr_unificado(e, a, b, 1e-10, 1e-10, 10_000_000, 4);
    (
        d.aceptada,
        d.motivo,
        d.orig_ns.to_bits(),
        d.aprox_ns.to_bits(),
        d.speedup.to_bits(),
        d.amortizacion_evals.to_bits(),
        d.segmentos,
        d.coeficientes,
    )
}

#[test]
fn decision_repetida_bit_identica() {
    std::env::set_var("HM_CON_APROX_CERT", "1");
    // softplus y norm_pdf: los dos casos que oscilaron por reloj.
    let casos = [
        (un(Un::Log1p, un(Un::Exp, v())), -1.0, 1.0),
        (
            un(Un::Exp, bin(Bin::Mul, c(-0.5), un(Un::Sqr, v()))),
            -2.0,
            2.0,
        ),
        (un(Un::Exp, v()), -1.0, 1.0),
        (
            bin(
                Bin::Add,
                bin(Bin::Add, un(Un::Exp, v()), un(Un::Sin, v())),
                un(Un::Log, bin(Bin::Add, v(), c(2.0))),
            ),
            -1.0,
            1.0,
        ),
    ];
    for (e, a, b) in &casos {
        let h0 = huella(e, *a, *b);
        for _ in 0..10 {
            assert_eq!(huella(e, *a, *b), h0, "decision no determinista");
        }
    }
}

#[test]
fn puerta_umbral_exacto_reproducible() {
    // speedup analitico exactamente 2,0 acepta; justo debajo rechaza.
    let (sp, _, r) = puerta_determinista(100.0, 50.0, 0.0, 0);
    assert_eq!(sp, 2.0);
    assert!(r.is_none());
    let (_, _, r) = puerta_determinista(99.9, 50.0, 0.0, 0);
    assert_eq!(r, Some("speedup_analitico_insuficiente"));
    // amortizacion: setup/(orig-aprox) contra uso, sin reloj.
    let (_, amort, r) = puerta_determinista(100.0, 25.0, 75_000.0, 999);
    assert_eq!(amort, 1000.0);
    assert_eq!(r, Some("no_amortiza_en_uso_esperado"));
    assert!(puerta_determinista(100.0, 25.0, 75_000.0, 1000).2.is_none());
    assert!(rentable_sin_sondas(140.0, 10_000_000));
    assert!(!rentable_sin_sondas(1.0, 10));
}

#[test]
fn coste_analitico_puro_y_monotono() {
    let e1 = un(Un::Exp, v());
    let e2 = un(Un::Log1p, un(Un::Exp, v()));
    assert_eq!(
        coste_analitico_expr(&e1).to_bits(),
        coste_analitico_expr(&e1).to_bits()
    );
    assert!(coste_analitico_expr(&e2) > coste_analitico_expr(&e1));
    let ap = |seg: usize, grado: usize| AproximacionCertificada {
        a: 0.0,
        b: 1.0,
        tol_abs: 0.0,
        tol_rel: 0.0,
        sondas: 0,
        segmentos: (0..seg)
            .map(|i| Segmento {
                a: i as f64 / seg as f64,
                b: (i + 1) as f64 / seg as f64,
                coef: vec![0.0; grado],
                err_rejilla: 0.0,
                cota: 0.0,
            })
            .collect(),
    };
    assert!(coste_analitico_aprox(&ap(1, 17)) > coste_analitico_aprox(&ap(1, 9)));
    assert!(coste_analitico_aprox(&ap(8, 9)) > coste_analitico_aprox(&ap(1, 9)));
}

#[test]
fn orden_autonomo_determinista() {
    std::env::set_var("HM_CON_APROX_CERT", "1");
    let cands: Vec<(&str, Expr, f64, f64)> = vec![
        ("exp", un(Un::Exp, v()), -1.0, 1.0),
        ("softplus", un(Un::Log1p, un(Un::Exp, v())), -1.0, 1.0),
        ("sin", un(Un::Sin, v()), -1.0, 1.0),
    ];
    let r1 = detectar_autonomo(&cands, 1e-10, 10_000_000, 4, 60_000);
    let r2 = detectar_autonomo(&cands, 1e-10, 10_000_000, 4, 60_000);
    for ((n1, _, d1), (n2, _, d2)) in r1.iter().zip(&r2) {
        assert_eq!(n1, n2);
        assert_eq!(
            (d1.aceptada, d1.motivo, d1.speedup.to_bits()),
            (d2.aceptada, d2.motivo, d2.speedup.to_bits())
        );
    }
}
