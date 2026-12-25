//! Regresiones permanentes de la auditoria externa MiniSol (0.2.0).
use hypermats_motor::breakthrough::aproximacion_intervalos::certificar_segmento_expr;
use hypermats_motor::breakthrough::certificacion::certificar_exacta;
use hypermats_motor::breakthrough::extractor_completo::{construir_indice, extraer_completa};
use hypermats_motor::breakthrough::real::{Bin, Expr, Un};
fn bin(op: Bin, a: Expr, b: Expr) -> Expr {
    Expr::Bin(op, Box::new(a), Box::new(b))
}
fn un(op: Un, a: Expr) -> Expr {
    Expr::Un(op, Box::new(a))
}

#[test]
fn x_mas_cero_conserva_signo() {
    let ix = construir_indice(&[(
        "lib.rs".into(),
        "pub fn z(x: f64) -> f64 { x + 0.0 }".into(),
    )]);
    let d = ix.defs.iter().find(|d| d.nombre == "z").unwrap();
    let a = extraer_completa(&ix, d).unwrap();
    assert_eq!(a.arbol.eval(&[-0.0]).to_bits(), 0.0f64.to_bits());
}
#[test]
fn cancelacion_1e16_no_exacta() {
    let v = Expr::Var(0);
    let orig = bin(
        Bin::Sub,
        bin(
            Bin::Add,
            bin(Bin::Add, Expr::Const(1e16), v.clone()),
            Expr::Const(1.0),
        ),
        Expr::Const(1e16),
    );
    let cert = certificar_exacta(&orig, &v, ((0.05, 0.95), (0.05, 0.95)));
    assert_ne!(cert.estado, "exacta");
}
#[test]
fn pow_negativo_exige_dominio() {
    let v = Expr::Var(0);
    let a = bin(Bin::Mul, bin(Bin::Pow, v.clone(), Expr::Const(-1.0)), v);
    let cert = certificar_exacta(&a, &Expr::Const(1.0), ((-1.0, 1.0), (-1.0, 1.0)));
    assert_ne!(cert.estado, "exacta");
}
#[test]
fn sqrt_psd_sin_tolerancia() {
    let v = Expr::Var(0);
    let q = bin(Bin::Sub, bin(Bin::Mul, v.clone(), v), Expr::Const(1e-12));
    let a = un(Un::Sqr, un(Un::Sqrt, q.clone()));
    let cert = certificar_exacta(&a, &q, ((-1.0, 1.0), (-1.0, 1.0)));
    assert_ne!(cert.estado, "exacta");
}
#[test]
fn aproximante_constante_no_certifica_lineal() {
    let c = certificar_segmento_expr(&Expr::Var(0), &[0.5], 0.0, 1.0, 1e-8, 0.0, 4, 100);
    assert!(!c.acepta, "acepto con cota {}", c.cota_rel_max);
}
