//! frentes8/representacion: atomos libm nativos
//! sinh/cosh/asinh/acosh/log2/log10/exp2/atan2.
use hypermats_motor::breakthrough::certificacion::certificar_exacta;
use hypermats_motor::breakthrough::dirigida::{mejorar_dirigida, Biblioteca};
use hypermats_motor::breakthrough::extractor_completo::{construir_indice, extraer_completa};
use hypermats_motor::breakthrough::identidades::mostrar;
use hypermats_motor::breakthrough::real::{Bin, Expr, Un};

fn v() -> Expr {
    Expr::Var(0)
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
#[ignore = "0.2.1: certificador exacto deshabilitado sin demostracion de solidez; no aceptar como prueba"]
fn dirigida_descubre_sinh_desde_exp() {
    let e = bin(
        Bin::Div,
        bin(Bin::Sub, un(Un::Exp, v()), un(Un::Exp, un(Un::Neg, v()))),
        c(2.0),
    );
    let mut bib = Biblioteca::nueva();
    let (r, inf) = mejorar_dirigida(&e, (0.05, 2.0), &mut bib);
    assert_eq!(mostrar(&r), "sinh(a)", "pasos={:?}", inf.pasos);
    assert!(inf.certificadas >= 1);
    assert_eq!((inf.coste_antes, inf.coste_despues), (46, 20));
}

#[test]
#[ignore = "0.2.1: certificador exacto deshabilitado sin demostracion de solidez; no aceptar como prueba"]
fn dirigida_descubre_log2_y_exp2() {
    let mut bib = Biblioteca::nueva();
    let e = bin(Bin::Div, un(Un::Log, v()), c(std::f64::consts::LN_2));
    let (r, _) = mejorar_dirigida(&e, (0.05, 2.0), &mut bib);
    assert_eq!(mostrar(&r), "log2(a)");
    let e2 = un(Un::Exp, bin(Bin::Mul, v(), c(std::f64::consts::LN_2)));
    let (r2, _) = mejorar_dirigida(&e2, (0.05, 2.0), &mut bib);
    assert_eq!(mostrar(&r2), "exp2(a)");
}

#[test]
#[ignore = "0.2.1: certificador exacto deshabilitado sin demostracion de solidez; no aceptar como prueba"]
fn certificado_exacto_atomos_nativos() {
    // sinh+cosh = exp: identidad entre atomos nativos y exp.
    let cara = bin(Bin::Add, un(Un::Sinh, v()), un(Un::Cosh, v()));
    let cert = certificar_exacta(&cara, &un(Un::Exp, v()), ((0.05, 2.0), (0.05, 2.0)));
    assert_eq!(cert.estado, "exacta", "{}", cert.detalle);
    // atan2 opaco: atan(y/x) NO se certifica (cuadrantes).
    let cara2 = bin(Bin::Atan2, Expr::Var(1), v());
    let barata = un(Un::Atan, bin(Bin::Div, Expr::Var(1), v()));
    let cert2 = certificar_exacta(&cara2, &barata, ((-2.0, 2.0), (-2.0, 2.0)));
    assert_ne!(cert2.estado, "exacta");
}

#[test]
fn extraccion_atan2_nativo_sin_sel() {
    let fuente = "pub fn angulo(y: f64, x: f64) -> f64 { y.atan2(x) + x.sinh() }\n".to_string();
    let indice = construir_indice(&[("lib.rs".into(), fuente)]);
    let def = indice.defs.iter().find(|d| d.nombre == "angulo").unwrap();
    let ext = extraer_completa(&indice, def).expect("extraida");
    // Antes: atan2 era arbol Sel => a_expr None (dirigida bloqueada).
    let e = ext.arbol.a_expr().expect("a_expr con atan2 nativo");
    assert!(mostrar(&e).contains("atan2"), "{}", mostrar(&e));
    assert!(mostrar(&e).contains("sinh"), "{}", mostrar(&e));
    assert!(
        ext.arbol.codigo().contains(".atan2("),
        "{}",
        ext.arbol.codigo()
    );
    assert!(
        ext.arbol.codigo().contains(".sinh()"),
        "{}",
        ext.arbol.codigo()
    );
}
