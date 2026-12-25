//! frentes8/generacion: regresiones de la ampliacion de generacion
//! de la dirigida (tam<=8, enumeracion binaria por diagonales,
//! atomos con variables siempre, Tan introducible desde sin/cos).
//! Cada caso era inalcanzable en 0.1.2 por un limite concreto de
//! generacion; la aceptacion sigue siendo solo certificado exacto.
use hypermats_motor::breakthrough::dirigida::{mejorar_dirigida, Biblioteca};
use hypermats_motor::breakthrough::real::{Bin, Expr, Un};

fn v(i: u8) -> Expr {
    Expr::Var(i)
}
fn c(x: f64) -> Expr {
    Expr::Const(x)
}
fn un(op: Un, a: Expr) -> Expr {
    Expr::Un(op, Box::new(a))
}
fn bin(op: Bin, a: Expr, b: Expr) -> Expr {
    Expr::Bin(op, Box::new(a), Box::new(b))
}

fn mejora(e: &Expr) -> (Expr, u64, u64, usize) {
    let mut bib = Biblioteca::nueva();
    let (m, inf) = mejorar_dirigida(e, (0.05, 0.95), &mut bib);
    (m, inf.coste_antes, inf.coste_despues, inf.certificadas)
}

#[test]
#[ignore = "0.2.1: certificador exacto deshabilitado sin demostracion de solidez; no aceptar como prueba"]
fn tan_desde_sin_cos() {
    // Tan no estaba en un_ops si no aparecia en el hotspot.
    let e = bin(Bin::Div, un(Un::Sin, v(0)), un(Un::Cos, v(0)));
    let (m, antes, despues, cert) = mejora(&e);
    assert!(cert >= 1 && despues < antes, "{m:?} {antes}->{despues}");
    assert!(format!("{m:?}").contains("Tan"), "{m:?}");
}

#[test]
#[ignore = "0.2.1: certificador exacto deshabilitado sin demostracion de solidez; no aceptar como prueba"]
fn hypot3_tam8() {
    // sqrt(sqr x+sqr y+sqr z) necesita tam 8 en la enumeracion.
    let e = bin(Bin::Hypot, bin(Bin::Hypot, v(0), v(1)), v(2));
    let (_m, antes, despues, cert) = mejora(&e);
    assert!(cert >= 1 && despues < antes / 2, "{antes}->{despues}");
}

#[test]
#[ignore = "limite demostrado frentes8: enumeracion sin guia, la candidata tam8 queda enterrada entre combinaciones aritmeticas baratas"]
fn dif_cuadrados_en_exp() {
    // exp((x+y)^2-(x-y)^2) = exp(4xy): la candidata desde los
    // compuestos (x+y),(x-y) necesita tam 8.
    let e = un(
        Un::Exp,
        bin(
            Bin::Sub,
            un(Un::Sqr, bin(Bin::Add, v(0), v(1))),
            un(Un::Sqr, bin(Bin::Sub, v(0), v(1))),
        ),
    );
    let (_m, antes, despues, cert) = mejora(&e);
    assert!(cert >= 1 && despues < antes, "{antes}->{despues}");
}

#[test]
#[ignore = "limite demostrado frentes8: enumeracion sin guia, par de coste asimetrico fuera de presupuesto"]
fn vars_desnudas_con_compuestos() {
    // (x+y)(x-y)+sin(x+y) = x^2-y^2+sin(x+y): exige variables
    // desnudas como atomos aunque los compuestos las cubran.
    let e = bin(
        Bin::Add,
        bin(
            Bin::Mul,
            bin(Bin::Add, v(0), v(1)),
            bin(Bin::Sub, v(0), v(1)),
        ),
        un(Un::Sin, bin(Bin::Add, v(0), v(1))),
    );
    let (_m, antes, despues, cert) = mejora(&e);
    assert!(cert >= 1 && despues < antes, "{antes}->{despues}");
}

#[test]
#[ignore = "0.2.1: certificador exacto deshabilitado sin demostracion de solidez; no aceptar como prueba"]
fn exp4_tam8() {
    // exp x*exp y*exp z*exp w = exp(x+y+z+w): tam 8.
    let e = bin(
        Bin::Mul,
        bin(Bin::Mul, un(Un::Exp, v(0)), un(Un::Exp, v(1))),
        bin(Bin::Mul, un(Un::Exp, v(2)), un(Un::Exp, v(3))),
    );
    let (_m, antes, despues, cert) = mejora(&e);
    assert!(cert >= 1 && despues < antes / 2, "{antes}->{despues}");
}

#[test]
#[ignore = "0.2.1: certificador exacto deshabilitado sin demostracion de solidez; no aceptar como prueba"]
fn armonica3_tam8() {
    // 1/(1/x+1/y+1/z) -> forma sin tres divisiones: tam 8.
    let e = bin(
        Bin::Div,
        c(1.0),
        bin(
            Bin::Add,
            bin(
                Bin::Add,
                bin(Bin::Div, c(1.0), v(0)),
                bin(Bin::Div, c(1.0), v(1)),
            ),
            bin(Bin::Div, c(1.0), v(2)),
        ),
    );
    let (_m, antes, despues, cert) = mejora(&e);
    assert!(cert >= 1 && despues < antes, "{antes}->{despues}");
}
