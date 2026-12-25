//! Composicion (frentes8): primitivas multivariante, constantes
//! derivadas y renombrado alfa de lemas. Aceptacion solo por
//! certificado exacto del motor; aqui se exige mejora de coste y
//! equivalencia numerica densa independiente.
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
fn assert_mejora(e: &Expr, bib: &mut Biblioteca) {
    let (m, inf) = mejorar_dirigida(e, (0.05, 0.95), bib);
    assert!(
        inf.coste_despues < inf.coste_antes,
        "sin mejora {} -> {} pasos={:?}",
        inf.coste_antes,
        inf.coste_despues,
        inf.pasos
    );
    for k in 0..2000usize {
        let x: Vec<f64> = (0..3)
            .map(|i| 0.05 + 0.90 * (((k * (37 + i * 17)) % 997) as f64 / 997.0))
            .collect();
        let (a, b) = (e.eval_f64(&x), m.eval_f64(&x));
        assert!((a - b).abs() <= 1e-9 * (1.0 + a.abs()), "k={k} {a} vs {b}");
    }
}
#[test]
fn multivariante_compone_desde_primitivas() {
    // pow(1/(1/x+1/y),1.5): barata usa x,y primitivas (suprimidas en 0.1.2)
    let e = bin(
        Bin::Pow,
        un(Un::Inv, bin(Bin::Add, un(Un::Inv, v(0)), un(Un::Inv, v(1)))),
        c(1.5),
    );
    assert_mejora(&e, &mut Biblioteca::nueva());
}
#[test]
#[ignore = "0.2.1: certificador exacto deshabilitado sin demostracion de solidez; no aceptar como prueba"]
fn constante_derivada_cuadrado_perfecto() {
    // exp(x^2+6x+9) = exp(sqr(x+3)); 3 derivada de 6/9, no atomo en 0.1.2
    let e = un(
        Un::Exp,
        bin(
            Bin::Add,
            bin(Bin::Add, un(Un::Sqr, v(0)), bin(Bin::Mul, c(6.0), v(0))),
            c(9.0),
        ),
    );
    assert_mejora(&e, &mut Biblioteca::nueva());
}
#[test]
#[ignore = "0.2.1: certificador exacto deshabilitado sin demostracion de solidez; no aceptar como prueba"]
fn lema_renombrado_alfa() {
    let mut bib = Biblioteca::nueva();
    assert_mejora(&bin(Bin::Hypot, v(0), v(1)), &mut bib);
    // hypot(y,z): mismo lema con variables renombradas
    assert_mejora(&bin(Bin::Hypot, v(1), v(2)), &mut bib);
}
#[test]
#[ignore = "0.2.1: certificador exacto deshabilitado sin demostracion de solidez; no aceptar como prueba"]
fn composicion_secuencial_dos_cuadrados() {
    let e = un(
        Un::Exp,
        bin(
            Bin::Add,
            bin(
                Bin::Add,
                bin(Bin::Add, un(Un::Sqr, v(0)), bin(Bin::Mul, c(6.0), v(0))),
                c(9.0),
            ),
            bin(
                Bin::Add,
                bin(Bin::Add, un(Un::Sqr, v(1)), bin(Bin::Mul, c(10.0), v(1))),
                c(25.0),
            ),
        ),
    );
    assert_mejora(&e, &mut Biblioteca::nueva());
}
#[test]
#[ignore = "0.2.1: certificador exacto deshabilitado sin demostracion de solidez; no aceptar como prueba"]
fn log_exp_exp_compone_primitivas() {
    let e = un(Un::Log, bin(Bin::Mul, un(Un::Exp, v(0)), un(Un::Exp, v(1))));
    assert_mejora(&e, &mut Biblioteca::nueva());
}
#[test]
#[ignore = "0.2.1: certificador exacto deshabilitado sin demostracion de solidez; no aceptar como prueba"]
fn lema_instanciado_por_sustitucion() {
    let mut bib = Biblioteca::nueva();
    assert_mejora(&bin(Bin::Hypot, v(0), v(1)), &mut bib);
    // hypot(a-b, b-2): instanciacion del lema con subexpresiones
    let e = bin(
        Bin::Mul,
        un(Un::Sin, v(0)),
        bin(
            Bin::Hypot,
            bin(Bin::Sub, v(0), v(1)),
            bin(Bin::Sub, v(1), c(2.0)),
        ),
    );
    assert_mejora(&e, &mut bib);
}
