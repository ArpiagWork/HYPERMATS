//! Regresion redundancia generacion/internado: el internado
//! estructural debe preservar la igualdad de las claves String
//! anteriores (Debug/mostrar): -0.0 != 0.0, NaN == NaN.
use hypermats_motor::breakthrough::extractor_completo::A;
use hypermats_motor::breakthrough::real::{Bin, Un};

fn v(i: u8) -> A {
    A::Var(i)
}
fn un(op: Un, a: A) -> A {
    A::Un(op, Box::new(a))
}
fn bin(op: Bin, a: A, b: A) -> A {
    A::Bin(op, Box::new(a), Box::new(b))
}

#[test]
fn coste_cse_repetido_se_paga_una_vez() {
    let sub = || un(Un::Exp, bin(Bin::Mul, v(0), v(1)));
    let a = bin(Bin::Add, sub(), sub());
    // Add(1) + Exp(20) + Mul(2); el segundo subarbol identico es 0.
    assert_eq!(a.coste_cse(), 23);
    assert_eq!(a.coste(), 45);
}

#[test]
fn coste_cse_menos_cero_distinto_de_cero() {
    // Clave Debug: Const(-0.0) != Const(0.0), no comparten CSE.
    let a = bin(
        Bin::Add,
        un(Un::Sqr, bin(Bin::Sub, v(0), A::Const(-0.0))),
        un(Un::Sqr, bin(Bin::Sub, v(0), A::Const(0.0))),
    );
    // Add(1) + 2*(Sqr(2)+Sub(1))
    assert_eq!(a.coste_cse(), 7);
}

#[test]
fn coste_cse_nan_comparte_clave() {
    // Clave Debug: todo NaN imprime "NaN", comparten CSE.
    let sub = || un(Un::Exp, bin(Bin::Add, v(0), A::Const(f64::NAN)));
    let a = bin(Bin::Add, sub(), sub());
    assert_eq!(a.coste_cse(), 1 + 20 + 1);
}

#[test]
fn codigo_cse_liga_repetidos_una_vez() {
    let sub = || un(Un::Exp, bin(Bin::Mul, v(0), v(1)));
    let a = bin(Bin::Mul, sub(), bin(Bin::Add, sub(), sub()));
    let codigo = a.codigo_cse();
    assert!(codigo.contains("let __c0 ="), "{codigo}");
    assert_eq!(codigo.matches(".exp()").count(), 1, "{codigo}");
}

#[test]
fn eval_directo_bit_identico() {
    let a = bin(
        Bin::Hypot,
        un(Un::Exp, bin(Bin::Mul, v(0), v(1))),
        un(Un::Sin, v(0)),
    );
    for x in [[0.3f64, 0.7], [1.2, -0.4], [0.0, 0.0], [-2.0, 3.0]] {
        let esperado = ((x[0] * x[1]).exp()).hypot(x[0].sin());
        assert_eq!(a.eval(&x).to_bits(), esperado.to_bits());
    }
}
