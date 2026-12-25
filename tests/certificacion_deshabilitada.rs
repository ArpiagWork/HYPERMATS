//! Regresion 0.2.1: ningun certificador no garantizado acepta.
//! Casos que la forma normal anterior certificaba falsamente:
//! log2(x)=log(x)/LN_2 (LN_2 f64 no es ln 2 real) y x*x^-1=1 sin
//! obligacion x!=0 (falso/indefinido en x=0).
use hypermats_motor::breakthrough::aproximacion_intervalos::certificar_segmento_expr;
use hypermats_motor::breakthrough::aproximacion_unificada::descubrir_beta_inversa_guiada;
use hypermats_motor::breakthrough::certificacion::{
    certificar, certificar_epsilon, certificar_exacta,
};
use hypermats_motor::breakthrough::garantias::{exp_iv_riguroso, ln_beta_riguroso, ln_iv_riguroso};
use hypermats_motor::breakthrough::identidades::{certificar_centrada, certificar_intervalar};
use hypermats_motor::breakthrough::precondiciones::{
    certificar_precondiciones, todas_certificadas,
};
use hypermats_motor::breakthrough::real::{Bin, Expr, Un};

fn v() -> Expr {
    Expr::Var(0)
}
fn un(op: Un, a: Expr) -> Expr {
    Expr::Un(op, Box::new(a))
}
fn bin(op: Bin, a: Expr, b: Expr) -> Expr {
    Expr::Bin(op, Box::new(a), Box::new(b))
}
const CAJA: ((f64, f64), (f64, f64)) = ((0.05, 2.0), (0.05, 2.0));

#[test]
fn exacta_no_acepta_ni_identidades_ni_falsas() {
    let log2 = un(Un::Log2, v());
    let falsa = bin(
        Bin::Div,
        un(Un::Log, v()),
        Expr::Const(std::f64::consts::LN_2),
    );
    assert_eq!(certificar_exacta(&log2, &falsa, CAJA).estado, "inconclusa");
    let cancel = bin(Bin::Mul, v(), bin(Bin::Pow, v(), Expr::Const(-1.0)));
    let caja0 = ((-1.0, 1.0), (-1.0, 1.0));
    assert_eq!(
        certificar_exacta(&cancel, &Expr::Const(1.0), caja0).estado,
        "inconclusa"
    );
    assert_eq!(certificar_exacta(&v(), &v(), CAJA).estado, "inconclusa");
    assert_eq!(
        certificar_epsilon(&v(), &v(), CAJA, 1e-9, 1000).estado,
        "inconclusa"
    );
    assert_eq!(
        certificar(&v(), &v(), CAJA, 1e-9, 1000).estado,
        "inconclusa"
    );
}

#[test]
fn nivel_a_beta_precondiciones_e_identidades_se_abstienen() {
    let e = un(Un::Exp, v());
    let cert = certificar_segmento_expr(&e, &[1.0, 0.5], -1.0, 1.0, 1e-12, 1e-12, 4, 100_000);
    assert!(!cert.acepta);
    let beta = descubrir_beta_inversa_guiada(&|x| x, "", 2.0, 2.0, 0.0, 0.1, 0.9, 1e-10);
    assert!(!beta.cert_ok && beta.aprox.is_none());
    let obs = certificar_precondiciones(&un(Un::Log, v()), 0.05, 2.0);
    assert!(!obs.is_empty() && !todas_certificadas(&obs));
    assert!(obs.iter().all(|o| o.estado == "inconclusa"));
    assert_eq!(
        certificar_intervalar(&v(), &v(), CAJA, 1000).eps,
        f64::INFINITY
    );
    assert_eq!(
        certificar_centrada(&v(), &v(), CAJA, 1000).eps,
        f64::INFINITY
    );
}

#[test]
fn garantias_solo_encierros_triviales() {
    assert_eq!(ln_iv_riguroso(0.5, 2.0), (f64::NEG_INFINITY, f64::INFINITY));
    assert_eq!(exp_iv_riguroso(-1.0, 1.0), (0.0, f64::INFINITY));
    let (lo, hi, cota) = ln_beta_riguroso(2.5, 3.5);
    assert!(lo == f64::NEG_INFINITY && hi == f64::INFINITY && cota == f64::INFINITY);
}
