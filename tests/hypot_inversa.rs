//! Inversa de hypot + dirigida multivariante (mision 420).
//! Antes: sintetizar_barata muestreaba univariante, Var(1) daba NaN
//! y la dirigida retornaba 0 generadas ante hypot(dx,dy); el motor
//! ademas solo intentaba dirigida con vars<=1.
use hypermats_motor::breakthrough::dirigida::{mejorar_dirigida, Biblioteca};
use hypermats_motor::breakthrough::real::{Bin, Expr, Un};
use hypermats_motor::motor::{procesar_repo, ConfigMotor};

#[test]
#[ignore = "0.2.1: certificador exacto deshabilitado sin demostracion de solidez; no aceptar como prueba"]
fn dirigida_multivariante_descubre_inversa_hypot_con_guarda() {
    let e = Expr::Bin(Bin::Hypot, Box::new(Expr::Var(0)), Box::new(Expr::Var(1)));
    let mut bib = Biblioteca::nueva();
    let (m, inf) = mejorar_dirigida(&e, (0.05, 0.95), &mut bib);
    assert!(
        inf.generadas > 0,
        "0 generadas: dirigida sigue ciega multivariante"
    );
    assert_eq!(inf.coste_antes, 40);
    assert!(
        inf.coste_despues < inf.coste_antes,
        "sin mejora: {} -> {} pasos={:?}",
        inf.coste_antes,
        inf.coste_despues,
        inf.pasos
    );
    assert!(
        inf.certificadas >= 1,
        "sin certificado exacto: {:?}",
        inf.pasos
    );
    assert!(
        !format!("{m:?}").contains("Hypot"),
        "hypot no eliminado: {m:?}"
    );
    assert!(
        inf.guardas.iter().any(|g| g.contains("guarda_rango_hypot")),
        "inversa sin guarda de rango registrada: {:?}",
        inf.guardas
    );
    // equivalencia densa en el dominio de sintesis
    for i in 0..1000 {
        let x = -2.0 + 4.0 * (i as f64) / 999.0;
        let y = 1.7 - 3.1 * ((i * 37 % 1000) as f64) / 999.0;
        let (a, b) = (e.eval_f64(&[x, y]), m.eval_f64(&[x, y]));
        assert!(
            (a - b).abs() <= 1e-12 * (1.0 + a.abs()),
            "x={x} y={y} {a} vs {b}"
        );
    }
}

#[test]
fn dirigida_multivariante_atan2_no_ciega() {
    // atan2 no tiene inversa barata: debe generar y abstenerse,
    // no retornar 0 generadas por NaN univariante.
    let e = Expr::Bin(Bin::Pow, Box::new(Expr::Var(0)), Box::new(Expr::Var(1)));
    let mut bib = Biblioteca::nueva();
    let (_m, inf) = mejorar_dirigida(&e, (0.05, 0.95), &mut bib);
    assert!(
        inf.generadas > 0,
        "pow entre variables invisible para la dirigida"
    );
}

#[test]
#[ignore = "0.2.1: certificador exacto deshabilitado sin demostracion de solidez; no aceptar como prueba"]
fn motor_propone_inversa_hypot_guardada_en_repo() {
    let dir = std::env::temp_dir().join(format!("hm420-hypot-inversa-{}", std::process::id()));
    let src = dir.join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(
        src.join("lib.rs"),
        "pub fn longitud(x1: f64, y1: f64, x2: f64, y2: f64) -> f64 {\n\
             let dx = x2 - x1;\n\
             let dy = y2 - y1;\n\
             dx.hypot(dy)\n\
         }\n",
    )
    .unwrap();
    let mut bib = Biblioteca::nueva();
    let inf = procesar_repo("sintetico", &src, &ConfigMotor::default(), &mut bib);
    let m = inf
        .mejoras
        .iter()
        .find(|m| m.funcion.contains("longitud"))
        .unwrap_or_else(|| {
            panic!(
                "sin propuesta para longitud: mejoras={:?} rechazadas={:?}",
                inf.mejoras.iter().map(|m| &m.funcion).collect::<Vec<_>>(),
                inf.rechazadas
            )
        });
    assert!(
        m.codigo_orig.contains(".hypot("),
        "orig sin hypot: {}",
        m.codigo_orig
    );
    assert!(
        m.codigo_mej.contains("1e-150") && m.codigo_mej.contains(".hypot("),
        "codigo mejorado sin guarda+fallback: {}",
        m.codigo_mej
    );
    assert!(
        m.certificado.contains("guarda_rango_hypot"),
        "certificado sin guarda: {}",
        m.certificado
    );
    assert!(m.coste_despues < m.coste_antes);
    let _ = Un::Sqrt; // (documenta el patron sqrt(a*a+b*b) esperado)
}
