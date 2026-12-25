//! Integracion final 420: candidatura generica + tipos/CSE + veto
//! hypot/dominio inferido en un solo motor (regresion de las tres
//! ramas sobre el pipeline publico, no sobre copias disjuntas).
use hypermats_motor::breakthrough::dirigida::Biblioteca;
use hypermats_motor::motor::{procesar_repo, ConfigMotor};

fn repo(nombre: &str, codigo: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("hm420-final-{nombre}-{}", std::process::id()));
    let src = dir.join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(src.join("lib.rs"), codigo).unwrap();
    src
}

#[test]
fn veto_hypot_no_introduce_libm_cara() {
    // sqrt(a*a+b*b) reformula a hypot (estabilidad) pero pierde
    // integral 0,17-0,39x: el motor final debe vetarlo, no aplicarlo.
    let src = repo(
        "hypot",
        "pub fn dist(x: f64, y: f64) -> f64 {\n\
             let a = (x - y) * (x + 2.0);\n\
             let b = (y - x) * (y + 3.0);\n\
             (a * a + b * b).sqrt() + (x * y).exp() + (x + y).sin().exp()\n\
         }\n",
    );
    let mut bib = Biblioteca::nueva();
    let inf = procesar_repo("sintetico", &src, &ConfigMotor::default(), &mut bib);
    for m in &inf.mejoras {
        assert!(
            !(m.codigo_mej.contains(".hypot(") && !m.codigo_orig.contains(".hypot(")),
            "hypot introducido sin veto: {} -> {}",
            m.codigo_orig,
            m.codigo_mej
        );
    }
    assert!(
        inf.rechazadas
            .iter()
            .any(|r| r.contains("veto_libm_cara_hypot"))
            || inf
                .mejoras
                .iter()
                .all(|m| !m.codigo_mej.contains(".hypot(")),
        "sin veto registrado: rechazadas={:?}",
        inf.rechazadas
    );
    std::fs::remove_dir_all(src.parent().unwrap()).ok();
}

#[test]
fn dominio_inferido_no_contrato_ciego() {
    // Univariante cara solo bajo sin/cos: si la rama nivel A acepta,
    // el certificado debe declarar dominio inferido (periodo_trig o
    // unitario) con fallback, nunca el contrato [0.05,0.95].
    let src = repo(
        "dominio",
        "pub fn grav(x: f64) -> f64 {\n\
             9.78 * (1.0 + 0.0053 * x.sin().powi(2) - 0.000006 * (2.0 * x).sin().powi(2))\n\
             + (x.sin() * 2.0).exp() + (x.cos() * 3.0).exp()\n\
         }\n",
    );
    let mut bib = Biblioteca::nueva();
    let inf = procesar_repo("sintetico", &src, &ConfigMotor::default(), &mut bib);
    for m in &inf.mejoras {
        if m.via == "aproximacion_experimental_no_prueba" {
            assert!(
                m.certificado.contains("fallback_fuera"),
                "{}",
                m.certificado
            );
            assert!(
                !m.certificado.contains("[0.05,0.95]"),
                "aceptada en contrato ciego: {}",
                m.certificado
            );
            assert!(m.max_rel < 1e-8, "max_rel medido {:e}", m.max_rel);
        }
    }
    std::fs::remove_dir_all(src.parent().unwrap()).ok();
}
