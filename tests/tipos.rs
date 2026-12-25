//! Frente tipos/CSE/falsa-certificacion (420, tras masiva).
use hypermats_motor::breakthrough::dirigida::Biblioteca;
use hypermats_motor::breakthrough::extractor_completo::{construir_indice, extraer_completa};
use hypermats_motor::motor::{procesar_repo, ConfigMotor};

fn repo(nombre: &str, codigo: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("hm420-tipos-{nombre}-{}", std::process::id()));
    let src = dir.join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(src.join("lib.rs"), codigo).unwrap();
    src
}

#[test]
fn powi_es_producto_no_powf() {
    let fuentes = vec![(
        "t.rs".into(),
        "pub fn f(x: f64) -> f64 { x.powi(3) + x.powi(-2) }".into(),
    )];
    let indice = construir_indice(&fuentes);
    let ex = extraer_completa(&indice, &indice.defs[0]).unwrap();
    assert!(!ex.arbol.codigo().contains("powf"), "{}", ex.arbol.codigo());
    assert!(
        ex.arbol.coste() < 25,
        "coste powi inflado: {}",
        ex.arbol.coste()
    );
    // base negativa: powi semantica, powf daria NaN
    assert!((ex.arbol.eval(&[-2.0]) - (-8.0 + 0.25)).abs() < 1e-12);
    assert!(!ex.es_f32);
}

#[test]
fn f32_marcado_y_sin_mejora() {
    let fuentes = vec![(
        "t.rs".into(),
        "pub fn f(x: f32) -> f32 { (x * 2.0).exp() + (x * 2.0).exp() \
         + x.powi(3) + x.sin().exp() }"
            .into(),
    )];
    let indice = construir_indice(&fuentes);
    let ex = extraer_completa(&indice, &indice.defs[0]).unwrap();
    assert!(ex.es_f32);
    let src = repo(
        "f32",
        "pub fn f(x: f32) -> f32 { (x * 2.0).exp() + (x * 2.0).exp() \
         + x.powi(3) + x.sin().exp() + x.cos().exp() }\n",
    );
    let mut bib = Biblioteca::nueva();
    let inf = procesar_repo("sintetico", &src, &ConfigMotor::default(), &mut bib);
    assert!(
        inf.mejoras.is_empty(),
        "mejora f32 afirmada: {:?}",
        inf.mejoras.len()
    );
    assert!(
        inf.rechazadas
            .iter()
            .any(|r| r.contains("tipo_f32_no_modelado")),
        "{:?}",
        inf.rechazadas
    );
}

#[test]
fn cast_no_f64_abstiene() {
    for codigo in [
        "pub fn f(x: f64) -> f64 { (x as f32) as f64 + x.exp() }",
        "pub fn f(x: f64) -> f64 { (x as i32) as f64 + x.exp() }",
    ] {
        let fuentes = vec![("t.rs".into(), codigo.into())];
        let indice = construir_indice(&fuentes);
        let r = extraer_completa(&indice, &indice.defs[0]);
        assert!(
            matches!(&r, Err(m) if m.contains("cast_no_modelado")),
            "{codigo}: {:?}",
            r.map(|e| e.arbol.codigo())
        );
    }
    // as f64 si es identidad exacta
    let fuentes = vec![(
        "t.rs".into(),
        "pub fn f(x: f64) -> f64 { x as f64 + x.exp() }".into(),
    )];
    let indice = construir_indice(&fuentes);
    assert!(extraer_completa(&indice, &indice.defs[0]).is_ok());
}

#[test]
fn cse_coste_y_codegen() {
    let fuentes = vec![(
        "t.rs".into(),
        "pub fn f(x: f64) -> f64 { let a = (x * 2.0).exp(); \
         a * a + a + (x * 2.0).exp() }"
            .into(),
    )];
    let indice = construir_indice(&fuentes);
    let ex = extraer_completa(&indice, &indice.defs[0]).unwrap();
    assert!(
        ex.arbol.coste_cse() < ex.arbol.coste(),
        "cse {} !< {}",
        ex.arbol.coste_cse(),
        ex.arbol.coste()
    );
    let cod = ex.arbol.codigo_cse();
    assert!(cod.contains("let __c0"), "{cod}");
    assert_eq!(cod.matches(".exp()").count(), 1, "{cod}");
}

#[test]
fn aproximacion_max_rel_es_medido_no_cota() {
    // Univariante cara sin mejora exacta debil: si la rama nivel A
    // acepta, max_rel debe ser el error denso medido (<=~tol), no
    // cota_rel (ratio a tol, ~1). Regresion masiva halfway/lanczos3.
    let src = repo(
        "aprox",
        "pub fn f(x: f64) -> f64 { (x * 3.0).sin().exp() \
         + (x * 2.0).cos().exp() + (1.0 + x).ln().exp() }\n",
    );
    let mut bib = Biblioteca::nueva();
    let inf = procesar_repo("sintetico", &src, &ConfigMotor::default(), &mut bib);
    for m in &inf.mejoras {
        if m.via == "aproximacion_experimental_no_prueba" {
            assert!(
                m.max_rel < 1e-8,
                "max_rel={:e} certificado={}",
                m.max_rel,
                m.certificado
            );
            assert!(m.certificado.contains("ratio_denso"), "{}", m.certificado);
            assert!(
                m.certificado.contains("dominio_experimental_no_prueba"),
                "{}",
                m.certificado
            );
        }
    }
}
