use hypermats_motor::breakthrough::certificacion::certificar_exacta;
use hypermats_motor::breakthrough::dirigida::Biblioteca;
use hypermats_motor::breakthrough::garantias::ln_beta_riguroso;
use hypermats_motor::breakthrough::real::{Bin, Expr};
use hypermats_motor::motor::{generar_bench, procesar_repo, ConfigMotor};

#[test]
fn garantias_ln_beta_contiene_valor() {
    let (lo, hi, cota) = ln_beta_riguroso(2.5, 3.5);
    let verdadero = -3.301835269962053f64;
    assert!(lo <= verdadero && verdadero <= hi, "[{lo}, {hi}]");
    assert!(
        hi.is_infinite() && cota.is_infinite(),
        "0.2.1: solo encierro trivial sound"
    );
}

#[test]
fn certificador_refuta_falsa() {
    let a = Expr::Var(0);
    let b = Expr::Var(1);
    let cara = Expr::Bin(Bin::Mul, Box::new(a.clone()), Box::new(a.clone()));
    let barata = Expr::Bin(Bin::Add, Box::new(a), Box::new(b));
    let c = certificar_exacta(&cara, &barata, ((0.1, 0.9), (0.1, 0.9)));
    assert_ne!(c.estado, "exacta", "certificado falso: {}", c.detalle);
}

#[test]
fn pipeline_repo_sintetico_extremo_a_extremo() {
    let dir = std::env::temp_dir().join(format!("hm420-motor-test-{}", std::process::id()));
    let src = dir.join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(
        src.join("lib.rs"),
        "pub fn costosa(x: f64) -> f64 {\n\
             let a = x.powf(3.0) + x.powf(2.0);\n\
             let b = (1.0 - x).powf(2.0);\n\
             (a * b).ln().exp() + x.powf(4.0) * (1.0 - x).powf(3.0)\n\
         }\n\
         pub fn barata(x: f64) -> f64 { x + 1.0 }\n",
    )
    .unwrap();
    let mut bib = Biblioteca::nueva();
    let inf = procesar_repo("sintetico", &src, &ConfigMotor::default(), &mut bib);
    assert!(inf.candidatas >= 2, "candidatas={}", inf.candidatas);
    assert!(inf.extraidas >= 1, "extraidas={}", inf.extraidas);
    // 0.2.1: certificadores deshabilitados; abstencion es el resultado
    // correcto, no una mejora presentada como probada.
    assert!(inf.mejoras.iter().all(|m| !m.hgv_material));
    for m in &inf.mejoras {
        assert!(m.max_rel < 1e-9 || m.via == "aproximacion_experimental_no_prueba");
    }
    let bench = generar_bench(&inf.mejoras, 4);
    assert!(bench.contains("BENCH") && bench.contains("black_box"));
    std::fs::remove_dir_all(&dir).ok();
}
