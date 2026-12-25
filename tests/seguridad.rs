use hypermats_motor::breakthrough::aproximacion::{AproximacionCertificada, Segmento};
use hypermats_motor::breakthrough::dirigida::Biblioteca;
use hypermats_motor::breakthrough::extractor_completo::A;
use hypermats_motor::breakthrough::extractor_rust::{codigo_rust_aprox, codigo_rust_expr};
use hypermats_motor::breakthrough::flujo_repos::inventario_repo;
use hypermats_motor::breakthrough::real::Expr;
use hypermats_motor::motor::{generar_bench, procesar_repo, ConfigMotor, MejoraMotor};

#[test]
fn msrv_declarado_es_el_verificado() {
    let cargo = include_str!("../Cargo.toml");
    let readme = include_str!("../README.md");
    let ci = include_str!("../.github/workflows/ci.yml");
    assert!(cargo.contains("rust-version = \"1.86\""));
    assert!(readme.contains("Rust 1.86 or newer"));
    assert!(ci.contains("\"1.86\""));
}

#[test]
fn codegen_no_interpola_identificadores_ni_constantes_sin_escape() {
    let e = Expr::Bin(
        hypermats_motor::breakthrough::real::Bin::Add,
        Box::new(Expr::Var(0)),
        Box::new(Expr::Const(f64::INFINITY)),
    );
    let codigo = codigo_rust_expr(&e, "x; std::process::exit(1); //");
    assert!(!codigo.contains("process::exit"), "{codigo}");
    assert!(
        codigo.contains("f64::from_bits(0x7ff0000000000000)"),
        "{codigo}"
    );
    assert!(!codigo.contains("inf)"), "{codigo}");

    let nan = f64::from_bits(0x7ff8_0000_0000_1234);
    assert_eq!(A::Const(nan).codigo(), "f64::from_bits(0x7ff8000000001234)");

    let ap = AproximacionCertificada {
        a: f64::NEG_INFINITY,
        b: 1.0,
        segmentos: vec![Segmento {
            a: 0.0,
            b: 1.0,
            coef: vec![f64::NAN, -0.0],
            err_rejilla: 0.0,
            cota: 0.0,
        }],
        tol_abs: 0.0,
        tol_rel: 0.0,
        sondas: 0,
    };
    let codigo = codigo_rust_aprox(&ap, "f() {} fn evil");
    assert!(codigo.starts_with("pub fn mejorada("), "{codigo}");
    assert!(!codigo.contains("evil"), "{codigo}");
    assert!(codigo.contains("f64::from_bits"), "{codigo}");
}

#[test]
fn bench_escapa_nombres_no_confiables() {
    let m = MejoraMotor {
        repo: "repo\"; evil();//".into(),
        funcion: "f\\\n\"".into(),
        via: "reformulacion",
        coste_antes: 10,
        coste_despues: 1,
        nvars: 1,
        max_rel: 0.0,
        certificado: String::new(),
        codigo_orig: "v[0]".into(),
        codigo_mej: "v[0]".into(),
        sondas: 0,
        nodos_certificacion: 0,
        setup_ms: 0.0,
        hgv_alcance: String::new(),
        hgv_material: false,
    };
    let bench = generar_bench(&[m], 1);
    assert!(bench.contains("repo\\\"; evil();//"), "{bench}");
    assert!(!bench.contains("bench(\"repo\";"), "{bench}");
}

#[cfg(unix)]
#[test]
fn recorrido_no_sigue_symlinks_fuera_de_la_raiz() {
    let base = std::env::temp_dir().join(format!("hm-seguridad-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let repo = base.join("repo");
    let fuera = base.join("fuera");
    std::fs::create_dir_all(repo.join("src")).unwrap();
    std::fs::create_dir_all(&fuera).unwrap();
    std::fs::write(
        repo.join("src/lib.rs"),
        "pub fn dentro(x: f64) -> f64 { x + 1.0 }\n",
    )
    .unwrap();
    std::fs::write(
        fuera.join("secreto.rs"),
        "pub fn fuera(x: f64) -> f64 { x.powf(1.5) }\n",
    )
    .unwrap();
    std::os::unix::fs::symlink(&fuera, repo.join("src/enlace_dir")).unwrap();
    std::os::unix::fs::symlink(fuera.join("secreto.rs"), repo.join("src/enlace.rs")).unwrap();
    // A symlink cycle must not hang the scanner either.
    std::os::unix::fs::symlink(&repo, repo.join("src/ciclo")).unwrap();

    let inv = inventario_repo(&repo);
    assert_eq!(inv.archivos_rs, 1, "{inv:?}");
    assert_eq!(inv.pub_fn, 1, "{inv:?}");

    let mut bib = Biblioteca::default();
    let inf = procesar_repo("repo", &repo.join("src"), &ConfigMotor::default(), &mut bib);
    assert_eq!(inf.archivos, 1, "{inf:?}");
    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn cli_no_propone_cancelar_exp_ln_sin_dominio_demostrado() {
    // MiniSol audit counterexample: ln(exp(1000)) overflows to inf
    // in f64; it is not 1000.  The reduced analysis box must not be
    // presented as a caller contract.
    assert_eq!(1000.0f64.exp().ln(), f64::INFINITY);
    assert!((-1.0f64).ln().exp().is_nan());

    let base = std::env::temp_dir().join(format!("hm-exp-ln-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let src = base.join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(
        src.join("lib.rs"),
        "pub fn f(x: f64) -> f64 { x.exp().ln() }\n\
         pub fn g(x: f64) -> f64 { x.ln().exp() }\n",
    )
    .unwrap();
    let mut bib = Biblioteca::default();
    let inf = procesar_repo("audit", &src, &ConfigMotor::default(), &mut bib);
    assert!(
        inf.mejoras
            .iter()
            .all(|m| m.funcion != "f" && m.funcion != "g"),
        "exp/ln cancellation proposed without domain proof: {:?}",
        inf.mejoras
    );
    let _ = std::fs::remove_dir_all(&base);
}
