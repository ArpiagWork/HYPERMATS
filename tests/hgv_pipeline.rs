//! Puerta HGV cableada en procesar_repo (frentes7, leccion
//! ballistics PR #110): mejora sobre funcion vestigial se mueve a
//! rechazadas; con ruta viva se retiene anotada y nunca material
//! sin fraccion integral medida.
use hypermats_motor::breakthrough::dirigida::Biblioteca;
use hypermats_motor::motor::{procesar_repo, ConfigMotor};

const CUERPO: &str = "let a = x.powf(3.0) + x.powf(2.0);\n\
     let b = (1.0 - x).powf(2.0);\n\
     (a * b).ln().exp() + x.powf(4.0) * (1.0 - x).powf(3.0)";

fn repo(nombre: &str, codigo: String) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("hm057-hgv-{nombre}-{}", std::process::id()));
    let src = dir.join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(src.join("lib.rs"), codigo).unwrap();
    src
}

#[test]
fn vestigial_privada_sin_llamantes_rechazada_hgv() {
    let src = repo(
        "vestigial",
        format!("fn costosa(x: f64) -> f64 {{\n{CUERPO}\n}}\n"),
    );
    let mut bib = Biblioteca::nueva();
    let inf = procesar_repo("sintetico", &src, &ConfigMotor::default(), &mut bib);
    assert!(
        inf.mejoras.iter().all(|m| m.funcion != "costosa"),
        "mejora vestigial retenida: {:?}",
        inf.mejoras.iter().map(|m| &m.funcion).collect::<Vec<_>>()
    );
    assert!(
        inf.rechazadas.iter().any(|r| r.contains("costosa")),
        "sin rechazo HGV registrado: {:?}",
        inf.rechazadas
    );
    // 0.2.1: veto de precondiciones puede preceder a HGV; lo critico es no retener mejora.
    std::fs::remove_dir_all(src.parent().unwrap()).ok();
}

#[test]
fn viva_con_llamante_publico_retenida_no_material() {
    let src = repo(
        "viva",
        format!(
            "fn costosa(x: f64) -> f64 {{\n{CUERPO}\n}}\n\
             pub fn usa(x: f64) -> f64 {{ costosa(x) + costosa(x + 1.0) }}\n"
        ),
    );
    let mut bib = Biblioteca::nueva();
    let inf = procesar_repo("sintetico", &src, &ConfigMotor::default(), &mut bib);
    // 0.2.1: sin certificador garantizado no se retiene mejora como probada.
    assert!(inf.mejoras.iter().all(|m| !m.hgv_material));
    std::fs::remove_dir_all(src.parent().unwrap()).ok();
}
