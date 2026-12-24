//! HGV multivariante (frentes8): alcanzabilidad con aridad de
//! sitios, impacto con cobertura de dominio y adversarial en caja.
use hypermats_motor::hgv::*;

fn fuentes(codigo: &str) -> Vec<(String, String)> {
    vec![("src/lib.rs".into(), codigo.into())]
}

const VIVA_MULTI: &str = r#"
pub fn simular(xs: &[f64], ys: &[f64]) -> f64 {
    let mut acc = 0.0;
    for i in 0..xs.len() { acc += caliente(xs[i], ys[i], 2.0); }
    acc
}
fn caliente(x: f64, y: f64, z: f64) -> f64 { (x * x + y * y).sqrt() * z }
"#;

fn cand(aridad: usize, cobertura: Option<f64>) -> CandidataHgvMulti {
    CandidataHgvMulti {
        aridad,
        micro_speedup: 4.0,
        fraccion_integral_medida: Some(0.9),
        cobertura_dominio_medida: cobertura,
        coste_fallback: 1.0,
        afirmacion_bit_exacta: true,
        tol_rel: 1e-12,
    }
}

#[test]
fn viva_multivariante_sitios_aridad_y_material_con_cobertura() {
    let alcance = analizar_alcanzabilidad_multi(&fuentes(VIVA_MULTI), None, "caliente");
    assert!(
        matches!(alcance.alcance, Alcanzabilidad::Viva { .. }),
        "{alcance:?}"
    );
    assert_eq!(alcance.aridad_definida, Some(3));
    assert_eq!(alcance.sitios_vivos_aridad_ok, 1);
    assert_eq!(alcance.sitios_vivos_aridad_mismatch, 0);
    let sitio = &alcance.sitios[0];
    assert_eq!(sitio.clasificacion, "vivo");
    assert!(sitio.en_bucle);
    // Tercer argumento literal 2.0 registrado; x/y no literales.
    assert_eq!(sitio.argumentos_literales, vec![None, None, Some(2.0)]);
    let numerico = verificar_numerico_multi(
        |p| (p[0] * p[0] + p[1] * p[1]).sqrt() * p[2],
        |p| (p[0] * p[0] + p[1] * p[1]).sqrt() * p[2],
        &[(-10.0, 10.0), (-10.0, 10.0), (0.5, 4.0)],
        20_000,
    );
    assert_eq!(numerico.bit_identicos, numerico.n, "{numerico:?}");
    let v = evaluar_hgv_multi(&alcance, &cand(3, Some(1.0)), &numerico);
    assert!(v.material, "{:?}", v.motivos);
    assert!(v.integral.unwrap() > 2.0);
}

#[test]
fn cobertura_baja_o_no_medida_mata_materialidad() {
    let alcance = analizar_alcanzabilidad_multi(&fuentes(VIVA_MULTI), None, "caliente");
    let numerico = verificar_numerico_multi(
        |p| p[0] + p[1] + p[2],
        |p| p[0] + p[1] + p[2],
        &[(0.0, 1.0); 3],
        5_000,
    );
    // Caja certificada [0,1]^3 pero solo 10% de llamadas calientes
    // dentro: micro 4x y fracción 0,9 no bastan (lección dominio
    // certificado != dominio real).
    let v = evaluar_hgv_multi(&alcance, &cand(3, Some(0.1)), &numerico);
    assert!(!v.material, "{:?}", v.motivos);
    assert!(v.integral.unwrap() < 1.1, "{:?}", v.integral);
    // Sin cobertura medida tampoco se afirma.
    let v2 = evaluar_hgv_multi(&alcance, &cand(3, None), &numerico);
    assert!(!v2.material && v2.integral.is_none());
    // Fallback con sobrecoste empeora el integral.
    let imp = impacto_amdahl_dominio(4.0, Some(0.9), Some(0.5), 1.2);
    let imp_sin = impacto_amdahl_dominio(4.0, Some(0.9), Some(0.5), 1.0);
    assert!(imp.integral.unwrap() < imp_sin.integral.unwrap());
    // Valores inválidos no producen integral afirmable.
    assert!(impacto_amdahl_dominio(4.0, Some(1.5), Some(1.0), 1.0)
        .integral
        .is_none());
    assert!(impacto_amdahl_dominio(f64::NAN, Some(0.9), Some(1.0), 1.0)
        .integral
        .is_none());
}

#[test]
fn vestigial_multivariante_rechazado_como_pr110() {
    let codigo = r#"
const CORRECCION: bool = false;
pub fn trayectoria(x: f64, y: f64) -> f64 {
    if CORRECCION { corregida(x, y) } else { x + y }
}
fn corregida(x: f64, y: f64) -> f64 { viscosidad(x, y) * 1.01 }
fn viscosidad(t: f64, s: f64) -> f64 { (t / 273.15).powf(1.5) * s }
"#;
    let alcance = analizar_alcanzabilidad_multi(&fuentes(codigo), None, "viscosidad");
    assert!(
        matches!(alcance.alcance, Alcanzabilidad::Vestigial { .. }),
        "{alcance:?}"
    );
    assert_eq!(alcance.sitios_vivos_aridad_ok, 0);
    let numerico = verificar_numerico_multi(
        |p| (p[0] / 273.15).powf(1.5) * p[1],
        |p| {
            let r = p[0] / 273.15;
            r * r.sqrt() * p[1]
        },
        &[(180.0, 350.0), (0.5, 2.0)],
        20_000,
    );
    assert!(numerico.contraejemplo_bit.is_some(), "{numerico:?}");
    let v = evaluar_hgv_multi(&alcance, &cand(2, Some(1.0)), &numerico);
    assert!(!v.material);
    assert_eq!(v.integral, Some(1.0));
    assert!(!v.afirmacion_bit_exacta_valida);
}

#[test]
fn sitio_vivo_aridad_incompatible_degrada_a_desconocida() {
    // El único llamante vivo pasa 1 argumento a una definición de
    // 2 parámetros: homónimo/macro, no evidencia de esta función.
    let codigo = r#"
pub fn usa(x: f64) -> f64 { caliente(x) }
fn caliente(x: f64, y: f64) -> f64 { x + y }
"#;
    let alcance = analizar_alcanzabilidad_multi(&fuentes(codigo), None, "caliente");
    assert!(
        matches!(alcance.alcance, Alcanzabilidad::Desconocida { .. }),
        "{alcance:?}"
    );
    assert_eq!(alcance.sitios_vivos_aridad_mismatch, 1);
}

#[test]
fn adversarial_multi_caza_cancelacion_y_overflow() {
    // Reasociación 3-var: (x+y)+z vs x+(y+z) no es bit-exacta.
    let num = verificar_numerico_multi(
        |p| (p[0] + p[1]) + p[2],
        |p| p[0] + (p[1] + p[2]),
        &[(-1e16, 1e16), (-1e16, 1e16), (-1.0, 1.0)],
        20_000,
    );
    assert!(num.contraejemplo_bit.is_some(), "{num:?}");
    assert!(num.max_ulp >= 1);
    // sqrt(x^2+y^2) desborda donde hypot no: disparidad de escala.
    let num2 = verificar_numerico_multi(
        |p| p[0].hypot(p[1]),
        |p| (p[0] * p[0] + p[1] * p[1]).sqrt(),
        &[(-1e200, 1e200), (-1e200, 1e200)],
        20_000,
    );
    assert!(num2.desajustes_nan_inf >= 1, "{num2:?}");
    // max_rel solo acumula puntos finitos en ambos brazos; el
    // overflow se caza como desajuste inf, no como rel.
    // Signo de cero por coordenada.
    let num3 = verificar_numerico_multi(
        |p| p[0] * p[1],
        |p| {
            let r = p[0] * p[1];
            if r == 0.0 {
                0.0
            } else {
                r
            }
        },
        &[(-1.0, 1.0), (-1.0, 1.0)],
        5_000,
    );
    assert!(num3.desajustes_signo_cero >= 1, "{num3:?}");
}

#[test]
fn puntos_multi_deterministas_acotados_y_en_caja() {
    let doms = [(-2.0, 3.0), (0.0, 1.0), (10.0, 20.0), (-1.0, -0.5)];
    let a = puntos_adversariales_multi(&doms, 10_000);
    let b = puntos_adversariales_multi(&doms, 10_000);
    assert_eq!(a.len(), b.len());
    assert!(a
        .iter()
        .zip(&b)
        .all(|(x, y)| x.iter().zip(y).all(|(u, v)| u.to_bits() == v.to_bits())));
    assert!(a.len() <= 120_000);
    assert!(a
        .iter()
        .all(|p| p.iter().zip(&doms).all(|(x, (lo, hi))| x >= lo && x <= hi)));
    // Esquinas presentes (2^4) y sin duplicados por bits.
    assert!(a.iter().any(|p| p == &vec![-2.0, 0.0, 10.0, -1.0]));
    assert!(a.iter().any(|p| p == &vec![3.0, 1.0, 20.0, -0.5]));
    let mut claves: Vec<Vec<u64>> = a
        .iter()
        .map(|p| p.iter().map(|x| x.to_bits()).collect())
        .collect();
    claves.sort();
    claves.dedup();
    assert_eq!(claves.len(), a.len());
    // Dominio inválido: vacío, y el veredicto no afirma nada.
    assert!(puntos_adversariales_multi(&[(1.0, 0.0), (0.0, 1.0)], 1_000).is_empty());
    assert!(puntos_adversariales_multi(&[(0.0, f64::INFINITY)], 1_000).is_empty());
    // Aridad alta acotada.
    let doms16 = [(0.0, 1.0); 16];
    assert!(puntos_adversariales_multi(&doms16, 100_000).len() <= 120_000);
}

#[test]
fn metodo_con_self_aridad_sin_self() {
    let codigo = r#"
pub struct S;
impl S {
    pub fn usa(&self, x: f64, y: f64) -> f64 { self.caliente(x, y) }
    fn caliente(&self, x: f64, y: f64) -> f64 { x * y }
}
"#;
    let alcance = analizar_alcanzabilidad_multi(&fuentes(codigo), None, "caliente");
    assert!(alcance.tiene_self);
    assert_eq!(alcance.aridad_definida, Some(2));
    assert_eq!(alcance.sitios_vivos_aridad_ok, 1, "{alcance:?}");
    assert!(matches!(alcance.alcance, Alcanzabilidad::Viva { .. }));
}

#[test]
fn pipeline_multivariante_anota_hgv_multi() {
    use hypermats_motor::breakthrough::dirigida::Biblioteca;
    use hypermats_motor::motor::{procesar_repo, ConfigMotor};
    let dir = std::env::temp_dir().join(format!("hm08-hgv-multi-{}", std::process::id()));
    let src = dir.join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(
        src.join("lib.rs"),
        "fn costosa(x: f64, y: f64) -> f64 {\n\
         let a = x.powf(3.0) + y.powf(3.0);\n\
         let b = (x + y).powf(2.0) + (x - y).powf(2.0);\n\
         (a * b).ln().exp() + x.powf(4.0) * y.powf(4.0)\n}\n\
         pub fn usa(x: f64, y: f64) -> f64 { costosa(x, y) + costosa(y, x) }\n",
    )
    .unwrap();
    let mut bib = Biblioteca::nueva();
    let inf = procesar_repo("sintetico", &src, &ConfigMotor::default(), &mut bib);
    let m = inf
        .mejoras
        .iter()
        .find(|m| m.funcion == "costosa")
        .unwrap_or_else(|| {
            panic!(
                "sin mejora multivariante: mejoras={:?} rechazadas={:?}",
                inf.mejoras.iter().map(|m| &m.funcion).collect::<Vec<_>>(),
                inf.rechazadas
            )
        });
    assert_eq!(m.nvars, 2, "{m:?}");
    assert!(m.hgv_alcance.starts_with("viva("), "{}", m.hgv_alcance);
    assert!(
        m.certificado
            .contains("hgv_multi aridad=2 sitios_vivos_ok=2"),
        "{}",
        m.certificado
    );
    assert!(!m.hgv_material, "material sin fracción/cobertura medidas");
    std::fs::remove_dir_all(&dir).ok();
}
