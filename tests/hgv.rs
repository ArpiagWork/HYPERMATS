//! HGV fortalecido: regresión permanente ballistics-engine PR #110
//! (vestigial + doble redondeo) y controles positivo/negativos.
use hypermats_motor::hgv::*;

fn fuentes(codigo: &str) -> Vec<(String, String)> {
    vec![("src/lib.rs".into(), codigo.into())]
}

/// Fixture PR #110: producción usa Sutherland sin corregir; la
/// corrección de bajo Reynolds está tras const false y su helper
/// de viscosidad solo se alcanza por esa ruta muerta y un test.
const PR110: &str = r#"
const CORRECCION_BAJO_REYNOLDS: bool = false;
pub fn trayectoria(t_k: f64) -> f64 {
    if CORRECCION_BAJO_REYNOLDS {
        apply_reynolds_correction(t_k)
    } else {
        viscosidad_sin_corregir(t_k)
    }
}
fn viscosidad_sin_corregir(t_k: f64) -> f64 { 1.716e-5 * (t_k / 273.15).powf(1.5) }
fn apply_reynolds_correction(t_k: f64) -> f64 { calculate_air_viscosity(t_k) * 1.01 }
fn calculate_air_viscosity(temperature_k: f64) -> f64 {
    const MU0: f64 = 1.716e-5; const T0: f64 = 273.15; const S: f64 = 110.4;
    MU0 * (T0 + S) / (temperature_k + S) * (temperature_k / T0).powf(1.5)
}
#[cfg(test)]
mod tests {
    #[test]
    fn viscosidad_ok() { assert!(super::calculate_air_viscosity(300.0) > 0.0); }
}
"#;

fn sutherland_orig(t: f64) -> f64 {
    const MU0: f64 = 1.716e-5;
    const T0: f64 = 273.15;
    const S: f64 = 110.4;
    MU0 * (T0 + S) / (t + S) * (t / T0).powf(1.5)
}
fn sutherland_mej(t: f64) -> f64 {
    const MU0: f64 = 1.716e-5;
    const T0: f64 = 273.15;
    const S: f64 = 110.4;
    let r = t / T0;
    MU0 * (T0 + S) / (t + S) * (r * r.sqrt())
}

#[test]
fn pr110_rechazo_vestigial_y_doble_redondeo() {
    let alcance = analizar_alcanzabilidad(&fuentes(PR110), None, "calculate_air_viscosity");
    assert!(
        matches!(alcance, Alcanzabilidad::Vestigial { .. }),
        "alcance={alcance:?}"
    );
    let numerico = verificar_numerico(sutherland_orig, sutherland_mej, (180.0, 350.0), 200_000);
    // Doble redondeo: hay contraejemplo bit a bit en el dominio físico.
    assert!(numerico.contraejemplo_bit.is_some(), "{numerico:?}");
    assert!(numerico.max_ulp >= 1);
    assert!(numerico.bit_identicos < numerico.n);
    // Aunque se afirmara fracción integral 0,9 y micro 3,41× (lo
    // medido en PR #110), vestigial => integral 1,0×, no material.
    let veredicto = evaluar_hgv(
        &alcance,
        &CandidataHgv {
            micro_speedup: 3.41,
            fraccion_integral_medida: Some(0.9),
            afirmacion_bit_exacta: true,
            tol_rel: 1e-12,
        },
        &numerico,
    );
    assert!(!veredicto.material, "{:?}", veredicto.motivos);
    assert!(!veredicto.afirmacion_bit_exacta_valida);
    assert_eq!(veredicto.integral, Some(1.0));
    assert!(veredicto.motivos.iter().any(|m| m.contains("vestigial")));
    assert!(veredicto
        .motivos
        .iter()
        .any(|m| m.contains("bit-exacta RECHAZADA")));
}

#[test]
fn viva_en_bucle_con_impacto_es_material() {
    let codigo = r#"
pub fn simular(xs: &[f64]) -> f64 {
    let mut acc = 0.0;
    for x in xs { acc += caliente(*x); }
    acc
}
fn caliente(x: f64) -> f64 { (x * x + 1.0).sqrt() }
"#;
    let alcance = analizar_alcanzabilidad(&fuentes(codigo), None, "caliente");
    match &alcance {
        Alcanzabilidad::Viva {
            llamantes,
            en_bucle,
        } => {
            assert_eq!(llamantes, &vec!["simular".to_string()]);
            assert!(*en_bucle);
        }
        otro => panic!("alcance={otro:?}"),
    }
    let numerico = verificar_numerico(
        |x| (x * x + 1.0).sqrt(),
        |x| (x * x + 1.0).sqrt(),
        (-10.0, 10.0),
        50_000,
    );
    let v = evaluar_hgv(
        &alcance,
        &CandidataHgv {
            micro_speedup: 3.0,
            fraccion_integral_medida: Some(0.8),
            afirmacion_bit_exacta: true,
            tol_rel: 1e-12,
        },
        &numerico,
    );
    assert!(v.material, "{:?}", v.motivos);
    assert!(v.afirmacion_bit_exacta_valida);
    assert!(v.integral.unwrap() > 2.0);
}

#[test]
fn solo_superficie_publica_no_es_material_sin_evidencia() {
    let codigo = "pub fn caliente(x: f64) -> f64 { x.powf(1.5) }\n";
    let alcance = analizar_alcanzabilidad(&fuentes(codigo), None, "caliente");
    assert_eq!(alcance, Alcanzabilidad::SoloSuperficiePublica);
    let numerico = verificar_numerico(|x| x, |x| x, (0.0, 1.0), 1_000);
    let v = evaluar_hgv(
        &alcance,
        &CandidataHgv {
            micro_speedup: 5.0,
            fraccion_integral_medida: Some(0.99),
            afirmacion_bit_exacta: false,
            tol_rel: 1e-12,
        },
        &numerico,
    );
    assert!(!v.material);
    assert_eq!(v.integral, None);
}

#[test]
fn micro_alto_fraccion_baja_no_material_amdahl() {
    let imp = impacto_amdahl(10.0, Some(0.1));
    assert!(imp.integral.unwrap() < 1.11, "{:?}", imp.integral);
    let codigo = "pub fn a(x: f64) -> f64 { b(x) }\nfn b(x: f64) -> f64 { x + 1.0 }\n";
    let alcance = analizar_alcanzabilidad(&fuentes(codigo), None, "b");
    let numerico = verificar_numerico(|x| x + 1.0, |x| x + 1.0, (-1.0, 1.0), 1_000);
    let v = evaluar_hgv(
        &alcance,
        &CandidataHgv {
            micro_speedup: 10.0,
            fraccion_integral_medida: Some(0.1),
            afirmacion_bit_exacta: true,
            tol_rel: 1e-12,
        },
        &numerico,
    );
    assert!(!v.material);
    // Sin fracción medida tampoco se afirma materialidad.
    let v2 = evaluar_hgv(
        &alcance,
        &CandidataHgv {
            micro_speedup: 10.0,
            fraccion_integral_medida: None,
            afirmacion_bit_exacta: true,
            tol_rel: 1e-12,
        },
        &numerico,
    );
    assert!(!v2.material && v2.integral.is_none());
}

#[test]
fn cfg_feature_no_default_es_vestigial() {
    let codigo = r#"
pub fn a(x: f64) -> f64 { x + 1.0 }
#[cfg(feature = "experimental")]
pub fn caliente(x: f64) -> f64 { x.powf(1.5) }
"#;
    let cargo = "[features]\ndefault = [\"std\"]\nexperimental = []\n";
    let alcance = analizar_alcanzabilidad(&fuentes(codigo), Some(cargo), "caliente");
    assert!(
        matches!(alcance, Alcanzabilidad::Vestigial { .. }),
        "{alcance:?}"
    );
    // Si la feature entra en default, pasa a superficie pública.
    let cargo2 = "[features]\ndefault = [\"experimental\"]\n";
    let alcance2 = analizar_alcanzabilidad(&fuentes(codigo), Some(cargo2), "caliente");
    assert_eq!(alcance2, Alcanzabilidad::SoloSuperficiePublica);
}

#[test]
fn adversarial_caza_signo_cero_y_nan_inf() {
    // Mejora que pierde el signo de -0 y convierte inf en finito.
    let numerico = verificar_numerico(
        |x| x,
        |x| {
            if x == 0.0 {
                0.0
            } else if x.is_infinite() {
                1e308
            } else {
                x
            }
        },
        (-1.0, 1.0),
        10_000,
    );
    assert!(numerico.desajustes_signo_cero >= 1, "{numerico:?}");
    assert!(numerico.desajustes_nan_inf >= 1, "{numerico:?}");
    let codigo = "pub fn a(x: f64) -> f64 { b(x) }\nfn b(x: f64) -> f64 { x }\n";
    let alcance = analizar_alcanzabilidad(&fuentes(codigo), None, "b");
    let v = evaluar_hgv(
        &alcance,
        &CandidataHgv {
            micro_speedup: 4.0,
            fraccion_integral_medida: Some(0.9),
            afirmacion_bit_exacta: false,
            tol_rel: 1e-9,
        },
        &numerico,
    );
    assert!(!v.material, "{:?}", v.motivos);
}

#[test]
fn tolerancia_excedida_rechaza_aunque_viva() {
    let numerico = verificar_numerico(|x| x.sin(), |x| x.sin() * 1.001, (-3.0, 3.0), 50_000);
    assert!(numerico.max_rel > 1e-12);
    let codigo = "pub fn a(x: f64) -> f64 { b(x) }\nfn b(x: f64) -> f64 { x.sin() }\n";
    let alcance = analizar_alcanzabilidad(&fuentes(codigo), None, "b");
    let v = evaluar_hgv(
        &alcance,
        &CandidataHgv {
            micro_speedup: 4.0,
            fraccion_integral_medida: Some(0.9),
            afirmacion_bit_exacta: false,
            tol_rel: 1e-12,
        },
        &numerico,
    );
    assert!(!v.material);
}

#[test]
fn nombre_ambiguo_o_ausente_es_desconocida() {
    let codigo = "fn b(x: f64) -> f64 { x }\nfn b(x: f64) -> f64 { x + 1.0 }\n";
    assert!(matches!(
        analizar_alcanzabilidad(&fuentes(codigo), None, "b"),
        Alcanzabilidad::Desconocida { .. }
    ));
    assert!(matches!(
        analizar_alcanzabilidad(&fuentes(codigo), None, "no_existe"),
        Alcanzabilidad::Desconocida { .. }
    ));
}

#[test]
fn pub_solo_llamantes_test_es_superficie_publica_no_vestigial() {
    // plasmoid sweet_parker_rate / gravitational phase_transition_shape:
    // pub, único llamante interno en test. Uso externo posible sin
    // evidencia integral: SoloSuperficiePublica, no Vestigial.
    let codigo = "pub fn caliente(x: f64) -> f64 { x.powf(1.5) }\n#[cfg(test)]\nmod t { #[test] fn u() { assert!(super::caliente(2.0) > 0.0); } }\n";
    let a = analizar_alcanzabilidad(&fuentes(codigo), None, "caliente");
    assert_eq!(a, Alcanzabilidad::SoloSuperficiePublica);
}

#[test]
fn emoji_en_fuente_no_panica() {
    // ballistics-engine: '🎯' en comentarios/strings rompía el
    // corte src_san[i..i+3] y la ventana de 400 bytes.
    let relleno = "🎯".repeat(150);
    let codigo = format!(
        "// {relleno}\npub fn a(x: f64) -> f64 {{ b(x) }}\nfn b(x: f64) -> f64 {{ x.powf(1.5) }}\n"
    );
    let a = analizar_alcanzabilidad(&fuentes(&codigo), None, "b");
    assert!(matches!(a, Alcanzabilidad::Viva { .. }), "{a:?}");
}

#[test]
fn optin_false_literal_no_es_ruta_de_produccion() {
    // ballistics real: producción pasa false al flag; solo la API
    // pub opt-in podría activarlo. No Viva: SoloSuperficiePublica.
    let codigo = r#"
pub fn solver(t: f64) -> f64 { drag(t, false) }
pub fn drag(t: f64, aplicar: bool) -> f64 {
    if aplicar && t > 0.0 { correccion(t) } else { t }
}
fn correccion(t: f64) -> f64 { viscosidad(t) }
fn viscosidad(t: f64) -> f64 { t.powf(1.5) }
"#;
    let a = analizar_alcanzabilidad(&fuentes(codigo), None, "viscosidad");
    assert_eq!(a, Alcanzabilidad::SoloSuperficiePublica);
    // Control: si producción pasa true, sí es Viva.
    let codigo2 = codigo.replace("drag(t, false)", "drag(t, true)");
    let a2 = analizar_alcanzabilidad(&fuentes(&codigo2), None, "viscosidad");
    assert!(matches!(a2, Alcanzabilidad::Viva { .. }), "{a2:?}");
}
#[test]
fn dbg_optin_estructura_real() {
    let codigo = r#"
pub fn solver(t: f64) -> f64 {
    drag(t, 1.0, false, false, None, Some(1.0), Some(2.0), Some(3.0), Some(4.0), Some(t))
}
pub fn drag(mach: f64, modelo: f64, transonica: bool, aplicar: bool,
            forma: Option<f64>, cal: Option<f64>, peso: Option<f64>,
            vel: Option<f64>, rho: Option<f64>, temp: Option<f64>) -> f64 {
    let mut cd = mach + modelo;
    if aplicar && mach < 1.0 {
        if let (Some(v), Some(c)) = (vel, cal) {
            cd = correccion(cd, v, c);
        }
    }
    cd
}
pub fn correccion(cd: f64, v: f64, c: f64) -> f64 { viscosidad(v) + cd + c }
fn viscosidad(t: f64) -> f64 { t.powf(1.5) }
"#;
    let a = analizar_alcanzabilidad(&fuentes(codigo), None, "viscosidad");
    assert_eq!(a, Alcanzabilidad::SoloSuperficiePublica, "{a:?}");
}

#[test]
fn retorno_array_no_trunca_cuerpo() {
    // [f64; 6] contiene ';' antes de '{': el cuerpo no es vacío.
    let codigo = r#"
pub fn solver(t: f64) -> [f64; 6] { [caliente(t), 0.0, 0.0, 0.0, 0.0, 0.0] }
fn caliente(t: f64) -> f64 { t.powf(1.5) }
"#;
    let a = analizar_alcanzabilidad(&fuentes(codigo), None, "caliente");
    assert!(matches!(a, Alcanzabilidad::Viva { .. }), "{a:?}");
}
