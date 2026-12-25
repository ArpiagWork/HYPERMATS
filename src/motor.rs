//! Pipeline único repo -> mejora candidata (consolidación 420).
//! 0.2.1: los certificadores exacto/epsilon/nivel A estan
//! deshabilitados por no estar garantizados; ninguna salida de este
//! pipeline es una prueba matematica. La validacion densa y HGV son
//! verificacion experimental/adversarial, no certificacion.
//!
//! Flujo por repositorio desconocido, sin reconocedores por
//! función/repo/familia ni soluciones aportadas por IA:
//! 1. Inventario + índice de funciones completas del repo.
//! 2. Extracción matemática completa (multivariante, dependencias
//!    inlineadas, Sel por ramas, bucles desplegados) con abstención
//!    trazable por categoría.
//! 3. Por candidata costosa, ramas en orden de garantía decreciente:
//!    a. reformulación simbólica/estabilidad exacta (árbol completo);
//!    b. síntesis dirigida con identidad certificada exacta
//!       (univariante sin Sel), biblioteca reutilizable entre repos;
//!    c. aproximación certificada nivel A guiada (solo si no hay
//!       mejora exacta; aceptación solo por cota intervalar).
//! 4. Validación densa determinista + precondiciones intervalares;
//!    cualquier incumplimiento revierte la mejora (queda registrada
//!    como rechazada, nunca aplicada).
//! 5. Codegen Rust del brazo original extraído y del mejorado para
//!    bench nativo (HGV) y aplicación con fallback fuera de dominio.

use crate::batch::BatchEvaluator;
use crate::breakthrough::aproximacion_unificada::detectar_expr_unificado;
use crate::breakthrough::dirigida::{mejorar_dirigida, Biblioteca};
use crate::breakthrough::extractor_completo::{
    construir_indice, extraer_componentes, reformular_arbol, A,
};
use crate::breakthrough::extractor_rust::codigo_rust_aprox;
use crate::breakthrough::precondiciones::{certificar_precondiciones, todas_certificadas};
use crate::hgv::{
    analizar_alcanzabilidad_multi, evaluar_hgv_multi, verificar_numerico_multi, Alcanzabilidad,
    AlcanzabilidadMulti, CandidataHgvMulti,
};
use std::collections::BTreeMap;
use std::time::Instant;

#[derive(Clone, Debug)]
pub struct ConfigMotor {
    pub tol: f64,
    pub uso_esperado: u64,
    pub coste_min: u64,
    pub max_dirigida: usize,
    pub max_aprox: usize,
    pub dominio_uni: (f64, f64),
}
impl Default for ConfigMotor {
    fn default() -> Self {
        Self {
            tol: 1e-10,
            uso_esperado: 10_000_000,
            coste_min: 20,
            max_dirigida: 10,
            max_aprox: 5,
            dominio_uni: (0.05, 0.95),
        }
    }
}

#[derive(Clone, Debug)]
pub struct MejoraMotor {
    pub repo: String,
    pub funcion: String,
    pub via: &'static str, // reformulacion | dirigida_experimental_no_prueba | aproximacion_experimental_no_prueba
    pub coste_antes: u64,
    pub coste_despues: u64,
    pub nvars: usize,
    pub max_rel: f64,
    pub certificado: String,
    pub codigo_orig: String,
    pub codigo_mej: String,
    pub sondas: u64,
    pub nodos_certificacion: usize,
    pub setup_ms: f64,
    /// Alcanzabilidad HGV de la funcion base (frentes7): viva /
    /// solo_superficie_publica / solo_tests / vestigial /
    /// desconocida, con evidencia. Vacio solo antes de la puerta
    /// HGV de `procesar_repo`; en el informe final siempre va
    /// relleno para las mejoras retenidas.
    pub hgv_alcance: String,
    /// Materialidad HGV (integral >= 1,5x con fraccion integral
    /// medida y ruta viva). `procesar_repo` no mide fraccion
    /// integral, asi que aqui es siempre false hasta una medicion
    /// integral externa: ninguna mejora se declara material solo
    /// por coste/micro (leccion ballistics PR #110).
    pub hgv_material: bool,
}

#[derive(Default, Debug)]
pub struct InformeMotor {
    pub repo: String,
    pub archivos: usize,
    pub fns_con_cuerpo: usize,
    pub candidatas: usize,
    pub candidatas_por_clase: Vec<(String, usize)>,
    pub duplicadas_macro: usize,
    pub componentes: usize,
    pub extraidas: usize,
    pub univariantes: usize,
    pub uni_extraidas: usize,
    pub con_sel: usize,
    pub con_inline: usize,
    pub multivariantes: usize,
    pub dirigidas_intentadas: usize,
    pub aprox_intentadas: usize,
    pub aprox_aceptadas: usize,
    pub abstenciones: Vec<(String, usize)>,
    pub mejoras: Vec<MejoraMotor>,
    pub rechazadas: Vec<String>,
    pub tiempo_ms: f64,
    pub eval_lotes: u64,
    pub eval_filas: u64,
    pub eval_fallbacks: u64,
    pub eval_intern_hits: u64,
    pub eval_nodos_vivos: u64,
    pub eval_bytes_aprox: u64,
    /// Mejoras retenidas con ruta viva demostrada por HGV.
    pub hgv_vivas: usize,
    /// Mejoras movidas a rechazadas por HGV (vestigial/solo tests).
    pub hgv_vestigiales_rechazadas: usize,
}

fn archivos_rs(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
    if let Ok(rd) = std::fs::read_dir(dir) {
        for e in rd.flatten() {
            // Do not follow symlinks below the caller-selected root.
            // Following them can read files outside the repository
            // being analyzed and can recurse forever on link cycles.
            let Ok(tipo) = e.file_type() else { continue };
            if tipo.is_symlink() {
                continue;
            }
            let p = e.path();
            if tipo.is_dir() {
                archivos_rs(&p, out);
            } else if tipo.is_file() && p.extension().map_or(false, |x| x == "rs") {
                out.push(p);
            }
        }
    }
}

fn contiene_inversa_exp_ln(a: &A) -> bool {
    use crate::breakthrough::real::Un;
    match a {
        A::Un(Un::Log, x) if matches!(**x, A::Un(Un::Exp, _)) => true,
        A::Un(Un::Exp, x) if matches!(**x, A::Un(Un::Log, _)) => true,
        A::Un(_, x) => contiene_inversa_exp_ln(x),
        A::Bin(_, x, y) => contiene_inversa_exp_ln(x) || contiene_inversa_exp_ln(y),
        A::Sel(_, x, y) => contiene_inversa_exp_ln(x) || contiene_inversa_exp_ln(y),
        _ => false,
    }
}

fn leer_archivo_regular_sin_symlink(ruta: &std::path::Path) -> Option<String> {
    let tipo = std::fs::symlink_metadata(ruta).ok()?.file_type();
    if tipo.is_symlink() || !tipo.is_file() {
        return None;
    }
    std::fs::read_to_string(ruta).ok()
}

/// Validación densa determinista (filtro, no garantía: la garantía es
/// el certificado exacto / nivel A de cada rama).
fn max_rel(ev: &mut BatchEvaluator, a: &A, b: &A, dominios: &[(f64, f64)], nvars: usize) -> f64 {
    // Mismos 20.000 puntos deterministas y misma reducción en orden
    // que la ruta original; solo cambia el evaluador (lote del evaluador interno
    // bit-idéntico o fallback recursivo intacto).
    let vars = nvars.max(1);
    let mut s: u64 = 0x9e3779b97f4a7c15;
    let mut puntos = vec![0.5f64; 20_000 * vars];
    for fila in 0..20_000 {
        for i in 0..nvars {
            s = s
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let u = ((s >> 33) as f64) / (1u64 << 31) as f64;
            let (lo, hi) = dominios.get(i).copied().unwrap_or((0.05, 0.95));
            puntos[fila * vars + i] = lo + (hi - lo) * u;
        }
    }
    let mut mr = 0.0f64;
    if let Some(out) = ev.eval_lote_a(&[a, b], &puntos, vars) {
        for fila in 0..20_000 {
            let (va, vb) = (out[fila], out[20_000 + fila]);
            if va.is_finite() && vb.is_finite() {
                mr = mr.max((va - vb).abs() / (1.0 + va.abs()));
            }
        }
        return mr;
    }
    for fila in 0..20_000 {
        let x = &puntos[fila * vars..(fila + 1) * vars];
        let (va, vb) = (a.eval(x), b.eval(x));
        if va.is_finite() && vb.is_finite() {
            mr = mr.max((va - vb).abs() / (1.0 + va.abs()));
        }
    }
    mr
}

/// Veto a libm caras (masiva2/reescaneo): hypot introducido por
/// reformulacion/dirigida pierde 2,6-5,9x integral frente a
/// sqrt(a*a+b*b) aunque el coste DAG lo premiara; solo gana
/// robustez ante overflow, que no es el objetivo velocidad.
/// Si el original ya usa hypot, no hay veto (no se introduce).
fn contar_hypot(a: &A) -> usize {
    // Estructural: antes format!("{a:?}") completo por llamada.
    use crate::breakthrough::real::Bin;
    fn en_cond(c: &crate::breakthrough::extractor_completo::Cond) -> usize {
        use crate::breakthrough::extractor_completo::Cond;
        match c {
            Cond::Const(_) => 0,
            Cond::Cmp(_, a, b) => contar_hypot(a) + contar_hypot(b),
            Cond::And(a, b) | Cond::Or(a, b) => en_cond(a) + en_cond(b),
            Cond::Not(a) => en_cond(a),
            Cond::EsNan(a) | Cond::EsInf(a) | Cond::EsFinito(a) => contar_hypot(a),
        }
    }
    match a {
        A::Bin(Bin::Hypot, x, y) => 1 + contar_hypot(x) + contar_hypot(y),
        A::Un(_, x) => contar_hypot(x),
        A::Bin(_, x, y) => contar_hypot(x) + contar_hypot(y),
        A::Sel(c, x, y) => en_cond(c) + contar_hypot(x) + contar_hypot(y),
        _ => 0,
    }
}

/// Codegen de la inversa de hypot descubierta por la dirigida:
/// sqrt(a*a+b*b) solo dentro de la guarda de rango certificada
/// [1e-150, 1e150] sobre max(|a|,|b|) (sin overflow: 2e300 finito;
/// sin underflow a cero); fuera, fallback al hypot original, lo
/// que preserva semantica f64 completa (inf, NaN: la comparacion
/// con NaN es falsa y cae al fallback, hypot(inf,NaN)=inf).
/// Solo se usa cuando la dirigida elimino un Hypot del original.
fn codigo_con_guarda_hypot(a: &A, n: &mut usize) -> String {
    codigo_con_guarda_hypot_rec(a, n).0
}
/// (codigo, contiene_patron_guardado). Antes cada nodo comparaba
/// contra x.codigo_cse() recomputado: codegen O(n^2). La salida
/// textual es identica: sin patron -> codigo_cse del arbol; con
/// patron -> sustitucion textual sobre codigo() como antes.
fn codigo_con_guarda_hypot_rec(a: &A, n: &mut usize) -> (String, bool) {
    use crate::breakthrough::real::{Bin, Un};
    fn cuad(e: &A) -> Option<&A> {
        match e {
            A::Un(Un::Sqr, x) => Some(x),
            A::Bin(Bin::Mul, x, y) if x == y => Some(x),
            _ => None,
        }
    }
    if let A::Un(Un::Sqrt, s) = a {
        if let A::Bin(Bin::Add, u, v) = &**s {
            if let (Some(x), Some(y)) = (cuad(u), cuad(v)) {
                let i = *n;
                *n += 1;
                let (cx, _) = codigo_con_guarda_hypot_rec(x, n);
                let (cy, _) = codigo_con_guarda_hypot_rec(y, n);
                return (
                    format!(
                        "{{ let __ha{i} = {cx}; let __hb{i} = {cy}; \
                     let __hm{i} = __ha{i}.abs().max(__hb{i}.abs()); \
                     if __hm{i} >= 1e-150 && __hm{i} <= 1e150 \
                     {{ (__ha{i} * __ha{i} + __hb{i} * __hb{i}).sqrt() }} \
                     else {{ __ha{i}.hypot(__hb{i}) }} }}"
                    ),
                    true,
                );
            }
        }
    }
    match a {
        A::Un(_, x) => {
            let (cx, cambiado) = codigo_con_guarda_hypot_rec(x, n);
            if !cambiado {
                (a.codigo_cse(), false)
            } else {
                (a.codigo().replacen(&x.codigo(), &cx, 1), true)
            }
        }
        A::Bin(_, x, y) => {
            let (cx, cambio_x) = codigo_con_guarda_hypot_rec(x, n);
            let (cy, cambio_y) = codigo_con_guarda_hypot_rec(y, n);
            if !cambio_x && !cambio_y {
                (a.codigo_cse(), false)
            } else {
                (
                    a.codigo()
                        .replacen(&x.codigo(), &cx, 1)
                        .replacen(&y.codigo(), &cy, 1),
                    true,
                )
            }
        }
        _ => (a.codigo_cse(), false),
    }
}

/// Dominios candidatos inferidos de la estructura (no contrato
/// ciego [0.05,0.95]): variable solo bajo sin/cos -> periodo
/// angular; abs(x) -> dominio simetrico amplio; resto -> [-1,1],
/// [0,1]. El contrato queda como ultimo recurso. Cada dominio
/// exige finitud y no-constancia muestreadas y, para aceptar,
/// certificado nivel A + puerta densa en ESE dominio; fuera de
/// el, fallback al original (particion, no extrapolacion).
fn dominios_inferidos(
    ev: &mut BatchEvaluator,
    a: &A,
    contrato: (f64, f64),
) -> Vec<(f64, f64, &'static str)> {
    use crate::breakthrough::real::Un;
    fn var_solo_trig(a: &A, dentro: bool) -> bool {
        match a {
            A::Var(_) => dentro,
            A::Const(_) => true,
            A::Un(Un::Sin | Un::Cos, x) => var_solo_trig(x, true),
            A::Un(_, x) => var_solo_trig(x, dentro),
            A::Bin(_, x, y) => var_solo_trig(x, dentro) && var_solo_trig(y, dentro),
            A::Sel(_, x, y) => var_solo_trig(x, dentro) && var_solo_trig(y, dentro),
        }
    }
    fn tiene_abs(a: &A) -> bool {
        match a {
            A::Un(Un::Abs, _) => true,
            A::Un(_, x) => tiene_abs(x),
            A::Bin(_, x, y) => tiene_abs(x) || tiene_abs(y),
            A::Sel(_, x, y) => tiene_abs(x) || tiene_abs(y),
            _ => false,
        }
    }
    let pi = std::f64::consts::PI;
    let mut v: Vec<(f64, f64, &'static str)> = Vec::new();
    if var_solo_trig(a, false) {
        v.push((-pi, pi, "periodo_trig"));
        v.push((-pi / 2.0, pi / 2.0, "periodo_trig_mitad"));
    } else if tiene_abs(a) {
        v.push((0.0, 20.0, "abs_positivo_amplio"));
        v.push((-20.0, 20.0, "abs_simetrico_amplio"));
    } else {
        v.push((-1.0, 1.0, "unitario_simetrico"));
        v.push((0.0, 1.0, "unitario"));
    }
    v.push((contrato.0, contrato.1, "contrato"));
    v.into_iter()
        .filter(|(lo, hi, _)| {
            // Mismo escaneo 0..=2000 y misma condición de aceptación;
            // El evaluador interno evalúa el lote, fallback a la ruta original.
            let puntos: Vec<f64> = (0..=2000)
                .map(|i| lo + (hi - lo) * i as f64 / 2000.0)
                .collect();
            let ys = ev.eval_lote_a(&[a], &puntos, 1);
            let (mut mn, mut mx) = (f64::INFINITY, f64::NEG_INFINITY);
            let finitos = puntos.iter().enumerate().all(|(i, x)| {
                let y = match &ys {
                    Some(out) => out[i],
                    None => a.eval(&[*x]),
                };
                if y.is_finite() {
                    mn = mn.min(y);
                    mx = mx.max(y);
                }
                y.is_finite()
            });
            finitos && mx - mn > 1e-9
        })
        .collect()
}

/// abs(x) con signo fijado por el dominio candidato: en [0,..]
/// es x, en [..,0] es -x (particion sound; el kink en 0 queda
/// en la frontera y el jet intervalar ya no lo atraviesa).
fn simplificar_abs(a: &A, lo: f64, hi: f64) -> A {
    use crate::breakthrough::real::Un;
    match a {
        A::Un(Un::Abs, x) if matches!(**x, A::Var(_)) && lo >= 0.0 => (**x).clone(),
        A::Un(Un::Abs, x) if matches!(**x, A::Var(_)) && hi <= 0.0 => A::Un(Un::Neg, x.clone()),
        A::Un(op, x) => A::Un(*op, Box::new(simplificar_abs(x, lo, hi))),
        A::Bin(op, x, y) => A::Bin(
            *op,
            Box::new(simplificar_abs(x, lo, hi)),
            Box::new(simplificar_abs(y, lo, hi)),
        ),
        A::Sel(c, x, y) => A::Sel(
            c.clone(),
            Box::new(simplificar_abs(x, lo, hi)),
            Box::new(simplificar_abs(y, lo, hi)),
        ),
        otro => otro.clone(),
    }
}

/// Alcanzabilidad HGV en una sola linea sin espacios (parseable en
/// la salida CLI): viva(llamantes=..;en_bucle=..) /
/// solo_superficie_publica / solo_tests / vestigial(evidencia) /
/// desconocida(motivo), evidencia con espacios sustituidos por _.
fn alcance_str(a: &Alcanzabilidad) -> String {
    match a {
        Alcanzabilidad::Viva {
            llamantes,
            en_bucle,
        } => {
            format!(
                "viva(llamantes={};en_bucle={en_bucle})",
                llamantes.join(",")
            )
        }
        Alcanzabilidad::SoloSuperficiePublica => "solo_superficie_publica".into(),
        Alcanzabilidad::SoloTests => "solo_tests".into(),
        Alcanzabilidad::Vestigial { evidencia } => {
            format!("vestigial({})", evidencia.join(";").replace(' ', "_"))
        }
        Alcanzabilidad::Desconocida { motivo } => {
            format!("desconocida({})", motivo.replace(' ', "_"))
        }
    }
}

/// Cargo.toml para features default de HGV: junto a `ruta_src` o en
/// su padre (ruta_src suele ser <repo>/src). Sin Cargo.toml -> None
/// (toda feature no declarada cuenta como no-default en HGV).
fn cargo_toml_de(ruta_src: &std::path::Path) -> Option<String> {
    leer_archivo_regular_sin_symlink(&ruta_src.join("Cargo.toml")).or_else(|| {
        ruta_src
            .parent()
            .and_then(|padre| leer_archivo_regular_sin_symlink(&padre.join("Cargo.toml")))
    })
}

pub fn procesar_repo(
    nombre: &str,
    ruta_src: &std::path::Path,
    cfg: &ConfigMotor,
    bib: &mut Biblioteca,
) -> InformeMotor {
    let t0 = Instant::now();
    // Opt-in del detector de aproximación: lo activa el motor, no el
    // entorno del llamante (decisión explícita de consolidación).
    std::env::set_var("HM_CON_APROX_CERT", "1");
    let mut inf = InformeMotor {
        repo: nombre.to_string(),
        ..Default::default()
    };
    let mut archivos = Vec::new();
    archivos_rs(ruta_src, &mut archivos);
    archivos.sort();
    inf.archivos = archivos.len();
    let mut fuentes: Vec<(String, String)> = Vec::new();
    for arch in &archivos {
        if let Some(src) = leer_archivo_regular_sin_symlink(arch) {
            fuentes.push((arch.to_string_lossy().to_string(), src));
        }
    }
    let cargo_toml = cargo_toml_de(ruta_src);
    // Engine interno persistente durante todo el repo: hash-consing
    // reutiliza NodeId entre candidatas/generaciones de mejora.
    let mut ev_batch = BatchEvaluator::nuevo();
    let indice = construir_indice(&fuentes);
    inf.fns_con_cuerpo = indice.defs.len();
    let mut motivos: BTreeMap<String, usize> = BTreeMap::new();
    let mut por_clase: BTreeMap<String, usize> = BTreeMap::new();
    let mut huellas: std::collections::HashSet<u64> = Default::default();
    let mut extraidas_lista = Vec::new();
    for def in &indice.defs {
        let clase = match def.clase_candidatura() {
            Some(c) => c,
            None => continue,
        };
        // codigo generado por macros: mismo nombre/retorno/cuerpo
        if !huellas.insert(def.huella()) {
            inf.duplicadas_macro += 1;
            continue;
        }
        inf.candidatas += 1;
        *por_clase.entry(clase.to_string()).or_default() += 1;
        let uni = def.es_univariante_x();
        if uni {
            inf.univariantes += 1;
        }
        match extraer_componentes(&indice, def) {
            Ok(comps) => {
                inf.extraidas += 1;
                if uni {
                    inf.uni_extraidas += 1;
                }
                for ex in comps {
                    if ex.componente.is_some() {
                        inf.componentes += 1;
                    }
                    if ex.sels > 0 {
                        inf.con_sel += 1;
                    }
                    if ex.inlinings > 0 {
                        inf.con_inline += 1;
                    }
                    if ex.vars.len() > 1 {
                        inf.multivariantes += 1;
                    }
                    let nombre = match &ex.componente {
                        Some(c) => format!("{}.{}", def.nombre, c),
                        None => def.nombre.clone(),
                    };
                    let coste_cse = ex.arbol.coste_cse();
                    extraidas_lista.push((nombre, ex, coste_cse));
                }
            }
            Err(m) => {
                let clave: String = m.chars().take(44).collect();
                *motivos.entry(clave).or_default() += 1;
            }
        }
    }
    inf.candidatas_por_clase = por_clase.into_iter().collect();
    let mut top: Vec<_> = motivos.into_iter().collect();
    top.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
    inf.abstenciones = top;

    // Coste con CSE estructural en ambos brazos: sin el, el
    // original extraido (variables compartidas expandidas) infla
    // coste y ganancia frente a lo que LLVM ya comparte.
    extraidas_lista.sort_by_key(|(_, _, c)| std::cmp::Reverse(*c));
    // Arboles (orig, mej, caja de dominio por variable) por mejora
    // exacta, en el mismo orden de push que inf.mejoras, para la
    // verificacion numerica adversarial HGV multivariante al final
    // (frentes8). None = aproximacion nivel A (sin par exacto aqui).
    let mut arboles_hgv: Vec<Option<(A, A, Vec<(f64, f64)>)>> = Vec::new();
    for (nombre_fn, ex, coste_orig) in &extraidas_lista {
        let coste_orig = *coste_orig;
        if coste_orig < cfg.coste_min {
            continue;
        }
        if ex.es_f32 {
            // DAG f64 != aritmetica f32 (redondeo por operacion,
            // powi f32): ninguna mejora/certificado es afirmable.
            inf.rechazadas.push(format!(
                "{nombre}::{nombre_fn} tipo_f32_no_modelado coste_cse={coste_orig}"
            ));
            continue;
        }
        let t_cand = Instant::now();
        // Rama a: reformulación exacta/estabilidad sobre árbol completo.
        let mut mejor = reformular_arbol(&ex.arbol);
        let mut coste_mejor = mejor.coste_cse();
        let mut via = "reformulacion";
        let mut certificado = "reformulacion_experimental+validacion_densa_no_prueba".to_string();
        let mut sondas = 0u64;
        let mut nodos_cert = 0usize;
        let mut guardas_dirigida: Vec<String> = Vec::new();
        // Rama b: síntesis dirigida certificada (multivariante:
        // la muestra y los atomos cubren todas las variables del
        // hotspot; antes vars<=1 dejaba hypot/atan2 invisibles).
        // Dirigida solo si la reformulacion exacta es debil (>80% del coste):
        // evita quemar segundos cuando ya hay ganancia material exacta.
        if inf.dirigidas_intentadas < cfg.max_dirigida
            && ex.vars.len() <= 4
            && coste_mejor * 5 > coste_orig * 4
        {
            if let Some(e) = ex.arbol.a_expr() {
                inf.dirigidas_intentadas += 1;
                let (m, informe) = mejorar_dirigida(&e, cfg.dominio_uni, bib);
                if informe.coste_despues < coste_mejor && informe.certificadas > 0 {
                    mejor = A::desde_expr(&m);
                    coste_mejor = mejor.coste_cse();
                    via = "dirigida_experimental_no_prueba";
                    certificado = format!(
                        "identidad_experimental_no_prueba generadas={} certificadas={}",
                        informe.generadas, informe.certificadas
                    );
                    nodos_cert = informe.generadas;
                    guardas_dirigida = informe.guardas.clone();
                    if !guardas_dirigida.is_empty() {
                        certificado += &format!(" {}", guardas_dirigida.join(" "));
                    }
                }
            }
        }
        // Veto hypot: si la mejora introduce hypot que el original
        // no tenia, se revierte a original (la aproximacion aun
        // puede intentarlo); queda registrada, nunca propuesta.
        let (hypot_orig, hypot_mejor) = (contar_hypot(&ex.arbol), contar_hypot(&mejor));
        if hypot_mejor > hypot_orig {
            inf.rechazadas.push(format!(
                "{nombre}::{nombre_fn} veto_libm_cara_hypot coste {}->{} hypot {}->{}",
                coste_orig, coste_mejor, hypot_orig, hypot_mejor
            ));
            mejor = ex.arbol.clone();
            coste_mejor = coste_orig;
            via = "reformulacion";
        }
        // A reduced analysis box is not a caller contract.  Never
        // present cancelling exp/ln as an improvement without a
        // proven domain plus runtime fallback: ln(exp(1000)) is inf
        // in f64, not 1000, and exp(ln(-1)) is NaN, not -1.  This
        // also stops directed synthesis from reintroducing the
        // cancellation that symbolic reformulation no longer makes.
        if coste_mejor < coste_orig
            && contiene_inversa_exp_ln(&ex.arbol)
            && !contiene_inversa_exp_ln(&mejor)
        {
            inf.rechazadas.push(format!(
                "{nombre}::{nombre_fn} dominio_exp_ln_no_demostrado coste {}->{}",
                coste_orig, coste_mejor
            ));
            mejor = ex.arbol.clone();
            coste_mejor = coste_orig;
            via = "reformulacion";
        }
        let hay_exacta = coste_mejor < coste_orig
            && !ex.arbol.contiene_sin_codegen()
            && !mejor.contiene_sin_codegen();
        if hay_exacta {
            // Precondiciones intervalares del brazo mejorado univariante.
            if ex.vars.len() <= 1 {
                if let Some(e) = mejor.a_expr() {
                    let obs = certificar_precondiciones(&e, cfg.dominio_uni.0, cfg.dominio_uni.1);
                    if !obs.is_empty() && !todas_certificadas(&obs) {
                        inf.rechazadas.push(format!(
                            "{nombre}::{nombre_fn} precondiciones_no_certificadas {}/{}",
                            obs.iter().filter(|o| o.estado == "certificada").count(),
                            obs.len()
                        ));
                        continue;
                    }
                    certificado += &format!(" precondiciones={}/{}", obs.len(), obs.len());
                }
            }
            let mr = max_rel(
                &mut ev_batch,
                &ex.arbol,
                &mejor,
                &ex.dominios,
                ex.vars.len(),
            );
            if mr < 1e-9 {
                arboles_hgv.push(Some((
                    ex.arbol.clone(),
                    mejor.clone(),
                    (0..ex.vars.len().max(1))
                        .map(|i| ex.dominios.get(i).copied().unwrap_or(cfg.dominio_uni))
                        .collect(),
                )));
                inf.mejoras.push(MejoraMotor {
                    repo: nombre.to_string(),
                    funcion: nombre_fn.clone(),
                    via,
                    coste_antes: coste_orig,
                    coste_despues: coste_mejor,
                    nvars: ex.vars.len(),
                    max_rel: mr,
                    certificado,
                    codigo_orig: ex.arbol.codigo_cse(),
                    codigo_mej: if guardas_dirigida.is_empty() {
                        mejor.codigo_cse()
                    } else {
                        codigo_con_guarda_hypot(&mejor, &mut 0)
                    },
                    sondas,
                    nodos_certificacion: nodos_cert,
                    setup_ms: t_cand.elapsed().as_secs_f64() * 1e3,
                    hgv_alcance: String::new(),
                    hgv_material: false,
                });
                continue;
            }
            inf.rechazadas.push(format!(
                "{nombre}::{nombre_fn} revertida max_rel={mr:.3e} coste {}->{}",
                coste_orig, coste_mejor
            ));
            continue;
        }
        // Rama c: aproximación nivel A solo sin mejora exacta,
        // sobre dominios inferidos de la estructura (veto.md):
        // se prueba en orden de amplitud; acepta solo certificado
        // nivel A + puerta densa en ese dominio; fuera, fallback.
        if contiene_inversa_exp_ln(&ex.arbol) {
            inf.rechazadas.push(format!(
                "{nombre}::{nombre_fn} dominio_exp_ln_no_demostrado coste={coste_orig}"
            ));
        } else if inf.aprox_intentadas < cfg.max_aprox && ex.vars.len() <= 1 && ex.sels == 0 {
            if let Some(e) = ex.arbol.a_expr() {
                inf.aprox_intentadas += 1;
                let doms = dominios_inferidos(&mut ev_batch, &ex.arbol, cfg.dominio_uni);
                let mut ultimo_rechazo = String::new();
                let mut aceptada = false;
                for (dlo, dhi, origen_dom) in &doms {
                    // El contrato [0.05,0.95] ya no acepta: certificar
                    // ahi no demuestra aplicabilidad al dominio real
                    // (log_cosh: guarda a>=20; gravity: latitud +-pi/2).
                    if *origen_dom == "contrato" {
                        ultimo_rechazo += &format!(
                            " | dominio_contrato_no_inferido=[{},{}] no_aceptable_sin_inferencia",
                            dlo, dhi
                        );
                        continue;
                    }
                    let e_dom = simplificar_abs(&ex.arbol, *dlo, *dhi)
                        .a_expr()
                        .unwrap_or_else(|| e.clone());
                    let (ap, dec) = detectar_expr_unificado(
                        &e_dom,
                        *dlo,
                        *dhi,
                        cfg.tol,
                        cfg.tol,
                        cfg.uso_esperado,
                        4,
                    );
                    let denso = ap.as_ref().map(|ap| {
                        let (mut mr, mut ratio) = (0.0f64, 0.0f64);
                        let (mut omin, mut omax) = (f64::INFINITY, f64::NEG_INFINITY);
                        // Original en lote del evaluador interno (mismos 20.001 puntos);
                        // la aproximación se sigue evaluando escalar.
                        let puntos_densos: Vec<f64> = (0..=20_000usize)
                            .map(|i| (dlo + (dhi - dlo) * i as f64 / 20_000.0).min(*dhi))
                            .collect();
                        let orig_lote = ev_batch.eval_lote_a(&[&ex.arbol], &puntos_densos, 1);
                        for i in 0..=20_000usize {
                            let x = puntos_densos[i];
                            let vo = match &orig_lote {
                                Some(out) => out[i],
                                None => ex.arbol.eval(&[x]),
                            };
                            let va = ap.eval(x).unwrap_or(f64::NAN);
                            if vo.is_finite() {
                                omin = omin.min(vo);
                                omax = omax.max(vo);
                            }
                            if vo.is_finite() && va.is_finite() {
                                mr = mr.max((va - vo).abs() / (1.0 + vo.abs()));
                                ratio = ratio.max((va - vo).abs() / (cfg.tol + cfg.tol * vo.abs()));
                            } else {
                                ratio = f64::INFINITY;
                            }
                        }
                        (mr, ratio, omax - omin)
                    });
                    if std::env::var("HM_DEBUG_DOM").is_ok() {
                        eprintln!("DOM {nombre_fn} [{dlo},{dhi}] {origen_dom} aceptada={} motivo={} coef={} cota={:.3}",
                            dec.aceptada, dec.motivo, dec.coeficientes, dec.cota_rel_max);
                    }
                    match (
                        ap,
                        dec.aceptada && (dec.coeficientes as u64) < coste_orig,
                        denso,
                    ) {
                        (Some(ap), true, Some((mr_denso, ratio_denso, rango_orig)))
                            if rango_orig > cfg.tol && ratio_denso <= 1.0 =>
                        {
                            inf.aprox_aceptadas += 1;
                            aceptada = true;
                            sondas = dec.sondas_propuesta;
                            arboles_hgv.push(None);
                            inf.mejoras.push(MejoraMotor {
                                repo: nombre.to_string(),
                                funcion: nombre_fn.clone(),
                                via: "aproximacion_experimental_no_prueba",
                                coste_antes: coste_orig,
                                coste_despues: dec.coeficientes as u64,
                                nvars: 1,
                                max_rel: mr_denso,
                                certificado: format!(
                                    "intervalar_experimental_no_prueba cota_rel={:.3} ratio_denso={:.3e} dominio_experimental_no_prueba=[{},{}]_{} fallback_fuera segmentos={} coef={} memoria={}B amort_evals={:.0}",
                                    dec.cota_rel_max, ratio_denso, dlo, dhi, origen_dom,
                                    dec.segmentos, dec.coeficientes, dec.memoria_bytes,
                                    dec.amortizacion_evals),
                                codigo_orig: ex.arbol.codigo_cse(),
                                codigo_mej: codigo_rust_aprox(&ap, "mejorada"),
                                sondas,
                                nodos_certificacion: dec.nodos_certificacion,
                                setup_ms: dec.setup_ms,
                                hgv_alcance: String::new(),
                                hgv_material: false,
                            });
                            break;
                        }
                        (_, _, d) => {
                            ultimo_rechazo +=
                                &format!(
                                "dominio=[{},{}]_{} motivo={} cota_rel={:.3} coef={} rango={:.3e}",
                                dlo, dhi, origen_dom, dec.motivo, dec.cota_rel_max,
                                dec.coeficientes, d.map(|x| x.2).unwrap_or(f64::NAN));
                        }
                    }
                }
                if !aceptada {
                    inf.rechazadas.push(format!(
                        "{nombre}::{nombre_fn} aproximacion_rechazada {ultimo_rechazo} coste={coste_orig}"));
                }
            }
        }
    }
    // Puerta HGV (frentes7, leccion ballistics PR #110): tras
    // recolectar todas las mejoras y ANTES del sort/dedup final,
    // para que las rechazadas por alcance no ocupen sitio ni se
    // dedupliquen contra retenidas. Por mejora se analiza la
    // alcanzabilidad de la funcion base (antes del '.' de
    // componente) sobre las fuentes del repo, con cache por nombre
    // (el analisis reparsea las fuentes; las mejoras por repo son
    // pocas pero pueden compartir funcion).
    // - Vestigial / SoloTests: a rechazadas con motivo
    //   hgv_no_material (micro alto en codigo muerto no es mejora).
    // - Viva / SoloSuperficiePublica / Desconocida: se quedan en
    //   mejoras con hgv_alcance anotado.
    // Materialidad: procesar_repo no mide micro_speedup real ni
    // fraccion integral. Se pasa micro estimado por
    // coste_antes/coste_despues como cota declarada (coste DAG, no
    // tiempo) y fraccion None, asi que evaluar_hgv_multi devuelve
    // material=false siempre hasta una medicion integral externa;
    // hgv_material nunca se afirma desde aqui.
    // Numerica adversarial multivariante (frentes8): en mejoras
    // exactas de cualquier aridad, donde arboles_hgv trae el par
    // (orig, mej) y la caja por variable; en aproximacion se
    // construye un informe neutro (sin contraejemplo, max_rel =
    // el ya medido en la puerta densa/nivel A). La puerta numerica no
    // rechaza candidatas aqui (la garantia ya la dio el certificado
    // exacto/nivel A + puerta densa; el adversarial incluye
    // +-inf/NaN fuera de dominio): solo degrada una afirmacion
    // bit-exacta si aparece contraejemplo. Bit-exacta solo se
    // afirma en via exacta con max_rel denso == 0; nunca en
    // aproximacion.
    {
        let mut cache_alcance: std::collections::HashMap<String, AlcanzabilidadMulti> =
            Default::default();
        let previas = std::mem::take(&mut inf.mejoras);
        debug_assert_eq!(previas.len(), arboles_hgv.len());
        for (mut m, arboles) in previas.into_iter().zip(arboles_hgv) {
            let base = m
                .funcion
                .split('.')
                .next()
                .unwrap_or(&m.funcion)
                .to_string();
            let alcance_multi = cache_alcance
                .entry(base.clone())
                .or_insert_with(|| {
                    analizar_alcanzabilidad_multi(&fuentes, cargo_toml.as_deref(), &base)
                })
                .clone();
            let alcance = alcance_multi.alcance.clone();
            m.hgv_alcance = alcance_str(&alcance);
            let aridad = m.nvars.max(1);
            let numerico = match &arboles {
                Some((orig, mej, dominios)) => {
                    let n_aleatorios = match dominios.len() {
                        0 | 1 => 20_000,
                        2 => 8_000,
                        _ => 4_000,
                    };
                    verificar_numerico_multi(
                        |p| orig.eval(p),
                        |p| mej.eval(p),
                        dominios,
                        n_aleatorios,
                    )
                }
                None => crate::hgv::InformeNumericoMulti {
                    aridad,
                    max_rel: m.max_rel,
                    ..Default::default()
                },
            };
            let afirmacion_bit_exacta =
                m.via != "aproximacion_experimental_no_prueba" && m.max_rel == 0.0;
            let veredicto = evaluar_hgv_multi(
                &alcance_multi,
                &CandidataHgvMulti {
                    aridad,
                    micro_speedup: m.coste_antes as f64 / m.coste_despues.max(1) as f64,
                    fraccion_integral_medida: None,
                    // Cobertura de la caja sobre llamadas reales no
                    // medida en procesar_repo: nunca material aqui.
                    cobertura_dominio_medida: None,
                    coste_fallback: 1.0,
                    afirmacion_bit_exacta,
                    tol_rel: cfg.tol.max(1e-9),
                },
                &numerico,
            );
            m.hgv_material = veredicto.material;
            if m.nvars >= 2 && arboles.is_some() {
                m.certificado += &format!(
                    " hgv_multi aridad={} sitios_vivos_ok={} mismatch={}                      adv_n={} max_ulp={} bit_identicos={}/{}",
                    m.nvars,
                    alcance_multi.sitios_vivos_aridad_ok,
                    alcance_multi.sitios_vivos_aridad_mismatch,
                    numerico.n,
                    numerico.max_ulp,
                    numerico.bit_identicos,
                    numerico.n
                );
            }
            if afirmacion_bit_exacta && !veredicto.afirmacion_bit_exacta_valida {
                m.certificado += &format!(
                    " hgv_bit_exacta_rechazada max_ulp={} bit_identicos={}/{}",
                    numerico.max_ulp, numerico.bit_identicos, numerico.n
                );
            }
            match alcance {
                Alcanzabilidad::Viva { .. } => {
                    inf.hgv_vivas += 1;
                    inf.mejoras.push(m);
                }
                Alcanzabilidad::Vestigial { .. } | Alcanzabilidad::SoloTests => {
                    inf.hgv_vestigiales_rechazadas += 1;
                    inf.rechazadas.push(format!(
                        "{}::{} hgv_no_material alcance={} via={} coste {}->{} \
                         max_rel={:.3e} motivos={}",
                        m.repo,
                        m.funcion,
                        m.hgv_alcance,
                        m.via,
                        m.coste_antes,
                        m.coste_despues,
                        m.max_rel,
                        veredicto.motivos.join("; ")
                    ));
                }
                Alcanzabilidad::SoloSuperficiePublica | Alcanzabilidad::Desconocida { .. } => {
                    inf.mejoras.push(m);
                }
            }
        }
    }
    inf.mejoras.sort_by(|a, b| {
        (&a.funcion, &a.codigo_orig, &a.codigo_mej).cmp(&(
            &b.funcion,
            &b.codigo_orig,
            &b.codigo_mej,
        ))
    });
    inf.mejoras.dedup_by(|a, b| {
        a.funcion == b.funcion && a.codigo_orig == b.codigo_orig && a.codigo_mej == b.codigo_mej
    });
    inf.eval_lotes = ev_batch.stats.lotes;
    inf.eval_filas = ev_batch.stats.filas;
    inf.eval_fallbacks = ev_batch.stats.fallbacks;
    inf.eval_intern_hits = ev_batch.intern_hits();
    inf.eval_nodos_vivos = ev_batch.nodos_vivos();
    inf.eval_bytes_aprox = ev_batch.bytes_aprox();
    inf.tiempo_ms = t0.elapsed().as_secs_f64() * 1e3;
    inf
}

/// Bench nativo generado (HGV local): original extraído vs mejorado,
/// `black_box`, validación densa incluida. Solo mejoras exactas con
/// codegen de expresión (la aproximación lleva su propio código).
pub fn generar_bench(mejoras: &[MejoraMotor], max: usize) -> String {
    let mut exactas: Vec<&MejoraMotor> = mejoras
        .iter()
        .filter(|m| m.via != "aproximacion_experimental_no_prueba")
        .collect();
    exactas.sort_by(|a, b| {
        let ra = a.coste_despues as f64 / a.coste_antes.max(1) as f64;
        let rb = b.coste_despues as f64 / b.coste_antes.max(1) as f64;
        ra.partial_cmp(&rb).unwrap()
    });
    exactas.dedup_by(|a, b| a.codigo_orig == b.codigo_orig && a.codigo_mej == b.codigo_mej);
    let mut s = String::from(
        "// generado por hypermats-motor (420): original extraido vs mejorado\n\
         use std::hint::black_box;\nuse std::time::Instant;\n",
    );
    let mut llamadas = String::new();
    for (i, m) in exactas.iter().take(max).enumerate() {
        s += &format!(
            "#[inline(never)] fn orig{i}(v: &[f64]) -> f64 {{ {} }}\n",
            m.codigo_orig
        );
        s += &format!(
            "#[inline(never)] fn mej{i}(v: &[f64]) -> f64 {{ {} }}\n",
            m.codigo_mej
        );
        let etiqueta = format!(
            "{}::{} via={} coste {}->{}",
            m.repo, m.funcion, m.via, m.coste_antes, m.coste_despues
        );
        llamadas += &format!("    bench({etiqueta:?}, orig{i}, mej{i}, {});\n", m.nvars);
    }
    s += "fn bench(nombre: &str, f: fn(&[f64]) -> f64, g: fn(&[f64]) -> f64, nvars: usize) {\n\
        let n = 2_000_000u64;\n\
        let mut s: u64 = 0x9e3779b97f4a7c15;\n\
        let mut max_rel = 0.0f64;\n\
        for _ in 0..100_000 {\n\
            let mut x = vec![0.5f64; nvars.max(1)];\n\
            for i in 0..nvars { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);\n\
                x[i] = 0.05 + 0.9 * (((s >> 33) as f64) / (1u64 << 31) as f64); }\n\
            let (a, b) = (f(&x), g(&x));\n\
            if a.is_finite() && b.is_finite() { max_rel = max_rel.max((a-b).abs()/(1.0+a.abs())); } }\n\
        let mut tiempos = [0.0f64; 2];\n\
        for (k, h) in [f, g].into_iter().enumerate() {\n\
            let t = Instant::now(); let mut acc = 0.0;\n\
            let mut x = vec![0.5f64; nvars.max(1)];\n\
            for i in 0..n { x[0] = 0.05 + 0.9 * ((i % 10007) as f64) / 10007.0;\n\
                if nvars > 1 { x[1] = 0.05 + 0.9 * ((i % 7919) as f64) / 7919.0; }\n\
                acc += black_box(h(black_box(&x))); }\n\
            tiempos[k] = t.elapsed().as_secs_f64() * 1e9 / n as f64;\n\
            black_box(acc); }\n\
        println!(\"BENCH {nombre} orig={:.2}ns mej={:.2}ns speedup={:.2}x max_rel={max_rel:.3e}\",\n\
            tiempos[0], tiempos[1], tiempos[0]/tiempos[1]);\n}\n";
    s += &format!("fn main() {{\n{llamadas}}}\n");
    s
}
