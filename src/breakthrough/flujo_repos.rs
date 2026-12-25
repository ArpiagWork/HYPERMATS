//! APROX7: conexion del detector unificado (APROX4-6) al flujo autonomo
//! de repositorios. Generico: ninguna rama conoce repo, funcion ni
//! familia; la procedencia (repo/archivo/funcion) es solo trazabilidad.
//! El flujo recibe candidatas ya extraidas a Expr (extraccion estructural
//! de los frentes anteriores), las ordena por beneficio esperado bajo un
//! presupuesto global de nodos (detectar_autonomo de APROX6) y devuelve
//! denominadores completos: escaneadas/admitidas/aceptadas/rechazadas
//! por motivo, sondas, nodos y setup totales. Presupuesto agotado =>
//! abstencion con 0 sondas, sin quemar busqueda improductiva.
use super::aproximacion::AproximacionCertificada;
use super::aproximacion_intervalos::DecisionFlujo;
use super::aproximacion_unificada::detectar_autonomo;
use super::real::Expr;
use std::collections::BTreeMap;
use std::path::Path;

#[derive(Clone, Debug)]
pub struct CandidataRepo {
    pub repo: &'static str,
    pub archivo: &'static str,
    pub funcion: &'static str,
    pub expr: Expr,
    pub a: f64,
    pub b: f64,
}

#[derive(Debug, Default)]
pub struct InventarioRepo {
    pub archivos_rs: usize,
    pub lineas: usize,
    pub pub_fn: usize,
}

/// Inventario generico de un arbol de repo (solo lectura): cuenta .rs,
/// lineas y `pub fn`. No ejecuta ni selecciona por nombre.
pub fn inventario_repo(raiz: &Path) -> InventarioRepo {
    let mut inv = InventarioRepo::default();
    let mut pila = vec![raiz.to_path_buf()];
    while let Some(d) = pila.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            // Never follow symlinks below the caller-selected root:
            // a hostile tree must not make the scanner read outside it
            // (or loop forever through a directory link).
            let Ok(tipo) = e.file_type() else { continue };
            if tipo.is_symlink() {
                continue;
            }
            let p = e.path();
            if tipo.is_dir() {
                if p.file_name().is_some_and(|n| n != "target") {
                    pila.push(p);
                }
            } else if tipo.is_file() && p.extension().is_some_and(|x| x == "rs") {
                // Re-check immediately before reading as well as
                // during traversal, so a swapped-in link is skipped.
                let es_regular = std::fs::symlink_metadata(&p)
                    .map(|m| m.file_type().is_file())
                    .unwrap_or(false);
                if es_regular {
                    if let Ok(s) = std::fs::read_to_string(&p) {
                        inv.archivos_rs += 1;
                        inv.lineas += s.lines().count();
                        inv.pub_fn += s.matches("pub fn ").count();
                    }
                }
            }
        }
    }
    inv
}

#[derive(Debug, Default)]
pub struct ResumenFlujo {
    pub escaneadas: usize,
    pub aceptadas: usize,
    pub rechazadas_por_motivo: BTreeMap<&'static str, usize>,
    pub sondas_totales: u64,
    pub nodos_totales: usize,
    pub setup_ms_total: f64,
    pub abstenciones_sin_sondas: usize,
}

pub fn flujo_repos(
    candidatas: &[CandidataRepo],
    tol: f64,
    uso_esperado: u64,
    ulp_libm: u32,
    presupuesto_global_nodos: usize,
) -> (
    Vec<(String, Option<AproximacionCertificada>, DecisionFlujo)>,
    ResumenFlujo,
) {
    let lote: Vec<(&str, Expr, f64, f64)> = candidatas
        .iter()
        .map(|c| (c.funcion, c.expr.clone(), c.a, c.b))
        .collect();
    let res = detectar_autonomo(&lote, tol, uso_esperado, ulp_libm, presupuesto_global_nodos);
    let mut r = ResumenFlujo {
        escaneadas: candidatas.len(),
        ..Default::default()
    };
    for (_, ap, d) in &res {
        r.sondas_totales += d.sondas_propuesta;
        r.nodos_totales += d.nodos_certificacion;
        r.setup_ms_total += d.setup_ms;
        if d.sondas_propuesta == 0 && !d.aceptada {
            r.abstenciones_sin_sondas += 1;
        }
        if d.aceptada && ap.is_some() {
            r.aceptadas += 1;
        } else {
            *r.rechazadas_por_motivo.entry(d.motivo).or_default() += 1;
        }
    }
    (res, r)
}
