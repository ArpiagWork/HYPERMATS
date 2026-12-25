//! Uso: hgv_analizar <dir_repo> <funcion>
//! Lee src/**/*.rs + Cargo.toml del repo y clasifica alcanzabilidad.
use hypermats_motor::hgv::analizar_alcanzabilidad_multi;
use std::path::{Path, PathBuf};

fn recoger(dir: &Path, out: &mut Vec<PathBuf>) {
    if let Ok(rd) = std::fs::read_dir(dir) {
        for e in rd.flatten() {
            let Ok(tipo) = e.file_type() else { continue };
            if tipo.is_symlink() {
                continue;
            }
            let p = e.path();
            if tipo.is_dir() {
                if p.file_name().map_or(false, |n| n != "target") {
                    recoger(&p, out);
                }
            } else if tipo.is_file() && p.extension().map_or(false, |x| x == "rs") {
                out.push(p);
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let repo = Path::new(&args[1]);
    let funcion = &args[2];
    let mut archivos = Vec::new();
    recoger(&repo.join("src"), &mut archivos);
    if archivos.is_empty() {
        recoger(repo, &mut archivos);
    }
    archivos.sort();
    let fuentes: Vec<(String, String)> = archivos
        .iter()
        .filter_map(|p| {
            std::fs::read_to_string(p)
                .ok()
                .map(|s| (p.to_string_lossy().into_owned(), s))
        })
        .collect();
    let cargo = std::fs::symlink_metadata(repo.join("Cargo.toml"))
        .ok()
        .filter(|m| m.file_type().is_file())
        .and_then(|_| std::fs::read_to_string(repo.join("Cargo.toml")).ok());
    let alcance = analizar_alcanzabilidad_multi(&fuentes, cargo.as_deref(), funcion);
    println!(
        "HGV-ALCANCE repo={} funcion={} archivos={} aridad_definida={:?} tiene_self={} sitios_vivos_ok={} mismatch={} veredicto={:?}",
        repo.display(),
        funcion,
        fuentes.len(),
        alcance.aridad_definida,
        alcance.tiene_self,
        alcance.sitios_vivos_aridad_ok,
        alcance.sitios_vivos_aridad_mismatch,
        alcance.alcance
    );
    for sitio in &alcance.sitios {
        println!(
            "HGV-SITIO llamante={} aridad={} literales={:?} en_bucle={} clasificacion={}",
            sitio.llamante,
            sitio.aridad_argumentos,
            sitio.argumentos_literales,
            sitio.en_bucle,
            sitio.clasificacion
        );
    }
}
