//! CLI del motor consolidado: hypermats-motor [--bench salida.rs]
//!   [--tol 1e-10] [--uso 10000000] repo=ruta_src [...]
use hypermats_motor::breakthrough::dirigida::Biblioteca;
use hypermats_motor::motor::{generar_bench, procesar_repo, ConfigMotor};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut cfg = ConfigMotor::default();
    let mut bench_path: Option<String> = None;
    let mut repos: Vec<(String, String)> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--bench" => {
                bench_path = args.get(i + 1).cloned();
                i += 2;
            }
            "--tol" => {
                cfg.tol = args
                    .get(i + 1)
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(cfg.tol);
                i += 2;
            }
            "--uso" => {
                cfg.uso_esperado = args
                    .get(i + 1)
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(cfg.uso_esperado);
                i += 2;
            }
            spec => {
                if let Some((n, r)) = spec.split_once('=') {
                    repos.push((n.to_string(), r.to_string()));
                }
                i += 1;
            }
        }
    }
    if repos.is_empty() {
        eprintln!("uso: hypermats-motor [--bench salida.rs] repo=ruta_src [...]");
        std::process::exit(2);
    }
    let mut bib = Biblioteca::nueva();
    let mut todas = Vec::new();
    for (nombre, ruta) in &repos {
        let inf = procesar_repo(nombre, std::path::Path::new(ruta), &cfg, &mut bib);
        println!(
            "REPO {} archivos={} fns={} candidatas={} extraidas={} ({:.2}%) uni={}/{} \
             con_sel={} con_inline={} multivariantes={} dirigidas={} aprox={}/{} \
             mejoras={} rechazadas={} tiempo_ms={:.1} eval_lotes={} eval_filas={} \
             eval_fallbacks={} eval_hits={} eval_nodos={} eval_bytes={} \
             hgv_vivas={} hgv_vestigiales_rechazadas={}",
            inf.repo,
            inf.archivos,
            inf.fns_con_cuerpo,
            inf.candidatas,
            inf.extraidas,
            100.0 * inf.extraidas as f64 / inf.candidatas.max(1) as f64,
            inf.uni_extraidas,
            inf.univariantes,
            inf.con_sel,
            inf.con_inline,
            inf.multivariantes,
            inf.dirigidas_intentadas,
            inf.aprox_aceptadas,
            inf.aprox_intentadas,
            inf.mejoras.len(),
            inf.rechazadas.len(),
            inf.tiempo_ms,
            inf.eval_lotes,
            inf.eval_filas,
            inf.eval_fallbacks,
            inf.eval_intern_hits,
            inf.eval_nodos_vivos,
            inf.eval_bytes_aprox,
            inf.hgv_vivas,
            inf.hgv_vestigiales_rechazadas
        );
        for (m, n) in inf.abstenciones.iter().take(6) {
            println!("  abstencion x{n}: {m}");
        }
        for m in &inf.mejoras {
            println!(
                "MEJORA {}::{} via={} coste {}->{} vars={} max_rel={:.3e} sondas={} \
                 nodos_cert={} setup_ms={:.2} hgv_alcance={} hgv_material={} certificado={}",
                m.repo,
                m.funcion,
                m.via,
                m.coste_antes,
                m.coste_despues,
                m.nvars,
                m.max_rel,
                m.sondas,
                m.nodos_certificacion,
                m.setup_ms,
                m.hgv_alcance,
                m.hgv_material,
                m.certificado
            );
        }
        for r in &inf.rechazadas {
            println!("RECHAZADA {r}");
        }
        todas.extend(inf.mejoras);
    }
    println!("BIBLIOTECA_IDENTIDADES {}", bib.len());
    if let Some(p) = bench_path {
        let bench = generar_bench(&todas, 12);
        std::fs::write(&p, bench).expect("escribir bench");
        println!("BENCH_GENERADO {p} mejoras_totales={}", todas.len());
    }
}
