//! frentes6/nodeid: reutilización NodeId entre generaciones de
//! candidatas de la dirigida real, trayectoria idéntica y memoria
//! acotada. Sin réplicas: se ejerce `mejorar_dirigida` del motor.
use hypermats_motor::breakthrough::dirigida::{mejorar_dirigida, Biblioteca};
use hypermats_motor::breakthrough::identidades::mostrar;
use hypermats_motor::breakthrough::nodepool::NodePool;
use hypermats_motor::breakthrough::real::{Bin, Expr, Un};

fn v(i: u8) -> Expr {
    Expr::Var(i)
}
fn un(op: Un, a: Expr) -> Expr {
    Expr::Un(op, Box::new(a))
}
fn bin(op: Bin, a: Expr, b: Expr) -> Expr {
    Expr::Bin(op, Box::new(a), Box::new(b))
}

/// Hotspots reales de la clase 420: inversa hypot y powf fraccionario.
fn hotspots() -> Vec<Expr> {
    vec![
        un(Un::Inv, bin(Bin::Hypot, v(0), v(1))),
        bin(
            Bin::Pow,
            bin(Bin::Add, un(Un::Sqr, v(0)), Expr::Const(1.0)),
            Expr::Const(1.5),
        ),
        un(Un::Exp, un(Un::Log, bin(Bin::Add, v(0), Expr::Const(2.0)))),
    ]
}

#[test]
fn trayectoria_y_reutilizacion_entre_hotspots() {
    let mut bib = Biblioteca::nueva();
    let mut resultados = Vec::new();
    for e in hotspots() {
        let (mej, inf) = mejorar_dirigida(&e, (0.05, 0.95), &mut bib);
        resultados.push((
            mostrar(&mej),
            inf.generadas,
            inf.certificadas,
            inf.podadas_clase,
            inf.podadas_dominio,
            inf.filtradas_muestra,
        ));
    }
    // Segunda pasada con la misma Biblioteca: biblioteca de
    // identidades + pool NodeId reutilizados entre "generaciones".
    let hits_antes = bib.pool.engine_stats().intern_hits;
    for e in hotspots() {
        let (mej, _inf) = mejorar_dirigida(&e, (0.05, 0.95), &mut bib);
        assert!(resultados.iter().any(|(m, ..)| *m == mostrar(&mej)));
    }
    let st = bib.pool.engine_stats();
    assert!(st.intern_hits >= hits_antes, "hits no decrecen");
    assert!(
        st.nodes_live <= 262_144,
        "memoria acotada: {}",
        st.nodes_live
    );
    eprintln!(
        "pool vivos={} hits={} bytes_approx={} gc={}",
        st.nodes_live, st.intern_hits, st.bytes_approx, bib.pool.stats.gc_recolectados
    );
}

#[test]
fn abstencion_ops_no_bit_exactas() {
    let mut pool = NodePool::nuevo();
    // Hypot/Tan/Max no tienen equivalente bit-exacto en el evaluador interno.
    assert!(pool.intern_expr(&bin(Bin::Hypot, v(0), v(1))).is_none());
    assert!(pool.intern_expr(&un(Un::Tan, v(0))).is_none());
    assert!(pool.intern_expr(&bin(Bin::Max, v(0), v(1))).is_none());
    // Soportadas: mismo NodeId al re-internar (reutilización).
    let e = un(
        Un::Sqrt,
        bin(Bin::Add, un(Un::Sqr, v(0)), un(Un::Sqr, v(1))),
    );
    let a = pool.intern_expr(&e).unwrap();
    let b = pool.intern_expr(&e).unwrap();
    assert_eq!(a, b);
    assert!(pool.is_valid(a));
}

#[test]
fn gc_acotado_sin_aba() {
    let mut pool = NodePool::nuevo();
    // Generar > umbral de nodos basura con constantes distintas.
    let mut basura = Vec::new();
    for i in 0..70_000u32 {
        let id = pool.intern_expr(&Expr::Const(i as f64 + 0.5)).unwrap();
        if i % 10_000 == 0 {
            basura.push(id);
        }
    }
    let viva = pool.intern_expr(&un(Un::Exp, v(0))).unwrap();
    let recolectados = pool.gc_si_excede(&[viva]);
    assert!(recolectados > 60_000, "recolectados={recolectados}");
    assert!(pool.is_valid(viva));
    for id in basura {
        assert!(
            !pool.is_valid(id),
            "handle recolectado debe ser stale, no alias"
        );
    }
    let st = pool.engine_stats();
    assert!(st.nodes_live < 1_000, "vivos tras GC: {}", st.nodes_live);
}
