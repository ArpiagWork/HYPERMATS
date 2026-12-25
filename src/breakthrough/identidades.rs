//! APROX10: descubrimiento autonomo de identidades por sintesis
//! enumerativa (bottom-up, equivalencia observacional) y composicion.
//!
//! No hay ninguna identidad preprogramada en este modulo: se enumeran
//! expresiones de una gramatica generica en dos metavariables (a, b)
//! hasta 6 nodos, se agrupan por firma numerica en sondas y cada
//! colision de firma entre una forma cara y una barata es una identidad
//! CANDIDATA. Se descartan las derivables por el motor de reglas de
//! APROX9 (`simbolico::reformular`): lo que queda es, por construccion,
//! mas alla de las reglas preprogramadas. Cada candidata se verifica en
//! rejilla densa sobre cajas de dominio y se conserva la caja mayor
//! verificada como PRECONDICION empirica (no es una demostracion formal:
//! se declara; la aplicacion final se reverifica densa sobre el dominio
//! real y exige que el rango intervalar de cada metavariable quepa en
//! la caja verificada).
//!
//! Aplicacion por composicion: las identidades descubiertas son
//! plantillas (a, b = metavariables) que se emparejan contra subarboles
//! de expresiones extraidas de codigo real, incluidos pares de factores
//! no adyacentes en cadenas Mul/Add (reagrupacion conmutativa), en
//! bucle voraz por ahorro de coste hasta punto fijo.
use super::real::{Bin as BinOp, Expr, Un as UnOp};
use super::simbolico::{coste, reformular};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug)]
pub struct Identidad {
    pub cara: Expr,
    pub barata: Expr,
    /// Caja verificada ((a_lo,a_hi),(b_lo,b_hi)): precondicion empirica.
    pub caja: ((f64, f64), (f64, f64)),
    pub origen: &'static str,
    pub max_rel_verif: f64,
}

#[derive(Default, Debug)]
pub struct Descubrimiento {
    pub podadas_canonicas: usize,
    pub podadas_presupuesto: usize,
    pub tam_max: usize,
    pub identidades: Vec<Identidad>,
    pub generadas: usize,
    pub clases: usize,
    pub candidatas: usize,
    pub derivables_reglas: usize,
    pub rechazadas_verificacion: usize,
}

pub fn mostrar(e: &Expr) -> String {
    match e {
        Expr::Var(0) => "a".into(),
        Expr::Var(1) => "b".into(),
        Expr::Var(i) => format!("v{i}"),
        Expr::Const(c) => format!("{c}"),
        Expr::Un(op, a) => format!("{}({})", op.name(), mostrar(a)),
        Expr::Bin(op, a, b) => {
            let s = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Pow => "^",
                BinOp::Hypot => "hypot",
                BinOp::Max => "max",
                BinOp::Min => "min",
                BinOp::Beta => "beta",
                BinOp::Atan2 => "atan2",
            };
            if matches!(
                op,
                BinOp::Hypot | BinOp::Max | BinOp::Min | BinOp::Beta | BinOp::Atan2
            ) {
                format!("{s}({},{})", mostrar(a), mostrar(b))
            } else {
                format!("({}{}{})", mostrar(a), s, mostrar(b))
            }
        }
    }
}

fn eval_un(op: UnOp, x: f64) -> f64 {
    use UnOp::*;
    match op {
        Neg => -x,
        Abs => x.abs(),
        Inv => 1.0 / x,
        Sqr => x * x,
        Sqrt => x.sqrt(),
        Cbrt => x.cbrt(),
        Exp => x.exp(),
        Expm1 => x.exp_m1(),
        Log => x.ln(),
        Log1p => x.ln_1p(),
        Sin => x.sin(),
        Cos => x.cos(),
        Tan => x.tan(),
        Asin => x.asin(),
        Acos => x.acos(),
        Atan => x.atan(),
        Tanh => x.tanh(),
        Atanh => x.atanh(),
        Sinh => x.sinh(),
        Cosh => x.cosh(),
        Asinh => x.asinh(),
        Acosh => x.acosh(),
        Log2 => x.log2(),
        Log10 => x.log10(),
        Exp2 => x.exp2(),
        Erf | Erfc | Lgamma | Digamma | Ncdf => f64::NAN,
    }
}
fn eval_bin(op: BinOp, a: f64, b: f64) -> f64 {
    use BinOp::*;
    match op {
        Add => a + b,
        Sub => a - b,
        Mul => a * b,
        Div => a / b,
        Max => a.max(b),
        Min => a.min(b),
        Pow => a.powf(b),
        Hypot => a.hypot(b),
        Beta => f64::NAN,
        Atan2 => a.atan2(b),
    }
}

// ---------- sintesis enumerativa ----------
struct Entrada {
    expr: Expr,
    sig: Vec<f64>,
    coste: u64,
}

fn clave(sig: &[f64]) -> Option<Vec<i64>> {
    let mut k = Vec::with_capacity(sig.len());
    for &v in sig {
        if !v.is_finite() || v.abs() > 30.0 {
            return None;
        }
        k.push((v / (1e-9 + 1e-9 * v.abs())).round() as i64);
    }
    Some(k)
}

fn contiene_var(e: &Expr) -> bool {
    match e {
        Expr::Var(_) => true,
        Expr::Const(_) => false,
        Expr::Un(_, a) => contiene_var(a),
        Expr::Bin(_, a, b) => contiene_var(a) || contiene_var(b),
    }
}
fn const_compuesta(e: &Expr) -> bool {
    // subarbol sin variables de tamano>=2: seria plegado de constantes,
    // no identidad; ademas genera saturaciones tanh(exp(exp(1)))~1.
    if e.size() >= 2 && !contiene_var(e) {
        return true;
    }
    match e {
        Expr::Un(_, a) => const_compuesta(a),
        Expr::Bin(_, a, b) => const_compuesta(a) || const_compuesta(b),
        _ => false,
    }
}
fn degenerada(e: &Expr) -> bool {
    // a-a, a/a y variantes: clases triviales que inundan el registro.
    match e {
        Expr::Bin(BinOp::Sub | BinOp::Div, a, b) if a == b => true,
        Expr::Un(_, a) => degenerada(a),
        Expr::Bin(_, a, b) => degenerada(a) || degenerada(b),
        _ => false,
    }
}

/// Forma canonica: hijos de operadores conmutativos ordenados por clave
/// estructural. Dos expresiones que solo difieren en el orden de hijos
/// conmutativos comparten forma canonica: la segunda se poda ANTES de
/// evaluar su firma (poda matematica + reutilizacion estructural).
pub fn canonica(e: &Expr) -> Expr {
    match e {
        Expr::Un(op, a) => Expr::Un(*op, Box::new(canonica(a))),
        Expr::Bin(op, a, b) => {
            let (x, y) = (canonica(a), canonica(b));
            if matches!(
                op,
                BinOp::Add | BinOp::Mul | BinOp::Hypot | BinOp::Max | BinOp::Min
            ) && mostrar(&x) > mostrar(&y)
            {
                Expr::Bin(*op, Box::new(y), Box::new(x))
            } else {
                Expr::Bin(*op, Box::new(x), Box::new(y))
            }
        }
        _ => e.clone(),
    }
}

fn enumerar(
    sondas: &[(f64, f64)],
    origen: &'static str,
    salida: &mut Vec<(Expr, Expr, &'static str)>,
    generadas: &mut usize,
    clases: &mut usize,
    tam_max: usize,
    presupuesto: usize,
    podadas_canonicas: &mut usize,
    podadas_presupuesto: &mut usize,
) {
    let un_ops = [
        UnOp::Neg,
        UnOp::Inv,
        UnOp::Sqr,
        UnOp::Sqrt,
        UnOp::Exp,
        UnOp::Log,
        UnOp::Sin,
        UnOp::Cos,
        UnOp::Tan,
        UnOp::Tanh,
        UnOp::Abs,
    ];
    let bin_ops = [
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::Div,
        BinOp::Pow,
        BinOp::Hypot,
    ];
    let mut banco: Vec<Entrada> = Vec::new();
    let mut mapa: HashMap<Vec<i64>, usize> = HashMap::new();
    let mut por_tamano: Vec<Vec<usize>> = vec![Vec::new(); tam_max + 2];
    let mut internadas: HashSet<String> = HashSet::new();
    let base = *generadas;
    let mut vistas: HashSet<(String, String)> = HashSet::new();

    // registrar recibe canonica + clave mostrar + clave de firma
    // ya calculadas: antes el bucle pre-chequeaba
    // internadas.contains(mostrar(canonica(cand))) y registrar
    // recomputaba canonica, mostrar y clave(sig) para cada
    // candidata no podada (doble internado por generada).
    // Contadores/orden identicos: generadas y presupuesto se
    // cuentan aqui, tras el pre-chequeo de duplicada del bucle.
    let mut registrar = |cand: Expr,
                         clave_mostrar: String,
                         sig: Vec<f64>,
                         clave_sig: Option<Vec<i64>>,
                         tam: usize,
                         banco: &mut Vec<Entrada>,
                         mapa: &mut HashMap<Vec<i64>, usize>,
                         por_tamano: &mut Vec<Vec<usize>>,
                         vistas: &mut HashSet<(String, String)>,
                         salida: &mut Vec<(Expr, Expr, &'static str)>,
                         internadas: &mut HashSet<String>,
                         generadas: &mut usize,
                         podadas_canonicas: &mut usize,
                         podadas_presupuesto: &mut usize| {
        *generadas += 1;
        if *generadas - base > presupuesto {
            *podadas_presupuesto += 1;
            return;
        }
        if !internadas.insert(clave_mostrar) {
            *podadas_canonicas += 1;
            return;
        }
        if const_compuesta(&cand) {
            return;
        }
        let Some(k) = clave_sig else { return };
        let c_cand = coste(&cand);
        match mapa.get(&k).copied() {
            None => {
                por_tamano[tam].push(banco.len());
                mapa.insert(k, banco.len());
                banco.push(Entrada {
                    expr: cand,
                    sig,
                    coste: c_cand,
                });
            }
            Some(idx) => {
                let (cara, barata, coste_cara, coste_barata) =
                    if (c_cand, cand.size()) > (banco[idx].coste, banco[idx].expr.size()) {
                        (
                            cand.clone(),
                            banco[idx].expr.clone(),
                            c_cand,
                            banco[idx].coste,
                        )
                    } else if (c_cand, cand.size()) < (banco[idx].coste, banco[idx].expr.size()) {
                        (
                            banco[idx].expr.clone(),
                            cand.clone(),
                            banco[idx].coste,
                            c_cand,
                        )
                    } else {
                        return;
                    };
                if cara.size() >= 4
                    && (coste_cara >= coste_barata + 2
                        || (coste_cara == coste_barata && cara.size() > barata.size()))
                    && !degenerada(&cara)
                    && !degenerada(&barata)
                    && vistas.insert((mostrar(&cara), mostrar(&barata)))
                {
                    salida.push((cara, barata, origen));
                }
                if (c_cand, cand.size()) < (banco[idx].coste, banco[idx].expr.size()) {
                    banco[idx].expr = cand;
                    banco[idx].sig = sig;
                    banco[idx].coste = c_cand;
                }
            }
        }
    };

    // atomos
    for atomo in [
        Expr::Var(0),
        Expr::Var(1),
        Expr::Const(1.0),
        Expr::Const(2.0),
    ] {
        let sig: Vec<f64> = sondas
            .iter()
            .map(|&(a, b)| atomo.eval_f64(&[a, b]))
            .collect();
        let cand = canonica(&atomo);
        let clave_mostrar = mostrar(&cand);
        let clave_sig = clave(&sig);
        registrar(
            cand,
            clave_mostrar,
            sig,
            clave_sig,
            1,
            &mut banco,
            &mut mapa,
            &mut por_tamano,
            &mut vistas,
            salida,
            &mut internadas,
            generadas,
            podadas_canonicas,
            podadas_presupuesto,
        );
    }
    for tam in 2..=tam_max {
        if *generadas - base > presupuesto {
            break;
        }
        // unarios desde tam-1
        let hijos = por_tamano[tam - 1].clone();
        for &hi in &hijos {
            for op in un_ops {
                if let Expr::Un(rop, _) = banco[hi].expr {
                    if rop == op && matches!(op, UnOp::Neg | UnOp::Abs | UnOp::Inv) {
                        continue;
                    }
                }
                if *generadas - base > presupuesto {
                    break;
                }
                let cand = canonica(&Expr::Un(op, Box::new(banco[hi].expr.clone())));
                let clave_mostrar = mostrar(&cand);
                if internadas.contains(&clave_mostrar) {
                    *generadas += 1;
                    *podadas_canonicas += 1;
                    continue;
                }
                let sig: Vec<f64> = banco[hi].sig.iter().map(|&v| eval_un(op, v)).collect();
                let clave_sig = clave(&sig);
                if clave_sig.is_none() {
                    continue;
                }
                registrar(
                    cand,
                    clave_mostrar,
                    sig,
                    clave_sig,
                    tam,
                    &mut banco,
                    &mut mapa,
                    &mut por_tamano,
                    &mut vistas,
                    salida,
                    &mut internadas,
                    generadas,
                    podadas_canonicas,
                    podadas_presupuesto,
                );
            }
        }
        // binarios
        for s in 1..tam - 1 {
            let t = tam - 1 - s;
            if t < 1 {
                continue;
            }
            let izq = por_tamano[s].clone();
            let der = por_tamano[t].clone();
            for &i in &izq {
                for &j in &der {
                    if matches!(banco[i].expr, Expr::Const(_))
                        && matches!(banco[j].expr, Expr::Const(_))
                    {
                        continue;
                    }
                    if *generadas - base > presupuesto {
                        break;
                    }
                    for op in bin_ops {
                        if matches!(op, BinOp::Add | BinOp::Mul | BinOp::Hypot) && i > j {
                            continue;
                        }
                        let cand = canonica(&Expr::Bin(
                            op,
                            Box::new(banco[i].expr.clone()),
                            Box::new(banco[j].expr.clone()),
                        ));
                        let clave_mostrar = mostrar(&cand);
                        if internadas.contains(&clave_mostrar) {
                            *generadas += 1;
                            *podadas_canonicas += 1;
                            continue;
                        }
                        let sig: Vec<f64> = banco[i]
                            .sig
                            .iter()
                            .zip(&banco[j].sig)
                            .map(|(&x, &y)| eval_bin(op, x, y))
                            .collect();
                        let clave_sig = clave(&sig);
                        if clave_sig.is_none() {
                            continue;
                        }
                        registrar(
                            cand,
                            clave_mostrar,
                            sig,
                            clave_sig,
                            tam,
                            &mut banco,
                            &mut mapa,
                            &mut por_tamano,
                            &mut vistas,
                            salida,
                            &mut internadas,
                            generadas,
                            podadas_canonicas,
                            podadas_presupuesto,
                        );
                    }
                }
            }
        }
    }
    *clases += banco.len();
}

fn verificar(cara: &Expr, barata: &Expr, caja: ((f64, f64), (f64, f64))) -> Option<f64> {
    let n = 32;
    let mut max_rel = 0.0f64;
    let (mut ylo, mut yhi) = (f64::INFINITY, f64::NEG_INFINITY);
    for i in 0..=n {
        let a = caja.0 .0 + (caja.0 .1 - caja.0 .0) * i as f64 / n as f64;
        for j in 0..=n {
            let b = caja.1 .0 + (caja.1 .1 - caja.1 .0) * j as f64 / n as f64;
            let (x, y) = (cara.eval_f64(&[a, b]), barata.eval_f64(&[a, b]));
            if !x.is_finite() || !y.is_finite() {
                return None;
            }
            let rel = (x - y).abs() / (1.0 + x.abs());
            if rel > 1e-11 {
                return None;
            }
            max_rel = max_rel.max(rel);
            ylo = ylo.min(y);
            yhi = yhi.max(y);
        }
    }
    if yhi - ylo < 1e-9 {
        return None;
    } // barata constante disfrazada
    Some(max_rel)
}

/// Descubre identidades en dos regimenes de sondas (positivo y signado),
/// filtra las derivables por reglas APROX9 y verifica en cajas.
pub fn descubrir() -> Descubrimiento {
    descubrir_con(6, usize::MAX)
}

/// Descubrimiento con tamano maximo y presupuesto de generadas.
/// APROX10: tam=6 sin poda canonica, OOM al intentar tam=7.
/// APROX11: poda canonica + internado estructural + presupuesto duro.
pub fn descubrir_con(tam_max: usize, presupuesto: usize) -> Descubrimiento {
    let pos: Vec<(f64, f64)> = [0.31, 0.83, 1.47]
        .iter()
        .flat_map(|&a| [0.53, 1.19, 1.83].iter().map(move |&b| (a, b)))
        .collect();
    let sig: Vec<(f64, f64)> = [-1.63, -0.47, 0.71]
        .iter()
        .flat_map(|&a| [-1.21, 0.37, 1.53].iter().map(move |&b| (a, b)))
        .collect();
    let mut crudas = Vec::new();
    let (mut generadas, mut clases) = (0usize, 0usize);
    let (mut pc, mut pp) = (0usize, 0usize);
    enumerar(
        &pos,
        "positivo",
        &mut crudas,
        &mut generadas,
        &mut clases,
        tam_max,
        presupuesto,
        &mut pc,
        &mut pp,
    );
    enumerar(
        &sig,
        "signado",
        &mut crudas,
        &mut generadas,
        &mut clases,
        tam_max,
        presupuesto,
        &mut pc,
        &mut pp,
    );

    let mut d = Descubrimiento {
        generadas,
        clases,
        tam_max,
        podadas_canonicas: pc,
        podadas_presupuesto: pp,
        ..Default::default()
    };
    // dedup entre regimenes, mayor ahorro primero
    let mut vistas = HashSet::new();
    crudas.retain(|(c, b, _)| {
        contiene_var(c)
            && contiene_var(b)
            && (0..2u8).any(|v| usa_var(c, v) && usa_var(b, v))
            && vistas.insert((mostrar(c), mostrar(b)))
    });
    let total_candidatas = crudas.len();
    // verificacion mixta: 12000 menores (utiles en composicion) +
    // 3000 de mayor ahorro (incluye tam=7 cuando se enumera)
    crudas.sort_by_cached_key(|(c, b, _)| {
        (
            c.size(),
            std::cmp::Reverse(coste(c) as i64 - coste(b) as i64),
        )
    });
    let mut resto = crudas.split_off(12000.min(crudas.len()));
    resto.sort_by_cached_key(|(c, b, _)| std::cmp::Reverse(coste(c) as i64 - coste(b) as i64));
    resto.truncate(3000);
    crudas.extend(resto);
    d.candidatas = total_candidatas;
    let cajas = [
        ((-3.0, 3.0), (-3.0, 3.0)),
        ((0.01, 5.0), (0.01, 5.0)),
        ((-3.0, 3.0), (0.01, 5.0)),
        ((0.01, 5.0), (-3.0, 3.0)),
        ((0.01, 3.0), (0.01, 3.0)),
        ((-1.9, 1.9), (-1.9, 1.9)),
        ((-1.9, 1.9), (0.01, 3.0)),
        ((0.01, 3.0), (-1.9, 1.9)),
        ((-0.9, 0.9), (-0.9, 0.9)),
        ((0.01, 0.99), (0.01, 0.99)),
    ];
    for (cara, barata, origen) in crudas.into_iter() {
        let rc = reformular(&cara).0;
        let rb = reformular(&barata).0;
        if rc == barata || rb == cara || rc == rb {
            d.derivables_reglas += 1;
            continue;
        }
        let mut ok = None;
        for caja in cajas {
            if let Some(m) = verificar(&cara, &barata, caja) {
                ok = Some((caja, m));
                break;
            }
        }
        match ok {
            Some((caja, m)) => d.identidades.push(Identidad {
                cara,
                barata,
                caja,
                origen,
                max_rel_verif: m,
            }),
            None => d.rechazadas_verificacion += 1,
        }
    }
    d
}

// ---------- rangos intervalares (precondiciones) ----------
#[derive(Clone, Copy)]
struct Iv {
    lo: f64,
    hi: f64,
}
impl Iv {
    fn nuevo(lo: f64, hi: f64) -> Iv {
        Iv {
            lo: lo.min(hi),
            hi: lo.max(hi),
        }
    }
    fn todo() -> Iv {
        Iv {
            lo: f64::NEG_INFINITY,
            hi: f64::INFINITY,
        }
    }
}
fn iv_un(op: UnOp, a: Iv) -> Iv {
    use UnOp::*;
    match op {
        Neg => Iv::nuevo(-a.lo, -a.hi),
        Abs => {
            if a.lo >= 0.0 {
                a
            } else if a.hi <= 0.0 {
                Iv::nuevo(-a.lo, -a.hi)
            } else {
                Iv::nuevo(0.0, a.lo.abs().max(a.hi.abs()))
            }
        }
        Inv => {
            if a.lo > 0.0 || a.hi < 0.0 {
                Iv::nuevo(1.0 / a.lo, 1.0 / a.hi)
            } else {
                Iv::todo()
            }
        }
        Sqr => {
            let m = if a.lo <= 0.0 && a.hi >= 0.0 {
                0.0
            } else {
                (a.lo * a.lo).min(a.hi * a.hi)
            };
            Iv::nuevo(m, (a.lo * a.lo).max(a.hi * a.hi))
        }
        Sqrt => {
            if a.lo >= 0.0 {
                Iv::nuevo(a.lo.sqrt(), a.hi.sqrt())
            } else {
                Iv::todo()
            }
        }
        Cbrt => Iv::nuevo(a.lo.cbrt(), a.hi.cbrt()),
        Exp => Iv::nuevo(a.lo.exp(), a.hi.exp()),
        Expm1 => Iv::nuevo(a.lo.exp_m1(), a.hi.exp_m1()),
        Log => {
            if a.lo > 0.0 {
                Iv::nuevo(a.lo.ln(), a.hi.ln())
            } else {
                Iv::todo()
            }
        }
        Log1p => {
            if a.lo > -1.0 {
                Iv::nuevo(a.lo.ln_1p(), a.hi.ln_1p())
            } else {
                Iv::todo()
            }
        }
        Sin | Cos => Iv::nuevo(-1.0, 1.0),
        Tan => {
            if a.lo > -1.57 && a.hi < 1.57 {
                Iv::nuevo(a.lo.tan(), a.hi.tan())
            } else {
                Iv::todo()
            }
        }
        Asin => {
            if a.lo >= -1.0 && a.hi <= 1.0 {
                Iv::nuevo(a.lo.asin(), a.hi.asin())
            } else {
                Iv::todo()
            }
        }
        Acos => {
            if a.lo >= -1.0 && a.hi <= 1.0 {
                Iv::nuevo(a.hi.acos(), a.lo.acos())
            } else {
                Iv::todo()
            }
        }
        Atan => Iv::nuevo(a.lo.atan(), a.hi.atan()),
        Tanh => Iv::nuevo(a.lo.tanh(), a.hi.tanh()),
        Atanh => {
            if a.lo > -1.0 && a.hi < 1.0 {
                Iv::nuevo(a.lo.atanh(), a.hi.atanh())
            } else {
                Iv::todo()
            }
        }
        Sinh => Iv::nuevo(a.lo.sinh(), a.hi.sinh()),
        Cosh => Iv::nuevo(
            if a.lo <= 0.0 && a.hi >= 0.0 {
                1.0
            } else {
                a.lo.cosh().min(a.hi.cosh())
            },
            a.lo.cosh().max(a.hi.cosh()),
        ),
        Asinh => Iv::nuevo(a.lo.asinh(), a.hi.asinh()),
        Acosh => {
            if a.lo >= 1.0 {
                Iv::nuevo(a.lo.acosh(), a.hi.acosh())
            } else {
                Iv::todo()
            }
        }
        Log2 => {
            if a.lo > 0.0 {
                Iv::nuevo(a.lo.log2(), a.hi.log2())
            } else {
                Iv::todo()
            }
        }
        Log10 => {
            if a.lo > 0.0 {
                Iv::nuevo(a.lo.log10(), a.hi.log10())
            } else {
                Iv::todo()
            }
        }
        Exp2 => Iv::nuevo(a.lo.exp2(), a.hi.exp2()),
        Erf | Erfc | Ncdf => Iv::nuevo(-1.0, 1.0),
        Lgamma | Digamma => Iv::todo(),
    }
}
fn iv_bin(op: BinOp, a: Iv, b: Iv) -> Iv {
    use BinOp::*;
    match op {
        Add => Iv::nuevo(a.lo + b.lo, a.hi + b.hi),
        Sub => Iv::nuevo(a.lo - b.hi, a.hi - b.lo),
        Mul => {
            let v = [a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi];
            Iv::nuevo(
                v.iter().cloned().fold(f64::INFINITY, f64::min),
                v.iter().cloned().fold(f64::NEG_INFINITY, f64::max),
            )
        }
        Div => {
            if b.lo > 0.0 || b.hi < 0.0 {
                iv_bin(Mul, a, Iv::nuevo(1.0 / b.lo, 1.0 / b.hi))
            } else {
                Iv::todo()
            }
        }
        Max => Iv::nuevo(a.lo.max(b.lo), a.hi.max(b.hi)),
        Min => Iv::nuevo(a.lo.min(b.lo), a.hi.min(b.hi)),
        Hypot => Iv::nuevo(
            a.lo.hypot(b.lo)
                .min(a.lo.hypot(b.hi))
                .min(a.hi.hypot(b.lo))
                .min(a.hi.hypot(b.hi)),
            a.lo.abs().max(a.hi.abs()).hypot(b.lo.abs().max(b.hi.abs())),
        ),
        Pow => {
            if a.lo > 0.0 {
                let v = [
                    a.lo.powf(b.lo),
                    a.lo.powf(b.hi),
                    a.hi.powf(b.lo),
                    a.hi.powf(b.hi),
                ];
                Iv::nuevo(
                    v.iter().cloned().fold(f64::INFINITY, f64::min),
                    v.iter().cloned().fold(f64::NEG_INFINITY, f64::max),
                )
            } else {
                Iv::todo()
            }
        }
        Beta => Iv::todo(),
        Atan2 => Iv::nuevo(-std::f64::consts::PI, std::f64::consts::PI),
    }
}
fn iv_eval(e: &Expr, x: Iv) -> Iv {
    match e {
        Expr::Var(_) => x,
        Expr::Const(c) => Iv::nuevo(*c, *c),
        Expr::Un(op, a) => iv_un(*op, iv_eval(a, x)),
        Expr::Bin(op, a, b) => iv_bin(*op, iv_eval(a, x), iv_eval(b, x)),
    }
}
/// Rango encerrado de `e` sobre el dominio, por subdivision (256 celdas).
pub fn rango(e: &Expr, dom: (f64, f64)) -> (f64, f64) {
    let (mut lo, mut hi) = (f64::INFINITY, f64::NEG_INFINITY);
    for i in 0..256 {
        let a = dom.0 + (dom.1 - dom.0) * i as f64 / 256.0;
        let b = dom.0 + (dom.1 - dom.0) * (i + 1) as f64 / 256.0;
        let r = iv_eval(e, Iv::nuevo(a, b));
        lo = lo.min(r.lo);
        hi = hi.max(r.hi);
    }
    let m = 1e-12 * (1.0 + lo.abs().max(hi.abs()));
    (lo - m, hi + m)
}

// ---------- emparejamiento de plantillas y composicion ----------
fn emparejar(patron: &Expr, e: &Expr, lig: &mut [Option<Expr>; 2]) -> bool {
    match (patron, e) {
        (Expr::Var(i), _) if *i < 2 => match &lig[*i as usize] {
            Some(prev) => prev == e,
            None => {
                lig[*i as usize] = Some(e.clone());
                true
            }
        },
        (Expr::Const(c), Expr::Const(d)) => c == d,
        (Expr::Un(o1, a), Expr::Un(o2, b)) => o1 == o2 && emparejar(a, b, lig),
        (Expr::Bin(o1, a, b), Expr::Bin(o2, c, d)) => {
            o1 == o2 && emparejar(a, c, lig) && emparejar(b, d, lig)
        }
        _ => false,
    }
}
fn instanciar(patron: &Expr, lig: &[Option<Expr>; 2]) -> Option<Expr> {
    match patron {
        Expr::Var(i) if *i < 2 => lig[*i as usize].clone(),
        Expr::Var(_) => None,
        Expr::Const(c) => Some(Expr::Const(*c)),
        Expr::Un(op, a) => Some(Expr::Un(*op, Box::new(instanciar(a, lig)?))),
        Expr::Bin(op, a, b) => Some(Expr::Bin(
            *op,
            Box::new(instanciar(a, lig)?),
            Box::new(instanciar(b, lig)?),
        )),
    }
}
fn usa_var(e: &Expr, v: u8) -> bool {
    match e {
        Expr::Var(i) => *i == v,
        Expr::Const(_) => false,
        Expr::Un(_, a) => usa_var(a, v),
        Expr::Bin(_, a, b) => usa_var(a, v) || usa_var(b, v),
    }
}
fn probar(id: &Identidad, sub: &Expr, dom: (f64, f64)) -> Option<Expr> {
    let mut lig: [Option<Expr>; 2] = [None, None];
    if !emparejar(&id.cara, sub, &mut lig) {
        return None;
    }
    for v in 0..2u8 {
        if usa_var(&id.cara, v) {
            let r = rango(lig[v as usize].as_ref()?, dom);
            let caja = if v == 0 { id.caja.0 } else { id.caja.1 };
            if !(r.0 >= caja.0 && r.1 <= caja.1) {
                return None;
            }
        }
    }
    let nueva = instanciar(&id.barata, &lig)?;
    if coste(&nueva) < coste(sub) || (coste(&nueva) == coste(sub) && nueva.size() < sub.size()) {
        Some(nueva)
    } else {
        None
    }
}
fn caminos(e: &Expr, pref: &mut Vec<bool>, out: &mut Vec<Vec<bool>>) {
    out.push(pref.clone());
    match e {
        Expr::Un(_, a) => {
            pref.push(false);
            caminos(a, pref, out);
            pref.pop();
        }
        Expr::Bin(_, a, b) => {
            pref.push(false);
            caminos(a, pref, out);
            pref.pop();
            pref.push(true);
            caminos(b, pref, out);
            pref.pop();
        }
        _ => {}
    }
}
fn sub_en<'a>(e: &'a Expr, camino: &[bool]) -> &'a Expr {
    let mut cur = e;
    for &d in camino {
        cur = match cur {
            Expr::Un(_, a) => a,
            Expr::Bin(_, a, b) => {
                if d {
                    b
                } else {
                    a
                }
            }
            _ => cur,
        };
    }
    cur
}
fn reemplazar(e: &Expr, camino: &[bool], nuevo: Expr) -> Expr {
    if camino.is_empty() {
        return nuevo;
    }
    match e {
        Expr::Un(op, a) => Expr::Un(*op, Box::new(reemplazar(a, &camino[1..], nuevo))),
        Expr::Bin(op, a, b) => {
            if camino[0] {
                Expr::Bin(*op, a.clone(), Box::new(reemplazar(b, &camino[1..], nuevo)))
            } else {
                Expr::Bin(*op, Box::new(reemplazar(a, &camino[1..], nuevo)), b.clone())
            }
        }
        _ => e.clone(),
    }
}
fn aplanar(e: &Expr, op: BinOp, out: &mut Vec<Expr>) {
    match e {
        Expr::Bin(o, a, b) if *o == op => {
            aplanar(a, op, out);
            aplanar(b, op, out);
        }
        _ => out.push(e.clone()),
    }
}

pub struct Aplicacion {
    pub expr: Expr,
    pub pasos: Vec<String>,
    pub coste_antes: u64,
    pub coste_despues: u64,
}

/// Composicion voraz: aplica identidades descubiertas (subarbol exacto o
/// par de factores/sumandos reagrupado) mientras el coste baje.
pub fn aplicar(e: &Expr, ids: &[Identidad], dom: (f64, f64)) -> Aplicacion {
    let mut actual = e.clone();
    let mut pasos = Vec::new();
    for _ in 0..24 {
        let mut mejor: Option<(u64, usize, Expr, String)> = None;
        let mut lista = Vec::new();
        caminos(&actual, &mut Vec::new(), &mut lista);
        let mut considerar =
            |nueva: Expr, desc: String, mejor: &mut Option<(u64, usize, Expr, String)>| {
                let clave = (coste(&nueva), nueva.size());
                if clave < (coste(&actual), actual.size())
                    && mejor.as_ref().map_or(true, |(c, s, _, _)| clave < (*c, *s))
                {
                    *mejor = Some((clave.0, clave.1, nueva, desc));
                }
            };
        for camino in &lista {
            let sub = sub_en(&actual, camino).clone();
            for id in ids {
                if let Some(nueva_sub) = probar(id, &sub, dom) {
                    let desc = format!("{} = {}", mostrar(&id.cara), mostrar(&id.barata));
                    considerar(reemplazar(&actual, camino, nueva_sub), desc, &mut mejor);
                }
            }
            // pares reagrupados en cadenas Mul/Add
            for op in [BinOp::Mul, BinOp::Add] {
                if matches!(&sub, Expr::Bin(o, _, _) if *o == op) {
                    let mut factores = Vec::new();
                    aplanar(&sub, op, &mut factores);
                    if factores.len() < 3 {
                        continue;
                    }
                    for i in 0..factores.len() {
                        for j in i + 1..factores.len() {
                            let par = Expr::Bin(
                                op,
                                Box::new(factores[i].clone()),
                                Box::new(factores[j].clone()),
                            );
                            for id in ids {
                                if let Some(nuevo_par) = probar(id, &par, dom) {
                                    let mut resto: Vec<Expr> = factores
                                        .iter()
                                        .enumerate()
                                        .filter(|(k, _)| *k != i && *k != j)
                                        .map(|(_, f)| f.clone())
                                        .collect();
                                    resto.push(nuevo_par);
                                    let mut nueva_sub = resto[0].clone();
                                    for f in &resto[1..] {
                                        nueva_sub =
                                            Expr::Bin(op, Box::new(nueva_sub), Box::new(f.clone()));
                                    }
                                    let desc = format!(
                                        "reagrupa {} = {}",
                                        mostrar(&id.cara),
                                        mostrar(&id.barata)
                                    );
                                    considerar(
                                        reemplazar(&actual, camino, nueva_sub),
                                        desc,
                                        &mut mejor,
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
        match mejor {
            Some((_, _, nueva, desc)) => {
                pasos.push(desc);
                actual = nueva;
            }
            None => break,
        }
    }
    Aplicacion {
        coste_antes: coste(e),
        coste_despues: coste(&actual),
        expr: actual,
        pasos,
    }
}

// ---------- certificacion intervalar rigurosa de identidades ----------
fn dn(x: f64) -> f64 {
    f64::from_bits(x.to_bits().wrapping_sub(1))
}
fn up(x: f64) -> f64 {
    f64::from_bits(x.to_bits().wrapping_add(1))
}
fn ensanchar(iv: Iv, ulps: u32) -> Iv {
    let (mut lo, mut hi) = (iv.lo, iv.hi);
    for _ in 0..ulps {
        if lo.is_finite() && lo != 0.0 {
            lo = dn(lo);
        }
        if hi.is_finite() && hi != 0.0 {
            hi = up(hi);
        }
    }
    Iv { lo, hi }
}
fn iv2_un(op: UnOp, a: Iv) -> Iv {
    // encierro con redondeo hacia fuera; transcendentales con ensanche
    // de 4 ulp (supuesto libm declarado, como en APROX10 precondiciones)
    let r = iv_un(op, a);
    if matches!(op, UnOp::Neg | UnOp::Abs | UnOp::Sqr) {
        ensanchar(r, 1)
    } else {
        ensanchar(r, 6)
    }
}
fn iv2_bin(op: BinOp, a: Iv, b: Iv) -> Iv {
    let r = iv_bin(op, a, b);
    if matches!(op, BinOp::Pow | BinOp::Hypot) {
        ensanchar(r, 6)
    } else {
        ensanchar(r, 2)
    }
}
fn iv2_eval(e: &Expr, vars: [Iv; 2]) -> Iv {
    match e {
        Expr::Var(i) => vars[(*i as usize).min(1)],
        Expr::Const(c) => Iv::nuevo(*c, *c),
        Expr::Un(op, a) => iv2_un(*op, iv2_eval(a, vars)),
        Expr::Bin(op, a, b) => iv2_bin(*op, iv2_eval(a, vars), iv2_eval(b, vars)),
    }
}
pub struct Certificado {
    pub eps: f64, // cota rigurosa |cara-barata| <= eps*(1+|barata|) en la caja
    pub celdas: usize,
    pub refutada: bool,
}
/// Certifica |cara - barata| <= eps*(1+|barata|) en toda la caja por
/// subdivision adaptativa con aritmetica intervalar y redondeo hacia
/// fuera. No es igualdad simbolica exacta: es una cota de error
/// rigurosa (salvo supuesto libm <=4 ulp declarado). Si el encierro de
/// la diferencia excluye el 0 en alguna celda, la identidad queda
/// REFUTADA en esa caja. Devuelve el eps alcanzado con el presupuesto
/// de celdas dado.
pub fn certificar_intervalar(
    _cara: &Expr,
    _barata: &Expr,
    _caja: ((f64, f64), (f64, f64)),
    _max_celdas: usize,
) -> Certificado {
    // 0.2.1 DESHABILITADO: dn/up por bits ensanchan en direccion
    // incorrecta para negativos, Var>=2 se aliasaba a Var(1) y el
    // supuesto libm no esta garantizado. No es una prueba.
    return Certificado {
        eps: f64::INFINITY,
        celdas: 0,
        refutada: false,
    };
    #[allow(unreachable_code)]
    {
        let (cara, barata, caja, max_celdas) = (_cara, _barata, _caja, _max_celdas);
        let mut pila = vec![caja];
        let mut celdas = 0usize;
        let mut eps = 0.0f64;
        while let Some(c) = pila.pop() {
            celdas += 1;
            let vars = [Iv::nuevo(c.0 .0, c.0 .1), Iv::nuevo(c.1 .0, c.1 .1)];
            let d = iv2_bin(BinOp::Sub, iv2_eval(cara, vars), iv2_eval(barata, vars));
            let y = iv2_eval(barata, vars);
            if !d.lo.is_finite() || !d.hi.is_finite() {
                // dominio no encerrado: subdividir o declarar eps infinito
                if celdas + pila.len() >= max_celdas {
                    return Certificado {
                        eps: f64::INFINITY,
                        celdas,
                        refutada: false,
                    };
                }
            } else {
                if d.lo > 0.0 || d.hi < 0.0 {
                    // diferencia acotada lejos de 0: refuta igualdad exacta,
                    // pero solo si la cota supera el redondeo plausible
                    let esc = 1.0 + y.lo.abs().max(y.hi.abs());
                    if d.lo.abs().min(d.hi.abs()) > 1e-12 * esc {
                        return Certificado {
                            eps: f64::INFINITY,
                            celdas,
                            refutada: true,
                        };
                    }
                }
                let esc = 1.0 + y.lo.abs().max(y.hi.abs());
                let e = d.lo.abs().max(d.hi.abs()) / esc;
                let ancho = (c.0 .1 - c.0 .0).max(c.1 .1 - c.1 .0);
                if e <= 1e-9 || ancho < 1e-7 || celdas + pila.len() >= max_celdas {
                    eps = eps.max(e);
                    continue;
                }
            }
            let (ma, mb) = ((c.0 .0 + c.0 .1) / 2.0, (c.1 .0 + c.1 .1) / 2.0);
            pila.push(((c.0 .0, ma), (c.1 .0, mb)));
            pila.push(((ma, c.0 .1), (c.1 .0, mb)));
            pila.push(((c.0 .0, ma), (mb, c.1 .1)));
            pila.push(((ma, c.0 .1), (mb, c.1 .1)));
        }
        Certificado {
            eps,
            celdas,
            refutada: false,
        }
    }
}

// ---------- forma centrada: gradiente intervalar (AD) ----------
// La diferencia intervalar ingenua sufre el problema de dependencia
// (eps ~0.15-0.99 medido: inutil). Forma centrada rigurosa:
//   diff(x) en diff(c) + grad_diff(caja) . (x-c)
// con gradiente encerrado por AD intervalar; el ancho tiende a 0 con
// la celda si la identidad es verdadera (gradiente de la diferencia
// ~0), y refuta si diff(c) se aleja de 0 mas alla de la cota.
#[derive(Clone, Copy)]
struct Ig {
    v: Iv,
    g: [Iv; 2],
}
fn ig_const(c: f64) -> Ig {
    Ig {
        v: Iv::nuevo(c, c),
        g: [Iv::nuevo(0.0, 0.0); 2],
    }
}
fn ig_un(op: UnOp, a: Ig) -> Ig {
    let v = iv2_un(op, a.v);
    let d = match op {
        UnOp::Neg => Iv::nuevo(-1.0, -1.0),
        UnOp::Abs => {
            if a.v.lo >= 0.0 {
                Iv::nuevo(1.0, 1.0)
            } else if a.v.hi <= 0.0 {
                Iv::nuevo(-1.0, -1.0)
            } else {
                Iv::nuevo(-1.0, 1.0)
            }
        }
        UnOp::Sqr => iv2_bin(BinOp::Mul, Iv::nuevo(2.0, 2.0), a.v),
        UnOp::Sqrt => iv2_un(UnOp::Inv, iv2_bin(BinOp::Mul, Iv::nuevo(2.0, 2.0), v)),
        UnOp::Exp | UnOp::Expm1 => iv2_un(UnOp::Exp, a.v),
        UnOp::Log | UnOp::Log1p => iv2_un(
            UnOp::Inv,
            if matches!(op, UnOp::Log) {
                a.v
            } else {
                iv2_bin(BinOp::Add, Iv::nuevo(1.0, 1.0), a.v)
            },
        ),
        UnOp::Sin => iv2_un(UnOp::Cos, a.v),
        UnOp::Cos => ensanchar(
            Iv::nuevo(-iv2_un(UnOp::Sin, a.v).hi, -iv2_un(UnOp::Sin, a.v).lo),
            2,
        ),
        UnOp::Tan => {
            let c = iv2_un(UnOp::Cos, a.v);
            iv2_un(UnOp::Inv, iv2_un(UnOp::Sqr, c))
        }
        UnOp::Tanh => iv2_bin(BinOp::Sub, Iv::nuevo(1.0, 1.0), iv2_un(UnOp::Sqr, v)),
        UnOp::Inv => ensanchar(
            Iv::nuevo(
                -iv2_un(UnOp::Inv, iv2_un(UnOp::Sqr, a.v)).hi,
                -iv2_un(UnOp::Inv, iv2_un(UnOp::Sqr, a.v)).lo,
            ),
            2,
        ),
        _ => Iv::todo(),
    };
    Ig {
        v,
        g: [
            iv2_bin(BinOp::Mul, d, a.g[0]),
            iv2_bin(BinOp::Mul, d, a.g[1]),
        ],
    }
}
fn ig_bin(op: BinOp, a: Ig, b: Ig) -> Ig {
    let v = iv2_bin(op, a.v, b.v);
    let g = match op {
        BinOp::Add => [
            iv2_bin(BinOp::Add, a.g[0], b.g[0]),
            iv2_bin(BinOp::Add, a.g[1], b.g[1]),
        ],
        BinOp::Sub => [
            iv2_bin(BinOp::Sub, a.g[0], b.g[0]),
            iv2_bin(BinOp::Sub, a.g[1], b.g[1]),
        ],
        BinOp::Mul => [
            iv2_bin(
                BinOp::Add,
                iv2_bin(BinOp::Mul, a.g[0], b.v),
                iv2_bin(BinOp::Mul, a.v, b.g[0]),
            ),
            iv2_bin(
                BinOp::Add,
                iv2_bin(BinOp::Mul, a.g[1], b.v),
                iv2_bin(BinOp::Mul, a.v, b.g[1]),
            ),
        ],
        BinOp::Div => {
            let den = iv2_un(UnOp::Sqr, b.v);
            [
                iv2_bin(
                    BinOp::Div,
                    iv2_bin(
                        BinOp::Sub,
                        iv2_bin(BinOp::Mul, a.g[0], b.v),
                        iv2_bin(BinOp::Mul, a.v, b.g[0]),
                    ),
                    den,
                ),
                iv2_bin(
                    BinOp::Div,
                    iv2_bin(
                        BinOp::Sub,
                        iv2_bin(BinOp::Mul, a.g[1], b.v),
                        iv2_bin(BinOp::Mul, a.v, b.g[1]),
                    ),
                    den,
                ),
            ]
        }
        BinOp::Pow => {
            // d(a^b) = a^b (b' ln a + b a'/a), a>0 encerrado
            let la = iv2_un(UnOp::Log, a.v);
            let t = |ga: Iv, gb: Iv| {
                iv2_bin(
                    BinOp::Mul,
                    v,
                    iv2_bin(
                        BinOp::Add,
                        iv2_bin(BinOp::Mul, gb, la),
                        iv2_bin(BinOp::Div, iv2_bin(BinOp::Mul, b.v, ga), a.v),
                    ),
                )
            };
            [t(a.g[0], b.g[0]), t(a.g[1], b.g[1])]
        }
        BinOp::Hypot => [
            iv2_bin(
                BinOp::Div,
                iv2_bin(
                    BinOp::Add,
                    iv2_bin(BinOp::Mul, a.v, a.g[0]),
                    iv2_bin(BinOp::Mul, b.v, b.g[0]),
                ),
                v,
            ),
            iv2_bin(
                BinOp::Div,
                iv2_bin(
                    BinOp::Add,
                    iv2_bin(BinOp::Mul, a.v, a.g[1]),
                    iv2_bin(BinOp::Mul, b.v, b.g[1]),
                ),
                v,
            ),
        ],
        _ => [Iv::todo(); 2],
    };
    Ig { v, g }
}
fn ig_eval(e: &Expr, vars: [Ig; 2]) -> Ig {
    match e {
        Expr::Var(i) => vars[(*i as usize).min(1)],
        Expr::Const(c) => ig_const(*c),
        Expr::Un(op, a) => ig_un(*op, ig_eval(a, vars)),
        Expr::Bin(op, a, b) => ig_bin(*op, ig_eval(a, vars), ig_eval(b, vars)),
    }
}
/// Certificacion rigurosa por forma centrada con gradiente intervalar.
/// eps = cota de |cara-barata|/(1+|barata|) en la caja (salvo supuesto
/// libm <=4 ulp declarado en los encierros transcendentales).
pub fn certificar_centrada(
    _cara: &Expr,
    _barata: &Expr,
    _caja: ((f64, f64), (f64, f64)),
    _max_celdas: usize,
) -> Certificado {
    // 0.2.1 DESHABILITADO: centro evaluado en f64 sin encierro, radio
    // sin redondeo hacia fuera, dn/up incorrectos en negativos y
    // Var>=2 aliasada. No es una prueba.
    Certificado {
        eps: f64::INFINITY,
        celdas: 0,
        refutada: false,
    }
}
#[allow(dead_code)]
fn certificar_centrada_experimental(
    cara: &Expr,
    barata: &Expr,
    caja: ((f64, f64), (f64, f64)),
    max_celdas: usize,
) -> Certificado {
    let mut pila: std::collections::VecDeque<_> = [caja].into_iter().collect();
    let mut celdas = 0usize;
    let mut eps = 0.0f64;
    while let Some(c) = pila.pop_front() {
        celdas += 1;
        let vars = [
            Ig {
                v: Iv::nuevo(c.0 .0, c.0 .1),
                g: [Iv::nuevo(1.0, 1.0), Iv::nuevo(0.0, 0.0)],
            },
            Ig {
                v: Iv::nuevo(c.1 .0, c.1 .1),
                g: [Iv::nuevo(0.0, 0.0), Iv::nuevo(1.0, 1.0)],
            },
        ];
        let dc = ig_bin(BinOp::Sub, ig_eval(cara, vars), ig_eval(barata, vars));
        let y = iv2_eval(barata, [vars[0].v, vars[1].v]);
        let esc = 1.0 + y.lo.abs().max(y.hi.abs());
        let (ca, cb) = ((c.0 .0 + c.0 .1) / 2.0, (c.1 .0 + c.1 .1) / 2.0);
        let centro = (cara.eval_f64(&[ca, cb]) - barata.eval_f64(&[ca, cb])).abs();
        let radio = dc.g[0].lo.abs().max(dc.g[0].hi.abs()) * (c.0 .1 - c.0 .0) / 2.0
            + dc.g[1].lo.abs().max(dc.g[1].hi.abs()) * (c.1 .1 - c.1 .0) / 2.0;
        let cota = (centro + radio) / esc;
        let ancho = (c.0 .1 - c.0 .0).max(c.1 .1 - c.1 .0);
        if !cota.is_finite() || (cota > 1e-9 && ancho > 1e-9 && celdas + pila.len() < max_celdas) {
            if celdas + pila.len() >= max_celdas {
                eps = eps.max(if cota.is_finite() {
                    cota
                } else {
                    f64::INFINITY
                });
                continue;
            }
            let (ma, mb) = (ca, cb);
            pila.push_back(((c.0 .0, ma), (c.1 .0, mb)));
            pila.push_back(((ma, c.0 .1), (c.1 .0, mb)));
            pila.push_back(((c.0 .0, ma), (mb, c.1 .1)));
            pila.push_back(((ma, c.0 .1), (mb, c.1 .1)));
            continue;
        }
        // refutacion: cota inferior de |diff| en la celda via centro-radio
        if centro - radio > 1e-9 * esc {
            return Certificado {
                eps: f64::INFINITY,
                celdas,
                refutada: true,
            };
        }
        eps = eps.max(cota);
    }
    Certificado {
        eps,
        celdas,
        refutada: false,
    }
}
