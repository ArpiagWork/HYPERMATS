//! HGV fortalecido (frentes7): alcanzabilidad real, impacto integral
//! y verificación numérica adversarial.
//!
//! Lección ballistics-engine PR #110 (cerrado sin fusionar por el
//! propietario, 2026-12-24): la candidata era micro 3,12–3,41× pero
//! (a) la función optimizada era vestigial —la corrección de bajo
//! Reynolds estaba desactivada y producción usaba la viscosidad de
//! Sutherland sin corregir— y (b) el cambio no era bit-exacto por
//! doble redondeo, contra lo afirmado. Materialidad HGV exige por
//! tanto tres puertas, no solo ratio en función aislada:
//! 1. Alcanzabilidad: ruta viva de producción (llamantes reales no
//!    test, no tras puerta muerta cfg/const-false). Solo superficie
//!    pública sin llamante interno = sin evidencia de ruta viva.
//! 2. Impacto integral: Amdahl con fracción integral medida; sin
//!    fracción medida no hay afirmación material. Vestigial => la
//!    fracción efectiva es 0 y el integral es 1,0× sea cual sea el
//!    micro. Puerta material: integral >= 1,5×.
//! 3. Numérica adversarial: puntos frontera/subnormales/±0/inf/NaN/
//!    potencias de dos ±ULP/aleatorios por bits; distancia ULP y
//!    contraejemplo bit a bit. Una afirmación bit-exacta con un solo
//!    contraejemplo queda rechazada (se degrada a tolerancia).
//!
//! Análisis estático conservador sobre fuentes Rust: grafo de
//! llamadas por nombre dentro del repo, visibilidad, #[cfg(test)],
//! #[cfg(feature=..)] contra features por defecto del Cargo.toml y
//! puertas `if CONST` con `const CONST: bool = false`. Lo que no se
//! puede demostrar se clasifica sin evidencia, nunca como vivo.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

// ---------- Alcanzabilidad ----------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Alcanzabilidad {
    /// Llamantes de producción alcanzables desde superficie pública
    /// o main, sin puerta muerta. `en_bucle` si algún llamante vivo
    /// llama dentro de un bucle (heurística textual).
    Viva {
        llamantes: Vec<String>,
        en_bucle: bool,
    },
    /// pub pero ningún llamante interno de producción: puede ser API
    /// externa caliente, pero HGV no tiene evidencia de ello.
    SoloSuperficiePublica,
    /// Solo llamantes en tests.
    SoloTests,
    /// Sin ruta viva: llamantes solo tras puerta muerta, solo desde
    /// código inalcanzable, o privada sin llamantes.
    Vestigial { evidencia: Vec<String> },
    /// Nombre ambiguo (varias definiciones) o no encontrado.
    Desconocida { motivo: String },
}

#[derive(Clone, Debug)]
struct FnDef {
    nombre: String,
    archivo: String,
    publica: bool, // pub (no pub(crate))
    es_test: bool,
    cfg_muerta: Option<String>,
    cuerpo: String,
    /// Parámetros formales sin `self` (frentes8, HGV multivariante).
    parametros: Vec<String>,
    tiene_self: bool,
}

#[derive(Clone, Debug)]
struct Arista {
    desde: usize,
    hacia_nombre: String,
    en_bucle: bool,
    puerta_muerta: Option<String>,
    /// Argumentos textuales del sitio de llamada (frentes8).
    argumentos: Vec<String>,
    guarda_param: Option<String>,
}

/// Divide por comas de nivel superior respetando (), [], {} y,
/// opcionalmente, <> (tipos genéricos en parámetros formales).
fn dividir_nivel_superior(s: &str, angulos: bool) -> Vec<String> {
    let mut partes = Vec::new();
    let (mut par, mut cor, mut lla, mut ang) = (0i64, 0i64, 0i64, 0i64);
    let mut ini = 0usize;
    for (i, c) in s.char_indices() {
        match c {
            '(' => par += 1,
            ')' => par -= 1,
            '[' => cor += 1,
            ']' => cor -= 1,
            '{' => lla += 1,
            '}' => lla -= 1,
            '<' if angulos => ang += 1,
            '>' if angulos && ang > 0 => ang -= 1,
            ',' if par == 0 && cor == 0 && lla == 0 && ang == 0 => {
                partes.push(s[ini..i].trim().to_string());
                ini = i + 1;
            }
            _ => {}
        }
    }
    let resto = s[ini..].trim().to_string();
    if !resto.is_empty() || !partes.is_empty() {
        partes.push(resto);
    }
    // Coma final: último fragmento vacío no es un argumento.
    if partes.last().map_or(false, |p| p.is_empty()) {
        partes.pop();
    }
    partes
}

/// Cierre del paréntesis abierto en `ini` (byte), si existe.
fn cierre_paren(src: &str, ini: usize) -> Option<usize> {
    let b = src.as_bytes();
    let mut prof = 0i64;
    for i in ini..b.len() {
        match b[i] {
            b'(' => prof += 1,
            b')' => {
                prof -= 1;
                if prof == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

fn sanitizar(src: &str) -> String {
    // Borra comentarios y contenido de strings conservando longitud
    // y saltos de línea, para que los offsets sigan siendo válidos.
    let b = src.as_bytes();
    let mut out = b.to_vec();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            while i < b.len() && b[i] != b'\n' {
                out[i] = b' ';
                i += 1;
            }
        } else if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
            let mut prof = 1;
            out[i] = b' ';
            out[i + 1] = b' ';
            i += 2;
            while i < b.len() && prof > 0 {
                if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
                    prof += 1;
                    out[i] = b' ';
                    out[i + 1] = b' ';
                    i += 2;
                } else if b[i] == b'*' && i + 1 < b.len() && b[i + 1] == b'/' {
                    prof -= 1;
                    out[i] = b' ';
                    out[i + 1] = b' ';
                    i += 2;
                } else {
                    if b[i] != b'\n' {
                        out[i] = b' ';
                    }
                    i += 1;
                }
            }
        } else if b[i] == b'"' {
            // Conserva strings dentro de #[cfg(...)] (feature = ".."):
            // son metadatos de alcanzabilidad, no código ejecutable.
            let ini = i.saturating_sub(60);
            let antes = String::from_utf8_lossy(&out[ini..i]).into_owned();
            if antes.contains("#[cfg") && !antes[antes.rfind("#[cfg").unwrap()..].contains(']') {
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    i += 1;
                }
                if i < b.len() {
                    i += 1;
                }
                continue;
            }
            out[i] = b' ';
            i += 1;
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' && i + 1 < b.len() {
                    out[i] = b' ';
                    i += 1;
                }
                if i < b.len() && b[i] != b'\n' {
                    out[i] = b' ';
                }
                i += 1;
            }
            if i < b.len() {
                out[i] = b' ';
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn es_ident(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}

fn constantes_falsas(src: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for (i, _) in src.match_indices("const ") {
        let resto = &src[i + 6..];
        let nombre: String = resto.chars().take_while(|c| es_ident(*c as u8)).collect();
        if nombre.is_empty() {
            continue;
        }
        let tras = &resto[nombre.len()..];
        if let Some(fin) = tras.find(';') {
            let decl = &tras[..fin];
            if decl.contains(": bool") && decl.contains("= false") {
                out.insert(nombre);
            }
        }
    }
    out
}

fn features_default(cargo_toml: Option<&str>) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    if let Some(t) = cargo_toml {
        for linea in t.lines() {
            let l = linea.trim();
            if l.starts_with("default") && l.contains('=') {
                for parte in l.split('"').skip(1).step_by(2) {
                    out.insert(parte.to_string());
                }
            }
        }
    }
    out
}

/// Spans de módulos #[cfg(test)] en un fuente sanitizado.
fn spans_cfg_test(src: &str) -> Vec<(usize, usize)> {
    let mut spans = Vec::new();
    for (i, _) in src.match_indices("#[cfg(test)]") {
        if let Some(rel) = src[i..].find('{') {
            let ini = i + rel;
            if let Some(fin) = cierre_llave(src, ini) {
                spans.push((ini, fin));
            }
        }
    }
    spans
}

fn cierre_llave(src: &str, ini: usize) -> Option<usize> {
    let b = src.as_bytes();
    let mut prof = 0i64;
    for i in ini..b.len() {
        match b[i] {
            b'{' => prof += 1,
            b'}' => {
                prof -= 1;
                if prof == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

fn extraer_fns(archivo: &str, src_san: &str, feats: &BTreeSet<String>) -> Vec<FnDef> {
    let b = src_san.as_bytes();
    let spans_test = spans_cfg_test(src_san);
    let mut fns = Vec::new();
    let mut i = 0;
    while i + 3 < b.len() {
        if &b[i..i + 3] == b"fn " && (i == 0 || !es_ident(b[i - 1])) {
            let ini_nombre = i + 3;
            let nombre: String = src_san[ini_nombre..]
                .chars()
                .take_while(|c| es_ident(*c as u8))
                .collect();
            if nombre.is_empty() {
                i += 3;
                continue;
            }
            // Prefijo: atributos y visibilidad en los 400 bytes previos.
            // Solo el segmento inmediatamente anterior (tras el
            // último } o ;): atributos y visibilidad de ESTA fn,
            // no los de la fn precedente.
            let mut desde = i.saturating_sub(400);
            while desde < i && !src_san.is_char_boundary(desde) {
                desde += 1;
            }
            let ventana = &src_san[desde..i];
            let corte = ventana.rfind(['}', ';']).map_or(0, |p| p + 1);
            let prefijo = &ventana[corte..];
            let publica = !prefijo.contains("pub(crate)")
                && !prefijo.contains("pub(super)")
                && (prefijo.trim_end().ends_with("pub")
                    || prefijo.contains("pub async")
                    || prefijo.contains("pub unsafe")
                    || prefijo.contains("pub const"));
            let es_test = prefijo.contains("#[test]")
                || archivo.contains("/tests/")
                || spans_test.iter().any(|(a, z)| i > *a && i < *z);
            let mut cfg_muerta = None;
            if let Some(p) = prefijo.rfind("#[cfg(feature") {
                let attr = &prefijo[p..];
                if let Some(q1) = attr.find('"') {
                    if let Some(q2) = attr[q1 + 1..].find('"') {
                        let feat = &attr[q1 + 1..q1 + 1 + q2];
                        if !feats.contains(feat) {
                            cfg_muerta = Some(format!("cfg(feature=\"{feat}\") no en default"));
                        }
                    }
                }
            }
            if prefijo.contains("#[allow(dead_code)]") && !publica {
                cfg_muerta = Some("allow(dead_code) privada".into());
            }
            // Cuerpo: primera { tras los parámetros (el ';' de un
            // retorno [f64; 6] no es declaración sin cuerpo).
            let resto = &src_san[ini_nombre + nombre.len()..];
            let tras_params = resto
                .find('(')
                .and_then(|p| cierre_paren(resto, p).map(|fin| fin + 1))
                .unwrap_or(0);
            let (mut llave, mut punto_y_coma) = (None, None);
            {
                let mut prof = 0i64;
                for (off, c) in resto[tras_params..].char_indices() {
                    match c {
                        '[' | '(' => prof += 1,
                        ']' | ')' => prof -= 1,
                        '{' if prof == 0 => {
                            llave = Some(off + tras_params);
                            break;
                        }
                        ';' if prof == 0 => {
                            punto_y_coma = Some(off + tras_params);
                            break;
                        }
                        _ => {}
                    }
                }
            }
            let cuerpo = match llave {
                Some(l) if punto_y_coma.map_or(true, |p| l < p) => {
                    let ini = ini_nombre + nombre.len() + l;
                    match cierre_llave(src_san, ini) {
                        Some(fin) => src_san[ini..=fin].to_string(),
                        None => String::new(),
                    }
                }
                _ => String::new(),
            };
            // Parámetros formales: primer '(' tras el nombre (con
            // genéricos opcionales antes) y su cierre.
            let (mut parametros, mut tiene_self) = (Vec::new(), false);
            if let Some(rel) = resto.find('(') {
                let ini_p = ini_nombre + nombre.len() + rel;
                if let Some(fin_p) = cierre_paren(src_san, ini_p) {
                    for p in dividir_nivel_superior(&src_san[ini_p + 1..fin_p], true) {
                        let p = p.trim();
                        if p.is_empty() {
                            continue;
                        }
                        let es_self = p == "self"
                            || p == "&self"
                            || p == "&mut self"
                            || p.starts_with("self:")
                            || p.starts_with("self :");
                        if es_self {
                            tiene_self = true;
                        } else {
                            let nombre_p = p
                                .split(':')
                                .next()
                                .unwrap_or(p)
                                .trim()
                                .trim_start_matches("mut ")
                                .trim()
                                .to_string();
                            parametros.push(nombre_p);
                        }
                    }
                }
            }
            fns.push(FnDef {
                nombre,
                archivo: archivo.to_string(),
                publica,
                es_test,
                cfg_muerta,
                cuerpo,
                parametros,
                tiene_self,
            });
            i = ini_nombre + 1;
        } else {
            i += 1;
        }
    }
    fns
}

fn extraer_aristas(fns: &[FnDef], falsas: &BTreeSet<String>) -> Vec<Arista> {
    let nombres: BTreeSet<&str> = fns.iter().map(|f| f.nombre.as_str()).collect();
    let mut aristas = Vec::new();
    for (idx, f) in fns.iter().enumerate() {
        let cuerpo = &f.cuerpo;
        let b = cuerpo.as_bytes();
        let mut i = 0;
        while i < b.len() {
            if es_ident(b[i]) && (i == 0 || !es_ident(b[i - 1])) {
                let ini = i;
                while i < b.len() && es_ident(b[i]) {
                    i += 1;
                }
                let token = &cuerpo[ini..i];
                // Llamada: token ( con solo espacios entre medias;
                // excluye definición y macros token!(
                let mut j = i;
                while j < b.len() && (b[j] == b' ' || b[j] == b'\n' || b[j] == b'\t') {
                    j += 1;
                }
                if j < b.len() && b[j] == b'(' && nombres.contains(token) && token != f.nombre {
                    let antes = &cuerpo[..ini];
                    let en_bucle = ["for ", "while ", "loop {"]
                        .iter()
                        .any(|k| antes.contains(k));
                    // Puerta muerta: `if CONST_FALSA` antes de la
                    // llamada en el mismo cuerpo (heurística: la
                    // llamada está tras el if sin else intermedio
                    // que la rescate; conservador al marcar).
                    let mut puerta = None;
                    for c in falsas {
                        let patron = format!("if {c}");
                        if let Some(p) = antes.rfind(&patron) {
                            if !antes[p..].contains("else") {
                                puerta = Some(format!("tras if {c} (const false)"));
                            }
                        }
                    }
                    let argumentos = match cierre_paren(cuerpo, j) {
                        Some(fin) => dividir_nivel_superior(&cuerpo[j + 1..fin], false),
                        None => Vec::new(),
                    };
                    let guarda_param = f
                        .parametros
                        .iter()
                        .find(|param| {
                            let patron = format!("if {param}");
                            antes
                                .rfind(&patron)
                                .map_or(false, |p| !antes[p..].contains("else"))
                        })
                        .cloned();
                    aristas.push(Arista {
                        desde: idx,
                        hacia_nombre: token.to_string(),
                        en_bucle,
                        puerta_muerta: puerta,
                        argumentos,
                        guarda_param,
                    });
                }
            } else {
                i += 1;
            }
        }
    }
    aristas
}

/// Analiza alcanzabilidad de `objetivo` en las fuentes del repo.
/// `fuentes`: (ruta, contenido). `cargo_toml`: para features default.
pub fn analizar_alcanzabilidad(
    fuentes: &[(String, String)],
    cargo_toml: Option<&str>,
    objetivo: &str,
) -> Alcanzabilidad {
    let feats = features_default(cargo_toml);
    let mut fns: Vec<FnDef> = Vec::new();
    let mut falsas = BTreeSet::new();
    for (ruta, src) in fuentes {
        let san = sanitizar(src);
        falsas.extend(constantes_falsas(&san));
        fns.extend(extraer_fns(ruta, &san, &feats));
    }
    let defs: Vec<usize> = fns
        .iter()
        .enumerate()
        .filter(|(_, f)| f.nombre == objetivo)
        .map(|(i, _)| i)
        .collect();
    if defs.is_empty() {
        return Alcanzabilidad::Desconocida {
            motivo: format!("{objetivo} no definida en las fuentes"),
        };
    }
    if defs.len() > 1 {
        return Alcanzabilidad::Desconocida {
            motivo: format!(
                "{objetivo} ambigua: {} definiciones ({})",
                defs.len(),
                defs.iter()
                    .map(|i| fns[*i].archivo.clone())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        };
    }
    let objetivo_idx = defs[0];
    let mut aristas = extraer_aristas(&fns, &falsas);
    // Puerta opt-in interprocedural (ballistics #110 real): llamada
    // guardada por `if <param_bool>` dentro de G, y TODOS los
    // llamantes internos no-test de G pasan literal `false` en esa
    // posición. La ruta interna de producción nunca la activa;
    // solo un llamante externo de la API pub podría (opt-in).
    let mut raices_optin: Vec<usize> = Vec::new();
    {
        let mut por_nombre_tmp: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (i, f) in fns.iter().enumerate() {
            por_nombre_tmp.entry(f.nombre.as_str()).or_default().push(i);
        }
        let mut marcar: Vec<(usize, String)> = Vec::new();
        for (ai, a) in aristas.iter().enumerate() {
            let Some(param) = &a.guarda_param else {
                continue;
            };
            let g = &fns[a.desde];
            let Some(pos) = g.parametros.iter().position(|p| p == param) else {
                continue;
            };
            // Posición en args: params excluye self; si G es método,
            // args no incluye self tampoco. Alineado.
            let llamantes: Vec<&Arista> = aristas
                .iter()
                .filter(|o| o.hacia_nombre == g.nombre && !fns[o.desde].es_test)
                .collect();
            if !llamantes.is_empty()
                && llamantes
                    .iter()
                    .all(|o| o.argumentos.get(pos).map_or(false, |v| v == "false"))
            {
                if g.publica && !raices_optin.contains(&a.desde) {
                    raices_optin.push(a.desde);
                }
                marcar.push((
                    ai,
                    format!(
                        "opt-in: llamantes internos pasan false a {param} de {}",
                        g.nombre
                    ),
                ));
            }
        }
        for (ai, motivo) in marcar {
            if aristas[ai].puerta_muerta.is_none() {
                aristas[ai].puerta_muerta = Some(motivo);
            }
        }
        // Pub cuyos llamantes internos no-test llegan solo por
        // aristas muertas/opt-in: no siembra producción (un externo
        // podría llamarla: superficie). Ej. apply_reynolds_correction.
        for (i, f) in fns.iter().enumerate() {
            if !f.publica {
                continue;
            }
            let entrantes: Vec<&Arista> = aristas
                .iter()
                .filter(|a| a.hacia_nombre == f.nombre && !fns[a.desde].es_test)
                .collect();
            if !entrantes.is_empty()
                && entrantes.iter().all(|a| a.puerta_muerta.is_some())
                && !raices_optin.contains(&i)
            {
                raices_optin.push(i);
            }
        }
    }
    // Índices por nombre (solo nombres únicos resuelven arista).
    let mut por_nombre: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, f) in fns.iter().enumerate() {
        por_nombre.entry(f.nombre.as_str()).or_default().push(i);
    }
    // BFS de producción: raíces = main + pub no test sin cfg muerta.
    // No se atraviesan aristas con puerta muerta ni fns cfg-muertas
    // ni fns de test. La raíz pub cuenta como alcanzable ella misma,
    // pero para el objetivo exigimos llamante interno vivo salvo
    // que el objetivo sea main.
    let mut alcanzable = vec![false; fns.len()];
    let mut cola: VecDeque<usize> = VecDeque::new();
    for (i, f) in fns.iter().enumerate() {
        if !f.es_test
            && f.cfg_muerta.is_none()
            && (f.publica || f.nombre == "main")
            && !raices_optin.contains(&i)
        {
            alcanzable[i] = true;
            cola.push_back(i);
        }
    }
    let mut adyacencia: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for a in &aristas {
        if a.puerta_muerta.is_some() {
            continue;
        }
        if let Some(destinos) = por_nombre.get(a.hacia_nombre.as_str()) {
            if destinos.len() == 1 {
                adyacencia.entry(a.desde).or_default().push(destinos[0]);
            }
        }
    }
    while let Some(u) = cola.pop_front() {
        if let Some(vs) = adyacencia.get(&u) {
            for &v in vs {
                if !alcanzable[v] && !fns[v].es_test && fns[v].cfg_muerta.is_none() {
                    alcanzable[v] = true;
                    cola.push_back(v);
                }
            }
        }
    }
    // Llamantes del objetivo clasificados.
    let mut vivos: Vec<String> = Vec::new();
    let mut en_bucle = false;
    let mut solo_test = false;
    let mut evidencia: Vec<String> = Vec::new();
    for a in &aristas {
        if a.hacia_nombre != objetivo {
            continue;
        }
        let llamante = &fns[a.desde];
        if llamante.es_test {
            solo_test = true;
            evidencia.push(format!("llamante solo test: {}", llamante.nombre));
        } else if let Some(p) = &a.puerta_muerta {
            evidencia.push(format!("llamante {} {p}", llamante.nombre));
        } else if llamante.cfg_muerta.is_some() {
            evidencia.push(format!(
                "llamante {} con {}",
                llamante.nombre,
                llamante.cfg_muerta.as_deref().unwrap_or("")
            ));
        } else if alcanzable[a.desde] {
            vivos.push(llamante.nombre.clone());
            en_bucle |= a.en_bucle;
        } else {
            evidencia.push(format!(
                "llamante {} inalcanzable desde producción",
                llamante.nombre
            ));
        }
    }
    if !vivos.is_empty() {
        vivos.sort();
        vivos.dedup();
        return Alcanzabilidad::Viva {
            llamantes: vivos,
            en_bucle,
        };
    }
    if let Some(cfg) = &fns[objetivo_idx].cfg_muerta {
        evidencia.push(format!("objetivo con {cfg}"));
        return Alcanzabilidad::Vestigial { evidencia };
    }
    // Pub sin ruta interna viva (aunque solo la llamen tests) es
    // superficie pública: uso externo posible, sin evidencia
    // integral; no vestigial (eso es privado/muerto, PR #110).
    if fns[objetivo_idx].publica {
        return Alcanzabilidad::SoloSuperficiePublica;
    }
    if !raices_optin.is_empty() {
        // ¿Alcanzable solo entrando por una API pub opt-in cuyos
        // llamantes internos pasan false? Superficie, no producción.
        let mut visto = vec![false; fns.len()];
        let mut cola2: VecDeque<usize> = raices_optin.iter().copied().collect();
        for &r in &raices_optin {
            visto[r] = true;
        }
        while let Some(u) = cola2.pop_front() {
            for a in aristas.iter().filter(|a| a.desde == u) {
                if let Some(ds) = por_nombre.get(a.hacia_nombre.as_str()) {
                    if ds.len() == 1 && !visto[ds[0]] {
                        visto[ds[0]] = true;
                        cola2.push_back(ds[0]);
                    }
                }
            }
        }
        if visto[objetivo_idx] {
            return Alcanzabilidad::SoloSuperficiePublica;
        }
    }
    if solo_test
        && evidencia
            .iter()
            .all(|e| e.starts_with("llamante solo test"))
    {
        return Alcanzabilidad::SoloTests;
    }
    if !evidencia.is_empty() {
        return Alcanzabilidad::Vestigial { evidencia };
    }
    Alcanzabilidad::Vestigial {
        evidencia: vec!["privada sin llamantes".into()],
    }
}

// ---------- Impacto integral ----------

#[derive(Clone, Debug)]
pub struct Impacto {
    pub micro_speedup: f64,
    /// Fracción del tiempo integral medida que ocupa la ruta
    /// optimizada. None = no medida: no hay afirmación material.
    pub fraccion_integral: Option<f64>,
    pub integral: Option<f64>,
}

pub fn impacto_amdahl(micro_speedup: f64, fraccion_integral: Option<f64>) -> Impacto {
    let integral = fraccion_integral.map(|f| {
        let f = f.clamp(0.0, 1.0);
        1.0 / ((1.0 - f) + f / micro_speedup.max(1e-9))
    });
    Impacto {
        micro_speedup,
        fraccion_integral,
        integral,
    }
}

// ---------- Verificación numérica adversarial ----------

#[derive(Clone, Debug, Default)]
pub struct InformeNumerico {
    pub n: usize,
    pub bit_identicos: usize,
    pub max_ulp: u64,
    pub max_rel: f64,
    /// Primer (x, orig, mej) con bits distintos.
    pub contraejemplo_bit: Option<(f64, f64, f64)>,
    pub desajustes_nan_inf: usize,
    pub desajustes_signo_cero: usize,
}

fn ulp_distancia(a: f64, b: f64) -> u64 {
    fn ordenado(x: f64) -> i64 {
        let bits = x.to_bits() as i64;
        if bits < 0 {
            i64::MIN - bits
        } else {
            bits
        }
    }
    (ordenado(a) as i128 - ordenado(b) as i128).unsigned_abs() as u64
}

/// Puntos adversariales deterministas en [lo, hi]: fronteras ±ULP,
/// cero/±0/subnormales si el dominio los contiene, potencias de dos
/// ±ULP, fracciones simples, LCG uniforme y log-uniforme, y patrones
/// de bits aleatorios filtrados al dominio.
pub fn puntos_adversariales(lo: f64, hi: f64, n_aleatorios: usize) -> Vec<f64> {
    let mut v: Vec<f64> = Vec::new();
    let mut push = |x: f64| {
        if x >= lo && x <= hi && x.is_finite() {
            v.push(x);
        }
    };
    for base in [lo, hi, 0.0, -0.0, 1.0, -1.0, 0.5, -0.5] {
        push(base);
        for d in [-2i64, -1, 1, 2] {
            push(f64::from_bits((base.to_bits() as i64 + d) as u64));
        }
    }
    if lo <= 0.0 && hi >= 0.0 {
        for x in [
            f64::MIN_POSITIVE,
            -f64::MIN_POSITIVE,
            5e-324,
            -5e-324,
            1e-320,
            -1e-320,
            1e-308,
            -1e-308,
        ] {
            push(x);
        }
    }
    for e in -60..=60 {
        let p = 2f64.powi(e);
        for x in [p, -p] {
            push(x);
            push(f64::from_bits(x.to_bits() + 1));
            push(f64::from_bits(x.to_bits() - 1));
        }
    }
    for k in 1..=16 {
        push(lo + (hi - lo) * k as f64 / 17.0);
    }
    let mut s: u64 = 0x9e3779b97f4a7c15;
    let mut rnd = move || {
        s = s
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        s
    };
    for _ in 0..n_aleatorios {
        let u = ((rnd() >> 33) as f64) / (1u64 << 31) as f64;
        push(lo + (hi - lo) * u);
        if lo > 0.0 {
            push((lo.ln() + (hi.ln() - lo.ln()) * u).exp());
        }
        let bits = rnd();
        push(f64::from_bits(bits));
    }
    v
}

pub fn verificar_numerico<F: Fn(f64) -> f64, G: Fn(f64) -> f64>(
    orig: F,
    mej: G,
    dominio: (f64, f64),
    n_aleatorios: usize,
) -> InformeNumerico {
    let mut inf = InformeNumerico::default();
    let mut puntos = puntos_adversariales(dominio.0, dominio.1, n_aleatorios);
    // Extremos no finitos siempre: la semántica NaN/inf también es
    // parte del contrato si el dominio real los admite; se registran
    // como desajuste solo si difieren entre brazos.
    puntos.extend([f64::INFINITY, f64::NEG_INFINITY, f64::NAN]);
    for x in puntos {
        let (a, b) = (orig(x), mej(x));
        inf.n += 1;
        if a.to_bits() == b.to_bits() {
            inf.bit_identicos += 1;
            continue;
        }
        if inf.contraejemplo_bit.is_none() {
            inf.contraejemplo_bit = Some((x, a, b));
        }
        if a.is_nan() != b.is_nan() || a.is_infinite() != b.is_infinite() {
            inf.desajustes_nan_inf += 1;
            continue;
        }
        if a == 0.0 && b == 0.0 {
            inf.desajustes_signo_cero += 1;
            continue;
        }
        if a.is_finite() && b.is_finite() {
            inf.max_ulp = inf.max_ulp.max(ulp_distancia(a, b));
            inf.max_rel = inf.max_rel.max((a - b).abs() / (1.0 + a.abs()));
        }
    }
    inf
}

// ---------- Veredicto HGV combinado ----------

#[derive(Clone, Debug)]
pub struct CandidataHgv {
    pub micro_speedup: f64,
    pub fraccion_integral_medida: Option<f64>,
    pub afirmacion_bit_exacta: bool,
    pub tol_rel: f64,
}

#[derive(Clone, Debug)]
pub struct VeredictoHgv {
    pub material: bool,
    pub afirmacion_bit_exacta_valida: bool,
    pub integral: Option<f64>,
    pub motivos: Vec<String>,
}

pub const UMBRAL_MATERIAL: f64 = 1.5;

pub fn evaluar_hgv(
    alcance: &Alcanzabilidad,
    cand: &CandidataHgv,
    numerico: &InformeNumerico,
) -> VeredictoHgv {
    let mut motivos: Vec<String> = Vec::new();
    let mut material = true;
    // Puerta 1: alcanzabilidad.
    let fraccion_efectiva = match alcance {
        Alcanzabilidad::Viva {
            llamantes,
            en_bucle,
        } => {
            motivos.push(format!(
                "ruta viva: llamantes={} en_bucle={en_bucle}",
                llamantes.join(",")
            ));
            cand.fraccion_integral_medida
        }
        Alcanzabilidad::SoloSuperficiePublica => {
            material = false;
            motivos.push(
                "solo superficie pública, sin llamante interno: \
                 sin evidencia de ruta viva, no material"
                    .into(),
            );
            None
        }
        Alcanzabilidad::SoloTests => {
            material = false;
            motivos.push("solo llamantes en tests: no material".into());
            Some(0.0)
        }
        Alcanzabilidad::Vestigial { evidencia } => {
            material = false;
            motivos.push(format!(
                "vestigial ({}): fracción efectiva 0, integral 1,0× \
                 aunque micro={:.2}×",
                evidencia.join("; "),
                cand.micro_speedup
            ));
            Some(0.0)
        }
        Alcanzabilidad::Desconocida { motivo } => {
            material = false;
            motivos.push(format!("alcanzabilidad desconocida: {motivo}"));
            None
        }
    };
    // Puerta 2: impacto integral.
    let impacto = impacto_amdahl(cand.micro_speedup, fraccion_efectiva);
    match impacto.integral {
        Some(i) if i >= UMBRAL_MATERIAL => {
            motivos.push(format!(
                "integral {i:.3}× >= {UMBRAL_MATERIAL}× (micro {:.2}×, fracción {:.3})",
                cand.micro_speedup,
                fraccion_efectiva.unwrap_or(0.0)
            ));
        }
        Some(i) => {
            material = false;
            motivos.push(format!(
                "integral {i:.3}× < {UMBRAL_MATERIAL}×: micro {:.2}× no basta",
                cand.micro_speedup
            ));
        }
        None => {
            material = false;
            motivos.push("fracción integral no medida: no se afirma materialidad".into());
        }
    }
    // Puerta 3: numérica adversarial.
    let bit_valida = numerico.contraejemplo_bit.is_none();
    if cand.afirmacion_bit_exacta && !bit_valida {
        let (x, a, b) = numerico.contraejemplo_bit.unwrap();
        motivos.push(format!(
            "afirmación bit-exacta RECHAZADA: contraejemplo x={x:e} \
             orig={a:e} mej={b:e} (doble redondeo); max_ulp={} \
             bit_idénticos {}/{}",
            numerico.max_ulp, numerico.bit_identicos, numerico.n
        ));
        // La afirmación falsa no mata la candidata si la tolerancia
        // se cumple, pero queda degradada y registrada.
    }
    if numerico.desajustes_nan_inf > 0 {
        material = false;
        motivos.push(format!(
            "desajustes NaN/inf entre brazos: {}",
            numerico.desajustes_nan_inf
        ));
    }
    if numerico.max_rel > cand.tol_rel {
        material = false;
        motivos.push(format!(
            "max_rel adversarial {:.3e} > tol {:.3e}",
            numerico.max_rel, cand.tol_rel
        ));
    }
    VeredictoHgv {
        material,
        afirmacion_bit_exacta_valida: bit_valida,
        integral: impacto.integral,
        motivos,
    }
}

// ---------- HGV multivariante (frentes8) ----------
//
// Extensión a expresiones de k variables sobre una caja de dominio
// producto. Tres puertas, mismas que el univariante, con lo que el
// caso multivariante añade de verdad:
// 1. Alcanzabilidad con sitios de llamada: aridad de argumentos
//    contra parámetros formales (sin self) y literales numéricos
//    por sitio. Una ruta "viva" cuyos sitios vivos no casan en
//    aridad con la definición no es evidencia de esta función
//    (homónimo/macro/método de otro tipo): se degrada a
//    Desconocida, nunca se promociona.
// 2. Impacto con cobertura de dominio: una candidata válida solo
//    en una sub-caja (guarda + fallback) solo acelera la fracción
//    de llamadas calientes que caen dentro; fuera paga el coste
//    de fallback. Sin cobertura medida no hay materialidad,
//    aunque micro y fracción integral sean altos. Es la versión
//    multivariante de la lección PR #110: dominio certificado
//    [0,1] con llamante real no acotado no es impacto integral.
// 3. Adversarial en caja k-dimensional: esquinas, ejes con fondos
//    extremo/centro, pares, diagonales y antidiagonales, coords
//    iguales/opuestas, disparidad de escala (una coord enorme,
//    resto subnormal), cancelación a+b≈c, Halton y LCG
//    uniforme/log-uniforme/por bits, más no-finitos por coord.
//    Determinista, deduplicado por bits y acotado en memoria.

/// Sitio de llamada al objetivo clasificado (frentes8).
#[derive(Clone, Debug)]
pub struct SitioLlamada {
    pub llamante: String,
    pub aridad_argumentos: usize,
    /// Literal numérico por argumento si es literal simple.
    pub argumentos_literales: Vec<Option<f64>>,
    pub en_bucle: bool,
    /// vivo | test | puerta_muerta | cfg_muerta | inalcanzable
    pub clasificacion: &'static str,
}

#[derive(Clone, Debug)]
pub struct AlcanzabilidadMulti {
    pub alcance: Alcanzabilidad,
    /// Parámetros formales sin self; None si ambigua/ausente.
    pub aridad_definida: Option<usize>,
    pub tiene_self: bool,
    pub sitios: Vec<SitioLlamada>,
    pub sitios_vivos_aridad_ok: usize,
    pub sitios_vivos_aridad_mismatch: usize,
}

fn literal_numerico(arg: &str) -> Option<f64> {
    let mut s = arg
        .trim()
        .trim_start_matches('(')
        .trim_end_matches(')')
        .trim();
    for suf in ["f64", "f32"] {
        if let Some(r) = s.strip_suffix(suf) {
            s = r.trim();
        }
    }
    let limpio: String = s.chars().filter(|c| *c != '_').collect();
    limpio.parse::<f64>().ok().filter(|v| v.is_finite())
}

pub fn analizar_alcanzabilidad_multi(
    fuentes: &[(String, String)],
    cargo_toml: Option<&str>,
    objetivo: &str,
) -> AlcanzabilidadMulti {
    let base = analizar_alcanzabilidad(fuentes, cargo_toml, objetivo);
    // Re-parseo para sitios/aridad (el análisis base ya clasificó;
    // aquí solo se anota y, en su caso, se degrada Viva sin sitio
    // vivo de aridad compatible).
    let feats = features_default(cargo_toml);
    let mut fns: Vec<FnDef> = Vec::new();
    let mut falsas = BTreeSet::new();
    for (ruta, src) in fuentes {
        let san = sanitizar(src);
        falsas.extend(constantes_falsas(&san));
        fns.extend(extraer_fns(ruta, &san, &feats));
    }
    let defs: Vec<usize> = fns
        .iter()
        .enumerate()
        .filter(|(_, f)| f.nombre == objetivo)
        .map(|(i, _)| i)
        .collect();
    if defs.len() != 1 {
        return AlcanzabilidadMulti {
            alcance: base,
            aridad_definida: None,
            tiene_self: false,
            sitios: Vec::new(),
            sitios_vivos_aridad_ok: 0,
            sitios_vivos_aridad_mismatch: 0,
        };
    }
    let def = &fns[defs[0]];
    let aridad_definida = Some(def.parametros.len());
    let tiene_self = def.tiene_self;
    let aristas = extraer_aristas(&fns, &falsas);
    // BFS de producción idéntico al de analizar_alcanzabilidad.
    let mut por_nombre: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, f) in fns.iter().enumerate() {
        por_nombre.entry(f.nombre.as_str()).or_default().push(i);
    }
    let mut alcanzable = vec![false; fns.len()];
    let mut cola: VecDeque<usize> = VecDeque::new();
    for (i, f) in fns.iter().enumerate() {
        if !f.es_test && f.cfg_muerta.is_none() && (f.publica || f.nombre == "main") {
            alcanzable[i] = true;
            cola.push_back(i);
        }
    }
    let mut adyacencia: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for a in &aristas {
        if a.puerta_muerta.is_some() {
            continue;
        }
        if let Some(destinos) = por_nombre.get(a.hacia_nombre.as_str()) {
            if destinos.len() == 1 {
                adyacencia.entry(a.desde).or_default().push(destinos[0]);
            }
        }
    }
    while let Some(u) = cola.pop_front() {
        if let Some(vs) = adyacencia.get(&u) {
            for &v in vs {
                if !alcanzable[v] && !fns[v].es_test && fns[v].cfg_muerta.is_none() {
                    alcanzable[v] = true;
                    cola.push_back(v);
                }
            }
        }
    }
    let mut sitios = Vec::new();
    let (mut ok, mut mismatch) = (0usize, 0usize);
    for a in &aristas {
        if a.hacia_nombre != objetivo {
            continue;
        }
        let llamante = &fns[a.desde];
        let clasificacion = if llamante.es_test {
            "test"
        } else if a.puerta_muerta.is_some() {
            "puerta_muerta"
        } else if llamante.cfg_muerta.is_some() {
            "cfg_muerta"
        } else if alcanzable[a.desde] {
            "vivo"
        } else {
            "inalcanzable"
        };
        if clasificacion == "vivo" {
            if a.argumentos.len() == def.parametros.len() {
                ok += 1;
            } else {
                mismatch += 1;
            }
        }
        sitios.push(SitioLlamada {
            llamante: llamante.nombre.clone(),
            aridad_argumentos: a.argumentos.len(),
            argumentos_literales: a.argumentos.iter().map(|x| literal_numerico(x)).collect(),
            en_bucle: a.en_bucle,
            clasificacion,
        });
    }
    let alcance = match &base {
        Alcanzabilidad::Viva { .. } if ok == 0 && mismatch > 0 => Alcanzabilidad::Desconocida {
            motivo: format!(
                "{objetivo}: {mismatch} sitio(s) vivo(s) con aridad \
                     incompatible con la definición ({} parámetros); \
                     homónimo/macro no demostrado",
                def.parametros.len()
            ),
        },
        _ => base,
    };
    AlcanzabilidadMulti {
        alcance,
        aridad_definida,
        tiene_self,
        sitios,
        sitios_vivos_aridad_ok: ok,
        sitios_vivos_aridad_mismatch: mismatch,
    }
}

// ---------- Impacto con cobertura de dominio ----------

#[derive(Clone, Debug)]
pub struct ImpactoMulti {
    pub micro_speedup: f64,
    pub fraccion_integral: Option<f64>,
    /// Fracción medida de llamadas calientes dentro de la caja
    /// donde la candidata es válida. None = no medida.
    pub cobertura_dominio: Option<f64>,
    /// Coste relativo fuera de dominio (1.0 = original; >1 si la
    /// guarda/fallback añade sobrecoste).
    pub coste_fallback: f64,
    pub integral: Option<f64>,
}

pub fn impacto_amdahl_dominio(
    micro_speedup: f64,
    fraccion_integral: Option<f64>,
    cobertura_dominio: Option<f64>,
    coste_fallback: f64,
) -> ImpactoMulti {
    let valido = micro_speedup.is_finite()
        && micro_speedup > 0.0
        && coste_fallback.is_finite()
        && coste_fallback > 0.0
        && fraccion_integral.map_or(true, |f| (0.0..=1.0).contains(&f))
        && cobertura_dominio.map_or(true, |c| (0.0..=1.0).contains(&c));
    let integral = if valido {
        match (fraccion_integral, cobertura_dominio) {
            (Some(f), Some(c)) => {
                Some(1.0 / ((1.0 - f) + f * (c / micro_speedup + (1.0 - c) * coste_fallback)))
            }
            _ => None,
        }
    } else {
        None
    };
    ImpactoMulti {
        micro_speedup,
        fraccion_integral,
        cobertura_dominio,
        coste_fallback,
        integral,
    }
}

// ---------- Adversarial multivariante ----------

#[derive(Clone, Debug, Default)]
pub struct InformeNumericoMulti {
    pub aridad: usize,
    pub n: usize,
    pub bit_identicos: usize,
    pub max_ulp: u64,
    pub max_rel: f64,
    pub contraejemplo_bit: Option<(Vec<f64>, f64, f64)>,
    pub peor_rel: Option<(Vec<f64>, f64, f64)>,
    pub desajustes_nan_inf: usize,
    pub desajustes_signo_cero: usize,
}

fn valores_eje(lo: f64, hi: f64) -> Vec<f64> {
    let mut v: Vec<f64> = Vec::new();
    let mut push = |x: f64| {
        if x >= lo && x <= hi && x.is_finite() {
            v.push(x);
        }
    };
    for base in [lo, hi, 0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 2.0, -2.0] {
        push(base);
        for d in [-2i64, -1, 1, 2] {
            push(f64::from_bits((base.to_bits() as i64 + d) as u64));
        }
    }
    if lo <= 0.0 && hi >= 0.0 {
        for x in [
            f64::MIN_POSITIVE,
            -f64::MIN_POSITIVE,
            5e-324,
            -5e-324,
            1e-320,
            -1e-320,
            1e-308,
            -1e-308,
            1e308,
            -1e308,
        ] {
            push(x);
        }
    }
    for e in -60..=60 {
        let p = 2f64.powi(e);
        for x in [p, -p] {
            push(x);
            push(f64::from_bits(x.to_bits() + 1));
            push(f64::from_bits(x.to_bits() - 1));
        }
    }
    for k in 1..=8 {
        push(lo + (hi - lo) * k as f64 / 9.0);
    }
    v.sort_by(|a, b| a.to_bits().cmp(&b.to_bits()));
    v.dedup_by(|a, b| a.to_bits() == b.to_bits());
    v
}

fn halton(mut indice: usize, base: usize) -> f64 {
    let mut f = 1.0;
    let mut r = 0.0;
    while indice > 0 {
        f /= base as f64;
        r += f * (indice % base) as f64;
        indice /= base;
    }
    r
}

/// Puntos adversariales deterministas en la caja producto.
/// Aridad 0 => un punto vacío. Dominio inválido (lo>hi o no
/// finito) => vacío: el veredicto rechazará por n=0, nunca se
/// afirma nada sobre una caja mal declarada. Total acotado
/// (<= 120.000 puntos) y deduplicado por bits (-0 != 0).
pub fn puntos_adversariales_multi(dominios: &[(f64, f64)], n_aleatorios: usize) -> Vec<Vec<f64>> {
    let k = dominios.len();
    if k == 0 {
        return vec![Vec::new()];
    }
    if k > 16
        || dominios
            .iter()
            .any(|(lo, hi)| !lo.is_finite() || !hi.is_finite() || lo > hi)
    {
        return Vec::new();
    }
    let centro: Vec<f64> = dominios
        .iter()
        .map(|(lo, hi)| lo + (hi - lo) / 2.0)
        .collect();
    let mut vistos: BTreeSet<Vec<u64>> = BTreeSet::new();
    let mut puntos: Vec<Vec<f64>> = Vec::new();
    let mut push = |p: Vec<f64>, puntos: &mut Vec<Vec<f64>>| {
        if puntos.len() >= 120_000 {
            return;
        }
        if p.iter()
            .zip(dominios)
            .all(|(x, (lo, hi))| x.is_finite() && x >= lo && x <= hi)
        {
            let clave: Vec<u64> = p.iter().map(|x| x.to_bits()).collect();
            if vistos.insert(clave) {
                puntos.push(p);
            }
        }
    };
    push(centro.clone(), &mut puntos);
    // Esquinas: todas si 2^k <= 256; si no, subconjunto estructurado.
    if k <= 8 {
        for mascara in 0..(1usize << k) {
            let p: Vec<f64> = (0..k)
                .map(|i| {
                    if mascara >> i & 1 == 1 {
                        dominios[i].1
                    } else {
                        dominios[i].0
                    }
                })
                .collect();
            push(p, &mut puntos);
        }
    } else {
        for base_hi in [false, true] {
            let base: Vec<f64> = dominios
                .iter()
                .map(|(lo, hi)| if base_hi { *hi } else { *lo })
                .collect();
            push(base.clone(), &mut puntos);
            for i in 0..k {
                let mut p = base.clone();
                p[i] = if base_hi {
                    dominios[i].0
                } else {
                    dominios[i].1
                };
                push(p, &mut puntos);
            }
            let alt: Vec<f64> = (0..k)
                .map(|i| {
                    if (i % 2 == 0) == base_hi {
                        dominios[i].1
                    } else {
                        dominios[i].0
                    }
                })
                .collect();
            push(alt, &mut puntos);
        }
    }
    // Ejes: una coord adversarial, resto en centro/lo/hi.
    let ejes: Vec<Vec<f64>> = dominios
        .iter()
        .map(|(lo, hi)| valores_eje(*lo, *hi))
        .collect();
    for i in 0..k {
        for fondo in 0..3 {
            let base: Vec<f64> = (0..k)
                .map(|j| match fondo {
                    0 => centro[j],
                    1 => dominios[j].0,
                    _ => dominios[j].1,
                })
                .collect();
            for &x in &ejes[i] {
                let mut p = base.clone();
                p[i] = x;
                push(p, &mut puntos);
            }
        }
    }
    // Pares con valores reducidos, resto en centro.
    let reducidos = |lo: f64, hi: f64| -> Vec<f64> {
        let mut r = vec![lo, hi, lo + (hi - lo) / 2.0];
        for x in [0.0, -0.0, 1.0, -1.0, 0.5, -0.5] {
            if x >= lo && x <= hi {
                r.push(x);
            }
        }
        r
    };
    let pares: Vec<(usize, usize)> = if k <= 8 {
        (0..k)
            .flat_map(|i| ((i + 1)..k).map(move |j| (i, j)))
            .collect()
    } else {
        let mut ps: Vec<(usize, usize)> = (0..k - 1).map(|i| (i, i + 1)).collect();
        ps.extend((1..k).map(|j| (0, j)));
        ps
    };
    for (i, j) in pares {
        for &x in &reducidos(dominios[i].0, dominios[i].1) {
            for &y in &reducidos(dominios[j].0, dominios[j].1) {
                let mut p = centro.clone();
                p[i] = x;
                p[j] = y;
                push(p, &mut puntos);
            }
        }
    }
    // Diagonales, antidiagonales, iguales y opuestos.
    for t_i in 0..=32 {
        let t = t_i as f64 / 32.0;
        push(
            dominios.iter().map(|(lo, hi)| lo + (hi - lo) * t).collect(),
            &mut puntos,
        );
        push(
            dominios
                .iter()
                .enumerate()
                .map(|(i, (lo, hi))| {
                    let u = if i % 2 == 0 { t } else { 1.0 - t };
                    lo + (hi - lo) * u
                })
                .collect(),
            &mut puntos,
        );
    }
    let mut candidatos_iguales: Vec<f64> = Vec::new();
    for (lo, hi) in dominios {
        candidatos_iguales.extend(valores_eje(*lo, *hi));
    }
    candidatos_iguales.sort_by(|a, b| a.to_bits().cmp(&b.to_bits()));
    candidatos_iguales.dedup_by(|a, b| a.to_bits() == b.to_bits());
    for &x in &candidatos_iguales {
        push(vec![x; k], &mut puntos);
        push(
            (0..k).map(|i| if i % 2 == 0 { x } else { -x }).collect(),
            &mut puntos,
        );
    }
    // Disparidad de escala: una coord en extremo, resto casi cero.
    for i in 0..k {
        for extremo in [dominios[i].0, dominios[i].1] {
            for relleno in [0.0, -0.0, 5e-324, -5e-324, f64::MIN_POSITIVE] {
                let mut p = vec![relleno; k];
                p[i] = extremo;
                push(p, &mut puntos);
            }
        }
    }
    // Cancelación: a + b ≈ c y a - b ≈ 0 con resto en centro,
    // para ternas adyacentes (la estructura que rompe reasociar).
    if k >= 3 {
        for i in 0..k - 2 {
            for &x in &ejes[i] {
                let mut p = centro.clone();
                p[i] = x;
                p[i + 1] = x;
                p[i + 2] = 2.0 * x;
                push(p, &mut puntos);
                let mut q = centro.clone();
                q[i] = x;
                q[i + 1] = -x;
                q[i + 2] = 5e-324;
                push(q, &mut puntos);
            }
        }
    }
    // Halton (baja discrepancia) + LCG uniforme/log/por bits.
    let n_rand = n_aleatorios.min(100_000);
    let primos = [
        2usize, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    ];
    for idx in 1..=(n_rand / 2) {
        let p: Vec<f64> = (0..k)
            .map(|i| {
                let (lo, hi) = dominios[i];
                let u = halton(idx, primos[i]);
                if lo > 0.0 && idx % 2 == 0 {
                    (lo.ln() + (hi.ln() - lo.ln()) * u).exp()
                } else {
                    lo + (hi - lo) * u
                }
            })
            .collect();
        push(p, &mut puntos);
    }
    let mut s: u64 = 0x9e3779b97f4a7c15 ^ (k as u64).wrapping_mul(0x2545f4914f6cdd1d);
    let mut rnd = move || {
        s = s
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        s
    };
    for t in 0..(n_rand - n_rand / 2) {
        let p: Vec<f64> = (0..k)
            .map(|i| {
                let (lo, hi) = dominios[i];
                match t % 3 {
                    0 => {
                        let u = ((rnd() >> 33) as f64) / (1u64 << 31) as f64;
                        lo + (hi - lo) * u
                    }
                    1 if lo > 0.0 => {
                        let u = ((rnd() >> 33) as f64) / (1u64 << 31) as f64;
                        (lo.ln() + (hi.ln() - lo.ln()) * u).exp()
                    }
                    _ => {
                        // Bits aleatorios reescalados a la caja por
                        // fracción de mantisa: conserva exponentes
                        // extremos sin salir del dominio.
                        let u = ((rnd() >> 11) as f64) / (1u64 << 53) as f64;
                        lo + (hi - lo) * u
                    }
                }
            })
            .collect();
        push(p, &mut puntos);
    }
    puntos
}

pub fn verificar_numerico_multi<F: Fn(&[f64]) -> f64, G: Fn(&[f64]) -> f64>(
    orig: F,
    mej: G,
    dominios: &[(f64, f64)],
    n_aleatorios: usize,
) -> InformeNumericoMulti {
    let k = dominios.len();
    let mut inf = InformeNumericoMulti {
        aridad: k,
        ..Default::default()
    };
    let mut puntos = puntos_adversariales_multi(dominios, n_aleatorios);
    if k > 0 && !puntos.is_empty() {
        // No-finitos: por coordenada con resto en centro, y todos.
        let centro: Vec<f64> = dominios
            .iter()
            .map(|(lo, hi)| lo + (hi - lo) / 2.0)
            .collect();
        for i in 0..k {
            for x in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
                let mut p = centro.clone();
                p[i] = x;
                puntos.push(p);
            }
        }
        puntos.push(vec![f64::INFINITY; k]);
        puntos.push(vec![f64::NEG_INFINITY; k]);
        puntos.push(vec![f64::NAN; k]);
        puntos.push(
            (0..k)
                .map(|i| {
                    if i % 2 == 0 {
                        f64::INFINITY
                    } else {
                        f64::NEG_INFINITY
                    }
                })
                .collect(),
        );
    }
    for p in puntos {
        let (a, b) = (orig(&p), mej(&p));
        inf.n += 1;
        if a.to_bits() == b.to_bits() {
            inf.bit_identicos += 1;
            continue;
        }
        if inf.contraejemplo_bit.is_none() {
            inf.contraejemplo_bit = Some((p.clone(), a, b));
        }
        if a.is_nan() != b.is_nan() || a.is_infinite() != b.is_infinite() {
            inf.desajustes_nan_inf += 1;
            continue;
        }
        if a == 0.0 && b == 0.0 {
            inf.desajustes_signo_cero += 1;
            continue;
        }
        if a.is_finite() && b.is_finite() {
            inf.max_ulp = inf.max_ulp.max(ulp_distancia(a, b));
            let rel = (a - b).abs() / (1.0 + a.abs());
            if rel > inf.max_rel {
                inf.max_rel = rel;
                inf.peor_rel = Some((p, a, b));
            }
        }
    }
    inf
}

// ---------- Veredicto HGV multivariante ----------

#[derive(Clone, Debug)]
pub struct CandidataHgvMulti {
    pub aridad: usize,
    pub micro_speedup: f64,
    pub fraccion_integral_medida: Option<f64>,
    /// Cobertura medida de la caja válida sobre llamadas calientes.
    /// Some(1.0) solo si la candidata es válida en todo el dominio
    /// real de llamada, demostrado, no supuesto.
    pub cobertura_dominio_medida: Option<f64>,
    pub coste_fallback: f64,
    pub afirmacion_bit_exacta: bool,
    pub tol_rel: f64,
}

pub fn evaluar_hgv_multi(
    alcance: &AlcanzabilidadMulti,
    cand: &CandidataHgvMulti,
    numerico: &InformeNumericoMulti,
) -> VeredictoHgv {
    let mut motivos: Vec<String> = Vec::new();
    let mut material = true;
    if numerico.n == 0 {
        material = false;
        motivos.push(
            "adversarial multivariante sin puntos (dominio inválido o \
             aridad >16): no se afirma nada"
                .into(),
        );
    }
    if numerico.aridad != cand.aridad {
        material = false;
        motivos.push(format!(
            "aridad adversarial {} != aridad candidata {}",
            numerico.aridad, cand.aridad
        ));
    }
    if let Some(def) = alcance.aridad_definida {
        if def != cand.aridad {
            // La expresión extraída puede usar un subconjunto de
            // parámetros; eso no invalida, pero la candidata HGV
            // debe declarar la aridad de la expresión verificada.
            motivos.push(format!(
                "nota: definición con {def} parámetros, expresión \
                 candidata de aridad {} (subconjunto o componente)",
                cand.aridad
            ));
        }
    }
    let fraccion_efectiva = match &alcance.alcance {
        Alcanzabilidad::Viva {
            llamantes,
            en_bucle,
        } => {
            motivos.push(format!(
                "ruta viva multivariante: llamantes={} en_bucle={en_bucle} \
                 sitios_vivos_aridad_ok={} mismatch={}",
                llamantes.join(","),
                alcance.sitios_vivos_aridad_ok,
                alcance.sitios_vivos_aridad_mismatch
            ));
            cand.fraccion_integral_medida
        }
        Alcanzabilidad::SoloSuperficiePublica => {
            material = false;
            motivos.push("solo superficie pública, sin llamante interno: no material".into());
            None
        }
        Alcanzabilidad::SoloTests => {
            material = false;
            motivos.push("solo llamantes en tests: no material".into());
            Some(0.0)
        }
        Alcanzabilidad::Vestigial { evidencia } => {
            material = false;
            motivos.push(format!(
                "vestigial ({}): fracción efectiva 0, integral 1,0× \
                 aunque micro={:.2}×",
                evidencia.join("; "),
                cand.micro_speedup
            ));
            Some(0.0)
        }
        Alcanzabilidad::Desconocida { motivo } => {
            material = false;
            motivos.push(format!("alcanzabilidad desconocida: {motivo}"));
            None
        }
    };
    // Cobertura: vestigial/solo-tests fuerzan integral 1,0× con
    // cobertura irrelevante; en ruta viva sin cobertura medida no
    // hay afirmación (caja certificada != dominio real de llamada).
    let cobertura_efectiva = match &alcance.alcance {
        Alcanzabilidad::Vestigial { .. } | Alcanzabilidad::SoloTests => Some(1.0),
        _ => cand.cobertura_dominio_medida,
    };
    let impacto = impacto_amdahl_dominio(
        cand.micro_speedup,
        fraccion_efectiva,
        cobertura_efectiva,
        cand.coste_fallback,
    );
    match impacto.integral {
        Some(i) if i >= UMBRAL_MATERIAL => {
            motivos.push(format!(
                "integral {i:.3}× >= {UMBRAL_MATERIAL}× (micro {:.2}×, \
                 fracción {:.3}, cobertura {:.3}, fallback {:.2})",
                cand.micro_speedup,
                fraccion_efectiva.unwrap_or(0.0),
                cobertura_efectiva.unwrap_or(0.0),
                cand.coste_fallback
            ));
        }
        Some(i) => {
            material = false;
            motivos.push(format!(
                "integral {i:.3}× < {UMBRAL_MATERIAL}×: micro {:.2}× con \
                 cobertura {:.3} no basta",
                cand.micro_speedup,
                cobertura_efectiva.unwrap_or(0.0)
            ));
        }
        None => {
            material = false;
            motivos.push(
                "fracción integral o cobertura de dominio no medida: \
                 no se afirma materialidad"
                    .into(),
            );
        }
    }
    let bit_valida = numerico.contraejemplo_bit.is_none() && numerico.n > 0;
    if cand.afirmacion_bit_exacta && !bit_valida {
        if let Some((p, a, b)) = &numerico.contraejemplo_bit {
            motivos.push(format!(
                "afirmación bit-exacta RECHAZADA: contraejemplo \
                 punto={p:?} orig={a:e} mej={b:e}; max_ulp={} \
                 bit_idénticos {}/{}",
                numerico.max_ulp, numerico.bit_identicos, numerico.n
            ));
        }
    }
    if numerico.desajustes_nan_inf > 0 {
        material = false;
        motivos.push(format!(
            "desajustes NaN/inf entre brazos: {}",
            numerico.desajustes_nan_inf
        ));
    }
    if numerico.max_rel > cand.tol_rel {
        material = false;
        motivos.push(format!(
            "max_rel adversarial multivariante {:.3e} > tol {:.3e}",
            numerico.max_rel, cand.tol_rel
        ));
    }
    VeredictoHgv {
        material,
        afirmacion_bit_exacta_valida: bit_valida,
        integral: impacto.integral,
        motivos,
    }
}
