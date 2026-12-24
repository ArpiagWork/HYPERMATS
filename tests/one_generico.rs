//! Regresion audit-one (oxiproj): one() generico anidado en la
//! componente k>0 de un retorno compuesto no se sustituye por 0.
use hypermats_motor::breakthrough::extractor_completo::*;

fn indice(src: &str) -> Indice {
    construir_indice(&[("sintetico.rs".to_string(), src.to_string())])
}
fn def<'a>(idx: &'a Indice, nombre: &str) -> &'a FnDef {
    idx.defs.iter().find(|d| d.nombre == nombre).unwrap()
}

#[test]
fn tupla_generica_one_anidado_es_uno() {
    // comp1 = ln(t + sqrt(t*t + S::one())): con el defecto era
    // ln(t + |t|); el DAG debe conservar el +1
    let idx = indice(
        r#"
        pub fn merc<S>(t: S) -> (S, S) {
            (t, (t + (t * t + S::one()).sqrt()).ln())
        }
    "#,
    );
    let comps = extraer_componentes(&idx, def(&idx, "merc")).unwrap();
    assert_eq!(comps.len(), 2);
    let t = 0.5f64;
    let esperado = (t + (t * t + 1.0).sqrt()).ln();
    let falso = (t + t.abs()).ln();
    let v = comps[1].arbol.eval(&[t]);
    assert!((v - esperado).abs() < 1e-12, "v={v} esperado={esperado}");
    assert!((v - falso).abs() > 0.1, "v={v} coincide con el DAG falso");
}

#[test]
fn self_one_directo_proyecta() {
    let idx = indice(
        r#"
        pub struct Par<T> { pub re: T, pub im: T }
        impl<T: Clone> Par<T> {
            pub fn uno() -> Self { Self::one() }
            pub fn cero() -> Self { Self::zero() }
        }
    "#,
    );
    let uno = extraer_componentes(&idx, def(&idx, "uno")).unwrap();
    assert_eq!(uno.len(), 2);
    assert_eq!(uno[0].arbol.eval(&[]), 1.0);
    assert_eq!(uno[1].arbol.eval(&[]), 0.0);
    let cero = extraer_componentes(&idx, def(&idx, "cero")).unwrap();
    assert_eq!(cero.len(), 2);
    assert_eq!(cero[0].arbol.eval(&[]), 0.0);
    assert_eq!(cero[1].arbol.eval(&[]), 0.0);
}

#[test]
fn zero_anidado_en_comp1_es_cero() {
    let idx = indice(
        r#"
        pub struct Par<T> { pub re: T, pub im: T }
        impl<T: Clone> Par<T> {
            pub fn con_cero(self) -> Self {
                Self { re: self.re, im: self.im + Self::zero() }
            }
        }
        pub fn tupla_cero<S>(t: S) -> (S, S) { (t, t + S::zero()) }
    "#,
    );
    let comps = extraer_componentes(&idx, def(&idx, "con_cero")).unwrap();
    assert_eq!(comps.len(), 2);
    // vars en orden de aparicion; evaluar con su nombre
    let xs: Vec<f64> = comps[1]
        .vars
        .iter()
        .map(|v| if v.ends_with("im") { 0.7 } else { 0.3 })
        .collect();
    assert_eq!(
        comps[1].arbol.eval(&xs),
        0.7,
        "vars={:?} arbol={:?}",
        comps[1].vars,
        comps[1].arbol
    );
    let t = extraer_componentes(&idx, def(&idx, "tupla_cero")).unwrap();
    assert_eq!(t[1].arbol.eval(&[0.5]), 0.5);
}

#[test]
fn self_one_anidado_abstiene() {
    // Self compuesto anidado en aritmetica escalar de comp1:
    // abstencion declarada, nunca 0 sustituido
    let idx = indice(
        r#"
        pub struct Par<T> { pub re: T, pub im: T }
        impl<T: Clone> Par<T> {
            pub fn mal(self) -> Self {
                Self { re: self.re, im: self.im + Self::one() }
            }
            pub fn mal_eps(self) -> Self {
                Self { re: self.re, im: self.im + Self::epsilon() }
            }
        }
    "#,
    );
    for n in ["mal", "mal_eps"] {
        let e = match extraer_componentes(&idx, def(&idx, n)) {
            Ok(_) => panic!("{n} debio abstenerse"),
            Err(e) => e,
        };
        assert!(e.contains("one_generico_en_componente"), "{n}: {e}");
    }
}

#[test]
fn cabeza_larga_no_asume_constante() {
    // Scalar::one() (len>3): abstencion, nunca constante asumida
    let idx = indice(
        r#"
        pub fn larga<Scalar>(t: Scalar) -> (Scalar, Scalar) {
            (t, t + Scalar::one())
        }
    "#,
    );
    assert!(extraer_componentes(&idx, def(&idx, "larga")).is_err());
}
