use hypermats_motor::breakthrough::extractor_completo::*;

fn indice(src: &str) -> Indice {
    construir_indice(&[("sintetico.rs".to_string(), src.to_string())])
}
fn def<'a>(idx: &'a Indice, nombre: &str) -> &'a FnDef {
    idx.defs.iter().find(|d| d.nombre == nombre).unwrap()
}

#[test]
fn generica_escalar_trait_y_fn() {
    let idx = indice(
        r#"
        pub trait Escalar: Sized {
            fn sinc(self) -> Self { self.sin() / self }
            fn doble(self) -> Self { self + Self::one() }
        }
        pub fn hip<T: Escalar>(a: T, b: T) -> T {
            (a * a + b * b).sqrt() + T::zero()
        }
        pub fn real_de<T>(z: T) -> T::Real { z.re }
    "#,
    );
    for n in ["sinc", "doble", "hip"] {
        assert_eq!(
            def(&idx, n).clase_candidatura(),
            Some("generica_escalar"),
            "{n}"
        );
        let ex = extraer_completa(&idx, def(&idx, n)).unwrap();
        assert!(ex.coste > 0, "{n}");
    }
    assert_eq!(
        def(&idx, "real_de").clase_candidatura(),
        Some("generica_escalar")
    );
    assert!(def(&idx, "hip").genericos.iter().any(|g| g == "T"));
    assert!(def(&idx, "sinc").contexto.contains("trait Escalar"));
}

#[test]
fn compuesto_por_componentes() {
    let idx = indice(
        r#"
        pub struct Par<T> { pub re: T, pub im: T }
        impl<T: Clone> Par<T> {
            pub fn expf(self, base: T) -> Self {
                Self::from_polar(base.powf(self.re), self.im * base.ln())
            }
            fn from_polar(r: T, th: T) -> Self {
                Par { re: r * th.cos(), im: r * th.sin() }
            }
            pub fn sin_cos(self) -> (Self, Self) {
                (Self::new(self.re.sin(), self.im.cos()),
                 Self::new(self.re.cos(), self.im.sin()))
            }
            pub fn conj(self) -> Self {
                Self { re: self.re, im: -self.im }
            }
        }
    "#,
    );
    let comps = extraer_componentes(&idx, def(&idx, "expf")).unwrap();
    assert_eq!(comps.len(), 2);
    assert_eq!(comps[0].componente.as_deref(), Some("re"));
    assert_eq!(comps[1].componente.as_deref(), Some("im"));
    // re = base^re * cos(im*ln base): coste con powf+cos+ln
    assert!(comps[0].coste >= 40, "{}", comps[0].coste);
    let conj = extraer_componentes(&idx, def(&idx, "conj")).unwrap();
    assert_eq!(conj.len(), 2);
    assert_eq!(
        def(&idx, "sin_cos").clase_candidatura(),
        Some("generica_compuesta")
    );
    // tupla de compuestos = 4 componentes escalares: la proyeccion
    // anidada abstiene en vez de devolver la diagonal falsa
    assert!(extraer_componentes(&idx, def(&idx, "sin_cos")).is_err());
}

#[test]
fn no_candidata_y_abstencion() {
    let idx = indice(
        r#"
        pub fn nombre() -> String { String::new() }
        pub fn lista<T>(x: T) -> Vec<T> { vec![x] }
        impl Builder {
            pub fn build(self) -> Self { self }
        }
    "#,
    );
    assert_eq!(def(&idx, "nombre").clase_candidatura(), None);
    assert_eq!(
        def(&idx, "lista").clase_candidatura(),
        Some("generica_compuesta")
    );
    // Vec<T> con macro vec! : abstencion, no DAG falso
    assert!(extraer_componentes(&idx, def(&idx, "lista")).is_err());
}

#[test]
fn aritmetica_compuesta_abstiene() {
    // asin complejo: -i*ln(sqrt(1-z^2)+iz) no es DAG escalar; antes
    // de la guarda producia un falso coste 32->2 en num-complex
    let idx = indice(
        r#"
        pub struct Par<T> { pub re: T, pub im: T }
        impl<T: Clone> Par<T> {
            pub fn asin(self) -> Self {
                let i = Self::i();
                -i * ((Self::one() - self * self).sqrt() + i * self).ln()
            }
            fn i() -> Self { Self::new(0.0, 1.0) }
            pub fn suma(self, rhs: Self) -> Self {
                Self::new(self.re + rhs.re, self.im + rhs.im)
            }
        }
    "#,
    );
    assert!(extraer_componentes(&idx, def(&idx, "asin")).is_err());
    assert!(extraer_completa(&idx, def(&idx, "suma")).is_err());
    let s = extraer_componentes(&idx, def(&idx, "suma")).unwrap();
    assert_eq!(s.len(), 2);
}

#[test]
fn huella_deduplica_generado() {
    let idx = indice(
        r#"
        impl Vec2 { pub fn len2(self) -> Self { self.x * self.x } }
        impl Vec3 { pub fn len2(self) -> Self { self.x * self.x } }
        impl Vec4 { pub fn len2(self) -> Self { self.x * self.x + self.y } }
    "#,
    );
    let hs: Vec<u64> = idx.defs.iter().map(|d| d.huella()).collect();
    assert_eq!(hs[0], hs[1]);
    assert_ne!(hs[0], hs[2]);
}
