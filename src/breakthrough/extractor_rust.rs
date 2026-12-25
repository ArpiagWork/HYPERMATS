//! APROX8: extractor matematico AUTOMATICO desde codigo cientifico Rust.
//! Parser generico de un subconjunto de Rust (tokenizer + Pratt) que
//! convierte el cuerpo de una `fn` real en un DAG `Expr` univariante:
//! - sin reconocedores por funcion/repo/familia: ninguna rama conoce
//!   nombres de distribuciones; solo sintaxis y semantica de operadores,
//!   metodos matematicos de f64 y llamadas de ruta conocidas por su
//!   nombre matematico (ln_gamma/gamma/digamma/ln_beta).
//! - instancia: los campos `self.campo` se sustituyen por valores del
//!   contrato de instancia suministrado (como el dominio); si falta un
//!   campo, abstencion. La formula sale del fuente, no de la IA.
//! - guardas if/else: se deciden solo si son demostrables en el dominio
//!   declarado (comparaciones constantes, is_infinite/is_nan con dominio
//!   finito, contains de rango que cubre/excluye el dominio, comparacion
//!   de la variable contra constante fuera del dominio). Si no, abstencion.
//! - plegado de constantes CONTABILIZADO: todo subarbol sin la variable
//!   se evalua una vez (incl. ln_gamma/gamma de constantes via `special`)
//!   y se cuenta en `constantes_plegadas`; asi la mejora por precálculo
//!   se mide separada de la mejora por aproximacion (ver ejemplo).
//! - codegen: emite Rust nativo de la expresion extraida (solo precálculo)
//!   y de la aproximacion certificada (segmentos Chebyshev + Clenshaw),
//!   para aplicar la mejora de forma autonoma y medirla compilada.
use super::aproximacion::AproximacionCertificada;
use super::real::{Bin, Expr, Un};
use special::{Beta as SpecialBeta, Gamma as SpecialGamma};
use std::collections::HashMap;

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Tok {
    Id(String),
    Num(f64),
    Sym(String),
}

pub(crate) fn tokenizar(fuente: &str) -> Vec<Tok> {
    let b: Vec<char> = fuente.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '/' && i + 1 < b.len() && b[i + 1] == '/' {
            while i < b.len() && b[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if c == '/' && i + 1 < b.len() && b[i + 1] == '*' {
            let mut prof = 1;
            i += 2;
            while i < b.len() && prof > 0 {
                if b[i] == '/' && i + 1 < b.len() && b[i + 1] == '*' {
                    prof += 1;
                    i += 2;
                } else if b[i] == '*' && i + 1 < b.len() && b[i + 1] == '/' {
                    prof -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        if c == '"' {
            i += 1;
            while i < b.len() && b[i] != '"' {
                if b[i] == '\\' {
                    i += 1;
                }
                i += 1;
            }
            i += 1;
            continue;
        }
        if c == '\'' {
            // lifetime o char: saltar
            i += 1;
            if i < b.len() && (b[i].is_alphanumeric() || b[i] == '_') {
                while i < b.len() && (b[i].is_alphanumeric() || b[i] == '_') {
                    i += 1;
                }
                if i < b.len() && b[i] == '\'' {
                    i += 1;
                }
            }
            continue;
        }
        if c.is_ascii_digit() {
            let ini = i;
            while i < b.len() && (b[i].is_ascii_digit() || b[i] == '_') {
                i += 1;
            }
            if i + 1 < b.len() && b[i] == '.' && !b[i + 1].is_alphabetic() && b[i + 1] != '.' {
                i += 1;
                while i < b.len() && (b[i].is_ascii_digit() || b[i] == '_') {
                    i += 1;
                }
            }
            if i < b.len() && (b[i] == 'e' || b[i] == 'E') {
                let mut j = i + 1;
                if j < b.len() && (b[j] == '+' || b[j] == '-') {
                    j += 1;
                }
                if j < b.len() && b[j].is_ascii_digit() {
                    i = j;
                    while i < b.len() && b[i].is_ascii_digit() {
                        i += 1;
                    }
                }
            }
            let txt: String = b[ini..i].iter().collect::<String>().replace('_', "");
            while i < b.len() && (b[i].is_alphanumeric()) {
                i += 1;
            } // sufijo f64/usize
            if let Ok(v) = txt.parse::<f64>() {
                out.push(Tok::Num(v));
            }
            continue;
        }
        if c.is_alphabetic() || c == '_' {
            let ini = i;
            while i < b.len() && (b[i].is_alphanumeric() || b[i] == '_') {
                i += 1;
            }
            out.push(Tok::Id(b[ini..i].iter().collect()));
            continue;
        }
        let resto: String = b[i..(i + 3).min(b.len())].iter().collect();
        let mut hecho = false;
        for s in [
            "..=", "::", "->", "==", "!=", ">=", "<=", "&&", "||", "..", "=>", "+=", "-=", "*=",
            "/=",
        ] {
            if resto.starts_with(s) {
                out.push(Tok::Sym(s.to_string()));
                i += s.len();
                hecho = true;
                break;
            }
        }
        if !hecho {
            out.push(Tok::Sym(c.to_string()));
            i += 1;
        }
    }
    out
}

/// Nombres de funciones `fn nombre(..., x: f64) -> f64` del fuente
/// (descubrimiento generico de candidatas, sin seleccionar por nombre).
pub fn listar_fns_univariantes(fuente: &str) -> Vec<String> {
    let t = tokenizar(fuente);
    let mut out = Vec::new();
    for i in 0..t.len().saturating_sub(2) {
        if t[i] == Tok::Id("fn".into()) {
            if let Tok::Id(nombre) = &t[i + 1] {
                // buscar '(' ... ')' y comprobar patron x: f64 dentro
                let mut j = i + 2;
                if j < t.len() && t[j] == Tok::Sym("(".into()) {
                    let mut prof = 0;
                    let ini = j;
                    while j < t.len() {
                        if t[j] == Tok::Sym("(".into()) {
                            prof += 1;
                        }
                        if t[j] == Tok::Sym(")".into()) {
                            prof -= 1;
                            if prof == 0 {
                                break;
                            }
                        }
                        j += 1;
                    }
                    let params = &t[ini..=j.min(t.len() - 1)];
                    let tiene_x = params.windows(3).any(|w| {
                        w[0] == Tok::Id("x".into())
                            && w[1] == Tok::Sym(":".into())
                            && w[2] == Tok::Id("f64".into())
                    });
                    if tiene_x {
                        out.push(nombre.clone());
                    }
                }
            }
        }
    }
    out
}

pub struct Extraccion {
    pub expr: Expr,
    pub constantes_plegadas: usize,
    pub ramas_descartadas: usize,
    pub lets: usize,
    pub nodos: usize,
}

struct Parser {
    t: Vec<Tok>,
    pos: usize,
    var: String,
    dom: (f64, f64),
    campos: HashMap<String, f64>,
    env: HashMap<String, Expr>,
    plegadas: usize,
    ramas: usize,
    lets: usize,
}
impl Parser {
    fn peek(&self) -> Option<&Tok> {
        self.t.get(self.pos)
    }
    fn peek2(&self, k: usize) -> Option<&Tok> {
        self.t.get(self.pos + k)
    }
    fn es_sym(&self, s: &str) -> bool {
        self.peek() == Some(&Tok::Sym(s.into()))
    }
    fn es_id(&self, s: &str) -> bool {
        self.peek() == Some(&Tok::Id(s.into()))
    }
    fn come_sym(&mut self, s: &str) -> bool {
        if self.es_sym(s) {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn espera_sym(&mut self, s: &str) -> Result<(), String> {
        if self.come_sym(s) {
            Ok(())
        } else {
            Err(format!("se_esperaba_{s}_en_{:?}", self.peek()))
        }
    }
    fn ident(&mut self) -> Result<String, String> {
        match self.peek().cloned() {
            Some(Tok::Id(n)) => {
                self.pos += 1;
                Ok(n)
            }
            o => Err(format!("se_esperaba_ident_en_{o:?}")),
        }
    }
    fn mk_un(&mut self, op: Un, e: Expr) -> Expr {
        if let Expr::Const(c) = e {
            let v = Expr::Un(op, Box::new(Expr::Const(c))).eval_f64(&[0.0]);
            if v.is_finite() {
                self.plegadas += 1;
                return Expr::Const(v);
            }
        }
        Expr::Un(op, Box::new(e))
    }
    fn mk_bin(&mut self, op: Bin, a: Expr, b: Expr) -> Expr {
        if let (Expr::Const(x), Expr::Const(y)) = (&a, &b) {
            let v = Expr::Bin(op, Box::new(Expr::Const(*x)), Box::new(Expr::Const(*y)))
                .eval_f64(&[0.0]);
            if v.is_finite() {
                self.plegadas += 1;
                return Expr::Const(v);
            }
        }
        Expr::Bin(op, Box::new(a), Box::new(b))
    }
    fn const_de(&self, e: &Expr) -> Option<f64> {
        if let Expr::Const(c) = e {
            Some(*c)
        } else {
            None
        }
    }

    // ---- expresiones (Pratt: + - | * / | unario | sufijo metodo) ----
    fn expr(&mut self) -> Result<Expr, String> {
        self.expr_nivel(0)
    }
    fn expr_nivel(&mut self, nivel: u8) -> Result<Expr, String> {
        let mut lhs = if nivel >= 2 {
            self.unaria()?
        } else {
            self.expr_nivel(nivel + 1)?
        };
        loop {
            let (op, n) = match self.peek() {
                Some(Tok::Sym(s)) if s == "+" => (Bin::Add, 0),
                Some(Tok::Sym(s)) if s == "-" => (Bin::Sub, 0),
                Some(Tok::Sym(s)) if s == "*" => (Bin::Mul, 1),
                Some(Tok::Sym(s)) if s == "/" => (Bin::Div, 1),
                _ => break,
            };
            if n != nivel {
                break;
            }
            self.pos += 1;
            let rhs = self.expr_nivel(nivel + 1)?;
            lhs = self.mk_bin(op, lhs, rhs);
        }
        Ok(lhs)
    }
    fn unaria(&mut self) -> Result<Expr, String> {
        if self.come_sym("-") {
            let e = self.unaria()?;
            return Ok(self.mk_un(Un::Neg, e));
        }
        if self.come_sym("+") {
            return self.unaria();
        }
        if self.come_sym("&") || self.come_sym("*") {
            return self.unaria();
        }
        self.sufijo()
    }
    fn sufijo(&mut self) -> Result<Expr, String> {
        let mut e = self.primaria()?;
        loop {
            if self.es_id("as") {
                self.pos += 1;
                let _ = self.ident()?;
                continue;
            }
            if !self.es_sym(".") {
                break;
            }
            // metodo: .nombre ( args ) ; campo ya tratado en primaria (self.x)
            match self.peek2(1).cloned() {
                Some(Tok::Id(m)) => {
                    self.pos += 2;
                    if !self.come_sym("(") {
                        return Err(format!("campo_no_soportado_{m}"));
                    }
                    let mut args = Vec::new();
                    if !self.es_sym(")") {
                        loop {
                            args.push(self.expr()?);
                            if !self.come_sym(",") {
                                break;
                            }
                        }
                    }
                    self.espera_sym(")")?;
                    e = self.aplicar_metodo(&m, e, args)?;
                }
                _ => break,
            }
        }
        Ok(e)
    }
    fn aplicar_metodo(&mut self, m: &str, e: Expr, args: Vec<Expr>) -> Result<Expr, String> {
        let un = |p: &mut Self, op: Un| -> Result<Expr, String> {
            if args.is_empty() {
                Ok(p.mk_un(op, e.clone()))
            } else {
                Err(format!("aridad_{m}"))
            }
        };
        match m {
            "exp" => un(self, Un::Exp),
            "ln" => un(self, Un::Log),
            "sqrt" => un(self, Un::Sqrt),
            "abs" => un(self, Un::Abs),
            "sin" => un(self, Un::Sin),
            "cos" => un(self, Un::Cos),
            "tan" => un(self, Un::Tan),
            "tanh" => un(self, Un::Tanh),
            "atan" => un(self, Un::Atan),
            "asin" => un(self, Un::Asin),
            "acos" => un(self, Un::Acos),
            "exp_m1" => un(self, Un::Expm1),
            "ln_1p" => un(self, Un::Log1p),
            "cbrt" => un(self, Un::Cbrt),
            "recip" => un(self, Un::Inv),
            "sinh" => un(self, Un::Sinh),
            "cosh" => un(self, Un::Cosh),
            "asinh" => un(self, Un::Asinh),
            "acosh" => un(self, Un::Acosh),
            "log2" => un(self, Un::Log2),
            "log10" => un(self, Un::Log10),
            "exp2" => un(self, Un::Exp2),
            "atanh" => un(self, Un::Atanh),
            "atan2" if args.len() == 1 => Ok(self.mk_bin(Bin::Atan2, e, args[0].clone())),
            "powf" if args.len() == 1 => Ok(self.mk_bin(Bin::Pow, e, args[0].clone())),
            "powi" if args.len() == 1 => Ok(self.mk_bin(Bin::Pow, e, args[0].clone())),
            "hypot" if args.len() == 1 => Ok(self.mk_bin(Bin::Hypot, e, args[0].clone())),
            "max" if args.len() == 1 => Ok(self.mk_bin(Bin::Max, e, args[0].clone())),
            "min" if args.len() == 1 => Ok(self.mk_bin(Bin::Min, e, args[0].clone())),
            _ => Err(format!("metodo_no_soportado_{m}")),
        }
    }
    fn primaria(&mut self) -> Result<Expr, String> {
        match self.peek().cloned() {
            Some(Tok::Num(v)) => {
                self.pos += 1;
                Ok(Expr::Const(v))
            }
            Some(Tok::Sym(s)) if s == "(" => {
                self.pos += 1;
                if self.come_sym(")") {
                    return Err("tupla_vacia".into());
                }
                let e = self.expr()?;
                if self.come_sym(",") {
                    return Err("tupla_no_soportada".into());
                }
                self.espera_sym(")")?;
                Ok(e)
            }
            Some(Tok::Id(nombre)) => {
                // ruta a::b::c (llamada o constante)
                let mut ruta = vec![nombre.clone()];
                let mut p = self.pos;
                while self.t.get(p + 1) == Some(&Tok::Sym("::".into())) {
                    match self.t.get(p + 2) {
                        Some(Tok::Id(n)) => {
                            ruta.push(n.clone());
                            p += 2;
                        }
                        _ => break,
                    }
                }
                if ruta.len() > 1 {
                    self.pos = p + 1;
                    return self.ruta(&ruta);
                }
                self.pos += 1;
                if nombre == self.var {
                    return Ok(Expr::Var(0));
                }
                if nombre == "self" {
                    self.espera_sym(".")?;
                    let campo = self.ident()?;
                    if self.es_sym("(") {
                        // getter generico self.campo() sin argumentos
                        if self.peek2(1) == Some(&Tok::Sym(")".into())) {
                            if let Some(v) = self.campos.get(&campo).copied() {
                                self.pos += 2;
                                self.plegadas += 1;
                                return Ok(Expr::Const(v));
                            }
                        }
                        return Err(format!("llamada_self_no_soportada_{campo}"));
                    }
                    return match self.campos.get(&campo) {
                        Some(v) => {
                            self.plegadas += 1;
                            Ok(Expr::Const(*v))
                        }
                        None => Err(format!("campo_sin_instancia_{campo}")),
                    };
                }
                if let Some(e) = self.env.get(&nombre).cloned() {
                    return Ok(e);
                }
                if self.es_sym("(") {
                    // llamada a funcion libre: solo nombres matematicos puros
                    self.pos += 1;
                    let mut args = Vec::new();
                    if !self.es_sym(")") {
                        loop {
                            args.push(self.expr()?);
                            if !self.come_sym(",") {
                                break;
                            }
                        }
                    }
                    self.espera_sym(")")?;
                    return self.llamada_matematica(&nombre, args);
                }
                Err(format!("ident_desconocido_{nombre}"))
            }
            o => Err(format!("primaria_no_soportada_{o:?}")),
        }
    }
    fn ruta(&mut self, ruta: &[String]) -> Result<Expr, String> {
        let ultimo = ruta.last().unwrap().as_str();
        if self.es_sym("(") {
            self.pos += 1;
            let mut args = Vec::new();
            if !self.es_sym(")") {
                loop {
                    args.push(self.expr()?);
                    if !self.come_sym(",") {
                        break;
                    }
                }
            }
            self.espera_sym(")")?;
            return self.llamada_matematica(ultimo, args);
        }
        match ultimo {
            "PI" => Ok(Expr::Const(std::f64::consts::PI)),
            "E" => Ok(Expr::Const(std::f64::consts::E)),
            "TAU" => Ok(Expr::Const(std::f64::consts::TAU)),
            "INFINITY" => Ok(Expr::Const(f64::INFINITY)),
            "NEG_INFINITY" => Ok(Expr::Const(f64::NEG_INFINITY)),
            "NAN" => Ok(Expr::Const(f64::NAN)),
            "SQRT_2" => Ok(Expr::Const(std::f64::consts::SQRT_2)),
            "FRAC_1_SQRT_2" => Ok(Expr::Const(std::f64::consts::FRAC_1_SQRT_2)),
            "LN_2" => Ok(Expr::Const(std::f64::consts::LN_2)),
            "LN_10" => Ok(Expr::Const(std::f64::consts::LN_10)),
            "SQRT_2PI" => Ok(Expr::Const((2.0 * std::f64::consts::PI).sqrt())),
            "LN_SQRT_2PI" => Ok(Expr::Const((2.0 * std::f64::consts::PI).sqrt().ln())),
            "FRAC_1_SQRT_2PI" => Ok(Expr::Const(1.0 / (2.0 * std::f64::consts::PI).sqrt())),
            _ => Err(format!("ruta_no_soportada_{}", ruta.join("::"))),
        }
    }
    fn llamada_matematica(&mut self, nombre: &str, args: Vec<Expr>) -> Result<Expr, String> {
        // Atomos especiales: si el argumento es constante se pliegan
        // (precálculo contabilizado); si depende de la variable quedan
        // como atomo sin jet y el detector se abstiene (0 sondas).
        match (nombre, args.len()) {
            ("ln_gamma", 1) => match self.const_de(&args[0]) {
                Some(c) => {
                    self.plegadas += 1;
                    Ok(Expr::Const(SpecialGamma::ln_gamma(c).0))
                }
                None => Ok(Expr::Un(Un::Lgamma, Box::new(args[0].clone()))),
            },
            ("gamma", 1) => match self.const_de(&args[0]) {
                Some(c) => {
                    self.plegadas += 1;
                    Ok(Expr::Const(SpecialGamma::gamma(c)))
                }
                None => Ok(Expr::Un(Un::Lgamma, Box::new(args[0].clone()))),
            },
            ("digamma", 1) => match self.const_de(&args[0]) {
                Some(c) => {
                    self.plegadas += 1;
                    Ok(Expr::Const(c.digamma()))
                }
                None => Ok(Expr::Un(Un::Digamma, Box::new(args[0].clone()))),
            },
            ("ln_beta", 2) => match (self.const_de(&args[0]), self.const_de(&args[1])) {
                (Some(a), Some(b)) => {
                    self.plegadas += 1;
                    Ok(Expr::Const(a.ln_beta(b)))
                }
                _ => Err("ln_beta_no_constante".into()),
            },
            ("exp", 1) => Ok(self.mk_un(Un::Exp, args[0].clone())),
            ("ln", 1) => Ok(self.mk_un(Un::Log, args[0].clone())),
            ("sqrt", 1) => Ok(self.mk_un(Un::Sqrt, args[0].clone())),
            ("sinh", 1) => Ok(self.mk_un(Un::Sinh, args[0].clone())),
            ("cosh", 1) => Ok(self.mk_un(Un::Cosh, args[0].clone())),
            ("asinh", 1) => Ok(self.mk_un(Un::Asinh, args[0].clone())),
            ("acosh", 1) => Ok(self.mk_un(Un::Acosh, args[0].clone())),
            ("log2", 1) => Ok(self.mk_un(Un::Log2, args[0].clone())),
            ("log10", 1) => Ok(self.mk_un(Un::Log10, args[0].clone())),
            ("exp2", 1) => Ok(self.mk_un(Un::Exp2, args[0].clone())),
            ("atan2", 2) => Ok(self.mk_bin(Bin::Atan2, args[0].clone(), args[1].clone())),
            _ => Err(format!("llamada_no_soportada_{nombre}")),
        }
    }

    // ---- guardas decidibles en el dominio ----
    fn guarda(&mut self) -> Result<bool, String> {
        self.guarda_or()
    }
    fn guarda_or(&mut self) -> Result<bool, String> {
        let mut v = self.guarda_and()?;
        while self.come_sym("||") {
            let r = self.guarda_and()?;
            v = v || r;
        }
        Ok(v)
    }
    fn guarda_and(&mut self) -> Result<bool, String> {
        let mut v = self.guarda_atomo()?;
        while self.come_sym("&&") {
            let r = self.guarda_atomo()?;
            v = v && r;
        }
        Ok(v)
    }
    fn guarda_atomo(&mut self) -> Result<bool, String> {
        if self.come_sym("!") {
            return Ok(!self.guarda_atomo()?);
        }
        if self.es_sym("(") {
            // puede ser (lo..=hi).contains(&x) o parentesis booleano
            let guarda_pos = self.pos;
            if let Ok(v) = self.intenta_contains() {
                return Ok(v);
            }
            self.pos = guarda_pos;
            self.pos += 1;
            let v = self.guarda()?;
            self.espera_sym(")")?;
            return Ok(v);
        }
        // x.is_infinite() / is_nan / is_finite con dominio finito
        if self.peek() == Some(&Tok::Id(self.var.clone()))
            && self.peek2(1) == Some(&Tok::Sym(".".into()))
        {
            if let Some(Tok::Id(m)) = self.peek2(2).cloned() {
                if ["is_infinite", "is_nan", "is_finite"].contains(&m.as_str()) {
                    self.pos += 3;
                    self.espera_sym("(")?;
                    self.espera_sym(")")?;
                    return Ok(m == "is_finite");
                }
            }
        }
        // comparacion expr cmp expr: decidible si ambos constantes o
        // variable contra constante fuera del dominio
        let lhs = self.expr()?;
        let op = match self.peek().cloned() {
            Some(Tok::Sym(s)) if ["==", "!=", ">=", "<=", ">", "<"].contains(&s.as_str()) => {
                self.pos += 1;
                s
            }
            _ => return Err("guarda_sin_comparacion".into()),
        };
        let rhs = self.expr()?;
        let cmp = |a: f64, b: f64| match op.as_str() {
            "==" => a == b,
            "!=" => a != b,
            ">=" => a >= b,
            "<=" => a <= b,
            ">" => a > b,
            _ => a < b,
        };
        match (self.const_de(&lhs), self.const_de(&rhs)) {
            (Some(a), Some(b)) => Ok(cmp(a, b)),
            (None, Some(b)) if lhs == Expr::Var(0) => {
                if (b < self.dom.0 || b > self.dom.1) && op == "==" {
                    Ok(false)
                } else if (b < self.dom.0 || b > self.dom.1) && op == "!=" {
                    Ok(true)
                } else if cmp(self.dom.0, b) && cmp(self.dom.1, b) {
                    Ok(true)
                } else if !cmp(self.dom.0, b) && !cmp(self.dom.1, b) && op != "==" && op != "!=" {
                    Ok(false)
                } else {
                    Err("guarda_variable_no_decidible".into())
                }
            }
            (Some(a), None) if rhs == Expr::Var(0) => {
                if cmp(a, self.dom.0) && cmp(a, self.dom.1) {
                    Ok(true)
                } else if !cmp(a, self.dom.0) && !cmp(a, self.dom.1) && op != "==" && op != "!=" {
                    Ok(false)
                } else {
                    Err("guarda_variable_no_decidible".into())
                }
            }
            _ => Err("guarda_no_decidible".into()),
        }
    }
    fn intenta_contains(&mut self) -> Result<bool, String> {
        self.espera_sym("(")?;
        let lo = self.expr()?;
        let inclusivo = if self.come_sym("..=") {
            true
        } else if self.come_sym("..") {
            false
        } else {
            return Err("no_es_rango".into());
        };
        let hi = self.expr()?;
        self.espera_sym(")")?;
        self.espera_sym(".")?;
        if !self.es_id("contains") {
            return Err("no_es_contains".into());
        }
        self.pos += 1;
        self.espera_sym("(")?;
        let _ = self.come_sym("&");
        let v = self.ident()?;
        self.espera_sym(")")?;
        if v != self.var {
            return Err("contains_otra_variable".into());
        }
        let (lo, hi) = match (self.const_de(&lo), self.const_de(&hi)) {
            (Some(a), Some(b)) => (a, b),
            _ => return Err("rango_no_constante".into()),
        };
        let dentro = self.dom.0 >= lo
            && (if inclusivo {
                self.dom.1 <= hi
            } else {
                self.dom.1 < hi
            });
        let fuera = self.dom.1 < lo || self.dom.0 > hi;
        if dentro {
            Ok(true)
        } else if fuera {
            Ok(false)
        } else {
            Err("contains_parcial_no_decidible".into())
        }
    }

    // ---- bloques y sentencias ----
    fn bloque(&mut self) -> Result<Expr, String> {
        self.espera_sym("{")?;
        let e = self.sentencias()?;
        self.espera_sym("}")?;
        Ok(e)
    }
    fn sentencias(&mut self) -> Result<Expr, String> {
        loop {
            if self.es_id("let") {
                self.pos += 1;
                let _ = self.come_sym("mut");
                let nombre = self.ident()?;
                if self.come_sym(":") {
                    // tipo: saltar hasta '='
                    let mut prof = 0;
                    while let Some(t) = self.peek() {
                        if t == &Tok::Sym("=".into()) && prof == 0 {
                            break;
                        }
                        if t == &Tok::Sym("<".into()) {
                            prof += 1;
                        }
                        if t == &Tok::Sym(">".into()) {
                            prof -= 1;
                        }
                        self.pos += 1;
                    }
                }
                self.espera_sym("=")?;
                let e = if self.es_id("if") {
                    self.si()?
                } else {
                    self.expr()?
                };
                self.espera_sym(";")?;
                self.env.insert(nombre, e);
                self.lets += 1;
                continue;
            }
            if self.es_id("if") {
                let e = self.si()?;
                if self.es_sym("}") || self.peek().is_none() {
                    return Ok(e);
                }
                if self.come_sym(";") {
                    return Err("if_como_sentencia_no_soportado".into());
                }
                return Err("sentencias_tras_if_no_soportadas".into());
            }
            if self.es_id("return") {
                self.pos += 1;
                let e = self.expr()?;
                let _ = self.come_sym(";");
                return Ok(e);
            }
            // expresion final
            let e = self.expr()?;
            if self.come_sym(";") {
                return Err("sentencia_expresion_no_soportada".into());
            }
            return Ok(e);
        }
    }
    fn si(&mut self) -> Result<Expr, String> {
        // if guarda { A } else if guarda2 { B } else { C }
        // Solo se parsea la rama elegida; las demas se saltan por llaves
        // (conteo de ramas descartadas) sin interpretarlas.
        self.pos += 1; // if
        let g = self.guarda()?;
        if g {
            let e = self.bloque()?;
            // saltar else...
            while self.es_id("else") {
                self.pos += 1;
                self.ramas += 1;
                if self.es_id("if") {
                    // saltar guarda y bloque
                    self.pos += 1;
                    self.salta_hasta_bloque()?;
                    self.salta_bloque()?;
                } else {
                    self.salta_bloque()?;
                }
            }
            Ok(e)
        } else {
            self.ramas += 1;
            self.salta_bloque()?;
            if self.es_id("else") {
                self.pos += 1;
                if self.es_id("if") {
                    return self.si();
                }
                return self.bloque();
            }
            Err("if_sin_else_guarda_falsa".into())
        }
    }
    fn salta_hasta_bloque(&mut self) -> Result<(), String> {
        let mut prof = 0i32;
        while let Some(t) = self.peek() {
            match t {
                Tok::Sym(s) if s == "(" => prof += 1,
                Tok::Sym(s) if s == ")" => prof -= 1,
                Tok::Sym(s) if s == "{" && prof == 0 => return Ok(()),
                _ => {}
            }
            self.pos += 1;
        }
        Err("sin_bloque".into())
    }
    fn salta_bloque(&mut self) -> Result<(), String> {
        self.espera_sym("{")?;
        let mut prof = 1;
        while prof > 0 {
            match self.peek() {
                Some(Tok::Sym(s)) if s == "{" => prof += 1,
                Some(Tok::Sym(s)) if s == "}" => prof -= 1,
                None => return Err("bloque_sin_cerrar".into()),
                _ => {}
            }
            self.pos += 1;
        }
        Ok(())
    }
}

/// Extrae `fn nombre` del fuente y la convierte en DAG univariante en
/// la variable `var`, con campos de instancia y dominio declarados.
pub fn extraer_fn(
    fuente: &str,
    nombre: &str,
    var: &str,
    campos: &[(&str, f64)],
    dom: (f64, f64),
) -> Result<Extraccion, String> {
    let t = tokenizar(fuente);
    // localizar fn nombre ( ... ) ... { cuerpo }
    let mut ini = None;
    for i in 0..t.len().saturating_sub(1) {
        if t[i] == Tok::Id("fn".into()) && t[i + 1] == Tok::Id(nombre.into()) {
            // saltar parametros y tipo de retorno hasta '{' o ';'
            let mut j = i + 2;
            let mut prof = 0i32;
            while j < t.len() {
                match &t[j] {
                    Tok::Sym(s) if s == "(" => prof += 1,
                    Tok::Sym(s) if s == ")" => prof -= 1,
                    Tok::Sym(s) if s == "{" && prof == 0 => break,
                    Tok::Sym(s) if s == ";" && prof == 0 => break,
                    _ => {}
                }
                j += 1;
            }
            if j < t.len() && t[j] == Tok::Sym("{".into()) {
                ini = Some(j);
                break;
            }
        }
    }
    let ini = ini.ok_or_else(|| format!("fn_no_encontrada_{nombre}"))?;
    let mut p = Parser {
        t,
        pos: ini,
        var: var.to_string(),
        dom,
        campos: campos.iter().map(|(k, v)| (k.to_string(), *v)).collect(),
        env: HashMap::new(),
        plegadas: 0,
        ramas: 0,
        lets: 0,
    };
    let expr = p.bloque()?;
    Ok(Extraccion {
        nodos: expr.size(),
        expr,
        constantes_plegadas: p.plegadas,
        ramas_descartadas: p.ramas,
        lets: p.lets,
    })
}

/// A caller-supplied name is emitted only if it is a plain,
/// non-keyword Rust identifier. Anything else falls back to a safe
/// generated name, so codegen cannot be turned into code injection
/// through `var`/`nombre` (quotes, braces, operators, newlines...).
pub(crate) fn identificador_seguro<'a>(nombre: &'a str, fallback: &'a str) -> &'a str {
    const KEYWORDS: &[&str] = &[
        "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum",
        "extern", "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move",
        "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super", "trait",
        "true", "type", "unsafe", "use", "where", "while",
    ];
    let mut chars = nombre.chars();
    let valido = !nombre.is_empty()
        && !KEYWORDS.contains(&nombre)
        && chars
            .next()
            .is_some_and(|c| c == '_' || c.is_ascii_alphabetic())
        && chars.all(|c| c == '_' || c.is_ascii_alphanumeric());
    if valido {
        nombre
    } else {
        fallback
    }
}

/// Exact, always-valid Rust literal for any f64 bit pattern
/// (including NaN payloads, infinities, -0.0 and subnormals).
/// `format!("{:?}", f64::INFINITY)` would emit `inf`, which is not
/// valid Rust.
pub(crate) fn literal_f64(c: f64) -> String {
    format!("f64::from_bits(0x{:016x})", c.to_bits())
}

/// Codegen Rust nativo de la expresion extraida (brazo "solo precálculo":
/// misma estructura del repo, constantes ya plegadas).
pub fn codigo_rust_expr(e: &Expr, var: &str) -> String {
    codigo_rust_expr_seguro(e, identificador_seguro(var, "x"))
}

fn codigo_rust_expr_seguro(e: &Expr, var: &str) -> String {
    match e {
        Expr::Var(_) => var.to_string(),
        Expr::Const(c) => literal_f64(*c),
        Expr::Un(op, a) => {
            let x = codigo_rust_expr_seguro(a, var);
            match op {
                Un::Neg => format!("(-({x}))"),
                Un::Inv => format!("(1.0 / ({x}))"),
                Un::Sqr => format!("(({x}) * ({x}))"),
                Un::Abs => format!("({x}).abs()"),
                Un::Sqrt => format!("({x}).sqrt()"),
                Un::Cbrt => format!("({x}).cbrt()"),
                Un::Exp => format!("({x}).exp()"),
                Un::Expm1 => format!("({x}).exp_m1()"),
                Un::Log => format!("({x}).ln()"),
                Un::Log1p => format!("({x}).ln_1p()"),
                Un::Sin => format!("({x}).sin()"),
                Un::Cos => format!("({x}).cos()"),
                Un::Tan => format!("({x}).tan()"),
                Un::Asin => format!("({x}).asin()"),
                Un::Acos => format!("({x}).acos()"),
                Un::Atan => format!("({x}).atan()"),
                Un::Tanh => format!("({x}).tanh()"),
                Un::Atanh => format!("({x}).atanh()"),
                Un::Sinh => format!("({x}).sinh()"),
                Un::Cosh => format!("({x}).cosh()"),
                Un::Asinh => format!("({x}).asinh()"),
                Un::Acosh => format!("({x}).acosh()"),
                Un::Log2 => format!("({x}).log2()"),
                Un::Log10 => format!("({x}).log10()"),
                Un::Exp2 => format!("({x}).exp2()"),
                _ => format!("f64::NAN /* atomo sin codegen */"),
            }
        }
        Expr::Bin(op, a, b) => {
            let (x, y) = (
                codigo_rust_expr_seguro(a, var),
                codigo_rust_expr_seguro(b, var),
            );
            match op {
                Bin::Add => format!("(({x}) + ({y}))"),
                Bin::Sub => format!("(({x}) - ({y}))"),
                Bin::Mul => format!("(({x}) * ({y}))"),
                Bin::Div => format!("(({x}) / ({y}))"),
                Bin::Pow => format!("({x}).powf({y})"),
                Bin::Hypot => format!("({x}).hypot({y})"),
                Bin::Max => format!("({x}).max({y})"),
                Bin::Min => format!("({x}).min({y})"),
                Bin::Beta => "f64::NAN".to_string(),
                Bin::Atan2 => format!("({x}).atan2({y})"),
            }
        }
    }
}

/// Codegen Rust nativo de la aproximacion certificada (brazo aplicado:
/// segmentos Chebyshev + Clenshaw, coeficientes del descubridor).
pub fn codigo_rust_aprox(ap: &AproximacionCertificada, nombre: &str) -> String {
    // Clenshaw inline por segmento (sin busqueda en tabla): el compilador
    // desenrolla el bucle sobre coeficientes constantes.
    let mut s = String::new();
    s.push_str(&format!(
        "pub fn {}(x: f64) -> f64 {{\n",
        identificador_seguro(nombre, "mejorada")
    ));
    s.push_str(&format!(
        "    if !({}..={}).contains(&x) {{ return f64::NAN; }} // fuera de dominio certificado: el llamante usa el original\n",
        literal_f64(ap.a),
        literal_f64(ap.b)
    ));
    for seg in &ap.segmentos {
        let coef: Vec<String> = seg.coef.iter().map(|c| literal_f64(*c)).collect();
        s.push_str(&format!("    if x <= {} {{\n", literal_f64(seg.b)));
        s.push_str(&format!(
            "        const C: &[f64] = &[{}];\n",
            coef.join(", ")
        ));
        s.push_str(&format!(
            "        let t = (2.0 * x - {} - {}) / ({} - {});\n",
            literal_f64(seg.a),
            literal_f64(seg.b),
            literal_f64(seg.b),
            literal_f64(seg.a)
        ));
        s.push_str("        let (mut b1, mut b2) = (0.0f64, 0.0f64);\n");
        s.push_str("        for k in (1..C.len()).rev() { let tmp = 2.0 * t * b1 - b2 + C[k]; b2 = b1; b1 = tmp; }\n");
        s.push_str("        return t * b1 - b2 + C[0];\n    }\n");
    }
    s.push_str("    f64::NAN\n}\n");
    s
}
