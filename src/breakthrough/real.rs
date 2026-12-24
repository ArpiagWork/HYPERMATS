//! APROX7 frente repos: subconjunto de `real.rs` de APROX6 (Expr/Un/Bin
//! y eval_f64) para compilar el detector sin arrastrar todo el crate
//! hypermats-discovery (timeout VM en APROX5/6). Los atomos sin jet
//! (Erf/Erfc/Lgamma/Digamma/Ncdf/Beta) evaluan NaN aqui: en el detector
//! la puerta jet_soportado los abstiene ANTES de cualquier evaluacion,
//! asi que ese NaN es inalcanzable en el flujo; fuera de el, este
//! subconjunto NO sustituye al real.rs completo (declarado).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Un {
    Neg,
    Abs,
    Inv,
    Sqr,
    Sqrt,
    Cbrt,
    Exp,
    Expm1,
    Log,
    Log1p,
    Sin,
    Cos,
    Tan,
    Asin,
    Acos,
    Atan,
    Tanh,
    Atanh,
    Erf,
    Erfc,
    Lgamma,
    Digamma,
    Ncdf,
    // frentes8/representacion: atomos libm nativos que antes solo
    // existian como expansion (sinh/cosh/asinh/acosh/log2/log10/
    // exp2): la expansion inflaba coste/tamano del original y la
    // sintesis dirigida no podia descubrir la forma nativa.
    Sinh,
    Cosh,
    Asinh,
    Acosh,
    Log2,
    Log10,
    Exp2,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Bin {
    Add,
    Sub,
    Mul,
    Div,
    Max,
    Min,
    Beta,
    Pow,
    Hypot,
    Atan2,
}
impl Un {
    pub fn name(self) -> &'static str {
        match self {
            Un::Neg => "neg",
            Un::Abs => "abs",
            Un::Inv => "inv",
            Un::Sqr => "sqr",
            Un::Sqrt => "sqrt",
            Un::Cbrt => "cbrt",
            Un::Exp => "exp",
            Un::Expm1 => "expm1",
            Un::Log => "log",
            Un::Log1p => "log1p",
            Un::Sin => "sin",
            Un::Cos => "cos",
            Un::Tan => "tan",
            Un::Asin => "asin",
            Un::Acos => "acos",
            Un::Atan => "atan",
            Un::Tanh => "tanh",
            Un::Atanh => "atanh",
            Un::Sinh => "sinh",
            Un::Cosh => "cosh",
            Un::Asinh => "asinh",
            Un::Acosh => "acosh",
            Un::Log2 => "log2",
            Un::Log10 => "log10",
            Un::Exp2 => "exp2",
            Un::Erf => "erf",
            Un::Erfc => "erfc",
            Un::Lgamma => "lgamma",
            Un::Digamma => "digamma",
            Un::Ncdf => "ncdf",
        }
    }
    pub(crate) fn eval_f64(self, x: f64) -> f64 {
        match self {
            Un::Neg => -x,
            Un::Abs => x.abs(),
            Un::Inv => 1.0 / x,
            Un::Sqr => x * x,
            Un::Sqrt => x.sqrt(),
            Un::Cbrt => x.cbrt(),
            Un::Exp => x.exp(),
            Un::Expm1 => x.exp_m1(),
            Un::Log => x.ln(),
            Un::Log1p => x.ln_1p(),
            Un::Sin => x.sin(),
            Un::Cos => x.cos(),
            Un::Tan => x.tan(),
            Un::Asin => x.asin(),
            Un::Acos => x.acos(),
            Un::Atan => x.atan(),
            Un::Tanh => x.tanh(),
            Un::Atanh => x.atanh(),
            Un::Sinh => x.sinh(),
            Un::Cosh => x.cosh(),
            Un::Asinh => x.asinh(),
            Un::Acosh => x.acosh(),
            Un::Log2 => x.log2(),
            Un::Log10 => x.log10(),
            Un::Exp2 => x.exp2(),
            Un::Erf | Un::Erfc | Un::Lgamma | Un::Digamma | Un::Ncdf => f64::NAN,
        }
    }
}
impl Bin {
    pub(crate) fn eval_f64(self, a: f64, b: f64) -> f64 {
        match self {
            Bin::Add => a + b,
            Bin::Sub => a - b,
            Bin::Mul => a * b,
            Bin::Div => a / b,
            Bin::Max => a.max(b),
            Bin::Min => a.min(b),
            Bin::Beta => f64::NAN,
            Bin::Pow => a.powf(b),
            Bin::Hypot => a.hypot(b),
            Bin::Atan2 => a.atan2(b),
        }
    }
}
#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    Var(u8),
    Const(f64),
    Un(Un, Box<Expr>),
    Bin(Bin, Box<Expr>, Box<Expr>),
}
impl Expr {
    pub fn size(&self) -> usize {
        match self {
            Expr::Var(_) | Expr::Const(_) => 1,
            Expr::Un(_, a) => 1 + a.size(),
            Expr::Bin(_, a, b) => 1 + a.size() + b.size(),
        }
    }
    pub fn eval_f64(&self, x: &[f64]) -> f64 {
        match self {
            Expr::Var(i) => x.get(*i as usize).copied().unwrap_or(f64::NAN),
            Expr::Const(c) => *c,
            Expr::Un(op, a) => op.eval_f64(a.eval_f64(x)),
            Expr::Bin(op, a, b) => op.eval_f64(a.eval_f64(x), b.eval_f64(x)),
        }
    }
}
