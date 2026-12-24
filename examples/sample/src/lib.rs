//! Small sample crate used to try the HYPERMATS CLI end to end.

/// Kinetic-energy-like term with a fractional power.
pub fn drag_term(x: f64) -> f64 {
    0.5 * x.powf(1.5)
}

/// Skewness-like normalization.
pub fn normalized_moment(variance: f64, third_moment: f64) -> f64 {
    third_moment / variance.powf(1.5)
}
