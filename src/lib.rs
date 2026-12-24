//! HYPERMATS — autonomous mathematical formula discovery.
//!
//! HYPERMATS scans Rust source code, extracts mathematical
//! expressions, and searches for superior equivalent or certified
//! approximate formulas:
//!
//! * complete expression extraction from real functions,
//! * symbolic reformulation and numerical-stability rewriting,
//! * directed synthesis with an exact identity certifier,
//! * certified level-A approximation with interval preconditions,
//! * HGV materiality validation: real reachability in production
//!   code, integral (Amdahl) impact, and adversarial numerical
//!   verification before anything is counted as a material gain.
//!
//! The crate is self-contained (only Rust plus the `special`
//! crate). Dense batch evaluation uses the internal hash-consing
//! evaluator in [`evaluator`]; an external accelerator is optional
//! and never required. See the repository README for usage,
//! measured results, and current limitations.

pub mod batch;
pub mod breakthrough;
pub mod evaluator;
pub mod hgv;
pub mod motor;
