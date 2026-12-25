# HYPERMATS

**Autonomous mathematical formula discovery for Rust codebases.**

HYPERMATS scans Rust source code, extracts the mathematical
expressions inside real functions, and searches for superior
formulas: reformulations, directed-synthesis candidates, and
approximation proposals. As of 0.2.1 the exact/epsilon/level-A
certifiers are **disabled**: an external audit found rewrites and
interval bounds whose validity could not be guaranteed, so HYPERMATS
does not present them as mathematical proofs. Nothing is
reported as a material improvement until it passes HGV validation —
real reachability in production code, measured integral impact, and
adversarial numerical verification.

HYPERMATS is developed by **ARPIAG** and released as free, open
source software under the Apache License 2.0.

## What it does

- **Extraction** — finds mathematical functions in Rust sources,
  including multivariant expressions, conditionals, helpers, and
  generic code, and reports honestly what it cannot admit.
- **Reformulation** — symbolic rewriting and numerical-stability
  transformations (for example, fractional powers that LLVM/libm do
  not lower to products and square roots).
- **Directed synthesis** — enumerates candidate formulas by size and
  cost and filters them against sample points. The exact identity
  certifier is disabled in 0.2.1 (see Limitations), so synthesis
  candidates are not accepted as proven identities.
- **Approximation proposals** — Chebyshev proposals with explicit
  domains and fallbacks outside them. The level-A interval certifier
  is disabled in 0.2.1; grid/Lipschitz estimates are experimental
  evidence, not error-bound proofs, and do not accept approximations.
- **HGV materiality validation** — reachability analysis (is the
  function actually alive in production, or vestigial / test-only /
  behind a dead gate?), Amdahl integral-impact accounting, and
  adversarial numerical checks (ULP boundaries, subnormals, NaN/∞,
  signed zeros). A fast microbenchmark on dead code counts as 1.0×,
  not as a win.

## Architecture

```
Rust sources
  └─ extractor ──► expression DAGs
                     ├─ reformulation / stability rewriting
                     ├─ directed synthesis (certifier disabled in 0.2.1)
                     ├─ approximation proposals (level-A certifier disabled)
                     └─ HGV validation (reachability, impact, adversarial)
  internal batch evaluator (hash-consing, bit-exact f64)
```

The crate is self-contained: pure Rust plus the `special` crate
(Apache-2.0 OR MIT) for gamma/beta functions. Dense batch evaluation
uses an internal hash-consing evaluator whose operations are the
plain `f64` operations of the same name — no FMA contraction, no
reassociation — so batch results are bit-identical to scalar
evaluation. An external accelerator is optional and never required;
it would only need to provide the same small evaluator surface with
the same bit-exact contract.

## Requirements

- Rust 1.86 or newer (stable), via [rustup](https://rustup.rs).
- No other system dependencies.

## Build and test

```sh
git clone https://github.com/ArpiagWork/HYPERMATS.git
cd HYPERMATS
cargo build --release
cargo test --release
```

## Usage

Analyze a Rust source tree (one or more `name=path` arguments):

```sh
cargo run --release -- sample=examples/sample/src
cargo run --release -- mycrate=path/to/mycrate/src
```

Options: `--tol <f64>` (approximation tolerance),
`--uso <n>` (expected number of evaluations, for amortization),
`--bench <file.rs>` (write a benchmark harness for the improvements
found).

Output reports, per repository: files and functions scanned,
candidate and extracted expressions, directed-synthesis and
approximation attempts, accepted improvements with their cost
before/after, maximum relative error, search size, and HGV
reachability/materiality fields — plus rejected candidates with
reasons. Abstentions are reported, not hidden.

Analyze the production reachability of one function:

```sh
cargo run --release --example hgv_analizar -- path/to/repo function_name
```

## Demonstrated results and methodology

In large-scale scans over dozens of unknown crates, the dominant
material class found was real `f64` fractional/integer `powf` calls
that LLVM/libm do not lower to products or square roots (for example
`x.powf(1.5)` → `x * x.sqrt()`), plus `libm::pow` and inverse-`hypot`
cases. Improvements were validated integrally: production-path
reachability, end-to-end timing against the original code, precision
against independent references, the original test suites, and
adversarial numerical checks.

Honest limits of that evidence: several early pull requests based on
isolated-function ratios were later re-audited with HGV and none was
demonstrated material at the integral level, because the integral
fraction had not been measured; one was closed by its maintainer
because the optimized function was vestigial. That rejection is now
a permanent regression test. Recent unknown-repository cohorts
yielded 0 material improvements, with admission/extraction (tuples,
macros, helpers, composite types) as the main bottleneck — not
synthesis or certification.

## Limitations

- Extraction admits a minority of candidate functions in typical
  crates; complex control flow, macros, and composite types often
  abstain.
- Materiality requires a measured integral fraction; HYPERMATS does
  not claim it from microbenchmarks alone.
- **Certification is disabled in 0.2.1.** The exact normal-form
  certifier contained non-exact rewrites (for example `log2(x)` via
  the approximate `f64` constant `LN_2`, and cancellation without the
  required nonzero obligations); the epsilon and level-A interval
  certifiers used bounds and a libm ULP assumption that are not
  guaranteed. They now always abstain. Reformulations that are still
  reported rest on dense/adversarial experimental validation, not on
  a mathematical proof. Black-box functions cannot be certified from
  finite samples in any case.
- Analysis is by name, without full type/trait resolution; ambiguous
  reachability is reported as unknown rather than guessed.
- The internal evaluator is scalar; it favors bit-exactness over
  SIMD throughput.

## Roadmap

- Wider admission/extraction for container functions.
- Adaptive synthesis budgets so wider search does not raise integral
  discovery cost on repositories where it finds nothing.
- Measured integral-impact collection to complete HGV materiality.
- Optional external accelerator behind the evaluator surface.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). Correctness first: no
certificate may be re-enabled without a soundness argument that
covers every rewrite/bound and its floating-point assumptions;
adversarial verification,
and measured integral impact — with negative results reported.

## License and authorship

HYPERMATS is authored by ARPIAG and licensed under the
[Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for third-party
attribution.
