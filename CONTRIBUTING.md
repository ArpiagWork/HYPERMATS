# Contributing to HYPERMATS

Thanks for your interest in HYPERMATS.

## Ground rules

- Rust only; no new runtime dependencies without discussion.
- Correctness first: a candidate formula is only an improvement with
  a claimed proof or error bound, adversarial
  numerical verification, and measured integral impact. Microbenchmark
  ratios alone do not count as material gains.
- Keep changes focused, with tests for new behavior.

## Development

```sh
cargo test --release
cargo fmt --check
cargo run --release -- sample=examples/sample/src
```

## Pull requests

Describe what changed, how it was verified (tests, evidence,
measurements with denominators), and any negative results. Honest
limitations are welcome and expected.
