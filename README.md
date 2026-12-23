# rutrix

A CPU inference and training engine in Rust, with the proof library it is checked against.

## What is in here

- `crates/rutrix` - the engine: f32 GEMM and Q4 kernels, a Qwen2.5-0.5B forward pass, a
  tokenizer, and a small training engine with a growing network. No dependencies.
- `crates/burhan` - the proof library and its kernel: definitions, theorems, shapes.
- `crates/burhan-parse` - the parser the library's scripts are read with.
- `crates/rutrix-base`, `-json`, `-hash`, `-base64`, `-model`, `-axml`, `-guardmax` -
  the pieces the rest stands on.
- `crates/rutrix-fuzz` - the harness that feeds every reader files that lie: one child
  process per input, a reproducer named by the sha256 of the bytes that broke it, and a
  canary that plants a break so that a clean sweep means something.
- `crates/rutrix-int` - a 64x32 finite automaton whose row weights are exact: a row's
  probability is its weight over the row's sum, reduced by the gcd, so the fractions sum
  to one. Outside the transformer path.
- `crates/xtask` and `gates/` - the checks. `docs/` says what they mean.

## One command

```
cargo test --workspace
```

The gates run in CI on every push and pull request.
