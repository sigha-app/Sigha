# rutrix

A CPU inference and training engine in Rust, with the proof library it is checked against.

## What is in here

- `crates/rutrix` - the engine: f32 GEMM and Q4 kernels, a Qwen2.5-0.5B forward pass, a
  tokenizer, and a small training engine with a growing network. No dependencies.
- `crates/burhan` - the proof library and its kernel: definitions, theorems, shapes.
- `crates/burhan-parse` - the parser the library's scripts are read with.
- `crates/rutrix-base`, `-text`, `-json`, `-hash`, `-compress`, `-base64`, `-formats`,
  `-model`, `-scene`, `-guardmax` - the pieces the rest stands on.
- `crates/xtask` and `gates/` - the checks. `docs/` says what they mean.

## One command

```
cargo test --workspace
```

The gates run in CI on every push and pull request.
