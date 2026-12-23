# rutrix

A CPU inference and training engine in Rust, with the proof library it is checked against.

## What is in here

- `crates/burhan` - the proof library and its kernel: definitions, theorems, shapes.
- `crates/burhan-parse` - the parser the library's scripts are read with.
- `crates/rutrix-base`, `-json`, `-hash`, `-base64`, `-model`, `-axml`, `-guardmax` -
  the pieces the rest stands on.
- `crates/model` - the model itself, in the integers and in `Z[w]`: one forward pass over the
  seven operations, and the binary that walks it. No float anywhere.
- `crates/rutrix-int` - a 64x32 finite automaton whose row weights are exact: a row's
  probability is its weight over the row's sum, reduced by the gcd, so the fractions sum
  to one. Outside the transformer path.
- `crates/xtask` and `gates/` - the checks. `docs/` says what they mean.

## One command

```
cargo test --workspace
```

The gates run in CI on every push and pull request.
