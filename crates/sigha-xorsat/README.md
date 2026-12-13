# sigha-xorsat

A CDCL SAT solver with native XOR constraints and Gauss-Jordan elimination, and
the reduced-round SHA-256 encoder it was measured on. Imported from the tunnel
project's `xorsat` tree (30 November - 1 December 2026), std only, no dependency
of any kind.

## What was changed, and what was not

The import changes no behaviour. Six of the seven imported files are byte
identical to the originals (`cdcl.rs`, `dimacs.rs`, `inproc.rs`, `prior.rs`,
`sha.rs`, `xor.rs`). `bench.rs` differs in two lines: it called `crate::meta_read`
and `crate::config_from_name`, which lived in the binary, and they are
`crate::meta::*` now. `src/bin/xorsat.rs` is the original `main.rs` with its
`mod` block replaced by a `use`, and with the four items that became `src/meta.rs`
taken out.

## Two corrections to what this crate looks like from outside

**`prior.rs` is not an experiment file.** It is 8,782 lines and it looks like a
scratch harness, and it is not: it is the VSIDS activity prior measured on the r17
encoding - 8,769 entries over 21,887 variables - and `cdcl.rs:360` applies it when
the instance has exactly that many variables. Dropping it as "the harness" would
have changed the search on the one instance family the measurements are about.

**`bench.rs` is not a benchmark harness in the throwaway sense.** It runs the same
instances against kissat, splr and CryptoMiniSat, and it verifies every SAT model
twice: once against the formula, and once by re-hashing the planted message
through the reference implementation. That is the check that makes a `sha-ok`
claim mean something, so it travels with the solver.

## Lints

`#![allow(clippy::all)]`, `dead_code`, `unused_*` and `unsafe_code` are allowed at
the crate root. The imported source indexes trails and arenas by invariant, panics
on a DIMACS file it cannot parse, and unwraps a `Result` it has just proved is
`Ok`. Making 12,000 lines satisfy this tree's per-crate denies is a rewrite whose
behaviour is the thing being kept; the allows keep the counts in `gates/`
measuring the code this tree wrote.

`prof` is declared as a feature because `cdcl.rs` gates its phase timers on it,
and an undeclared `cfg` is 23 warnings against a pin of 0.

## Known debt

84 narrowing casts in the imported source carry `pending:` rows in
`gates/laws/casts.txt`: a length or an arena offset held in a `u32` with nothing
that refuses an arena past 2^32 entries, a tuning parameter parsed as `f64` and
truncated, a literal index printed as `i32`. They are rows saying what is
missing, not claims that the cast is safe. The legacy count did not move.

## Build and run

    cargo build -p sigha-xorsat --offline
    ./target/debug/xorsat selftest --n 200
    ./target/debug/xorsat gen --out inst --rounds 16,17,18 --config base
    ./target/debug/xorsat solve --file inst/base_17.x.cnf --timeout 60 --meta inst/base_17.meta
