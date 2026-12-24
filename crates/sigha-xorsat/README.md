# sigha-xorsat

A CDCL SAT solver with native XOR constraints and Gauss-Jordan elimination.
Imported from the `xorsat` tree (30 November - 1 December 2026), std only, no
dependency of any kind.

## What was changed, and what was not

The import changes no behaviour. `cdcl.rs`, `dimacs.rs`, `inproc.rs` and
`xor.rs` are byte identical to the originals, apart from one block removed from
`cdcl.rs` (below). `src/bin/xorsat.rs` is the original `main.rs` with its `mod`
block replaced by a `use`.

## What is not here

The encoder this solver was first measured on, and the files that existed only
to describe its instances, are gone: `sha.rs`, `bench.rs`, `prior.rs` and
`meta.rs`. With them went the `gen` and `bench` subcommands, the `--meta` flag,
and the built-in activity prior in `cdcl.rs` (a bump table measured on one
instance family, applied when the variable count matched). What is left is a
general solver: `solve` on a DIMACS file, `selftest` against brute force, and
`rup` for checking a lemma stream. `selftest` now verifies a model against the
formula itself, so a SAT answer is checked by the thing that has to hold.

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

80 narrowing casts in the imported source carry `pending:` rows in
`gates/laws/casts.txt`: a length or an arena offset held in a `u32` with nothing
that refuses an arena past 2^32 entries, a tuning parameter parsed as `f64` and
truncated, a literal index printed as `i32`. They are rows saying what is
missing, not claims that the cast is safe.

## Build and run

    cargo build -p sigha-xorsat --offline
    ./target/debug/xorsat selftest --n 200
    ./target/debug/xorsat solve --file instance.cnf --timeout 60
