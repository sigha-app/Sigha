# Branches, and what each one came to

Every branch ends in one of two ways: it lands on `main`, or it is archived with
its number here. A branch that is neither is work nobody can account for.

The verdict is not an opinion: a branch is **superseded** when `main` already
carries what it was for, **landed** when its commits are in `main`'s history, and
**measured** when its content is a number in a document rather than code.

| branch | sha | commits | verdict | why |
| --- | --- | --- | --- | --- |
| `wip/normmul2` | `dae2ed2ba6` | 16 | superseded | Its `measure.rs` is older than the one on `main` (232 lines against 240: `main` carries seven more rows and the `law!(catchall)` arm this branch lacks), and its `examples/measure_normmul.rs` is byte-identical to `main`'s. What it did add is `eisenstein::self_double`, `x + x = 2*x`, carried over in `a76a4f4f38` with its test. The rest of the branch is an alternative history: `cddf940dfb` deletes 375 lines of `eisenstein.rs` that `main` now uses in three files. |
