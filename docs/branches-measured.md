# Branches, and what each one came to

Its facts are carried in the one library page, `docs/burhan-library.md`, section *Branches, and what each one came to*. The long form stays here.

Every branch ends in one of two ways: it lands on `main`, or it is archived with
its number here. A branch that is neither is work nobody can account for.

The verdict is not an opinion: a branch is **superseded** when `main` already
carries what it was for, **landed** when its commits are in `main`'s history, and
**measured** when its content is a number in a document rather than code.

| branch | sha | commits | verdict | why |
| --- | --- | --- | --- | --- |
| `wip/normmul2` | `dae2ed2ba6` | 16 | superseded | Its `measure.rs` is older than the one on `main` (232 lines against 240: `main` carries seven more rows and the `law!(catchall)` arm this branch lacks), and its `examples/measure_normmul.rs` is byte-identical to `main`'s. What it did add is `eisenstein::self_double`, `x + x = 2*x`, carried over in `a76a4f4f38` with its test. The rest of the branch is an alternative history: `cddf940dfb` deletes 375 lines of `eisenstein.rs` that `main` now uses in three files. |
| `backup/main-before-author-fix` | `b373a74e5b` | 22 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `lane/burhan-sharp-third-5` | `331d39aa04` | 27 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `lane/t2-catchall` | `4ee15d892d` | 4 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `lane/tensor-layer` | `4e98604b3b` | 28 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `lane/three-regions` | `e208d6e521` | 30 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `lane/triangle-route` | `6b7b79754e` | 29 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `lane/z-add-zero-2` | `9180b507fb` | 2 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `lane/z-ring-4` | `f5893b2316` | 3 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `tool/build-stamp-workspace` | `1d3d9c4f0c` | 2 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `tool/head-step-zero-mul` | `75a1c442ce` | 20 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `tool/laws-catchall-rule` | `1fe33acc57` | 24 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `tool/recorded-trans` | `71d43c3792` | 9 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/abstraction-cost` | `0a063e5889` | 14 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/abstraction-cost-2` | `b484647b45` | 15 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/abstraction-cost-3` | `ac45c47f50` | 17 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/burhan-normmulz` | `c287909ded` | 2 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/burhan-t2-probe` | `20ff2c6c46` | 13 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/burhan-t2-probe-da51` | `da51a78916` | 8 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/burhan-uncond` | `5c5f111bd2` | 1 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/normmul-mirrors` | `68ac72463f` | 3 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/normmul-z` | `0ad45e9932` | 3 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/normmul2-merge` | `e9097e718a` | 3 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
