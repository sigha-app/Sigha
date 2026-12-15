# Branches, and what each one came to

Its facts are carried in the one library page, `docs/burhan-library.md`, section *Branches, and what each one came to*. The long form stays here.

Every branch ends in one of two ways: it lands on `main`, or it is archived with
its number here. A branch that is neither is work nobody can account for.

The verdict is not an opinion: a branch is **superseded** when `main` already
carries what it was for, **landed** when its commits are in `main`'s history, and
**measured** when its content is a number in a document rather than code.

| branch | sha | commits | verdict | why |
| --- | --- | --- | --- | --- |
| `wip/normmul2` | the commit "measure: print the counter, both of them" | 16 | superseded | Its `measure.rs` is older than the one on `main` (232 lines against 240: `main` carries seven more rows and the `law!(catchall)` arm this branch lacks), and its `examples/measure_normmul.rs` is byte-identical to `main`'s. What it did add is `eisenstein::self_double`, `x + x = 2*x`, carried over in `a76a4f4f38` with its test. The rest of the branch is an alternative history: the commit "eisenstein: the tie lane comes out" deletes 375 lines of `eisenstein.rs` that `main` now uses in three files. |
| `backup/main-before-author-fix` | the commit "eisenstein: the norm is anisotropic - the area form of Z[ome" | 22 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `lane/burhan-sharp-third-5` | `c999cebe` | 27 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `lane/t2-catchall` | the commit "t2: the eight arms that answer for a shape they do not know" | 4 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `lane/tensor-layer` | `3ca2f0b6` | 28 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `lane/three-regions` | `6f0c2556` | 30 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `lane/triangle-route` | `8a363efb` | 29 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `lane/z-add-zero-2` | the commit "z: adding zero leaves the integer alone, 21 steps" | 2 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `lane/z-ring-4` | the commit "docs: the code map measured on this tree, not on the one the" | 3 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `tool/build-stamp-workspace` | `3dba6a0c` | 2 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `tool/head-step-zero-mul` | `4e609dad` | 20 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `tool/laws-catchall-rule` | the commit "formats: `identify`'s catchall is declared, and it was never" | 24 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `tool/recorded-trans` | `90d3fab2` | 9 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/abstraction-cost` | `2cbb942a` | 14 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/abstraction-cost-2` | `6b1009db` | 15 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/abstraction-cost-3` | the commit "docs: name the third application, settle the count in place," | 17 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/burhan-normmulz` | `6de883d3` | 2 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/burhan-t2-probe` | the commit "z: the product is associative, with a flatten that moves fac" | 13 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/burhan-t2-probe-da51` | the commit "kernel-traps: a term count is not a leaf count" | 8 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/burhan-uncond` | `2971c9ce` | 1 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/normmul-mirrors` | the commit "eisenstein: the catalogue rows for the mirror lemmas, and fo" | 3 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/normmul-z` | the commit "eisenstein: register norm_mul_z and six_is_k_products, and t" | 3 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
| `wip/normmul2-merge` | the commit "measure: transform_pair goes, transform_statement takes the" | 3 | superseded | No function in `crates/burhan/src` that `main` lacks: what it adds is either already in `main`'s history or an older edit of the same functions. Archived, not merged. |
