# Provenance: who built the commits that carry no trailers

Every commit this repository hands over names its checker and its lane in
`Checked-by:` and `Lane:`. Three commits on main do not, and they are not going to
be rewritten to add them: rewriting history to correct a message breaks every
branch built on it, and the commits are correct code with an incomplete message.

This page is the record the trailers would have carried. It is not a substitute for
the trailers on new work; it is what the tree says about the work that arrived
without them.

## `eisenstein`: the bilinear algorithm (landed 15 December 2026)

Three commits, built by the task agent `agent-01M9VGZGC78M642JFV09K98YR5` on
`lane/mu-three-upper-v2` and landed on main by the merge gate after the eight gates
passed on the rebased tree:

| commit | subject |
|---|---|
| `5c1e7a28e` | `eisenstein: the bilinear algorithm, as a proposition` |
| `a01db491f` | `eisenstein: the definition binds twelve naturals per term` |
| `d9abe2939` | `eisenstein: the product is three products, as the definition counts them` |

The gate results for the tree that landed, `d9abe2939`: `laws`, `matrix` (0
failures), `graph`, `checks-wired`, `claims`, `contracts`, `warnings` (0 across 29
packages), `casts` (1641 of 1641), `tables` (7 of 7), and `catalogue` — 279
theorems in 23 modules, 2791395 occurrences. The pin rose on `emittable`, 216 to
217, in the branch's own commit and for the reason that commit names: the new
theorem carries a derivation the recorder can write.

## `0931ef1ec`: a message that named a module the tree does not have

`0931ef1ec` ("library: the page regenerated on the element-to-region tree") says the module
`element-to-region` adds four theorems. No module carries that name: `catalogue::MODULES`
holds twenty-three and none of them is this, and `git grep element-to-region` over `crates/`
and `docs/` returns nothing. `element_to_region` is not on main either - the page lists it
under "Written, not on main yet".

The four theorems are in `eisenstein.rs`, registered in `derived()`: `norm_sum_of_two`,
`norm_sum_of_two_grows`, `norm_sum_of_two_mixed`, and `norm_z_zero_signed`. The numbers on
the page and in the tree are right; the name in the message is not. It is recorded here and
not rewritten, because main is not rewritten.

The rule that follows from it: a commit message that names a module checks the name against
`catalogue::MODULES` in the same tree before it is written.

## The triangle lane: two commits written before the trailer rule

The lane opened its work on `4d7851373` and wrote these two commits before `Base:` and `Gates:`
were required. They were rebased onto `92dffa822`, which is the base the table names - the main
each commit was actually built on after the rebase, not the one the lane started from. They are
recorded here rather than rewritten, and the gates for the tree that lands are on the commit
that carries this file.

| commit | base | subject |
|---|---|---|
| `c2eb413a3` | `92dffa822` | lattice: the builder stops computing the answer for D(1, omega) |
| `dfd4508cd` | `92dffa822` | lattice: the triangle law, the polarisation and Pythagoras over Z[omega] |

## The at-close lane: the commits written before the trailer rule

These commits came from the at-close lane, written before `Base:` and `Gates:` were required of
a lane commit. They are listed here rather than rewritten: the gates ran once, on the tip of the
series, and a `Gates:` line on each would claim a separate run that never happened. The base
column names the main each commit was actually built on.

The gates for the tree that lands are on the merge commit that carries this file, and the
`Covers:` line names every sha below, so `prepush` and `git-identity --trailers` read the record
instead of refusing the series.

| commit | base | subject |
|---|---|---|
| `585741232` | `d9abe2939` | matrix: `bubble` re-hashes, and twelve proofs moved through it |
| `6f6a9edaa` | `d9abe2939` | sum: `bubble` moves the atom all the way, and twelve more theorems close |
| `b3909dfb6` | `d9abe2939` | matrix: `goal_tactics` re-hashes for the hole, and no proof moved |
| `551450032` | `d9abe2939` | exists_hole: the existential becomes a smaller goal at a named place, and 44 stops now carry that place |
| `858a926bc` | `d9abe2939` | matrix: `goal_tactics` re-hashes, and one theorem moved through it |
| `69479adb1` | `d9abe2939` | exists: a witness the goal already carries closes one existential, and the other twenty are named |
| `1223af0d1` | `d9abe2939` | matrix: `attempt_in` re-hashes again, and no proof moved this time |
| `bc2fea48e` | `d9abe2939` | attempt: the second tactic list is gone, so the two layers cannot drift apart in silence |
| `655cc9733` | `d9abe2939` | matrix: the two tactic lists re-hash, and this time proofs did move |
| `e0bb6c921` | `d9abe2939` | sum_norm: the normaliser answers `None` where it cannot normalise, and four theorems close |
| `8f99987c2` | `d9abe2939` | docs: where a catchall declaration goes, and why the failure text can point the wrong way |
| `af140e28f` | `d9abe2939` | attempt: the test that stops binds no `scope`, so it stops binding one |
| `f02dd5d6e` | `d9abe2939` | matrix: the two tactics helpers the laws fix rewrote re-hash, and no proof moved |
| `4a68e9af2` | `d9abe2939` | sum: the normaliser reads its result off a proof instead of sorting twice |
| `d015cc915` | `d9abe2939` | laws: the catchall declaration belongs in the arm that answers `None`, not in the named one |
| `171c1c8c9` | `d9abe2939` | catalogue: the builders pin falls 14 -> 5, because the 14 was measured against a stale helpers file |
| `697efdb7e` | `d9abe2939` | attempt: a sum in the other order closes, and the normaliser is named as the next step |
| `2806f1721` | `f8b1a6bba` | attempt: the integer equality gets an entry, and two theorems come with it |
| `0eda23d5c` | `f8b1a6bba` | attempt: the 281 stops sorted by the reason they stopped |
| `b22943fc1` | `f8b1a6bba` | attempt: conversion measured against the plain matcher, and it buys nothing here |
| `8567ea0b4` | `f8b1a6bba` | attempt: the goal carries the position it is posed at, and the answer prints it |
| `0522425a2` | `f8b1a6bba` | attempt: the stops that left a scope, and whether conversion would have closed them |
| `1ed5f9792` | `f8b1a6bba` | attempt: the layer measured on the library, and a build that refuses is not a crash |
| `406319063` | `f8b1a6bba` | attempt: a hypothesis carries the theorem that put it in scope |
| `eb0401b24` | `f8b1a6bba` | attempt: the conjunction split, and a close that has to be a proof of the goal |
| `33e59087a` | `f8b1a6bba` | attempt: the tactic list is written down, and a goal gets an answer |
| `ee2377423` | `f8b1a6bba` | tiff: the module takes its rules from the recorder, and the ceiling closes |
| `811a67b22` | `f8b1a6bba` | bounds: the module takes its rules from the recorder, and divmod_bounds closes |
| `ef77b0531` | `f8b1a6bba` | kraft: the induction is recorded, and its twenty-nine theorems stop being a gap |
| `729a01306` | `f8b1a6bba` | matrix: peano's derived() carries one more theorem, so its helper row moves |
| `5f9955e94` | `f8b1a6bba` | catalogue: no_zero_factor_all was in the builder pile, and it is a theorem the index does not see |
| `dd3ab13f9` | `f8b1a6bba` | catalogue: the unregistered number is a defect pile and an expected pile, not one number |
| `51bd1df23` | `f8b1a6bba` | xtask: the scan reads pub(crate) fn, and seven builders come out of hiding |
| `b362d1846` | `f8b1a6bba` | recorder: a step can carry a label per premise, and nothing else moves |
| `dbc8188f7` | `f8b1a6bba` | recorder: subst_eq gets a wrapper, and the six c3 holes close |
| `47f2e0fc7` | `f8b1a6bba` | burhan: data.rs stops calling the kernel's rules directly |
| `d1feab2ef` | `f8b1a6bba` | burhan: bits.rs stops importing the kernel's rules |
| `afd3bb1c5` | `f8b1a6bba` | catalogue: a use count and a step count do not print alike |
| `5fa92aaf0` | `f8b1a6bba` | burhan: pow.rs stops importing the kernel's rules |
| `f32c90b20` | `f8b1a6bba` | catalogue: six proved theorems were outside the index |
| `4b9b98f42` | `f8b1a6bba` | q is not a route: coordinate_division leaves the tree |
| `2f8f931c2` | `f8b1a6bba` | burhan: one order for binder lists, a hypothesis any rule can take, a witness |
| `6f7b31838` | `f8b1a6bba` | burhan: five theorems, five script attempts, and where each one stopped |
| `bccc09d55` | `f8b1a6bba` | burhan: the binder names live in one place, and `wrap!` closes a chain by name |
| `f8fd5504c` | `f8b1a6bba` | burhan: `coordinate_division` is the script |

## What this page does not cover

The Euclidean series (`74963499` through `d1d6b515`, rebased as `85291e5ba` through
`1d86c2ef8`) arrived from `agent-01M9RAV9KYSNNJGNMP8AVD7V60` with its trailers
intact, and the gate data that series needed was added in `854c5a48c` by the merge
gate. Neither is listed here because neither is missing a record.
