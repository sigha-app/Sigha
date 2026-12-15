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
| `bef6b8c3e` | `eisenstein: the bilinear algorithm, as a proposition` |
| `6fc8ccafb` | `eisenstein: the definition binds twelve naturals per term` |
| `23d0e666e` | `eisenstein: the product is three products, as the definition counts them` |

The gate results for the tree that landed, `23d0e666e`: `laws`, `matrix` (0
failures), `graph`, `checks-wired`, `claims`, `contracts`, `warnings` (0 across 29
packages), `casts` (1641 of 1641), `tables` (7 of 7), and `catalogue` — 279
theorems in 23 modules, 2791395 occurrences. The pin rose on `emittable`, 216 to
217, in the branch's own commit and for the reason that commit names: the new
theorem carries a derivation the recorder can write.

## `b66c0e282`: a message that named a module the tree does not have

`b66c0e282` ("library: the page regenerated on the element-to-region tree") says the module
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

The lane opened its work on `a77d672ea` and wrote these two commits before `Base:` and `Gates:`
were required. They were rebased onto `6d9be089a`, which is the base the table names - the main
each commit was actually built on after the rebase, not the one the lane started from. They are
recorded here rather than rewritten, and the gates for the tree that lands are on the commit
that carries this file.

| commit | base | subject |
|---|---|---|
| `d87d83a43` | `6d9be089a` | lattice: the builder stops computing the answer for D(1, omega) |
| `cea86d133` | `6d9be089a` | lattice: the triangle law, the polarisation and Pythagoras over Z[omega] |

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
| `bc673f3d1` | `23d0e666e` | matrix: `bubble` re-hashes, and twelve proofs moved through it |
| `ee36fc54b` | `23d0e666e` | sum: `bubble` moves the atom all the way, and twelve more theorems close |
| `3356a4e53` | `23d0e666e` | matrix: `goal_tactics` re-hashes for the hole, and no proof moved |
| `70187c75b` | `23d0e666e` | exists_hole: the existential becomes a smaller goal at a named place, and 44 stops now carry that place |
| `46e641ae9` | `23d0e666e` | matrix: `goal_tactics` re-hashes, and one theorem moved through it |
| `ef42c6510` | `23d0e666e` | exists: a witness the goal already carries closes one existential, and the other twenty are named |
| `6c69bc78f` | `23d0e666e` | matrix: `attempt_in` re-hashes again, and no proof moved this time |
| `c520ad1a0` | `23d0e666e` | attempt: the second tactic list is gone, so the two layers cannot drift apart in silence |
| `b3efab2df` | `23d0e666e` | matrix: the two tactic lists re-hash, and this time proofs did move |
| `f3846f64f` | `23d0e666e` | sum_norm: the normaliser answers `None` where it cannot normalise, and four theorems close |
| `b0d2d52be` | `23d0e666e` | docs: where a catchall declaration goes, and why the failure text can point the wrong way |
| `1c0d9f1d0` | `23d0e666e` | attempt: the test that stops binds no `scope`, so it stops binding one |
| `e7f918c21` | `23d0e666e` | matrix: the two tactics helpers the laws fix rewrote re-hash, and no proof moved |
| `bfb8d03f1` | `23d0e666e` | sum: the normaliser reads its result off a proof instead of sorting twice |
| `f0d214cf6` | `23d0e666e` | laws: the catchall declaration belongs in the arm that answers `None`, not in the named one |
| `9c0a87ebd` | `23d0e666e` | catalogue: the builders pin falls 14 -> 5, because the 14 was measured against a stale helpers file |
| `ea1949fb9` | `23d0e666e` | attempt: a sum in the other order closes, and the normaliser is named as the next step |
| `b3fc9e23d` | `8901caf74` | attempt: the integer equality gets an entry, and two theorems come with it |
| `a1309107d` | `8901caf74` | attempt: the 281 stops sorted by the reason they stopped |
| `8d4e508f8` | `8901caf74` | attempt: conversion measured against the plain matcher, and it buys nothing here |
| `b28467ef0` | `8901caf74` | attempt: the goal carries the position it is posed at, and the answer prints it |
| `7076ca3b3` | `8901caf74` | attempt: the stops that left a scope, and whether conversion would have closed them |
| `dbe60c8dc` | `8901caf74` | attempt: the layer measured on the library, and a build that refuses is not a crash |
| `90b37dd9e` | `8901caf74` | attempt: a hypothesis carries the theorem that put it in scope |
| `13d144cdc` | `8901caf74` | attempt: the conjunction split, and a close that has to be a proof of the goal |
| `901b3789e` | `8901caf74` | attempt: the tactic list is written down, and a goal gets an answer |
| `1b00e77a0` | `8901caf74` | tiff: the module takes its rules from the recorder, and the ceiling closes |
| `33959e709` | `8901caf74` | bounds: the module takes its rules from the recorder, and divmod_bounds closes |
| `c8b1ceeaf` | `8901caf74` | kraft: the induction is recorded, and its twenty-nine theorems stop being a gap |
| `85b459743` | `8901caf74` | matrix: peano's derived() carries one more theorem, so its helper row moves |
| `82bfdddc9` | `8901caf74` | catalogue: no_zero_factor_all was in the builder pile, and it is a theorem the index does not see |
| `1e9dd06d6` | `8901caf74` | catalogue: the unregistered number is a defect pile and an expected pile, not one number |
| `961f5c4dc` | `8901caf74` | xtask: the scan reads pub(crate) fn, and seven builders come out of hiding |
| `3c0cafa8e` | `8901caf74` | recorder: a step can carry a label per premise, and nothing else moves |
| `432d8949a` | `8901caf74` | recorder: subst_eq gets a wrapper, and the six c3 holes close |
| `8f264417b` | `8901caf74` | burhan: data.rs stops calling the kernel's rules directly |
| `28fbc48d8` | `8901caf74` | burhan: bits.rs stops importing the kernel's rules |
| `1dda34fbe` | `8901caf74` | catalogue: a use count and a step count do not print alike |
| `9ca160741` | `8901caf74` | burhan: pow.rs stops importing the kernel's rules |
| `ed857259f` | `8901caf74` | catalogue: six proved theorems were outside the index |
| `10d440e88` | `8901caf74` | q is not a route: coordinate_division leaves the tree |
| `2e518535a` | `8901caf74` | burhan: one order for binder lists, a hypothesis any rule can take, a witness |
| `32bc1200f` | `8901caf74` | burhan: five theorems, five script attempts, and where each one stopped |
| `55a8bf4d1` | `8901caf74` | burhan: the binder names live in one place, and `wrap!` closes a chain by name |
| `e7b8a52a8` | `8901caf74` | burhan: `coordinate_division` is the script |

## What this page does not cover

The Euclidean series (`74963499` through `d1d6b515`, rebased as `ba8c88cb7` through
`22384fc35`) arrived from `agent-01M9RAV9KYSNNJGNMP8AVD7V60` with its trailers
intact, and the gate data that series needed was added in `c51e6108e` by the merge
gate. Neither is listed here because neither is missing a record.
