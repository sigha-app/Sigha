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

## What this page does not cover

The Euclidean series (`74963499` through `d1d6b515`, rebased as `85291e5ba` through
`1d86c2ef8`) arrived from `agent-01M9RAV9KYSNNJGNMP8AVD7V60` with its trailers
intact, and the gate data that series needed was added in `854c5a48c` by the merge
gate. Neither is listed here because neither is missing a record.
