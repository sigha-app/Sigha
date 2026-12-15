# Routes measured for the shear transport, and what each one cost

Its facts are carried in the one library page, `docs/burhan-library.md`, section *The routes, measured against each other*. The long form stays here.

The identity under test is the one the reduction needs: a shear does not change
what a form represents.

    a(x + qy)^2 + b(x + qy)y + c y^2  =  ax^2 + (b + 2aq)xy + (c + bq + aq^2)y^2

Everything below was measured on that identity, with the two sides built by the
kernel's own `evaluate` and `shear`. Nothing here is an estimate; where an
estimate was also read off, it is named as one.

Every number is a kernel step count, a peak resident set, or both. The shape the
number was measured on is written beside it.

## The routes

| # | route | shape | steps | peak | verdict |
|---|-------|-------|-------|------|---------|
| 1 | normal form, 6 integers | `evaluate`/`shear`, `prove::sum_equal` | 1,539,541 | 1.81 GB | proves; over the step budget and over memory |
| 2 | normal form, 5 integers (`c` dropped) | `evaluate`/`shear`, `ring_nf` | 1,301,702 | 1,405 MB | proves; −15% steps, −22% memory |
| 3 | arithmetic decomposition (determinant product) | one piece, 8 variables | 397,700 | 334 MB | the whole identity is over a million; refused |
| 4 | partitions, sides built by hand | two six-monomial sums | 297,292 | 798 MB | **not a valid measurement**: the hand-built side was wrong (a swapped `y` index) |
| 5 | partitions, sides from the kernel | 96 monomials a side | ≈1,992,624 | > 1 GB a side | one side collected (761,440), the other ran out of memory |
| 6 | 30 direct merges | 96 monomials, no sorting | 0 merges performed | 130 MB | **refuted by measurement**: 0 of 30 like pairs are adjacent |
| 7 | monomial → coefficient map | not measured | — | — | candidate |
| 8 | exponent vector (prime factors) | not measured | — | — | candidate; moves the cost to the one factorisation, which needs `gcd`, and there is none |

Route 6's parts, each measured on the same side: `expand` 224,523 · the
per-monomial shape pass 131,264 · the sort and the merges 405,653 · one merge
699. Direct merging with no sorting merges nothing, because every duplicate is
separated from its twin.

## The same state on `t2::polynomial`

The state in route 5 was measured again on the tree that carries `t2`: the same
two sides, built by the same `evaluate` and `shear` - `gauss.rs` is not in this
tree, so `crates/burhan/examples/measure_shear_t2.rs` carries the builder that
tree had - and the check that it is the same state is the expansion: 96
monomials a side, 66 distinct, 30 runs of like terms, on both sides.
`cargo run --release -p burhan --example measure_shear_t2 -- shape`, `-- lhs`,
`-- rhs`, `-- prove`.

| state | route | `steps()` | `occurrences()` | tree |
|-------|-------|-----------|-----------------|------|
| 96 monomials, left side | `t2::polynomial` | 401,553 | 401,579 | `a536fcac` |
| 96 monomials, right side | `t2::polynomial` | 396,518 | 396,544 | `a536fcac` |
| the identity: both sides and the `trans` between them | `t2::polynomial` | 798,125 | 798,125 | `a536fcac` |

`steps()` is `Thm::steps`, one record each; `occurrences()` is
`Thm::occurrences`, a lemma once per use. Both are written down because they
differ on these derivations, and a number is only comparable to one read off the
same counter. The two normal forms are one term of 66 summands, so the identity
closes. One side per process: 27 MB and 25 MB peak, 1.2 s each.

Routes 1 and 5 cannot be measured on this tree. `prove::sum_equal` and
`ring::collect_side`, the two functions those numbers came from, were removed in
`a19ab833` ("burhan: ring is gone, and the proofs that leaned on it with it").
`t2::polynomial` is the successor of route 5's stages on this state - the
distribution, the per-monomial product form, the sort and the merge into one
coefficient - so 401,553 and 396,518 are what those 96 monomials cost here, not
the 761,440: the pipeline that produced 761,440 is not in this tree.

## What the table establishes about the engine

- `collect_side` on 96 monomials collecting into 66 costs 761,440 steps and
  1,047 MB, and 405,653 of that is reordering and merging.
- `PROOF_BUDGET` = 500,000 is a memory guard, not a mathematical bound. "2.6×
  over the budget" is not "2.6× away from the best possible proof".
- Memory is not a function of the step count: 140,296 steps took 16 MB and
  99,564 steps took 171 MB.
- `estimate` is wrong in both directions: −68%, −36%, −2.77×, +10%.
- `canonical_key` did not fold numerals, and that was recorded here as a
  fragility rather than a reachable defect. That reading was optimistic: it was
  reached twice in one day, `2 * 2` against `4` inside `(2a - b)^2` and the
  repeated terms `2x + 2x` against `4x`. It is a reachable defect with a price,
  not a fragility. `2 * (2 * x)` against `4 * x` proves, 509 steps through
  `ring_nf`.
- Folding numerals is not the lever it looks like. `linear_step_z` went 69,519 to
  69,523 (+4) when the fold was added, because the whole loop is variables. The
  lever was the order the sums are built in: merging instead of inserting took
  the same loop to 47,015, 32.7% down.
- Folding numerals is not free either. After `2 * 2` to `4` and `2 + 2` to `4`,
  the three loops cost +196, +52 and +48 steps (0.3% to 0.7%). Small, and not
  zero.
- The partitions route did not collect like terms: `x + x` against `2 * x` was
  refused there and proved by `ring_nf` in 712 steps, and that was the recorded
  gap that stopped route 5 from matching anything. `t2.rs` closes it: equal
  monomials merge into one coefficient, so `x + x` and `2 * x` are one key.

## The floor for one part

A written model of what one kernel step can do, and then what it costs. The first
version of this model was wrong, and the measurement is what showed it.

The model: one rule instance at one position; the only rules that change the
order of summands are the adjacent exchange and associativity; two like terms are
added only once associativity has made them siblings; a merge must at least add
two numerals. That model gives 2,049 steps for this list - 1,989 crossings plus
one associativity and one numeral step per merge - and the route pays 405,653,
which reads as 198 times the floor.

The model assumed one adjacent exchange is one step. It is not. Measured on the
same engine, inserting one term into a sorted sum by adjacent exchanges alone:

| k (terms already in the map) | insert at the front | at the middle | at the end |
|---|---|---|---|
| 1 | 42 | - | 42 |
| 10 | 105 | 541 | 1,068 |
| 50 | 105 | 3,201 | 7,588 |
| 95 | 105 | 7,051 | 18,748 |

One exchange in a long right-nested sum costs 105 steps, because the swap rule is
an associativity chain plus a congruence lift, not a single rewrite. The floor
recomputed on the real cost: inserting the 96 monomials in the order `expand`
writes them into a sorted map takes 936 exchange positions, so 936 x 105 = 98,280,
plus 30 merges at 699 = 20,970, for **119,250**. The route pays 405,653, so it is
**3.4 times the floor**, not 198.

Unioning two sorted maps of disjoint keys, measured: n=2 gives 360 steps, n=4
1,696, n=8 7,488, n=16 34,240 - about 134 n^2, so a union is quadratic in the
number of keys and must not be done repeatedly on a growing map.

What that leaves for the monomial-to-coefficient map route, as an arithmetic
combination of these measured primitives and not as a measured total: one side is
224,523 to expand plus about 119,250 to build and merge, so about 343,773, and two
sides about 687,546. That is still over the 500,000 guard, and the guard is a
memory guard rather than a mathematical bound.

The model bounds a proof that reorders and merges this list. It does not bound a
proof that never builds the list.

Every number in this table was measured on a named form. A number without its
shape is not a number.
