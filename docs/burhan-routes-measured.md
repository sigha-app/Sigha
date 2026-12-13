# Routes measured for the shear transport, and what each one cost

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

## What the table establishes about the engine

- `collect_side` on 96 monomials collecting into 66 costs 761,440 steps and
  1,047 MB, and 405,653 of that is reordering and merging.
- `PROOF_BUDGET` = 500,000 is a memory guard, not a mathematical bound. "2.6×
  over the budget" is not "2.6× away from the best possible proof".
- Memory is not a function of the step count: 140,296 steps took 16 MB and
  99,564 steps took 171 MB.
- `estimate` is wrong in both directions: −68%, −36%, −2.77×, +10%.
- `canonical_key` does not fold numerals, but `expand` folds them first, so the
  gap is a fragility, not a reachable defect. `2 * (2 * x)` against `4 * x`
  proves, 509 steps through `ring_nf`.
- The partitions route does not collect like terms: `x + x` against `2 * x` is
  refused there and proved by `ring_nf` in 712 steps. This is the recorded gap
  that stops route 5 from matching anything.

## The floor for one part

A written model of what one kernel step can do: one rule instance at one
position; the only rules that change the order of summands are the adjacent
exchange and associativity, so a term moves past one neighbour per step; two like
terms are added only once associativity has made them siblings; a merge must at
least add two numerals.

On the measured key sequence of the 96 monomials, grouping equal keys needs 1,989
adjacent exchanges. With one associativity and one numeral step per merge the
floor is 1,989 + 30 + 30 = 2,049 steps. The route pays 405,653 for that part, 198
times the floor.

The model bounds a proof that reorders and merges this list. It does not bound a
proof that never builds the list.

Every number in this table was measured on a named form. A number without its
shape is not a number.
