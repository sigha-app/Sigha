# What abstraction costs here, measured once

One identity, two routes, the same tree, the same kernel rules.

The identity is the multiplicativity of the Eisenstein norm on the integer carrier:

    (a*a + 3*(b*b)) * (c*c + 3*(d*d)) = (a*c - 3*b*d)^2 + 3*(a*d + b*c)^2

written as a `ZEq` between the two pairs, with no hypothesis and no `Exists`.

## The two routes

**Specialised.** `norm_mul_z` in `eisenstein.rs` closes it through the lemmas that were
written for it: `brahma` (5384), `six_is_k_products` (1927), `pull_nine_at` (711),
`k_times_three` (375), `twice_three` (219), and the mirror family behind them. Every
numeral and every factor order the normaliser cannot see is written into a lemma of its
own.

**General.** `expand_all` on both sides and then `same_terms_flat`, with no custom
arithmetic lemma at all.

## The numbers

Measured on `4d434d22`, `Thm::steps()` and `Thm::occurrences()`:

| route | steps | occurrences |
|---|---|---|
| specialised (`norm_mul_z`) | **7,638** | **29,370** |
| general (`expand_all` + `same_terms_flat`) | **24,809** | **24,809** |

**The two counters disagree about which route is cheaper, and neither is wrong.**
By distinct steps the specialised route costs 3.25x less. By occurrences, which is the
counter `gates/catalogue.tsv` pins, the general route costs 1.18x less, because the
specialised proof reaches the same sub-proofs again and again and the general one does
not.

The general route is stated with the terms written so the comparison can see them:
`6abcd` as `3abcd + 3abcd` and `9(bd)^2` as `(3*3)(bd)^2`. Written the way the tree
states the identity (`6abcd`, `9(bd)^2`) it does not close at all.

## What the general route needs and does not have

The normaliser compares multisets of monomials. Two gaps stand between it and the
identity as written:

1. **Literal folding** — `3*3` and `9` are different leaves. `eval_lit` folds one in a
   single step and is already a kernel rule; `same_terms_flat` does not call it.
2. **Collecting like terms** — `3x + 3x` and `6x` are different monomials. Nothing in
   the tree collects them; `same_terms_flat` reorders a flat sum and stops.

Measured: with gap 1 closed and gap 2 open the two sides still differ (5 monomials
against 6, `6abcd` against `3abcd + 3abcd`). With both closed they are equal. Gap 1 is
one kernel step away. Gap 2 is what `ring::same_sum` did, and `ring.rs` (1623 lines) was
deleted in `a19ab833`.

Closing gap 1 alone would leave `pull_nine_at` (711) and `k_times_three` (375) with no
callers, 1086 steps of 1,299,968, about 0.08%. Closing both would leave the whole
norm-multiplicativity family without callers, because every one of those lemmas is used
only inside `eisenstein.rs` by that family.

## The finding

Specialised lemmas buy fewer steps and more code; a general normaliser buys fewer lemmas
and more steps. Deleting `ring` was not a mistake: it chose one side of a trade that
nobody had the numbers for at the time. The difference between the two routes for this
identity is what abstraction costs in this calculus.

Two numbers for the same identity by two routes are never put in one table without
saying which route each is, and "the general route is more expensive" always carries
"than what" and which counter.
