# What abstraction costs here, measured once

Its facts are carried in the one library page, `docs/burhan-library.md`, section *The routes, measured against each other*. The long form stays here.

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

## Which route is cheaper depends on the counter

Read the table again with the two columns kept apart. They do not agree, and neither of
them is wrong.

- By `steps()` the specialised route is **3.25x cheaper** (7,638 against 24,809).
- By `occurrences()` the general route is **1.18x cheaper** (24,809 against 29,370).
- **`gates/catalogue.tsv` pins `occurrences()`.**

**So under the counter we actually pin by, the general route is the cheaper one.** A
statement that "the specialised route is cheaper" is true of `steps()` and false of the
counter the library is held to, and the two are not a rounding difference in opposite
directions: they are an order flip. The reason is that the specialised proof reaches the
same sub-proofs again and again, which `steps()` counts once and `occurrences()` counts
each time.

There is no single ordering of these two routes. Any table that puts them side by side
without naming the counter is not comparing anything.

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
and more steps. The difference between the two routes for this identity is what
abstraction costs in this calculus.

**By the counter the library is pinned by, deleting `ring` was the wrong side of the
trade, not the right one.** That sentence has a limit and the limit belongs in the same
breath: it is one identity, and the specialised route also pays for its lemma family
elsewhere in the tree, so it does not follow that a general normaliser would be cheaper
for the library as a whole. What follows is narrower and still worth having: for the
identity we can measure both ways, the counter we hold ourselves to prefers the route
that was deleted.

Two numbers for the same identity by two routes are never put in one table without
saying which route each is, and "the general route is more expensive" always carries
"than what" and which counter.

## A count carries its scope, the way a number carries its tree

Not a defect in the library: a trap I fell into while counting the kernel's rules, recorded
because it is the same lesson as the counters above wearing different clothes.

`crates/burhan/README.md:464` says forty-seven rules are trusted, in three lists, and the
lists add up: 24 arithmetic axioms, 20 logic rules, 1 numeral computation, and the 2
inductive rules. Scanning `crates/burhan/src/kernel.rs` for `pub fn ... -> Result<Thm,
Error>` finds **45** (43 written on one line, `ceil_intro` and `induction_on` across
several), and counting only the single-line ones gives **43**. The three numbers are all
true and they are not the same count: the rules are not all in `kernel.rs`.
`divmod_intro`, `divmod_eq` and `divmod_lt` are `pub fn`s in `divmod.rs`, and the README
counts them.

Since this paragraph was written the count was settled by name, and it is **48**: the
README's prose list is short `subst_eq` (`kernel.rs:871`, which ends in `conclude` and is
named among the logic rules by the module comment at `kernel.rs:12`). Issue #515 carries
that.

A count of the rules has to say which scope it counted, exactly as a step count has to say
which tree and which counter. "43 rules" is a count of one file's one-line signatures, and
an enumeration that walks it leaves at least `ceil_intro`, `induction_on`,
`divmod_intro`, `divmod_eq` and `divmod_lt` out of the induction it is trying to make.

## Not implemented and not measured: class-level lower bounds

Everything above is measured. Nothing in this section is. It is recorded here because it
is the one idea from the night of 14 December that would produce a theorem rather than a
number, and it is attributed to the merge gate's report of that night rather than to the
measurements in this file.

**Single-theorem certification.** Enumerate derivations up to a bound N. Feasible only
for small N, roughly 9-10, with a goal-directed search over 43 kernel rules and a
branching factor of 3-8; at N=15 the space is about 10^13 and it is out of reach. The
certificate is deterministic replay, not a proof inside the calculus, and it only becomes
a theorem about the system if the enumerator itself enters the trusted base.

**Class-level lower bounds.** Not by enumeration. They would be proved by a fixed
argument, induction on the derivation itself, of the form "any derivation of a statement
in class P must apply rule R at least k times". This requires derivations to be objects
inside the calculus, that is, reflection. Theorems are objects in our system today;
derivations are not. Without reflection, a class-level statement is a theorem about the
calculus in the meta-language, not in the calculus.

**The first sensible class if reflection existed.** The guess written here first was
"`S^m(0) = S^n(0)` with `m != n` needs at least `|m - n|` steps". It was wrong twice
over: the equality version is vacuous (nothing proves it), and the disproof costs a
constant number of rule applications at every gap, because `nat_no_confusion` reads the
two constructor heads of the equation and charges nothing for the depth under them.
`docs/kernel.md`, "What the kernel lost", is where that is stated with the step counts;
the three rules this paragraph used to name - `lit_ne`, `succ_inj`, `succ_ne_zero` - are
not in the tree.

**A limit of the instrument.** `Step` (`recorder.rs:10`) holds the rule, its arguments,
its premise steps and its printed conclusion, and no calling module. So the recorder can
say which rule ran and not who asked for it: "which module is paying for this" cannot be
answered from a derivation, and no walk over one recovers the caller.

None of this is implemented, and none of it is measured. The numbers in the sections
above are the only measured things in this file.
