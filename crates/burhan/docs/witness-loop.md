# The witness loop: how an existential is closed here

Its facts are carried in the one library page, `docs/burhan-library.md`, section *The witness loop: how an existential is closed*. The long form stays here.

One page on the one thing burhan does with `∃`, written because the loop was
being described from outside as "a solver proposes, the checker verifies" and
that is not what happens in this tree. The numbers below are from
`grep -rn 'exists_intro(' crates/burhan/src | grep -v 'pub fn'` on `a1ab2d67`:
38 sites.

## The rule

`exists_intro` (`crates/burhan/src/kernel.rs:699`) takes the body, the variable
name, a witness term, and **a theorem of the body at that witness**. It does not
take a witness and decide the body: it substitutes and compares
(`kernel.rs:700-705`), so a premise about anything else is refused. The rule that
states an existential is the one that knows which term made it true.

`exists_elim` (`kernel.rs:712`) is the other half: it opens an existential on a
fresh variable, and the branch must prove the goal under the body at that
variable. A witness that occurs in the goal or in another hypothesis is refused.

## The loop on a real theorem

`shift_fits_from` (`crates/burhan/src/bounds.rs:141`). Goal: given `c <= 2^K`,
prove `∃w. value <= max + w` where `max` and `top_value` are the numerals the
caller fixed.

1. `pow_monotone()` states `∀j m k n b c. … -> ∃k'. …`. Five `all_elim`s
   (`bounds.rs:121-127`) instantiate it at `1`, `n`, `bound_witness(h_exp)`,
   `exp_top`, `value`, `top_value`.
2. Three `imp_elim`s discharge the antecedents and leave an **existential**
   (`bounds.rs:128`).
3. `exists_elim` on that existential would need a branch; instead the code reads
   the shape (`bounds.rs:133-136`), substitutes the eigenvariable `__w0`, and
   assumes the body at it (`bounds.rs:138`).
4. The branch constructs the witness: `room = max - top_value`, and the witness is
   `eigen + lit(room)` (`bounds.rs:143`).
5. The premise the rule needs is `le_trans` of the assumption with
   `lit_le(top_value, max)` (`bounds.rs:142`) — a real proof, not an evaluation.
6. `exists_intro` closes the existential (`bounds.rs:141`), and `exists_elim`
   returns the goal (`bounds.rs:148`).

## What the loop is not

**A SAT solver is not part of it, and cannot be.** The measurement that settled
this is in `crates/burhan/README.md`: of the 38 sites, **zero** have a closed body
— every one is inside a universally quantified theorem (`pow_total` at
`pow.rs:474` is `∀a b. ∃c. Pow(a,b,c)`, and its base case `Pow(a, 0, 1)` still has
`a` free) — and in every site the witness is **built from the case's own terms**:
a variable of the case (`total.rs:47`), `zero()` (`total.rs:122`), `seven()`
(`tiff.rs:70`), a product (`eisenstein.rs:267`), a sum (`bounds.rs:143`), or the
output of a division (`divmod.rs:249`). There is no site where the witness is any
term of a domain that has to be searched.

So the certificate in this loop is: **a term, plus a proof of the body at that
term**. The checker is the kernel, and it checks both. Nothing proposes; the
construction is the proof.

## Where the pattern would need a solver

The shape that needs one is an existential over a **closed** body: `∃k. 2^k = N`,
`∃x. f(x) = y` for a concrete `f` and `y`, a lookup in a table of numerals. There
the body at a candidate witness is a closed arithmetic statement, and closing it
needs a decision rule (a `decide`/`by_eval` in the kernel that runs the evaluator
and accepts the result) before a search is worth anything — the search only picks
the candidate. No such statement exists in this tree today, and no such rule does
either. Building either before the first statement of that shape is building for
a caller that does not exist.
