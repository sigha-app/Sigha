# Kernel traps

Its facts are carried in the one library page, `docs/burhan-library.md`, section *Kernel traps*. The long form stays here.

Every entry here cost somebody hours. Each one is three lines: the signature,
the mistake it causes, and the right way. Nothing else.

These are traps in the interface, not bugs. The kernel is right; the names and
the argument order mislead.

## 1. `exists_intro` takes the body, not the `Exists`

`exists_intro` wants the witness and the body, and it builds the `Exists`.
Passing an `Exists` you already built produces a nested quantifier that nothing
matches later. Build the body, hand it over, let the rule do the quantifying.

## 2. `exists_elim` takes the branch that still assumes the body

The branch is a theorem whose premise is the body under the new name, not an
`implication` you constructed. Wrap the goal, not the hypothesis.

## 3. `at_witness` reads the inequality from the `exists` body

Both sides of the comparison come from the body of the `exists` itself, not from
the caller's arguments. Passing the caller's terms silently instantiates at the
wrong witness.

## 4. `le_congr_left` and `le_congr_right` are not general rewriting

`le_congr_left` keeps the witness and changes only the left operand.
`le_congr_right` is `chain([le_elim(t), eq])`, so its `eq` must read
`old = new`. Treating either as a rewrite in any position fails.

## 5. `le_cancel_right(a, b, c, j)` has `Add` in its premise

The premise is written over `Add`, so `2b` has to be turned into `b+b` before
the cancellation. A numeral times a term is not the shape the rule reads.

## 6. `add_assoc_at` needs `sym` on the opening and not on the closing

In a `chain`, the opening step needs the symmetry applied first; the closing
step does not. Getting the order wrong reads as a shape error somewhere else.

## 7. `rewrite_in(e, eq)` replaces the first occurrence only

`m*m` with `m = 0` becomes `0*m`, not `0*0`. Put `mul_comm_at` before
`mul_zero_at` when you need the other side rewritten.

## 8. `mul_zero_at(x)` is `x*0 = 0`, not `0*x = 0`

The direction is in the name and the name is easy to read backwards. Use
`mul_comm_at` first when you hold `0*x`.

## 9. `conclude` collects the premises' hypotheses, not their conclusions

That is why a side condition checked at build time leaves no trace in the
theorem. If you expected a hypothesis to survive, it was a conclusion.

## 10. `induction` requires the step to carry the hypothesis even when unused

The step must state the case with the induction hypothesis among its premises,
whether or not the proof reads it. `and_intro` followed by `and_elim_right`
carries it across without inventing a use.

## 11. `le_congr_left` and `le_congr_right` disagree about the equation's order

Left wants `new = old`; right wants `old = new`. Four attempts went into this.
Related: write the factor as `N*S(p)` and not `S(p)*S(p)`, or the cancellation
rule does not see it.

## 12. A fold whose parameter changes in the recursive call passes `define` and stops `induction_on`

`Env::define` accepts a parameter that changes in the recursive call, and then
`induction_on` cannot be applied to the function. The definition passes, the
tests pass, and the proof by induction fails later for a reason nobody can see.

This one is a trap in `Env`, not in the kernel: the definition accepts something
the proof cannot use. If `define` is ever narrowed, this is the reason written
down.

The rule: if you plan to induct on the function, the parameter stays fixed.

## 13. The induction hypothesis is a hypothesis of the case, not an `imp_intro` in front of it

The hypothesis arrives inside the case `induction_on` builds. Wrapping it in
`imp_intro` is refused with "a premise is not the case it belongs to".

The rule: `induction_on`, then the case with its hypothesis, and no `imp_intro`
in front of it.

## 14. A mechanical edit justified by dead code does not carry its justification across a rebase

`git rebase` moves the edit and not the reason. An `_sp`/`_sn` prefix that was
right on the branch where the variables were unused becomes a naming error on
the branch where they are read, and the build fails there.

The rule: a mechanical edit that came from another branch has its justification
re-checked on the branch it lands on. When the re-check is not cheap, the edit
does not travel.

## Cost

A theorem's step count is a fact about its derivation, not about its statement.
The traps below are the ones where the expensive derivation is the avoidable one.

## 15. Open the left factor first

`mul_distrib_right` costs 648 steps: it buys its direction with three
`mul_comm`s at 148 each. `dist_at` costs 201. They do the same work and the
second is three times cheaper.

Measured on two shapes: a square of a binomial goes 1,499 to 1,052, and a
product of a three-term sum goes 4,305 to 2,517.

The rule: whenever the distribution can be rearranged so the left factor is the
one that opens, rearrange it. This is not a small saving; it is a third of the
cost at every use, and `catalogue --check` names any theorem it pushes over
50,000 steps.

## 16. `distributed` opens brackets; it does not carry a sum of monomials to a normal form

Two polynomials that are equal can leave `distributed` in different shapes, so a
term count is a fact about the polynomial and a leaf count is a fact about the
tree. The multiplicativity identity for the norm is 30 monomials a side after
merging, difference zero by full coefficient comparison, and `distributed` returns
86 leaves on one side and 67 on the other; `same_terms` then fails with
`move_to_front needs a sum`, and the failure is not about order. `align`,
`factors_ordered` and `right_nest` were written for six- and eight-term sums where
the two shapes happen to coincide. Anything larger needs a normal form first, and
the only one that sorts monomials is `t2::polynomial`, in a layer that is not
registered; the normaliser the library's proofs are built with is
`eisenstein::expand_all` with `same_terms_flat`.

## 17. A script's steps only compose when the goal closes

`kernel::run_script` keeps each step as a closure and drains them only after the goal
is closed - the one `Vec<Box<dyn FnOnce(Thm) -> Result<Thm, Error>>>` in the tree,
built at `kernel.rs:1641` and drained at `:1839` behind
`let Some(mut theorem) = closed else { return Err("the script ran out of steps with
the goal open") }`. A script that never closes runs **none** of the proof-side checks,
so every refusal a composition rule would give is invisible.

The mistake is reading "every step applied" as progress. It cannot mean "the steps
compose", and a step whose check lives in its closure is not checked at all. `rewrite`
was exactly that until `26a02b16`: it rewrote the goal in the interpreter and
validated the rewrite in the closure, so a hypothesis that occurred nowhere was
accepted and the failure surfaced one step later as an `identity` refusal that never
mentioned the rewrite.

The right way: validate in the interpreter, compose in the closure. A step whose
check cannot run eagerly is a step whose diagnostic cannot be trusted.
