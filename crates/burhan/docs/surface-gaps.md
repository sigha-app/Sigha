# What the surface cannot say, and how to tell which kind of gap it is

Three refusals tonight looked like the same thing and were three different things. The
distinction matters because one of them is a word, one was already a word, and one is
not a word at all.

**A word.** The kernel has the rule and the language has no spelling for it. `obtain`
opened only the last hypothesis, so a statement with two existential premises could not
be proved; `obtain <fresh> first` is the same `exists_elim` with a target, and
`le_trans` closes with it at 47 steps. Nothing in the kernel moved.

**Already a word.** `divmod/distinct` was recorded as needing and-elimination, and
`cases` already opens a conjunction hypothesis - its own documentation says so. The
cell was `owed` for a year of nobody reading the word list. Before adding a word, read
`crates/burhan/src/source.rs`'s tactic list and `docs/kernel.md`'s rules side by side.

**Not a word.** Normalising a hypothesis is the third kind, and it is written down here
so the next person does not try to add a tactic for it.

## Hypothesis normalisation: a frame change, not a word

`identity` decides a *goal* by reading both sides as polynomials (`poly_of`, then
`poly_to_term`). The hypothesis form would take a hypothesis `x + 0 = y + 0` and replace
it with `x = y`, which is what `add_cancel` needs at its base case: after `induction` on
`d` the goal is `forall x y. x + 0 = y + 0 -> x = y` and `assumption` refuses it because
no step normalises the hypothesis.

No kernel rule is missing. `identity` proves `x + 0 = x` as a goal and `subst_eq`
replaces a subterm inside a proposition, so the derivation exists as a chain of two
existing rules per side.

What is missing is a place to keep the result. The interpreter's frame holds
`hyps: Vec<Prop>` and re-assumes each one lazily inside the builders that assemble the
final theorem - `assume(env, &h)` is called at the point of use, not when the hypothesis
arrives. Replacing the `Prop` in that vector is unsound: the final theorem would assume
`x = y` where its statement has `x + 0 = y + 0`, and `imp_intro` refuses the premise
mismatch. So the step has to carry the derived hypothesis beside the assumed one.

The shape, if someone builds it:

- a `derived: Vec<Option<Thm>>` beside `hyps` in `Frame`, one slot per hypothesis;
- the step pushes two `identity` theorems and one `subst_eq` per side into `builds` and
  stores the result in `derived[i]`;
- every step that reads a hypothesis - `rewrite`, `assumption`, `trans`,
  `no_confusion` - reads `derived[i]` when it is there and `hyps[i]` otherwise;
- `assume(env, &hyps[i])` stays the premise of the final theorem, unchanged.

That is a change to the assembly, so it wants a calm run with nothing else in flight.
The cell that justifies it is `add/injective` (`add_cancel`, `forall x y d. x + d = y + d
-> x = y`), which is `owed` with that reason until the frame change lands.

## Isolation: no entry states `x = E` with `x` absent from `E`

The library holds no relation that isolates a variable, so nothing can be removed by
rewriting with one: 80 variables over 43 entries, 0 isolable. The refusals are
counted - 49 where both sides mention it, 11 where it sits inside an `exists`, 7
where the other side mentions it, 4 where the side is not the name, 4 only in a
hypothesis, 2 only under hypotheses, 2 a disjunct, 1 a conjunct - and of 3,170 pair
candidates none survived. The tool that measured this is gone and the number stays
here, so the next person does not rebuild it to learn the same thing.

## The corner needs two shapes the surface does not have

The four region entries landed at #679 - `region_sharp_a` through `_d`, four steps
each - are four true polynomial identities, and none of them is a statement about
its region. Each is written in that region's own parameters: region A is
`a = 2*b + q, N = 3*b + 2*q + r`, so its goal carries `b`, `q`, `r` free and no
premise at all. The region lives in the substitution, not in the statement.

Two shapes are missing between those four identities and the corner bound, and they
are named here so the next run does not read the four as a proof:

- **The substitution lemma.** Nothing turns "the identity holds at every `b, q, r`"
  into "the bound holds at every point of region A". That is a statement about the
  parametrisation - every point of the region is one of those triples - and a script
  cannot state it today.
- **The disjunction over the four regions.** The corner is proved by cases, and the
  disjunction that says the four regions cover the fundamental domain is not a shape
  a script states today. The critic did not assemble it, and neither did this run.
