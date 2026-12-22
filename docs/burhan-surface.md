# What the burhan surface actually does

Four behaviours measured while proving `forall f m. (injection from m into N+1) -> m <= N+1`
on `bfaf527`. Each one cost a round of rewriting, and each one is a claim about the surface that
a reader of `source.rs` would not predict. Every item is the claim, the reality, the command that
shows it, and the recipe that works.

## 1. `cases n` and `split n` are not the same split

**Claim.** Both split a goal on the constructors of `n`, so either can be used wherever the other
fits.

**Reality.** They differ on the frame, and the difference is deliberate. `cases` is
`constructor_split` and it exposes the premise of `induction_on` on purpose, so the successor
branch arrives with the frame's hypotheses folded into the goal as a chain of arrows. `split`
gives both branches the goal in the same shape and does not supply an induction hypothesis. This
is not a defect to repair: the library carries 74 uses of `cases <name>`, and making the two
agree would change every one of them.

**Command.** The same goal, `forall n. (exists k. n + k = 1) -> (exists k. n + k = 1)`, with
`intro n; intro h` and then the split, closed by `assumption` in both branches:

    split n;  assumption; assumption          assumptions=0 goal_size=16 kernel_steps=14
    cases n;  assumption; assumption          step 5 (`assumption`) refused, the goal printed as
                                              All("n", Imp(Imp(...n...), Imp(...S n...)))

The first closes in 14 kernel steps. The second refuses in the successor branch, and what it
prints is the induction premise, not a leaked hypothesis.

**Recipe.** `split n` when both branches need the same goal shape and no induction hypothesis;
`cases n` when the induction hypothesis is the point. With `cases`, put `intros` immediately
after it in the successor branch.

## 2. `imp_elim` takes the whole arrow, and the consequent must be the goal

**Claim.** `imp_elim A` discharges the arrow whose premise is `A`.

**Reality.** `imp_elim` is written with the whole implication, `imp_elim (A -> B)`, and it only
fires when `B` is the goal (or an instance of it). An arrow chain `A -> B -> C` therefore cannot
be walked by three `imp_elim`s toward `C`: after the first step the consequent is still an arrow.

**Command.** On `bfaf527`, in `inj_base0.script`, replacing the three nested `have`s with

    imp_elim ((exists k. S(0) + k = S(S(m))) -> ((exists k. S(S(0)) + k = S(S(m))) -> (f(0) = f(S(0)) -> 0 = S(0))))

returns "that hypothesis is in the frame, but it is not an arrow into the goal".

**Recipe.** One `have` per arrow, innermost last. The `have`'s statement is the arrow's
consequent, and inside it the `imp_elim` names the arrow whose consequent is exactly that.

## 3. `exact_law` cannot infer a binder the goal does not mention

**Claim.** `exact_law sum_zero_left` closes `f(0) = 0` from `f(0) + kk = 0` in the frame, because
`sum_zero_left` is `forall pp qq. pp + qq = 0 -> pp = 0`.

**Reality.** `exact_law` matches the entry's statement against the goal only. The goal `f(0) = 0`
fixes `pp` and leaves `qq` free, and the step is refused with "the goal does not fix the binder
`qq`" even though the frame states the equation that would fix it.

**Command.** `~/critic/inj_base0.script`, the `have hz` block, with `exact_law sum_zero_left`
in place of the three steps that are there.

**Recipe.**

    cite sum_zero_left
    all_elim (forall pp. forall qq. (pp + qq = 0) -> (pp = 0)) (f(0))
    all_elim (forall qq. (f(0) + qq = 0) -> (f(0) = 0)) (kk)
    imp_elim ((f(0) + kk = 0) -> (f(0) = 0))

`cite` puts the entry's own statement in the frame uninstantiated; `all_elim` instantiates one
binder per step; `imp_elim` spends the arrow.

## 4. `identity` does not rewrite inside a function application

**Claim.** `identity` normalises both sides and rewrites with the frame's equations, so from
`f(0) = 0` and `f(S 0) = 0` it closes `f(0) = f(S 0)`.

**Reality.** It does not rewrite the argument of an application. The step is refused with both
normalised sides printed:

    identity: the two sides are not one polynomial. Left: 1*(app (var f) (lit 0)).
    Right: 1*(app (var f) (lit 1))

**Command.** `~/critic/inj_base0.script`, the `have heq` block, with a bare `identity` in place of
the three steps that are there.

**Recipe.** Rewrite each side by the equation that names it, then close with `identity`:

    rewrite left (f(0)) = 0
    rewrite right (f(S(0))) = 0
    identity
