# What the burhan surface actually does

Four behaviours met while proving `forall f m. (injection from m into N+1) -> m <= N+1`, measured
on `main` at the commit that merged this file. Each one cost a round of rewriting, and each one is
a claim about the surface that a reader of `source.rs` would not predict.

Every example is a complete script in this file and the command that runs it, so each one can be
reproduced from the tree alone. Write the block to `x.script` and run, from the repository root:

    cargo run -q -p burhan --bin burhan-script -- x.script

Exit 0 means the script closed its goal, 1 means the kernel refused a step. A run that closes
prints `assumptions= goal_size= kernel_steps= reductions= aux_vars=`; a refusal names the step, the
tactic and the reason. The numbers quoted below are that output, copied as it prints.

## 1. `cases n` and `split n` are not the same split

**Claim.** Both split a goal on the constructors of `n`, so either can be used wherever the other
fits.

**Reality.** They differ on the frame, and the difference is deliberate. `split n` (`SplitOn` in
`kernel.rs`) gives both branches the goal at `0` and at `S v`, with the frame's hypotheses
substituted into each, so both branches have the same shape and neither carries an induction
hypothesis. `cases n` (`CasesOn`) hands the goal to `constructor_split` with `read_back`, and that
is what makes the property it inducts on the frame's own: the successor branch's goal is
`(H -> goal) -> (H[S n] -> goal[S n])`, the premise of `induction_on`. This is not a defect to
repair: the library carries 74 uses of `cases <name>`, and making the two agree would change every
one of them. The count is the one in the tree:

    grep -cE '^[[:space:]]+cases ' crates/burhan/library.proofs
    74

**Command.** The same goal, `forall n. (exists k. n + k = 1) -> (exists k. n + k = 1)`, with
`intro n; intro h` and then the split, closed by `assumption` in both branches:

    script 1
    goal: forall n. (exists k. n + k = 1) -> (exists k. n + k = 1)
    steps:
      intro n
      intro h
      split n
      assumption
      assumption

    split.script	assumptions=0 goal_size=16 kernel_steps=14 reductions=0 aux_vars=4

The same script with `cases n` in place of `split n`:

    script 1
    goal: forall n. (exists k. n + k = 1) -> (exists k. n + k = 1)
    steps:
      intro n
      intro h
      cases n
      assumption
      assumption

    cases.script	step 5 (`assumption`): no hypothesis states the goal: All("n", Imp(Imp(Exists("k", Eq(App(Name("add"), [Var("n"), Var("k")]), Lit(1))), Exists("k", Eq(App(Name("add"), [Var("n"), Var("k")]), Lit(1)))), Imp(Exists("k", Eq(App(Name("add"), [Succ(Var("n")), Var("k")]), Lit(1))), Exists("k", Eq(App(Name("add"), [Succ(Var("n")), Var("k")]), Lit(1))))))

The first closes in 14 kernel steps. The second refuses in the successor branch, and what it
prints is the induction premise, not a leaked hypothesis.

**Recipe.** `split n` when both branches need the same goal shape and no induction hypothesis;
`cases n` when the induction hypothesis is the point. With `cases`, put `intros` immediately
after it in the successor branch.

## 2. `imp_elim` takes the whole arrow, and the consequent must be the goal

**Claim.** `imp_elim A` discharges the arrow whose premise is `A`.

**Reality.** `imp_elim` is written with the whole implication, `imp_elim (A -> B)`, and it fires
only when `B` is the goal, or the goal is an instance of `B`. An arrow chain `A -> B -> C`
therefore cannot be walked by `imp_elim`s toward `C`: the consequent of the named arrow is still
an arrow, and it is not the goal.

**Command.** With `h : 0 = 0 -> 1 = 1 -> 2 = 2` in the frame and the goal `2 = 2`:

    script 1
    goal: ((0 = 0) -> (1 = 1) -> (2 = 2)) -> (2 = 2)
    steps:
      intro h
      imp_elim ((0 = 0) -> (1 = 1) -> (2 = 2))

    imp_elim.script	step 2 (`imp_elim` ((0 = 0 -> (1 = 1 -> 2 = 2)))): that hypothesis is in the frame, but it is not an arrow into the goal and not an arrow whose consequent has the goal as an instance: Eq(Lit(2), Lit(2))

**Recipe.** Open a `have` whose statement is the arrow's consequent, prove the arrow's premise
inside it, and `imp_elim` the whole arrow there. For `A -> B -> C` that is one `have` per arrow,
the innermost premise last. This closes:

    script 1
    goal: ((0 = 0) -> (1 = 1)) -> (2 = 2)
    steps:
      intro h
      have h1 : (1 = 1)
        have h0 : (0 = 0)
          identity
        imp_elim ((0 = 0) -> (1 = 1))
      identity

    imp_elim_recipe.script	assumptions=0 goal_size=11 kernel_steps=10 reductions=0 aux_vars=0

## 3. `exact_law` cannot infer a binder the goal does not mention

**Claim.** `exact_law sum_zero_left` closes `f(0) = 0` from `f(0) + kk = 0` in the frame, because
`sum_zero_left` is `forall pp qq. pp + qq = 0 -> pp = 0`.

**Reality.** `exact_law` matches the entry's statement against the goal only. The goal `f(0) = 0`
fixes `pp` and leaves `qq` free, and the step is refused even though the frame states the equation
that would fix it.

**Command.** The goal is stated with the equation as its premise, which is the frame the refusal
is about:

    script 1
    goal: forall f. forall kk. (f(0) + kk = 0) -> (f(0) = 0)
    steps:
      intro f
      intro kk
      intro h
      exact_law sum_zero_left

    exact_law.script	step 4 (`exact_law sum_zero_left`): `sum_zero_left`: the goal does not fix the binder `qq`

**Recipe.** `cite` the entry, instantiate one binder per `all_elim`, then spend the arrow. This
closes the same goal:

    script 1
    goal: forall f. forall kk. (f(0) + kk = 0) -> (f(0) = 0)
    steps:
      intro f
      intro kk
      intro h
      cite sum_zero_left
      all_elim (forall pp. forall qq. (pp + qq = 0) -> (pp = 0)) (f(0))
      all_elim (forall qq. (f(0) + qq = 0) -> (f(0) = 0)) (kk)
      imp_elim ((f(0) + kk = 0) -> (f(0) = 0))

    exact_law_recipe.script	assumptions=0 goal_size=16 kernel_steps=17 reductions=0 aux_vars=2

`cite` puts the entry's own statement in the frame uninstantiated; `all_elim` instantiates one
binder per step; `imp_elim` spends the arrow.

## 4. `identity` does not rewrite inside a function application

**Claim.** `identity` normalises both sides and rewrites with the frame's equations, so from
`f(0) = 0` and `f(S(0)) = 0` it closes `f(0) = f(S(0))`.

**Reality.** It does not rewrite the argument of an application. The step is refused with both
normalised sides printed.

**Command.** The two equations are the premises, so the frame the refusal is about is stated in
the goal:

    script 1
    goal: forall f. (f(0) = 0) -> (f(S(0)) = 0) -> (f(0) = f(S(0)))
    steps:
      intro f
      intro h0
      intro h1
      identity

    identity.script	step 4: Refused("identity: the two sides are not one polynomial. Left: 1*(app (var f) (lit 0)). Right: 1*(app (var f) (lit 1))")

**Recipe.** Rewrite each side by the equation that names it, then close with `identity`:

    script 1
    goal: forall f. (f(0) = 0) -> (f(S(0)) = 0) -> (f(0) = f(S(0)))
    steps:
      intro f
      intro h0
      intro h1
      rewrite left (f(0)) = 0
      rewrite right (f(S(0))) = 0
      identity

    identity_recipe.script	assumptions=0 goal_size=22 kernel_steps=34 reductions=0 aux_vars=1
