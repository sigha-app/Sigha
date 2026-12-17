//! `cases`, the three shapes it reads, and the rule each one is.
//!
//! A word is not a rule. Each shape here is written twice - once as a script and
//! once as the kernel calls the interpreter makes for it - and the two theorems
//! must measure the same. A word that quietly became a different route, or that
//! took a step of its own, fails here instead of landing.
//!
//! The three shapes: a variable's two constructors (the goal's binder, and the
//! variable free in the goal after `intros`, which is the shape that was missing),
//! a disjunction hypothesis's two sides, and a conjunction hypothesis's two halves.

use burhan::kernel::*;

/// The variable's constructors, with the binder spent: `cases n` on `n = n`.
///
/// The hand-built route is the one the interpreter takes - the base at zero, the
/// step at the successor, `induction_on`, and `all_elim` at the variable the word
/// named, because the frame's goal is the universal's body at that variable.
#[test]
fn a_free_variable_s_two_constructors_measure_like_the_hand_built_route() {
    let env = Env::nat();
    let n = Term::var("n");
    let p = Prop::Eq(n.clone(), n.clone());

    let base = refl(&env, &Term::Lit(0)).expect("0 = 0");
    let at_succ = refl(&env, &Term::succ(n.clone())).expect("S n = S n");
    let arrow = imp_intro(&env, &p, &at_succ).expect("p -> p at the successor");
    let step = all_intro(&env, "n", &arrow).expect("the step");
    let all = induction_on(&env, "n", &p, &base, &step).expect("the two constructors");
    let at_n = all_elim(&env, &all, &n).expect("the universal read back at n");
    // The script's `intros` is the binder's step, and it is the last rule the
    // script applies, so the hand-built route ends with the same generalisation.
    let hand_built = all_intro(&env, "n", &at_n).expect("generalise the variable");

    let script = "script 1\ngoal: forall n. n = n\nsteps:\n  intros\n  cases n\n  rfl\n  intros\n  rfl\n";
    let through_word = run_script(&env, script).expect("the word proves it");
    assert_eq!(through_word.concl(), hand_built.concl(), "one theorem, two routes");
    assert_eq!(
        through_word.measure_line(),
        hand_built.measure_line(),
        "the word and the hand-built route measure differently: word `{}`, hand-built `{}`",
        through_word.measure_line(),
        hand_built.measure_line()
    );
    println!("cases n word {}", through_word.measure_line());
    println!("cases n hand {}", hand_built.measure_line());
}

/// The goal's own binder: `cases n` before `intros` is the step `cases` already
/// means, and it measures the same as the word without a name.
#[test]
fn the_named_binder_is_the_step_the_bare_word_means() {
    let env = Env::nat();
    let named = run_script(
        &env,
        "script 1\ngoal: forall n. n = n\nsteps:\n  cases n\n  rfl\n  intros\n  rfl\n",
    )
    .expect("the named word proves it");
    let bare = run_script(
        &env,
        "script 1\ngoal: forall n. n = n\nsteps:\n  cases\n  rfl\n  intros\n  rfl\n",
    )
    .expect("the bare word proves it");
    assert_eq!(named.concl(), bare.concl());
    assert_eq!(
        named.measure_line(),
        bare.measure_line(),
        "the name must not change the step: named `{}`, bare `{}`",
        named.measure_line(),
        bare.measure_line()
    );
    println!("cases (named binder) {}", named.measure_line());
}

/// A conjunction hypothesis, split into its two halves.
///
/// The hand-built route is the interpreter's: the branch proves the goal from the
/// two halves, each half is discharged, and the conjunction is assumed once to
/// hand each half to the arrow - the rule pair `and_elim_left`/`and_elim_right`
/// then `imp_elim` twice.
#[test]
fn a_conjunction_hypothesis_measures_like_the_hand_built_route() {
    let env = Env::nat();
    let a = Term::var("a");
    let b = Term::var("b");
    let eq_ab = Prop::Eq(a.clone(), b.clone());
    let eq_ba = Prop::Eq(b.clone(), a.clone());
    let conjunction = Prop::And(Box::new(eq_ab.clone()), Box::new(eq_ba.clone()));

    let branch = assume(&env, &eq_ab).expect("the left half states the goal");
    let arrow_b = imp_intro(&env, &eq_ba, &branch).expect("discharge the right half");
    let arrow_a = imp_intro(&env, &eq_ab, &arrow_b).expect("discharge the left half");
    let assumed = assume(&env, &conjunction).expect("assume the conjunction");
    let left = and_elim_left(&env, &assumed).expect("the left half");
    let right = and_elim_right(&env, &assumed).expect("the right half");
    let at_b = imp_elim(&env, &arrow_a, &left).expect("the left half, spent");
    let at_goal = imp_elim(&env, &at_b, &right).expect("the right half, spent");
    let discharged = imp_intro(&env, &conjunction, &at_goal).expect("discharge the conjunction");
    let at_b = all_intro(&env, "b", &discharged).expect("generalise b");
    let hand_built = all_intro(&env, "a", &at_b).expect("generalise a");

    let script = "script 1\ngoal: forall a. forall b. (a = b /\\ b = a) -> a = b\nsteps:\n  intros\n  cases\n  assumption\n";
    let through_word = run_script(&env, script).expect("the word proves it");
    assert_eq!(through_word.concl(), hand_built.concl(), "one theorem, two routes");
    assert_eq!(
        through_word.measure_line(),
        hand_built.measure_line(),
        "the word and the hand-built route measure differently: word `{}`, hand-built `{}`",
        through_word.measure_line(),
        hand_built.measure_line()
    );
    println!("cases (conjunction) word {}", through_word.measure_line());
    println!("cases (conjunction) hand {}", hand_built.measure_line());
}

/// A disjunction hypothesis's two sides, and the same theorem by `or_elim`.
///
/// One route, two spellings: the word and `or_elim` reach the same rule with the
/// same branches, so the measures are equal. A difference here would be a second
/// route to one theorem, which the tree does not keep.
#[test]
fn a_disjunction_hypothesis_is_the_or_elim_route() {
    let env = Env::nat();
    let through_cases = run_script(
        &env,
        "script 1\ngoal: forall a. forall b. (a = a \\/ b = b) -> a = a\nsteps:\n  intros\n  cases\n  rfl\n  rfl\n",
    )
    .expect("the word proves it");
    let through_or_elim = run_script(
        &env,
        "script 1\ngoal: forall a. forall b. (a = a \\/ b = b) -> a = a\nsteps:\n  intros\n  or_elim\n  rfl\n  rfl\n",
    )
    .expect("or_elim proves it");
    assert_eq!(through_cases.concl(), through_or_elim.concl());
    assert_eq!(
        through_cases.measure_line(),
        through_or_elim.measure_line(),
        "`cases` and `or_elim` must be one route: cases `{}`, or_elim `{}`",
        through_cases.measure_line(),
        through_or_elim.measure_line()
    );
    println!("cases (disjunction) {}", through_cases.measure_line());
}

/// A variable the goal does not mention, and a hypothesis does.
///
/// The division step's `w` is that shape: the goal says nothing about it and the
/// hypotheses are about it, so the word has to read the hypotheses too. The two
/// constructors are the same two, and the hypotheses travel into both branches as
/// they stand.
#[test]
fn a_variable_only_in_the_hypotheses_can_be_cased_on() {
    let env = Env::nat();
    let script = "script 1\ngoal: forall w. w = w -> 1 = 1\nsteps:\n  intros\n  cases w\n  rfl\n  intros\n  rfl\n";
    let proved = run_script(&env, script).expect("the hypothesis names the variable");
    assert_eq!(
        proved.concl(),
        &Prop::All(
            "w".to_string(),
            Box::new(Prop::Imp(
                Box::new(Prop::Eq(Term::var("w"), Term::var("w"))),
                Box::new(Prop::Eq(Term::lit(1), Term::lit(1)))
            ))
        ),
        "the theorem is the goal the script states"
    );
    println!("cases w (in the hypotheses) {}", proved.measure_line());
}

/// A case split substitutes the variable in the frame, not only in the goal.
///
/// The defect this pins: `cases w` rewrote the goal to `r + 1 + 0 = k` and left the
/// hypothesis as `r + 1 + w = k`, so the next `rewrite` could not find the equation
/// it was handed. The substitution is sound because the property inducted on is the
/// frame's own - the hypotheses, then the goal - so the branch proves the property at
/// zero and the last steps spend the original hypotheses again.
#[test]
fn a_case_split_substitutes_the_frame() {
    let env = Env::nat();
    let script = "script 1\ngoal: forall k. forall r. forall w. (r + 1 + w = k) -> (r + 1 + w = k)\nsteps:\n  intros\n  cases w\n  rewrite r + 1 + 0 = k\n  identity\n  intros\n  assumption\n";
    let proved = run_script(&env, script).expect("the branch's hypothesis is the substituted one");
    println!("cases (frame substituted) {}", proved.measure_line());
    assert_eq!(
        proved.measure_line(),
        "assumptions=0 goal_size=22 kernel_steps=28 reductions=0 aux_vars=5",
        "the cost of the split with a hypothesis in the frame"
    );
}

/// The refusals, because a word that only ever accepts is a word nothing checks.
#[test]
fn the_word_refuses_what_it_cannot_split() {
    let env = Env::nat();
    let no_variable = run_script(
        &env,
        "script 1\ngoal: forall a. a = a\nsteps:\n  intros\n  cases b\n  rfl\n",
    )
    .expect_err("the goal does not mention `b`");
    assert!(
        no_variable.contains("neither the goal nor a hypothesis mentions `b`"),
        "the refusal names the variable: {no_variable}"
    );
    let wrong_binder = run_script(
        &env,
        "script 1\ngoal: forall a. a = a\nsteps:\n  cases b\n  rfl\n  intros\n  rfl\n",
    )
    .expect_err("the goal binds `a`");
    assert!(
        wrong_binder.contains("the goal binds `a`"),
        "the refusal names the binder: {wrong_binder}"
    );
    let nothing_to_split = run_script(
        &env,
        "script 1\ngoal: forall a. a = a -> a = a\nsteps:\n  intros\n  cases\n  rfl\n",
    )
    .expect_err("the last hypothesis is an equation, not a disjunction or a conjunction");
    assert!(
        nothing_to_split.contains("neither a disjunction nor a conjunction"),
        "the refusal names the shapes it reads: {nothing_to_split}"
    );
}
