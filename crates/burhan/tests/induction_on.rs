//! The case principle, as a rule: `induction_on`.
//!
//! `|- p 0` and `|- all n. p -> p[S n]` give `|- all n. p`. Two premises, one per
//! constructor of `Nat`. What the rule buys that `nat_strong_ind` could not: it
//! decides which constructor a variable stands for, so the case split that
//! separates `0` from `S k` is available here.
//!
//! The first thing built with it is that case split itself, `n = 0 or exists k. n
//! = S k`, which is the lemma every proof needs and no rule supplied.

use burhan::kernel::*;

/// `p(n) := n = 0 or exists k. n = S k`.
fn zero_or_succ(n: &Term) -> Prop {
    Prop::Or(
        Box::new(Prop::Eq(n.clone(), Term::Lit(0))),
        Box::new(Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(n.clone(), Term::succ(Term::var("k")))),
        )),
    )
}

/// `all n. n = 0 or exists k. n = S k`, from the rule.
///
/// The base is the left branch at zero, and the step puts the right branch at the
/// successor with the successor's own predecessor as the witness.
fn case_split(env: &Env) -> Thm {
    let n = Term::var("n");

    let base = refl(env, &Term::Lit(0)).expect("0 = 0");
    let base = or_intro_left(
        env,
        &base,
        &Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(Term::Lit(0), Term::succ(Term::var("k")))),
        ),
    )
    .expect("the left branch at zero");

    // The step: `p n -> p (S n)`, and at `S n` the witness is `n`.
    let assumed = assume(env, &zero_or_succ(&n)).expect("assume the body at n");
    let reflexivity = refl(env, &Term::succ(n.clone())).expect("S n = S n");
    let witness = exists_intro(
        env,
        &Prop::Eq(Term::succ(n.clone()), Term::succ(Term::var("k"))),
        "k",
        &Term::var("n"),
        &reflexivity,
    )
    .expect("the witness is n");
    let at_succ = or_intro_right(
        env,
        &Prop::Eq(Term::succ(n.clone()), Term::Lit(0)),
        &witness,
    )
    .expect("the right branch at the successor");
    // The branch does not need the assumption, so it has to carry it: `imp_intro`
    // discharges a hypothesis the premise holds, not one it could have held.
    let carried = and_intro(env, &assumed, &at_succ).expect("carry the assumption");
    let at_succ = and_elim_right(env, &carried).expect("and read the branch back out");
    let discharged = imp_intro(env, &zero_or_succ(&n), &at_succ).expect("discharge the assumption");
    assert!(discharged.hyps().is_empty(), "the step carries nothing");
    let step = all_intro(env, "n", &discharged).expect("generalise the step");
    induction_on(env, "n", &zero_or_succ(&n), &base, &step).expect("the case principle")
}

#[test]
fn every_natural_is_zero_or_a_successor() {
    let env = Env::nat();
    let t = case_split(&env);
    assert!(t.hyps().is_empty(), "a theorem, not a conditional");
    assert_eq!(
        t.concl(),
        &Prop::All("n".to_string(), Box::new(zero_or_succ(&Term::var("n")))),
        "the statement is the split itself"
    );
    println!("{}", t.measure_line());
}

/// The rule refuses a base that is not the body at zero, and a step that does not
/// conclude at the successor. A rule that only ever accepts is a rule nothing
/// checks.
#[test]
fn the_rule_refuses_a_base_that_is_not_at_zero() {
    let env = Env::nat();
    let n = Term::var("n");
    let base = refl(&env, &Term::succ(Term::Lit(0))).expect("S 0 = S 0");
    let assumed = assume(&env, &zero_or_succ(&n)).expect("assume the body at n");
    let reflexivity = refl(&env, &Term::succ(n.clone())).expect("S n = S n");
    let witness = exists_intro(
        &env,
        &Prop::Eq(Term::succ(n.clone()), Term::succ(Term::var("k"))),
        "k",
        &Term::var("n"),
        &reflexivity,
    )
    .expect("the witness is n");
    let at_succ = or_intro_right(
        &env,
        &Prop::Eq(Term::succ(n.clone()), Term::Lit(0)),
        &witness,
    )
    .expect("the right branch");
    let carried = and_intro(&env, &assumed, &at_succ).expect("carry the assumption");
    let at_succ = and_elim_right(&env, &carried).expect("read the branch back out");
    let discharged = imp_intro(&env, &zero_or_succ(&n), &at_succ).expect("discharge");
    let step = all_intro(&env, "n", &discharged).expect("generalise");
    let refused = induction_on(&env, "n", &zero_or_succ(&n), &base, &step)
        .expect_err("the base is not the body at zero");
    assert!(
        format!("{refused:?}").contains("not the body at zero"),
        "the refusal names the premise: {refused:?}"
    );
}
