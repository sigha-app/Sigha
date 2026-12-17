//! The case principle, as a rule: `induction_on`.
//!
//! `|- p 0` and `|- all n. p -> p[S n]` give `|- all n. p`. Two premises, one per
//! constructor of `Nat`. What the rule buys that `nat_strong_ind` could not: it
//! decides which constructor a variable stands for, so the case split that
//! separates `0` from `S k` is available here.
//!
//! The first thing built with it is that case split itself, `n = 0 or exists k. n
//! = S k`, which is the lemma every proof needs and no rule supplied. The split is
//! the library entry `case_split` now, not a proof written here: what stays in this
//! file is what the rule refuses, which a goal-shaped script cannot say.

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

/// `imp_intro` discharges a premise the proof never assumed.
///
/// The arrow is true whether or not the branch needed its hypothesis, so the rule
/// records the premise as discharged and keeps the hypotheses the proof had. Before
/// this, every branch that did not use the hypothesis it was handed failed to close.
#[test]
fn a_premise_the_proof_never_used_is_still_discharged() {
    let env = Env::nat();
    let a = Term::var("a");
    let reflexivity = refl(&env, &a).expect("a = a");
    assert!(reflexivity.hyps().is_empty());
    let arrow = imp_intro(&env, &Prop::Eq(a.clone(), a.clone()), &reflexivity)
        .expect("an unused premise is discharged");
    assert_eq!(
        arrow.concl(),
        &Prop::Imp(
            Box::new(Prop::Eq(a.clone(), a.clone())),
            Box::new(Prop::Eq(a.clone(), a.clone()))
        )
    );
    assert!(arrow.hyps().is_empty(), "nothing was invented either");
    println!("{}", arrow.measure_line());
}

/// A premise the proof did assume is still recorded, and still discharged.
#[test]
fn a_premise_the_proof_used_is_still_recorded_and_discharged() {
    let env = Env::nat();
    let a = Term::var("a");
    let p = Prop::Eq(a.clone(), a.clone());
    let assumed = assume(&env, &p).expect("assume the premise");
    assert_eq!(assumed.hyps().len(), 1, "the premise is in the proof");
    let arrow = imp_intro(&env, &p, &assumed).expect("discharge it");
    assert!(arrow.hyps().is_empty(), "and it is gone from the conclusion");
    assert_eq!(
        arrow.concl(),
        &Prop::Imp(Box::new(p.clone()), Box::new(p)),
        "the arrow is the premise to itself"
    );
    println!("{}", arrow.measure_line());
}
