//! Strong induction derived from the primitive case principle.
//!
//! `nat_strong_ind` is a rule in this tree. This test builds the same theorem
//! without it: the strong step `all n. (all m. m < n -> p[m]) -> p[n]` is the
//! weak step at the accumulated property `all m. m < n -> p m`, so `induction_on`
//! carries it and the conclusion follows.

use burhan::induction::{below, case_split, strong_from_weak, zero_or_succ};
use burhan::kernel::*;

/// `p(n) := 2 * n = n + n`, a statement that depends on the variable and is true.
fn doubled(n: &Term) -> Prop {
    Prop::Eq(Term::lit(2) * n.clone(), n.clone() + n.clone())
}

/// A strong step for `doubled`: from `all m. m < n -> 2 * m = m + m` conclude
/// `2 * n = n + n`, which `identity` decides at a numeral and needs no induction
/// for here - the point of this test is the shape of the derivation, not the
/// arithmetic.
fn strong_step(env: &Env) -> Thm {
    let n = Term::var("n");
    let m = Term::var("m");
    let hypothesis = Prop::All(
        "m".to_string(),
        Box::new(Prop::Imp(
            Box::new(below(&m, &n)),
            Box::new(doubled(&m)),
        )),
    );
    let assumed = assume(env, &hypothesis).expect("assume the strong hypothesis");
    let statement = identity(env, &doubled(&n)).expect("2 * n = n + n, by the definition of *");
    let carried = and_intro(env, &assumed, &statement).expect("carry the hypothesis");
    let at_n = and_elim_right(env, &carried).expect("read the statement back out");
    let discharged = imp_intro(env, &hypothesis, &at_n).expect("discharge the hypothesis");
    assert!(discharged.hyps().is_empty(), "the step carries nothing");
    all_intro(env, "n", &discharged).expect("generalise the step")
}

#[test]
fn the_case_split_is_a_theorem_of_the_primitive() {
    let env = Env::nat();
    let t = case_split(&env).expect("the split");
    assert!(t.hyps().is_empty(), "a theorem, not a conditional");
    assert_eq!(
        t.concl(),
        &Prop::All(
            "n".to_string(),
            Box::new(zero_or_succ(&Term::var("n")))
        )
    );
    println!("{}", t.measure_line());
}

#[test]
fn strong_induction_follows_from_the_case_principle() {
    let env = Env::nat();
    let strong = strong_step(&env);
    let t = strong_from_weak(&env, "n", &doubled(&Term::var("n")), &strong)
        .expect("strong induction from the case principle");
    assert!(t.hyps().is_empty(), "a theorem, not a conditional");
    assert_eq!(
        t.concl(),
        &Prop::All("n".to_string(), Box::new(doubled(&Term::var("n")))),
        "the conclusion is the strong form's own conclusion"
    );
    println!("{}", t.measure_line());
}
