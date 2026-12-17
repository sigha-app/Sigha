//! Powers: a function of its base and exponent, and the numeral lane's limit.
//!
//! This file used to be four rules - `pow_zero`, `pow_succ`, `pow_zero_inv`,
//! `pow_succ_inv` - over a `Pow(a, b, c)` proposition. None of them is in the tree:
//! `pow` is a table of clauses in the environment, `identity` reads it, and the
//! uniqueness of a power is `trans` and `sym` rather than a rule. So the claims are
//! the same claims and the proofs are shorter.

use burhan::kernel::*;

fn power(b: &Term) -> Term {
    Term::pow(Term::lit(2), b.clone())
}

fn pow_of(b: &Term, c: &Term) -> Prop {
    Prop::Eq(power(b), c.clone())
}

/// `forall b c __c. 2^b = c -> 2^b = __c -> c = __c`, from `sym` and `trans`.
fn uniqueness(env: &Env) -> Thm {
    let (b, c, other) = (Term::var("b"), Term::var("c"), Term::var("__c"));
    let first = assume(env, &pow_of(&b, &c)).expect("assume `2^b = c`");
    let second = assume(env, &pow_of(&b, &other)).expect("assume `2^b = __c`");
    let flipped = sym(env, &first).expect("`c = 2^b`");
    let tied = trans(env, &flipped, &second).expect("`c = __c`");
    let under_second = imp_intro(env, &pow_of(&b, &other), &tied).expect("discharge the second");
    let under_first = imp_intro(env, &pow_of(&b, &c), &under_second).expect("discharge the first");
    let under_c = all_intro(env, "__c", &under_first).expect("generalise `__c`");
    let under_cc = all_intro(env, "c", &under_c).expect("generalise `c`");
    all_intro(env, "b", &under_cc).expect("generalise `b`")
}

/// A power is a function of its base and exponent: two values of `2 ^ b` are one
/// value. The old kernel spent four rules on it; `sym` and `trans` are enough,
/// because `2 ^ b` is one term and the two hypotheses meet at it.
#[test]
fn a_power_is_a_function_of_its_base_and_exponent() {
    let env = Env::nat();
    let t = uniqueness(&env);
    assert!(t.hyps().is_empty(), "a theorem, not a conditional");
    assert_eq!(
        burhan::peano::show(t.concl()),
        "forall b. forall c. forall __c. (pow(2, b) = c -> (pow(2, b) = __c -> c = __c))"
    );
    assert_eq!(t.steps(), 10, "two assumptions, `sym` (two steps of its own), `trans`, two discharges, three `all_intro`");
    println!("{}", t.measure_line());
}

/// Uniqueness is worth something only if it can be applied: at a concrete
/// exponent it turns two values of the same power into one equation.
#[test]
fn uniqueness_at_an_exponent_ties_two_values_together() {
    let env = Env::nat();
    let unique = uniqueness(&env);
    let b = Term::succ(Term::lit(0));
    let (c, other) = (Term::var("c"), Term::var("__c"));
    let at = all_elim(
        &env,
        &all_elim(
            &env,
            &all_elim(&env, &unique, &b).expect("at b"),
            &c,
        )
        .expect("at c"),
        &other,
    )
    .expect("at __c");
    let first = assume(&env, &pow_of(&b, &c)).expect("assume");
    let second = assume(&env, &pow_of(&b, &other)).expect("assume");
    let tied = imp_elim(
        &env,
        &imp_elim(&env, &at, &first).expect("first"),
        &second,
    )
    .expect("second");
    assert_eq!(tied.concl(), &Prop::Eq(c, other));
    println!("{}", tied.measure_line());
}

/// A wrong value for a power collapses: `2 ^ 0 = 1` is a definitional consequence,
/// and assuming `2 ^ 0 = 2` ties the two into `1 = 2`, which `nat_no_confusion`
/// turns into `False`. The old test stopped at the tied equation because the
/// numerals lane could not tell two numerals apart; it can now.
#[test]
fn a_wrong_value_for_a_power_collapses_to_a_false_equation() {
    let env = Env::nat();
    let unique = uniqueness(&env);
    let (one, two) = (Term::lit(1), Term::lit(2));
    let at = all_elim(
        &env,
        &all_elim(
            &env,
            &all_elim(&env, &unique, &Term::lit(0)).expect("at 0"),
            &one,
        )
        .expect("at 1"),
        &two,
    )
    .expect("at 2");
    let known = identity(&env, &Prop::Eq(power(&Term::lit(0)), one.clone()))
        .expect("`2 ^ 0` reduces to one");
    let wrong = assume(&env, &Prop::Eq(power(&Term::lit(0)), two.clone()))
        .expect("assume `2 ^ 0 = 2`");
    let tied = imp_elim(
        &env,
        &imp_elim(&env, &at, &known).expect("at 1"),
        &wrong,
    )
    .expect("at 2");
    assert_eq!(tied.concl(), &Prop::Eq(one.clone(), two.clone()));
    let no = nat_no_confusion(&env, &tied).expect("two numerals with different heads");
    assert!(matches!(no.concl(), Prop::False), "one is not two: {:?}", no.concl());
    println!("{}", tied.measure_line());
}

/// The limit is the reduction budget, and it is much lower than the numeral's width.
///
/// The claim this test used to make was that a power whose value does not fit a
/// `u128` is refused rather than wrapped. It is refused, but the refusal arrives long
/// before any numeral is too wide: `env.normal` gives up on `2 ^ 10` with "the
/// definition did not terminate", because the reduction of a product is linear in
/// its first factor and the budget is spent on the way to 1024. So a power is not
/// computed by `normal` at all beyond a handful of steps; what decides the powers
/// this tree states is `identity`, and only where the exponent is a numeral.
#[test]
fn a_power_stops_at_the_reduction_budget_long_before_the_numeral_is_wide() {
    let env = Env::nat();
    for exponent in [10u128, 127] {
        let deep = Term::pow(Term::lit(2), Term::lit(exponent));
        let refused = env
            .normal(&deep)
            .expect_err("the budget gives up long before the numeral does");
        let message = format!("{refused:?}");
        assert!(
            message.contains("did not terminate"),
            "the refusal names the budget: {message}"
        );
    }
    // What the budget does reach: a power at exponent zero is one step, and
    // `identity` decides it.
    let one = identity(&env, &Prop::Eq(Term::pow(Term::lit(2), Term::lit(0)), Term::lit(1)))
        .expect("`2 ^ 0` is one reduction");
    assert!(one.hyps().is_empty());
    println!("{}", one.measure_line());
}
