//! The cell the matrix calls `refuted` because the property is false, with the
//! counterexample asserted rather than noted.
//!
//! A row that says "false" and names no test is a claim, not a finding: nothing in
//! the tree would notice if the refutation stopped being one. This test is the
//! finding.
//!
//! It used to share a file with the refutation of `le`'s commutativity, which is
//! still owed: `1 <= 0` is false and proving it false needs the case split on
//! whether the witness is zero or a successor. The two claims have different
//! answers, so they live in different files now - one that closes and one that
//! does not.

use burhan::kernel::*;

/// A power is not commutative: `2^3` is eight and `3^2` is nine, and the equation
/// between them is refuted by the numerals themselves.
#[test]
fn a_power_is_not_commutative() {
    let env = Env::nat();
    let two = Term::lit(2);
    let three = Term::lit(3);
    // The two powers, decided by `identity`: `pow` is a table of clauses and both
    // sides of each equation reduce to a numeral.
    let two_cubed = identity(&env, &Prop::Eq(Term::pow(two.clone(), three.clone()), Term::lit(8)))
        .expect("`2 ^ 3` reduces to eight");
    let three_squared = identity(&env, &Prop::Eq(Term::pow(three, two), Term::lit(9)))
        .expect("`3 ^ 2` reduces to nine");

    // The counterexample, as a theorem: `8 = 9` is false, and the numerals say so.
    let assumed = assume(&env, &Prop::Eq(Term::lit(8), Term::lit(9))).expect("assume eight is nine");
    let no = nat_no_confusion(&env, &assumed).expect("two numerals with different heads");
    assert!(
        matches!(no.concl(), Prop::False),
        "eight is not nine, and the numerals say so: {:?}",
        no.concl()
    );
    let refuted = imp_intro(&env, &Prop::Eq(Term::lit(8), Term::lit(9)), &no)
        .expect("the assumption is discharged");
    assert!(refuted.hyps().is_empty(), "a refutation, not a conditional");
    assert_eq!(refuted.steps(), 3, "one `assume`, one rule, one `imp_intro`");
    println!("{}", two_cubed.measure_line());
    println!("{}", three_squared.measure_line());
    println!("{}", refuted.measure_line());
}
