//! `S k + j = 0` is false: nothing is below zero.
//!
//! The base of strong induction is the vacuous case, and this is the arithmetic
//! behind it: a successor plus anything is a successor, and a successor is not
//! zero. It is the first half of the rule: `Q(0)` - "no `k` is below zero" - is
//! proved by eliminating the witness of `k < 0` and closing the branch here.

#[test]
fn nothing_is_below_zero() {
    let t = burhan::peano::nothing_is_below_zero().expect("the lemma builds");
    println!("{}", t.measure_line());
    println!(
        "nothing_is_below_zero: {} records, {} occurrences\n  {}",
        t.steps(),
        t.occurrences(),
        burhan::peano::show(t.concl())
    );
    assert!(t.hyps().is_empty());
    assert_eq!(
        burhan::peano::show(t.concl()),
        "forall k. forall j. ((S(k) + j) = 0 -> false)"
    );
}
