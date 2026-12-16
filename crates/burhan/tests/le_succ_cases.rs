//! The case lemma strong induction needs.
//!
//! Strong induction on the naturals is ordinary induction over the accumulated
//! property `Q(n) = forall k. k <= n -> P k`, and the step needs one case split:
//! from `k <= S n` either `k = S n` (the bound is met exactly) or `k <= n` (the
//! bound can be lowered by one). `peano::le_succ_cases` is that split, stated over
//! the slack: `k + j = S n` gives `k = S n` or `exists i. k + i = n`.
//!
//! The proof is `zero_or_succ` on the slack, `add_succ_at` to read the successor
//! out of the sum, `succ_inj` to take it off both sides, and `add_zero_at` for the
//! branch where the slack is zero. No rule is added and nothing is searched.

use burhan::kernel::Expr;

#[test]
fn the_slack_split_builds() {
    let (k, n, j) = (Expr::var("k"), Expr::var("n"), Expr::var("j"));
    let t = burhan::peano::le_succ_cases(&k, &n, &j).expect("the split builds");
    println!("{}", t.measure_line());
    println!(
        "le_succ_cases: {} records, {} occurrences\n  {}",
        t.steps(),
        t.occurrences(),
        burhan::peano::show(t.concl())
    );
    assert!(t.hyps().is_empty(), "the lemma carries no hypotheses");
    assert_eq!(
        burhan::peano::show(t.concl()),
        "forall k. forall n. forall j. ((k + j) = S(n) -> (k = S(n) or exists i. (k + i) = n))"
    );
}
