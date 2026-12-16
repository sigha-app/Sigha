//! `alpha * conj(alpha) = (N, 0)`: the product with the mirror is the norm.
//!
//! The mirror is `conjugate_coords`, which is addition only - the real coordinate
//! gains `-Im(alpha)` and the imaginary pair is swapped. This is the identity that
//! says what the mirror is for: the product with it lands on the norm in the real
//! coordinate and on zero in the imaginary one.
//!
//! The number is not the estimate it was proposed with. The proposal guessed
//! 50-150 records; measured, it is 1,629 records and 6,985 occurrences. The reason
//! is the shape of the two coordinates: each is a polynomial identity in the four
//! halves of `alpha` over the signed pairs, and `integer_pair_equal` opens both
//! sides and matches them, so the cost is the expansion and the match rather than
//! a handful of rewrites. The statement is the one the proposal asked for; only
//! the cost was off.

#[test]
fn the_mirror_identity_is_registered_and_measures() {
    let all = burhan::eisenstein::derived().expect("the list builds");
    let (_, t) = all
        .iter()
        .find(|(name, _)| *name == "mirror_identity")
        .expect("the identity is registered");
    println!("{}", t.measure_line());
    println!(
        "mirror_identity: {} records, {} occurrences, {:?}",
        t.steps(),
        t.occurrences(),
        t.derivation_state()
    );
    assert_eq!(format!("{:?}", t.derivation_state()), "\"emittable\"");
    assert!(t.hyps().is_empty(), "the identity carries no hypotheses");
}
