//! `(e_s + e_t) * e_u = e_s * e_u + e_t * e_u` on every triple of blades.
//!
//! The exterior product is bilinear by construction - each coordinate of a
//! product is the sum of the table entries its pairs contribute - and this is the
//! right-linear half of that, stated where the kernel checks it: 64 numeral
//! identities at two generators, one per triple, each discharged by `z_intro`
//! over `eval_lit`.
//!
//! The theorem is not in `grassmann::derived()` yet, on purpose: registering it
//! moves the catalogue pin, and the pin may only move through
//! `cargo xtask catalogue --raise-pin` with a reason, which is a gate run this
//! change has not had. The theorem and its numbers are here so the pin move is a
//! decision and not a surprise.

use burhan::grassmann::mul_add_right;

#[test]
fn the_product_is_linear_on_the_right() {
    let t = mul_add_right(2).expect("the theorem builds");
    println!("{}", t.measure_line());
    println!(
        "mul_add_right: {} records, {} occurrences, {} hypotheses",
        t.steps(),
        t.occurrences(),
        t.hyps().len()
    );
    assert!(t.hyps().is_empty(), "the theorem carries no hypotheses");
    assert!(t.occurrences() > 0);
}

/// Three generators is 512 instances of the same identity, and it does not build:
/// the term `conjoin` hands to `and_intro` runs out of stack before the kernel
/// sees it (the process aborts with "fatal runtime error: stack overflow"). That
/// is a capability limit of this shape and not a defect in the theorem - the
/// identity is the same one at every generator count - so two is the shape this
/// module states its theorems at, the same choice `derived()` makes for every
/// theorem in it. Anyone wanting three should expect to pay for a different
/// conjunction, not to find a bug here.
#[test]
fn two_generators_is_the_shape() {
    let t = mul_add_right(2).expect("the theorem builds");
    println!("{}", t.measure_line());
    assert!(t.occurrences() > 0);
}
