//! Integers as pairs of naturals.
//!
//! `a - b` is the pair `(a, b)`, and two pairs are the same integer exactly when
//! `a + d = c + b`. The kernel owns that meaning (`Prop::ZEq` with `z_intro` and
//! `z_elim`); this module is the arithmetic on top of it, and every step here is
//! a lemma the kernel already proves.
//!
//! What is here: reflexivity, symmetry, addition of two integers, and
//! transitivity - so two integer equalities compose. `z_trans` is what
//! cancellation was proved for: `x + d = y + d  |-  x = y` is an induction
//! whose statement is an implication, the kernel can state one (`Prop::Imp`,
//! `imp_intro`, `imp_elim`), and `peano::add_cancel` proves it. The rest of the
//! composition is `+`'s own laws: associativity and commutativity carry
//! `(a + f) + d` and `(e + b) + d` out of the two premises, and cancellation
//! drops the `d`.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::{
    add_congr, assume, imp_elim, imp_intro, lit_ne, mul_congr, refl, sym, z_elim, z_intro,
    zero_add_ax,
};
use crate::peano;







































/// The norm of `a + b*w`, written as the integer `a*a + b*b - a*b`.
///
/// `a*a` is the pair `(a1*a1 + a2*a2, a1*a2 + a2*a1)`, `b*b` the same at `b`, and
/// `a*b` the pair `(a1*b1 + a2*b2, a1*b2 + a2*b1)`; the sum of the first two minus
/// the third is the pair below, and the subtraction is the third pair's sides
/// swapped and added.
pub(crate) fn norm_coordinates(a1: &Term, a2: &Term, b1: &Term, b2: &Term) -> (Term, Term) {
    let p = |x: &Term, y: &Term| x.clone() * y.clone();
    let (a1a1, a2a2) = (p(a1, a1), p(a2, a2));
    let (b1b1, b2b2) = (p(b1, b1), p(b2, b2));
    let (a1b2, a2b1) = (p(a1, b2), p(a2, b1));
    let (a1b1, a2b2) = (p(a1, b1), p(a2, b2));
    let (a1a2, a2a1) = (p(a1, a2), p(a2, a1));
    let (b1b2, b2b1) = (p(b1, b2), p(b2, b1));
    let first = (a1a1 + a2a2) + ((b1b1 + b2b2) + (a1b2 + a2b1));
    let second = (a1a2 + a2a1) + ((b1b2 + b2b1) + (a1b1 + a2b2));
    (first, second)
}






/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about integers";


// The declarations below use this: the import sits with them so that adding
// a cell moves no theorem down a line.
use crate::cells::{cell, test, theorem};
use crate::recorder::nat_env;

// ---------------------------------------------------------------------------
// The cells of the `z` row: this is the module that defines the integers.
//
// One `cell!` per column, in the order the matrix prints them. A pull request
// that proves something about `z` edits this block and no other file, which
// is the point: the matrix was one tsv that every theorem pull request edited.
// `cargo xtask matrix --check` refuses a cell declared twice, a malformed one,
// and one the generated page does not carry.
// ---------------------------------------------------------------------------

cell! {
    row: "z",
    column: "commutative",
    state: "proved",
    evidence: [theorem("z_add_comm", "z.rs", 61, "f760f7506c2a2b63"), test("crates/burhan/tests/proofs.rs::integer_addition_does_not_depend_on_the_order")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "associative",
    state: "proved",
    evidence: [theorem("z_add_assoc", "z.rs", 78, "c2b4192286bcf8fb"), test("crates/burhan/tests/proofs.rs::integer_addition_does_not_depend_on_the_bracketing")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "distributive-left",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "a relation does not distribute over an operation",
}

cell! {
    row: "z",
    column: "distributive-right",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "a relation does not distribute over an operation",
}

cell! {
    row: "z",
    column: "identity",
    state: "proved",
    evidence: [theorem("z_refl", "z.rs", 40, "9f1b859492be1eb0")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "cancellation",
    state: "proved",
    evidence: [theorem("z_cancel_right", "z.rs", 127, "d1b9fc0322db5da3"), test("crates/burhan/tests/proofs.rs::an_integer_cancels_out_of_a_sum")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "monotone",
    state: "proved",
    evidence: [theorem("z_le_add", "zorder.rs", 313, "eb23a1b84bdfc7a8"), theorem("z_le_scale", "zorder.rs", 272, "00b9c67490729161"), test("crates/burhan/tests/proofs.rs::the_integer_order_survives_adding_and_scaling")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "total",
    state: "proved",
    evidence: [theorem("z_le_total", "zorder.rs", 211, "365342f8fc03db28"), test("crates/burhan/tests/proofs.rs::the_integer_order_is_total")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "distinct",
    state: "proved",
    evidence: [theorem("z_distinct", "z.rs", 172, "d9dde8494ffee8ab"), test("crates/burhan/tests/proofs.rs::two_different_integers_are_different")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "injective",
    state: "proved",
    evidence: [theorem("z_injective", "z.rs", 155, "0c53d29e9c1721ba"), test("crates/burhan/tests/proofs.rs::writing_a_natural_as_an_integer_loses_nothing")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "transport",
    state: "proved",
    evidence: [theorem("z_trans", "z.rs", 665, "4da6c9a8247241cf"), theorem("z_sym", "z.rs", 46, "35620a13bc9e1dd2"), test("crates/burhan/tests/integers.rs::two_integer_equalities_compose"), test("crates/burhan/tests/integers.rs::symmetry_is_reversible")],
    risk: "-",
    shape: "-",
    note: "-",
}

#[cfg(test)]
mod tests {



    use super::*;

    #[test]
    fn the_product_formula_names_the_identity_it_should() {
        let (a, b) = (Term::var("za"), Term::var("zb"));
        let product = z_mul(&a, &b, &Term::lit(1), &Term::lit(0)).expect("the formula builds");
        let one = z_mul_one(&a, &b).expect("the identity builds");
        assert!(product.hyps().is_empty(), "the formula carries no hypothesis");
        assert!(one.hyps().is_empty(), "the identity carries no hypothesis");
        println!("z_mul {}", crate::peano::show(product.concl()));
        println!("z_mul kernel_steps={}", product.steps());
        println!("z_mul_one {}", crate::peano::show(one.concl()));
        println!("z_mul_one kernel_steps={}", one.steps());
    }

    #[test]
    fn the_product_does_not_depend_on_the_representative() {
        let (a, b, c, d) = (Term::var("za"), Term::var("zb"), Term::var("zc"), Term::var("zd"));
        let (e, f, g, h) = (Term::var("ze"), Term::var("zf"), Term::var("zg"), Term::var("zh"));
        let first = assume(nat_env(), Prop::Eq(a.clone() + d.clone(), c.clone() + b.clone())).expect("the first equality is assumed");
        let second = assume(nat_env(), Prop::Eq(e.clone() + h.clone(), g.clone() + f.clone())).expect("the second equality is assumed");
        let product = z_mul_congr(&first, &second).expect("the product respects the representatives");
        assert_eq!(product.hyps().len(), 2, "the two integer equalities are the whole hypothesis");
        println!("z_mul_congr {}", crate::peano::show(product.concl()));
        println!("z_mul_congr kernel_steps={}", product.steps());
    }

    #[test]
    fn the_product_with_zero_is_zero_and_with_minus_one_swaps_the_sides() {
        let (a, b) = (Term::var("za"), Term::var("zb"));
        let zero = z_mul_zero(&a, &b).expect("the zero product builds");
        let neg = z_mul_neg(&a, &b).expect("the negation builds");
        assert!(zero.hyps().is_empty(), "the zero product carries no hypothesis");
        assert!(neg.hyps().is_empty(), "the negation carries no hypothesis");
        println!("z_mul_zero {}", crate::peano::show(zero.concl()));
        println!("z_mul_zero kernel_steps={}", zero.steps());
        println!("z_mul_neg {}", crate::peano::show(neg.concl()));
        println!("z_mul_neg kernel_steps={}", neg.steps());
    }












}



#[cfg(test)]
mod script_probe {
    use super::*;

    /// `z_add_comm`, the pair shape: two congruences and `z_intro`.
    #[test]
    fn z_add_comm_as_a_script() -> Result<(), Error> {
        let (a, b, c, d) = (
            Term::var("a"),
            Term::var("b"),
            Term::var("c"),
            Term::var("d"),
        );
        let hand = super::z_add_comm(&a, &b, &c, &d).expect("hand");
        let (ac, bd) = (a.clone() + c.clone(), b.clone() + d.clone());
        let eq = crate::peano::chain(&[
            add_congr(nat_env(), &refl(nat_env(), &ac).expect("refl"), &crate::peano::add_comm_at(&d, &b).expect("ac")).expect("c1"),
            add_congr(nat_env(), &crate::peano::add_comm_at(&a, &c).expect("ac"), &refl(nat_env(), &bd).expect("refl")).expect("c2"),
        ])
        .expect("chain");
        let script = z_intro(&ac, &bd, &(c.clone() + a.clone()), &(d.clone() + b.clone()), &eq).expect("z_intro");
        crate::tactics::report_probe("z_add_comm", &hand, &script);
        Ok(())
    }
}
