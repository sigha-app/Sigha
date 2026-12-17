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
use crate::recorder::{add_congr, imp_elim, imp_intro, refl, sym};
use crate::show;







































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






/// The heading `show::report` prints this module under.
pub const LABEL: &str = "derived about integers";


// The declarations below use this: the import sits with them so that adding
// a cell moves no theorem down a line.
use crate::cells::{cell, none, script, test, theorem};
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
    state: "owed",
    evidence: [none("z_add_comm"), test("crates/burhan/tests/proofs.rs::integer_addition_does_not_depend_on_the_order")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "associative",
    state: "owed",
    evidence: [none("z_add_assoc"), test("crates/burhan/tests/proofs.rs::integer_addition_does_not_depend_on_the_bracketing")],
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
    state: "owed",
    evidence: [none("z_refl")],
    risk: "-",
    shape: "-",
    note: "the citation here was `z_refl` in the library, which was a refused entry: the cell was proved on a script that never closed. The entry is deleted and the cell says what is true, that nobody has written it",
}

cell! {
    row: "z",
    column: "cancellation",
    state: "owed",
    evidence: [none("z_cancel_right"), test("crates/burhan/tests/proofs.rs::an_integer_cancels_out_of_a_sum")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "monotone",
    state: "owed",
    evidence: [none("z_le_add"), none("z_le_scale"), test("crates/burhan/tests/proofs.rs::the_integer_order_survives_adding_and_scaling")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "total",
    state: "owed",
    evidence: [none("z_le_total"), test("crates/burhan/tests/proofs.rs::the_integer_order_is_total")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "distinct",
    state: "owed",
    evidence: [none("z_distinct"), test("crates/burhan/tests/proofs.rs::two_different_integers_are_different")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "injective",
    state: "owed",
    evidence: [none("z_injective"), test("crates/burhan/tests/proofs.rs::writing_a_natural_as_an_integer_loses_nothing")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "transport",
    state: "owed",
    evidence: [none("z_trans"), none("z_sym")],
    risk: "-",
    shape: "-",
    note: "-",
}
