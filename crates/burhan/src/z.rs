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













































/// The heading `show::report` prints this module under.
pub const LABEL: &str = "derived about integers";


// The declarations below use this: the import sits with them so that adding
// a cell moves no theorem down a line.
use crate::cells::{cell, none, script, test};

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
    evidence: [script("z_add_comm", "library.proofs")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "associative",
    state: "proved",
    evidence: [script("z_add_assoc", "library.proofs")],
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
    evidence: [script("z_refl", "library.proofs")],
    risk: "-",
    shape: "-",
    note: "the entry behind this cell used a tactic the surface does not have and was refused for weeks; it closes at 3 steps and 2 aux now, with `identity`",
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
    state: "proved",
    evidence: [script("refute_integer_one_minus_two_is_zero", "library.proofs")],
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
