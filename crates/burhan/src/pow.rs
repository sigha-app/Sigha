//! A power is a function of its base and its exponent.
//!
//! `Pow(a, b, c)` says `a ^ b = c`, and the two inversion rules let a proof open
//! one. What they do not give for free is that `c` is the only value that fits:
//! that is a theorem here, by induction on the exponent, and it is the theorem a
//! cycle argument needs when it writes `2 ^ c` on one side and `3 ^ a` on the
//! other and has to know each side means one number.

use crate::at;
use crate::close;
use crate::kernel::{Error, Term, Prop, Thm};
use crate::numeral::Op;
use crate::recorder::*;

/// The heading `show::report` prints this module under.
pub const LABEL: &str = "derived about powers";

// The declarations below use this: the import sits with them so that adding
// a cell moves no theorem down a line.
use crate::cells::{cell, none, test, theorem};
use crate::recorder::nat_env;

// ---------------------------------------------------------------------------
// The cells of the `pow` row: this is the module that defines the power relation.
//
// One `cell!` per column, in the order the matrix prints them. A pull request
// that proves something about `pow` edits this block and no other file, which
// is the point: the matrix was one tsv that every theorem pull request edited.
// `cargo xtask matrix --check` refuses a cell declared twice, a malformed one,
// and one the generated page does not carry.
// ---------------------------------------------------------------------------

cell! {
    row: "pow",
    column: "commutative",
    state: "owed",
    evidence: [none("pow_commutative")],
    risk: "-",
    shape: "-",
    note: "false: 2^3 = 8 and 3^2 = 9; refutations.rs asserts the equation between them is refused",
}

cell! {
    row: "pow",
    column: "associative",
    state: "owed",
    evidence: [none("pow_associative"), test("crates/burhan/tests/proofs.rs::a_power_of_a_power_multiplies_the_exponents")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "pow",
    column: "distributive-left",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "a relation does not distribute over an operation",
}

cell! {
    row: "pow",
    column: "distributive-right",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "a relation does not distribute over an operation",
}

cell! {
    row: "pow",
    column: "identity",
    state: "owed",
    evidence: [none("pow_identity"), test("crates/burhan/tests/proofs.rs::the_first_power_of_a_base_is_the_base")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "pow",
    column: "cancellation",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "cancellation presupposes a function; `Pow(a, b, c)` is a relation, so there is no `a^b` to cancel",
}

cell! {
    row: "pow",
    column: "monotone",
    state: "owed",
    evidence: [none("pow_monotone")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "pow",
    column: "total",
    state: "owed",
    evidence: [none("pow_total")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "pow",
    column: "distinct",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "distinctness of exponents presupposes the function `a^b`; the relation gives a value, not a function",
}

cell! {
    row: "pow",
    column: "injective",
    state: "owed",
    evidence: [none("pow_unique")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "pow",
    column: "transport",
    state: "owed",
    evidence: [none("pow_congr"), test("crates/burhan/tests/pow_congr.rs::an_exponent_is_rewritten_across_an_equation"), test("crates/burhan/tests/pow_congr.rs::a_base_is_rewritten_across_an_equation"), test("crates/burhan/tests/pow_congr.rs::every_occurrence_is_rewritten")],
    risk: "-",
    shape: "-",
    note: "-",
}
