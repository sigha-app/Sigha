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
use crate::peano::{
    add_assoc_at, add_comm_at, add_succ_at, add_zero_at, chain, mul_assoc_at, mul_succ_at, mul_zero_at,
};



/// The statement `forall c c'. (Pow(a, b, c) -> (Pow(a, b, c') -> c = c'))`.
fn statement(a: &Term, b: &Term) -> Prop {
    let c = Term::var("c");
    let other = Term::var("__c");
    Prop::All(
        "c".to_string(),
        Box::new(Prop::All(
            "__c".to_string(),
            Box::new(Prop::Imp(
                Box::new(Prop::Eq(Term::pow(a.clone().clone(), b.clone().clone()), c.clone().clone())),
                Box::new(Prop::Imp(
                    Box::new(Prop::Eq(Term::pow(a.clone().clone(), b.clone().clone()), other.clone().clone())),
                    Box::new(Prop::Eq(c, other)),
                )),
            )),
        )),
    )
}

/// What a branch of `exists_elim` assumes: the body of the existential at the
/// name the branch invents.
fn assumed_body(t: &Thm, fresh: &str) -> Result<Prop, Error> {
    match t.concl() {
        Prop::Exists(name, body) => subst(body, name, &Term::var(fresh)),
        _ => Err(Error::Shape("pow: expected an existential")),
    }
}


/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about powers";





/// The statement of monotonicity at one witness: `m <= n` with `k` the amount by
/// which `n` passes `m`, and then the values compare the same way.
fn grows_at(a: &Term, m: &Term, n: &Term, k: &Term, b: &Term, c: &Term) -> Prop {
    Prop::Imp(
        Box::new(Prop::Le(m.clone(), n.clone(), k.clone())),
        Box::new(Prop::Imp(
            Box::new(Prop::Eq(Term::pow(a.clone().clone(), m.clone().clone()), b.clone().clone())),
            Box::new(Prop::Imp(
                Box::new(Prop::Eq(Term::pow(a.clone().clone(), n.clone().clone()), c.clone().clone())),
                Box::new(Prop::Exists(
                    "w".to_string(),
                    Box::new(Prop::Le(b.clone(), c.clone(), Term::var("w"))),
                )),
            )),
        )),
    )
}

/// `forall n b c.` over the statement at one witness.
fn grows(k: &Term, a: &Term, m: &Term) -> Prop {
    let (n, b, c) = (Term::var("n"), Term::var("b"), Term::var("c"));
    Prop::All(
        "n".to_string(),
        Box::new(Prop::All(
            "b".to_string(),
            Box::new(Prop::All(
                "c".to_string(),
                Box::new(grows_at(a, m, &n, k, &b, &c)),
            )),
        )),
    )
}



// The declarations below use this: the import sits with them so that adding
// a cell moves no theorem down a line.
use crate::cells::{cell, test, theorem};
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
    state: "refuted",
    evidence: [test("crates/burhan/tests/refutations.rs::a_power_is_not_commutative")],
    risk: "-",
    shape: "-",
    note: "false: 2^3 = 8 and 3^2 = 9; refutations.rs asserts the equation between them is refused",
}

cell! {
    row: "pow",
    column: "associative",
    state: "proved",
    evidence: [theorem("pow_associative", "pow.rs", 264, "5531350bcb58afb7"), test("crates/burhan/tests/proofs.rs::a_power_of_a_power_multiplies_the_exponents")],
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
    state: "proved",
    evidence: [theorem("pow_identity", "pow.rs", 22, "cda47cf032cbafeb"), test("crates/burhan/tests/proofs.rs::the_first_power_of_a_base_is_the_base")],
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
    state: "proved",
    evidence: [theorem("pow_monotone", "pow.rs", 380, "3f3d6296fc688ead"), test("crates/burhan/tests/proofs.rs::a_power_grows_with_its_exponent"), test("crates/burhan/tests/bounds.rs::h264_sps_the_frame_num_width_is_a_shift_a_u32_can_take"), test("crates/burhan/tests/bounds.rs::hevc_sps_the_sizes_are_shifts_a_usize_can_take")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "pow",
    column: "total",
    state: "proved",
    evidence: [theorem("pow_total", "pow.rs", 482, "f41b6cb6e62c7198"), test("crates/burhan/tests/proofs.rs::every_power_has_a_value"), test("crates/burhan/tests/pow.rs::a_power_that_overflows_is_refused")],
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
    state: "proved",
    evidence: [theorem("pow_unique", "pow.rs", 33, "9ed43bd406c3a18d"), test("crates/burhan/tests/pow.rs::a_power_is_a_function_of_its_base_and_exponent"), test("crates/burhan/tests/pow.rs::uniqueness_at_an_exponent_ties_two_values_together"), test("crates/burhan/tests/pow.rs::a_wrong_value_for_a_power_collapses_to_a_false_equation")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "pow",
    column: "transport",
    state: "proved",
    evidence: [theorem("pow_congr", "kernel.rs", 1097, "8c36977f96dbd56d"), test("crates/burhan/tests/pow_congr.rs::an_exponent_is_rewritten_across_an_equation"), test("crates/burhan/tests/pow_congr.rs::a_base_is_rewritten_across_an_equation"), test("crates/burhan/tests/pow_congr.rs::every_occurrence_is_rewritten")],
    risk: "-",
    shape: "-",
    note: "-",
}
