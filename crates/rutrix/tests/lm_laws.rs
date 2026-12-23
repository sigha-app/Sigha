//! The two directions: the ops against the library, and the library against the ops.
//!
//! `crates/rutrix/src/lm_laws.rs` names the operations the model's forward runs and the
//! entries that state each one. This test is what makes that naming a check rather than a
//! comment: an op whose entry is not in `crates/burhan/library.proofs` fails here, and an
//! entry in the model's list that no op names fails here too. One direction alone passes
//! trivially - a list of ops whose laws were deleted still names them, and a list of laws
//! that no code reaches still proves - so both are written and neither is allowed to be the
//! one that runs.

use rutrix::lm_laws::{self, Op};

/// Every op names a law, and every law it names is an entry the library carries.
#[test]
fn every_op_names_a_law_the_library_carries() {
    for op in Op::ALL {
        assert!(!op.laws().is_empty(), "op `{}` names no law", op.name());
        for law in op.laws() {
            assert!(
                lm_laws::entry_exists(law),
                "op `{}` names `{law}`, and library.proofs has no entry of that name",
                op.name()
            );
        }
    }
}

/// Every entry the model lists is named by an op: a law the list keeps and no op uses is a
/// law that stopped being part of the model, and the list is the side that would hide it.
#[test]
fn every_entry_the_model_lists_is_an_op_s_law() {
    for entry in lm_laws::ENTRIES {
        let named = Op::ALL.iter().any(|op| op.laws().contains(&entry));
        assert!(
            named,
            "`{entry}` is in the model's entry list and no op names it, so nothing in the forward rests on it"
        );
    }
}

/// The two lists are the same set, which is the direction pair stated once.
#[test]
fn the_ops_and_the_entries_are_the_same_set() {
    lm_laws::ops_and_laws_agree().expect("the ops and the entries disagree");
}

/// Every entry the model names closes in the kernel, in the base environment.
#[test]
fn every_entry_the_model_names_proves() {
    lm_laws::prove().expect("an entry the model names does not prove");
}

/// The arithmetic entries add up, computed from their own goal lines.
///
/// `exists k. A + k = B` is true for any `A` with `B >= A`, so a witness computed from a
/// different product than the goal states is a proof of a true statement about the wrong
/// quantity. That is the one failure a kernel cannot see, and this is the row that sees it.
#[test]
fn the_arithmetic_entries_add_up() {
    lm_laws::arithmetic_holds().expect("an arithmetic entry's witness does not add up to its own goal");
}

/// The binary laws prove, and they are in the library before any op spends them.
///
/// The order is the point: the law a model rests on lands first, and the model that would
/// spend it is refused until the bounds that go with it are stated too.
#[test]
fn the_binary_laws_prove() {
    lm_laws::prove_binary().expect("a binary law does not prove");
}

/// Every number the entries state is the number the code uses.
#[test]
fn the_entries_state_the_numbers_the_code_uses() {
    lm_laws::constants_hold().expect("an entry states a number this crate no longer uses");
}

/// The exp numbers are the measurement, not a proof, and this row is the one place they are
/// written down as a claim a test can fail on.
///
/// It is a `#[test]` and not a proof on purpose: `2.41e-06` is the largest error of a
/// degree-five polynomial over `[-0.347, 0.347]`, and this language has no floats, so no
/// entry can state it. `crates/rutrix/tests/lm_int.rs` re-measures the polynomial itself;
/// this row only pins what the model's constants say it is.
#[test]
fn the_exp_numbers_are_the_measured_ones() {
    let exp = &lm_laws::EXP;
    assert_eq!(exp.degree, 5, "the reduced polynomial's degree moved");
    assert_eq!(exp.max_error_e9, 2_000, "the error bound moved");
    assert_eq!(exp.argument_min_milli, -18_802, "the widest exp argument moved");
    assert_eq!(exp.reduced_milli, 347, "the reduced range moved");
    assert!(
        exp.reduced_milli > 0 && exp.reduced_milli < 1_000,
        "the reduced range is inside one ln2, so the reduction lands on the interval it was measured on"
    );
}

/// `XMAX` is derived from the polynomial and not chosen at the type's edge.
///
/// The activation is `s(t) = (t*t >> S) + t` and its output has to fit the same `i16` its
/// input does, so the bound is the largest `t` that stays inside. A bound taken at
/// `i16::MAX` would let `s` produce 294895 - nineteen bits - and the check that read as
/// `XMAX <= i16::MAX` would have been guarding a quantity the code never computes.
#[test]
fn the_activation_bound_is_the_one_the_polynomial_allows() {
    let s = |t: i64| ((t * t) >> lm_laws::S) + t;
    let x = lm_laws::XMAX as i64;
    assert!(s(x) <= i16::MAX as i64, "s({x}) = {} does not fit an i16", s(x));
    assert!(
        s(x + 1) > i16::MAX as i64,
        "XMAX could be larger: s({}) = {} still fits",
        x + 1,
        s(x + 1)
    );
}

/// The widths the model fixes are the widths the entries are proved against, in the units
/// the forward uses them: an activation at scale `2^S` inside `+-XMAX`, and `XMAX` inside an
/// `i16`.
#[test]
fn the_widths_are_the_ones_the_types_carry() {
    assert_eq!(lm_laws::S, 12, "the activation scale moved");
    assert!(lm_laws::XMAX < i16::MAX as u128, "an activation must fit an i16");
    assert!(lm_laws::QMAX <= i8::MAX as u128, "a weight must fit an i8");
    assert_eq!(lm_laws::ACC_BOUND, 1u128 << 31, "the accumulator bound is 2^31");
    assert_eq!(lm_laws::WS_BOUND, 1u128 << 63, "the weighted sum's bound is 2^63");
    assert_eq!(lm_laws::D % 4, 0, "d splits into four heads");
}
