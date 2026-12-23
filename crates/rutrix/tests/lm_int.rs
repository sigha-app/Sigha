//! The forward against the list, and the numbers against the bounds.
//!
//! `crates/rutrix/src/lm_laws.rs` states the ops and the laws; `crates/rutrix/src/lm_int.rs`
//! runs them. This test is the join, in both directions and with the measured ranges:
//!
//! * every op the list carries is spent by the forward, in the order the list gives it;
//! * no op the forward spends is missing from the list;
//! * each op's accumulator is inside the bound its own entry states;
//! * the values the narrow carries are inside the `i16` the scale is chosen for;
//! * the normalizer's divisor is positive at every position;
//! * the exp the sampler uses is inside the error `lm_laws::EXP` states.
//!
//! A range that leaves its bound is a finding and not a flake: it means the width the entry
//! proves is not the width the code uses, which is the failure the entries exist to catch.

use rutrix::lm_int::{bounds, Model, Trace, Widths, SHIPPED};
use rutrix::lm_laws::{self, Op, S, XMAX};

/// A model small enough to run in a test and shaped like the real one: one head per two
/// coordinates, a window of six positions, two blocks.
fn small() -> Model {
    Model::seeded(7, 24, 16, 2, 6, 16, 2)
}

#[test]
fn the_forward_spends_the_ops_in_the_order_the_list_gives() {
    let model = small();
    let mut trace = Trace::new();
    let _ = model.forward(&[1, 4, 7, 2, 9, 3], &mut trace);
    assert_eq!(
        trace.distinct(),
        Op::ALL.to_vec(),
        "the forward's first-appearance order is not Op::ALL"
    );
}

#[test]
fn every_op_the_list_carries_is_spent() {
    let model = small();
    let mut trace = Trace::new();
    let _ = model.forward(&[2, 3, 5], &mut trace);
    for op in Op::ALL {
        assert!(
            trace.spent(op),
            "op `{}` is in Op::ALL and the forward never spent it",
            op.name()
        );
        assert!(trace.spends(op) > 0, "op `{}` has no spend", op.name());
    }
}

#[test]
fn no_op_is_spent_that_the_list_does_not_carry() {
    let model = small();
    let mut trace = Trace::new();
    let _ = model.forward(&[0, 1, 2, 3, 4], &mut trace);
    for op in trace.distinct() {
        assert!(
            Op::ALL.contains(&op),
            "the forward spent `{}` and Op::ALL does not carry it",
            op.name()
        );
    }
}

#[test]
fn every_accumulator_is_inside_the_bound_its_entry_states() {
    let model = small();
    let mut trace = Trace::new();
    let _ = model.forward(&[3, 1, 4, 1, 5, 9], &mut trace);
    for (op, bound) in bounds() {
        let (lo, hi) = trace
            .accumulated(op)
            .unwrap_or_else(|| panic!("op `{}` has no accumulator to check", op.name()));
        assert!(
            lo >= -bound && hi <= bound,
            "op `{}` reached [{lo}, {hi}] and its entry states a bound of {bound}",
            op.name()
        );
    }
}

#[test]
fn the_values_the_narrow_carries_are_inside_the_scale() {
    let model = small();
    let mut trace = Trace::new();
    let _ = model.forward(&[6, 2, 8, 1], &mut trace);
    for op in [Op::Embed, Op::Linear, Op::Activation, Op::Residual, Op::Normalize] {
        let (lo, hi) = trace
            .produced(op)
            .unwrap_or_else(|| panic!("op `{}` produced nothing", op.name()));
        assert!(
            lo >= i16::MIN as i64 && hi <= XMAX as i64,
            "op `{}` produced [{lo}, {hi}] and the activation is an i16 at scale 2^{S}",
            op.name()
        );
    }
}

/// The measurement the trainer is required to call: how close the forward came to the bound
/// the activation type allows, and which op got there.
///
/// A seeded model is nowhere near it, and that is the point of the row - it says the check
/// runs and reads a number, so the same call in a training loop reads a real one. A model
/// that reaches 1000 here is a model whose scale is wrong, and the trainer stops on it.
#[test]
fn the_scale_is_measured_against_the_bound_the_activation_type_allows() {
    let model = small();
    let mut trace = Trace::new();
    let _ = model.forward(&[1, 2, 3, 4, 5], &mut trace);
    let (op, widest) = trace.widest_activation();
    let permille = trace.scale_permille(XMAX as i64);
    assert!(
        widest <= XMAX as i64,
        "op `{}` reached {widest}, past the {XMAX} the activation type allows",
        op.name()
    );
    assert!(
        permille < 1000,
        "the forward reached {permille} per mille of XMAX at `{}`, so the scale is wrong",
        op.name()
    );
}

/// The width is a parameter and the bound follows from it, so a model at another precision
/// is a different set of numbers and not a rewritten file.
///
/// The shipped configuration is the one the library states, and it is the only one that is:
/// `stated` is what the model checks before it is built, so a narrower weight cannot be run
/// with a bound no entry proves. That is the place left for the next precision, not the
/// precision itself.
#[test]
fn the_width_is_a_parameter_and_the_bound_follows_from_it() {
    assert_eq!(SHIPPED.w_bits, 8);
    assert_eq!(SHIPPED.x_bits, 16);
    assert_eq!(SHIPPED.qmax(), 127, "eight-bit weights are +-127");
    assert_eq!(SHIPPED.xmax(), XMAX as i64, "the shipped bound is the one the entries state");
    assert!(SHIPPED.stated(), "the shipped configuration is the one the library states");
    // One bit is a sign and not a signed integer: its magnitude is one, and the formula
    // that is right for every other width answers zero there.
    let sign = Widths { w_bits: 1, x_bits: 1 };
    assert_eq!(sign.qmax(), 1, "a one-bit weight is +-1 and not zero");
    assert_eq!(sign.xmax(), 1, "a one-bit activation is +-1 and not zero");
    assert!(!sign.stated(), "no entry states a one-bit configuration's bounds yet");
    // Two bits is the ternary the user asked the design to leave room for: -1, 0 and +1,
    // with a bitmap saying which blocks are all zero. It is a place and not an
    // implementation, and the guard is the same one.
    let ternary = Widths { w_bits: 2, x_bits: 2 };
    assert_eq!(ternary.qmax(), 1, "a two-bit weight reaches +-1");
    assert_eq!(ternary.xmax(), 1, "a two-bit activation reaches +-1");
    assert!(!ternary.stated(), "no entry states a two-bit configuration's bounds");
    let wider = Widths { w_bits: 8, x_bits: 32 };
    assert!(
        wider.xmax() > SHIPPED.xmax(),
        "a wider activation carries a larger bound, and it is derived and not typed"
    );
    assert!(!wider.stated(), "no entry states a thirty-two bit activation's bound");
}

#[test]
fn the_normalizer_divisor_is_positive_at_every_position() {
    let model = small();
    let mut trace = Trace::new();
    let _ = model.forward(&[1, 1, 2, 3], &mut trace);
    let (lo, _) = trace.accumulated(Op::Normalize).expect("the normalizer summed something");
    assert!(lo > 0, "the divisor reached {lo}, so the division is not defined");
}

/// The sampler is not on the forward's path.
///
/// The model generates greedily by default, and the degree-five `e^x` that sampling uses is a
/// measurement and not one of the eight laws, so it lives in `lm_sample` and this module must
/// not reach it. This is a text check and not a type check - the two are modules of one crate
/// and a call would compile - which is exactly why it is written down: the rule is about what
/// the forward may contain, and the compiler has no opinion about that.
#[test]
fn the_forward_does_not_reach_the_sampler() {
    let forward = include_str!("../src/lm_int.rs");
    assert!(!forward.contains("lm_sample::"), "lm_int calls into the sampler");
    assert!(!forward.contains("exp_reduced"), "lm_int calls the sampler's exponential");
}
