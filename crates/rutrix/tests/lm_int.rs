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

use rutrix::lm_int::{bounds, exp_reduced, Model, Trace};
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
    let permille = trace.scale_permille();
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

#[test]
fn the_normalizer_divisor_is_positive_at_every_position() {
    let model = small();
    let mut trace = Trace::new();
    let _ = model.forward(&[1, 1, 2, 3], &mut trace);
    let (lo, _) = trace.accumulated(Op::Normalize).expect("the normalizer summed something");
    assert!(lo > 0, "the divisor reached {lo}, so the division is not defined");
}

/// The exp is measured and not proven: this is the measurement.
///
/// The bound is the one `lm_laws::EXP` carries, which is wider than the 1.61e-07 the
/// reduction's own arithmetic produces, so the claim holds with room and a regression that
/// doubles the error still fails here before it reaches the model.
#[test]
fn the_exp_is_inside_the_error_the_laws_state() {
    let mut worst = 0.0f64;
    let mut at = 0.0f64;
    let steps = 20_000;
    for k in 0..=steps {
        let x = -18.802 + 18.802 * (k as f64) / (steps as f64);
        let got = exp_reduced((x * (1u64 << 24) as f64).round() as i64) as f64 / (1u64 << 24) as f64;
        let want = x.exp();
        let e = (got - want).abs();
        if e > worst {
            worst = e;
            at = x;
        }
    }
    let bound = lm_laws::EXP.max_error_e9 as f64 / 1e9;
    assert!(
        worst <= bound,
        "the reduction's error is {worst:e} at {at}, and the entry states {bound:e}"
    );
}

/// `e^0` is one and `e^-18.802` underflows to zero at `2^24`: both are the arithmetic the
/// sampler has, stated here so a change that breaks either is named.
#[test]
fn the_exp_ends_are_what_the_scale_allows() {
    let one = exp_reduced(0);
    assert!(
        (one - (1i64 << 24)).abs() <= 1,
        "e^0 is one to within a unit of the scale, and the reduction gave {one}"
    );
    assert_eq!(exp_reduced((-18.802 * (1u64 << 24) as f64).round() as i64), 0);
}
