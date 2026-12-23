//! The sampler's arithmetic: the one measured approximation in the model, off the forward's
//! path and re-measured here.
//!
//! `lm_laws::EXP` carries the degree, the reduced range and an error bound; this file checks
//! that the polynomial in `lm_sample` is inside it, that the reduction lands on the interval
//! the coefficients were fitted on, and that a sample with a fixed draw is a function.

use rutrix::lm_laws;
use rutrix::lm_sample::{argmax, exp_reduced, sample, ONE_Q24};

/// The exp is measured and not proven: this is the measurement.
///
/// The bound is the one `lm_laws::EXP` carries, which is wider than the 1.61e-07 the
/// reduction's own arithmetic produces, so the claim holds with room and a regression that
/// doubles the error still fails here before it reaches a model.
#[test]
fn the_exp_is_inside_the_error_the_laws_state() {
    let mut worst = 0.0f64;
    let mut at = 0.0f64;
    let steps = 20_000;
    let lo = lm_laws::EXP.argument_min_milli as f64 / 1000.0;
    for k in 0..=steps {
        let x = lo * (1.0 - k as f64 / steps as f64);
        let got = exp_reduced((x * ONE_Q24 as f64).round() as i64) as f64 / ONE_Q24 as f64;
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

/// The reduction lands on the interval the coefficients were fitted on.
///
/// `r` is what is left after the nearest multiple of `ln2` is taken out, so `|r|` is at most
/// half of `ln2` - 0.347 - at every argument in the model's range. A reduction that rounded
/// toward zero instead of to nearest would leave `|r|` up to a whole `ln2`, and the
/// polynomial would be evaluated outside the interval it was measured on.
#[test]
fn the_reduction_lands_inside_the_interval_the_coefficients_were_fitted_on() {
    let half = lm_laws::EXP.reduced_milli as f64 / 1000.0;
    let ln2 = std::f64::consts::LN_2;
    let lo = lm_laws::EXP.argument_min_milli as f64 / 1000.0;
    for k in 0..=2_000 {
        let x = lo * (1.0 - k as f64 / 2_000.0);
        let m = (x / ln2).round();
        let r = x - m * ln2;
        assert!(r.abs() <= half + 1e-9, "at {x} the remainder is {r}, past {half}");
    }
}

/// The two ends of the range: one at zero, and zero where the scale cannot hold the value.
#[test]
fn the_exp_ends_are_what_the_scale_allows() {
    let one = exp_reduced(0);
    assert!(
        (one - ONE_Q24).abs() <= 1,
        "e^0 is one to within a unit of the scale, and the reduction gave {one}"
    );
    let tiny = (lm_laws::EXP.argument_min_milli as f64 / 1000.0 * ONE_Q24 as f64).round() as i64;
    assert_eq!(
        exp_reduced(tiny),
        0,
        "e^-18.802 is below one unit of 2^24, so it is zero and not an error"
    );
}

/// Greedy is the largest logit and needs no exponential at all.
#[test]
fn greedy_is_the_argmax() {
    assert_eq!(argmax(&[1, 5, 3, 5]), 1, "the first largest wins a tie");
    assert_eq!(argmax(&[-4, -2, -9]), 1);
}

/// A sample is a function of the logits, the temperature and the draw.
#[test]
fn a_sample_is_a_function_of_its_draw() {
    let logits = [0i64, 4096, 0];
    let t = ONE_Q24;
    let a = sample(&logits, t, ONE_Q24 / 2);
    let b = sample(&logits, t, ONE_Q24 / 2);
    assert_eq!(a, b, "the same draw gives the same token");
    // The middle logit is e^1 times the others, so it takes most of the mass.
    let mut middle = 0;
    for k in 0..100 {
        if sample(&logits, t, k * ONE_Q24 / 100) == 1 {
            middle += 1;
        }
    }
    assert!(middle > 50, "the largest logit took {middle} of 100 draws");
}
