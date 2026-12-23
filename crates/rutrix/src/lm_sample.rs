//! The sampler: the one place the model's output is turned into a token, and the only place
//! an exponential is computed.
//!
//! WHY THIS IS NOT IN `lm_int`. The model's forward is a sequence of laws - eight of them,
//! every one an identity in the integers - and an exponential is not one of them: it is a
//! degree-five polynomial that agrees with `e^x` to 1.61e-07 over the range the logits
//! produce, which is a measurement and not a proof. Putting it in the forward would put a
//! measured number on the path every token takes. It lives here instead, and the forward's
//! own source must not mention it: `crates/rutrix/tests/lm_int.rs` reads `lm_int.rs` and
//! fails if the word appears there.
//!
//! GREEDY IS THE DEFAULT. The engine generates by taking the largest logit, which needs no
//! exponential at all; [`sample`] is the opt-in path, and a run that never calls it pays
//! nothing. That is why removing the exp from the forward costs nothing: it was never on the
//! path a greedy run takes.
//!
//! THE REDUCTION IS THE MEASURED ONE. `x = m*ln2 + r` with `m` the nearest integer to
//! `x/ln2`, `2^m` a shift and `p(r)` the degree-five interpolation of `e^r` on
//! `[-0.347, 0.347]`. The coefficients are at scale `2^24`, so `x` is at `2^24` and the
//! result is at `2^24`. `lm_laws::EXP` carries the degree, the range and the error bound, and
//! `crates/rutrix/tests/lm_sample.rs` re-measures the error.

/// The polynomial's coefficients, low order first, at scale `2^24`.
///
/// They are the Chebyshev interpolation of `e^r` on `[-0.347, 0.347]`, which is where the
/// reduction puts `r`: the interval is half of `ln2`, so every argument lands inside it.
pub const EXP_COEF_Q24: [i64; 6] = [16_777_217, 16_777_216, 8_388_417, 2_796_175, 703_269, 140_412];

/// `ln2` at scale `2^24`: the multiplier the reduction subtracts `m` times.
pub const LN2_Q24: i64 = 11_629_080;

/// `1/ln2` at scale `2^24`: the multiplier that finds `m`. `x * INV_LN2_Q24` is at `2^48`,
/// which is why the reduction shifts by 48 and not by 24.
pub const INV_LN2_Q24: i64 = 24_204_406;

/// The largest `|m|` the reduction allows, so an argument out of range saturates instead of
/// shifting an `i64` out of its width.
pub const EXP_MAX_M: i64 = 30;

/// One at the sampler's scale.
pub const ONE_Q24: i64 = 1 << 24;

/// `e^x` at scale `2^24`, by the reduction and the degree-five polynomial.
pub fn exp_reduced(x_q24: i64) -> i64 {
    // The clamp comes before the multiply that finds `m`, not after it. `x * INV_LN2_Q24` is
    // at scale 2^48, so any `|x|` above about 2^38 leaves the i64 width on the way in: a
    // saturated `m` read afterwards cannot undo a product that already wrapped. `e^-30` is
    // zero at this scale and `e^30` is past anything a weight can be, so clipping the
    // argument loses nothing a caller could have seen.
    let limit = EXP_MAX_M * LN2_Q24;
    let x_q24 = x_q24.clamp(-limit, limit);
    // `m` needs no clamp of its own now: the argument is inside `EXP_MAX_M * ln2`, so the
    // nearest integer to `x/ln2` is inside `EXP_MAX_M` already. The clamp that used to sit
    // here was the guard in the wrong place, and moving it up costs nothing.
    let m = ((x_q24 * INV_LN2_Q24) + (1 << 47)) >> 48;
    let r = x_q24 - m * LN2_Q24;
    let mut acc = EXP_COEF_Q24[5];
    for i in (0..5).rev() {
        acc = ((acc * r) >> 24) + EXP_COEF_Q24[i];
    }
    if m >= 0 {
        acc << m
    } else {
        acc >> (-m)
    }
}

/// The largest logit, which is the greedy answer and needs no exponential.
pub fn argmax(logits: &[i64]) -> usize {
    let mut best = 0usize;
    for (i, &v) in logits.iter().enumerate() {
        if v > logits[best] {
            best = i;
        }
    }
    best
}

/// One token by inverse-CDF sampling, from a draw in `[0, 1)` at scale `2^24`.
///
/// The logits are at the activation scale; they are shifted to the sampler's scale, the
/// largest is subtracted (which changes no ratio), and each is exponentiated. `draw_q24` is
/// the only source of randomness, so the function is a function: the same logits, the same
/// temperature and the same draw give the same token, which is what makes it testable
/// without a generator.
///
/// `temperature_q24` is the temperature at the sampler's scale: `ONE_Q24` is one, larger is
/// flatter, and zero is refused rather than read as greedy - a caller that wants greedy
/// calls [`argmax`].
pub fn sample(logits: &[i64], temperature_q24: i64, draw_q24: i64) -> usize {
    assert!(!logits.is_empty(), "there is nothing to sample from");
    assert!(temperature_q24 > 0, "a temperature of zero is greedy; call argmax");
    assert!(
        (0..ONE_Q24).contains(&draw_q24),
        "the draw is in [0, 1) at scale 2^24: {draw_q24}"
    );
    // The logits are at the activation scale, and the sampler works at its own. The largest
    // is found once and subtracted inside the loop, so no scaled copy of the logits is made.
    let scale = ONE_Q24 >> crate::lm_laws::S;
    let max = *logits.iter().max().expect("non-empty");
    // The gap is subtracted before the scale is applied, which is the same number and one
    // multiply fewer, and it is held at -2^38 so the multiply by `ONE_Q24` below cannot
    // leave the i64 width. `exp_reduced` clips whatever is past the range it carries.
    const GAP_LIMIT: i64 = 1 << 38;
    let mut weights = Vec::with_capacity(logits.len());
    let mut total: i64 = 0;
    for &v in logits {
        let gap = (v - max).saturating_mul(scale).max(-GAP_LIMIT);
        let w = exp_reduced(gap * ONE_Q24 / temperature_q24);
        total += w;
        weights.push(w);
    }
    assert!(total > 0, "every weight is zero, so there is no distribution to sample");
    let target = total * draw_q24 / ONE_Q24;
    let mut acc: i64 = 0;
    for (i, &w) in weights.iter().enumerate() {
        acc += w;
        if acc > target {
            return i;
        }
    }
    weights.len() - 1
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_argument_the_reduction_cannot_carry_saturates_instead_of_overflowing() {
        // 2^40 is far past what `x * INV_LN2_Q24` can hold. The clamp in front of that
        // multiply is what makes the function total; without it this is a debug panic and a
        // wrapped, wrong weight in a release build.
        assert_eq!(exp_reduced(-(1i64 << 40)), 0);
        assert!(exp_reduced(1i64 << 40) > 0);
    }

    #[test]
    fn a_small_temperature_with_a_real_gap_still_samples() {
        // the gap is 16 at the activation scale and the temperature is one quantum, which is
        // the smallest one the assert above allows: the widest argument the sampler can make.
        let logits = [0i64, 16 << 12];
        assert_eq!(sample(&logits, 1, 0), 1);
        assert_eq!(sample(&logits, ONE_Q24, ONE_Q24 - 1), 1);
    }
}
