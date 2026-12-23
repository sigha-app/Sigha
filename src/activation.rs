//! The activation, as a Q15 quadratic: `0.233512 x^2 + 0.5 x + 0.001605`.
//!
//! `silu` is `x / (1 + exp(-x))`, and `exp` is not in this surface: a transcendental is
//! the one thing an integer path cannot carry. The quadratic is not a coincidence that
//! fits: on `[-1, 1]`, where the RMS norm puts the values it feeds, `silu` is close to a
//! parabola and the least-squares fit of one leaves `0.00406` at its worst and `0.00120`
//! on average over the interval.
//!
//! **`x^2` alone is not an approximation of `silu` and this file does not claim one.** On
//! `[-2^15, 2^15]` the difference between `x^2` and `silu` reaches `1,073,741,824` at
//! `x = -32768` and averages `357,916,972`: that is a different function, not a rounded
//! one. What is written below is the fit, and its domain is stated because it matters:
//! outside `[-1, 1]` the error grows to `1.81` on `[-4, 4]` and `24.24` at `11.31`.
//!
//! The coefficients are the fit rounded to Q15 - `A = 7652`, `b = 1/2` exactly so the
//! linear term is a halving and not a multiply, `C = 53` - and the rounded form keeps the
//! error the real fit had: `0.004079` at its worst and `0.001202` on average over all
//! 65,536 inputs, measured by the test at the bottom of this file.

/// The scale: an input and an output are both a real number times `2^15`.
pub const Q15: i64 = 1 << 15;

/// `round(0.233512 * 2^15)`: the quadratic coefficient at Q15.
pub const ACT_A: i64 = 7652;

/// `round(0.001605 * 2^15)`: the constant term at Q15.
pub const ACT_C: i64 = 53;

/// The scale of the quadratic term above the output's: `2^30`, so one rounding division.
const Q30: i128 = 1 << 30;

/// `silu_quadratic(x)` for `x` in Q15, or `None` outside `[-1, 1]`, where the fit was made
/// and where this returns a number that is not an approximation of anything.
///
/// # The bound, with its numbers
///
/// The domain is `[-2^15, 2^15 - 1]` = `[-32768, 32767]`, and `|x| <= 32768` is what
/// makes the `i128` arithmetic total:
///
/// | term | at `|x| = 32768` |
/// |---|---|
/// | `ACT_A * x * x` | `7652 * 2^30` = `8,215,853,924,352` |
/// | `x * (Q30 / 2)` | `2^15 * 2^29` = `17,592,186,044,416` |
/// | `ACT_C * Q30` | `53 * 2^30` = `56,902,816,768` |
/// | the sum, signed | at most `2.59 x 10^13`, which is 44 bits |
///
/// `i128` holds 127 bits, so the margin is **83 bits**: `num + half` cannot leave the
/// type, and the quotient `total / 2^30` is at most `24,117` - far inside `i64`. The
/// conversion at the end is `i64::try_from` anyway, so a domain this file did not state
/// would be a `None` and not a wrapped activation.
pub fn silu_quadratic(x: i64) -> Option<i64> {
    if !(-Q15..Q15).contains(&x) {
        return None;
    }
    let x = i128::from(x);
    // `b = 1/2` exactly: `x * 2^29` and `16384 * x * 2^15` are the same integer, and the
    // first is a shift. All 65,536 inputs give the same output either way.
    let total = i128::from(ACT_A) * x * x + x * (Q30 / 2) + i128::from(ACT_C) * Q30;
    i64::try_from(round_div(total, Q30)).ok()
}

/// `num / den` rounded to the nearest integer, halves away from zero, `den > 0`.
fn round_div(num: i128, den: i128) -> i128 {
    let half = den / 2;
    if num >= 0 {
        (num + half) / den
    } else {
        -((-num + half) / den)
    }
}

#[cfg(test)]
#[allow(clippy::expect_used)] // the message on each expect says which value failed
mod tests {
    use super::*;

    /// `silu` in `f64`, which is the reference this module is measured against and is
    /// allowed here and nowhere in the module.
    fn silu(x: f64) -> f64 {
        if x < -700.0 {
            return 0.0;
        }
        x / (1.0 + (-x).exp())
    }

    #[test]
    fn the_rounded_coefficients_keep_the_error_of_the_real_fit() {
        let mut worst = 0.0f64;
        let mut total = 0.0f64;
        let mut count = 0u32;
        for x in -Q15..Q15 {
            let got = silu_quadratic(x).expect("inside the domain");
            let got = f64::from(i32::try_from(got).expect("a Q15 value fits i32")) / 32768.0;
            let want = silu(f64::from(i32::try_from(x).expect("Q15 fits i32")) / 32768.0);
            let d = (got - want).abs();
            worst = worst.max(d);
            total += d;
            count += 1;
        }
        let mean = total / f64::from(count);
        assert!(worst <= 0.0041, "worst {worst}");
        assert!(mean <= 0.0013, "mean {mean}");
        assert_eq!(count, 65536);
    }

    #[test]
    fn the_domain_is_the_fit_s_domain_and_ends_are_in_it() {
        assert!(silu_quadratic(-Q15).is_some());
        assert!(silu_quadratic(Q15 - 1).is_some());
        assert_eq!(silu_quadratic(Q15), None);
        assert_eq!(silu_quadratic(-Q15 - 1), None);
        assert_eq!(silu_quadratic(i64::MIN), None);
        assert_eq!(silu_quadratic(i64::MAX), None);
    }

    #[test]
    fn the_halving_is_the_multiply_and_not_an_approximation_of_it() {
        for x in -Q15..Q15 {
            let xw = i128::from(x);
            let shifted = i128::from(ACT_A) * xw * xw + xw * (Q30 / 2) + i128::from(ACT_C) * Q30;
            let multiplied =
                i128::from(ACT_A) * xw * xw + xw * 16384 * i128::from(Q15) + i128::from(ACT_C) * Q30;
            assert_eq!(shifted, multiplied, "x = {x}");
        }
    }

    #[test]
    fn the_curve_is_the_one_the_fit_has() {
        // the three values the fit was made to: silu(0) = 0, silu(1) = 0.7310586 and
        // silu(-1) = -0.2689414
        let at = |x: i64| {
            let got = silu_quadratic(x).expect("inside the domain");
            f64::from(i32::try_from(got).expect("a Q15 value fits i32")) / 32768.0
        };
        assert!(at(0).abs() <= 0.002, "silu_quadratic(0) = {}", at(0));
        assert!((at(Q15 - 1) - 0.7310586).abs() < 0.01, "silu_quadratic(1) = {}", at(Q15 - 1));
        assert!((at(-Q15) + 0.2689414).abs() < 0.01, "silu_quadratic(-1) = {}", at(-Q15));
    }
    /// The domain and the bound, at the two ends of it. Outside `[-2^15, 2^15)` the answer
    /// is `None`; inside it the `i128` sum is 44 bits against 127, so nothing here can
    /// leave the type, and the widest input still converts to an `i64`.
    #[test]
    fn the_domain_is_the_bound_and_the_bound_is_the_domain() {
        assert_eq!(silu_quadratic(i64::MAX), None, "a value past the fit");
        assert_eq!(silu_quadratic(i64::MIN), None);
        assert_eq!(silu_quadratic(Q15), None, "one past the top of the domain");
        assert_eq!(silu_quadratic(-Q15 - 1), None, "one below the bottom");
        assert!(silu_quadratic(-Q15).is_some(), "the bottom of the domain is inside it");
        assert!(silu_quadratic(Q15 - 1).is_some(), "and so is the top");
        // The sum's width, recomputed from the constants the module declares.
        let widest = i128::from(ACT_A) * i128::from(Q15) * i128::from(Q15)
            + i128::from(Q15) * (Q30 / 2)
            + i128::from(ACT_C) * Q30;
        assert!(widest < i128::MAX, "the widest term is inside i128");
        assert!(widest.unsigned_abs().ilog2() < 45, "44 bits, against i128's 127");
    }

}
