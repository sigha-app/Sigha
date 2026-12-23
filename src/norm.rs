//! The RMS norm's division, integer only.
//!
//! The norm is `x / sqrt(mean(x*x)) * w`. The square root is not taken: the divisor is an
//! [`Eis`] and the division is [`Eis::divmod`], whose remainder is smaller than the
//! divisor under the norm. Two things this file adds to that division.
//!
//! **The ceiling.** `mean(x*x) = 1` bounds the *root mean square* of the vector and not
//! any one element: a vector with all of its energy in one coordinate has that coordinate
//! at `sqrt(d)`, and `d = 128` puts it at `11.31`. So dividing by the root alone leaves
//! values outside `[-1, 1]`, and the activation's fit does not hold there - its error is
//! `0.00406` inside the interval and `24.24` at `11.31`. Dividing by `s * ceil(sqrt(d))`
//! instead puts every element inside `[-1, 1]` by the same argument that said `sqrt(d)`:
//! the ceiling is a proof and not a clamp, and it scales the vector instead of erasing
//! the elements a clamp would erase.
//!
//! **The root is exact.** [`ceil_sqrt`] is [`crate::ops::isqrt`] one step up, so no float is
//! in the divisor and no rounding of a root can put the bound one off.

use crate::eis::Eis;

/// The least `k >= 0` with `k*k >= n`, or `None` when `n` is negative.
///
/// This is [`crate::ops::isqrt`] one step up: the least `k` above the root is the greatest
/// `k` below `n` plus one, so `ceil_sqrt(n) = isqrt(n - 1) + 1`. The tree keeps one search,
/// not two - the doubling and bisection in `ops` - and the ceiling is a line on top of it
/// rather than a second loop that could disagree with the first one day.
///
/// # The bound, with its numbers
///
/// `n - 1` cannot underflow: `n < 0` answers `None` and `n == 0` answers `0` before the
/// subtraction. `isqrt(i64::MAX)` is `3_037_000_499`, so the sum is at most
/// **`3_037_000_500`** - an `i64` with `5.5 x 10^18` of headroom above it. The root is
/// never squared here: `ceil_sqrt` only adds one, and the square that would leave the
/// type is the one `ops::isqrt` compares and never returns.
pub fn ceil_sqrt(n: i64) -> Option<i64> {
    if n < 0 {
        return None;
    }
    if n == 0 {
        return Some(0);
    }
    Some(crate::ops::isqrt(n - 1) + 1)
}

/// `s * ceil(sqrt(d))`: the divisor that puts every element of a normalised vector of
/// width `d` inside `[-1, 1]`, and `None` when `d` is negative or the product does not fit.
pub fn rms_divisor(s: Eis, d: i64) -> Option<Eis> {
    let root = ceil_sqrt(d)?;
    s.checked_mul(Eis::new(root, 0))
}

/// `x / s` in the ring: the quotient of [`Eis::divmod`], whose remainder satisfies
/// `norm(r) <= (3/4) * norm(s)` because the rounding is coordinate by coordinate.
///
/// `None` when `s` is zero, which is a divisor that divides nothing and is not a panic.
pub fn norm_div(x: Eis, s: Eis) -> Option<Eis> {
    x.divmod(s).map(|(q, _)| q)
}

#[cfg(test)]
#[allow(clippy::expect_used)] // the message on each expect says which value failed
mod tests {
    use super::*;

    #[test]
    fn the_root_is_the_least_one_above_and_never_below() {
        for n in 0..=10_000i64 {
            let k = ceil_sqrt(n).expect("not negative");
            let k = i128::from(k);
            let n = i128::from(n);
            assert!(k * k >= n, "ceil_sqrt({n}) = {k} is below the root");
            if n > 0 {
                assert!((k - 1) * (k - 1) < n, "ceil_sqrt({n}) = {k} is not the least");
            }
        }
    }

    #[test]
    fn the_root_at_the_ends_of_the_type() {
        assert_eq!(ceil_sqrt(-1), None);
        assert_eq!(ceil_sqrt(i64::MIN), None);
        assert_eq!(ceil_sqrt(0), Some(0));
        assert_eq!(ceil_sqrt(1), Some(1));
        let k = ceil_sqrt(i64::MAX).expect("not negative");
        let k = i128::from(k);
        assert!(k * k >= i128::from(i64::MAX));
        assert!((k - 1) * (k - 1) < i128::from(i64::MAX));
    }

    #[test]
    fn the_divisor_carries_the_root_of_the_width() {
        let s = Eis::new(3, -2);
        assert_eq!(rms_divisor(s, 0), Some(Eis::ZERO));
        assert_eq!(rms_divisor(s, 1), Some(s));
        // 128 is not a square: the divisor is 12 and not 11.31, which is what the ceiling
        // is for and the number that keeps every element inside the interval
        assert_eq!(rms_divisor(s, 128), Some(Eis::new(36, -24)));
        assert_eq!(rms_divisor(s, 144), Some(Eis::new(36, -24)));
        assert_eq!(rms_divisor(s, -1), None);
    }

    #[test]
    fn the_division_reconstructs_and_keeps_the_remainder_under_three_quarters() {
        let mut cases = 0u32;
        for sa in -6..=6i64 {
            for sb in -6..=6i64 {
                let s = Eis::new(sa, sb);
                if s == Eis::ZERO {
                    continue;
                }
                for xa in -10..=10i64 {
                    for xb in -10..=10i64 {
                        let x = Eis::new(xa, xb);
                        let q = norm_div(x, s).expect("s is not zero");
                        let r = x
                            .checked_sub(q.checked_mul(s).expect("small"))
                            .expect("small");
                        let norm_r = r.norm().expect("small");
                        let norm_s = s.norm().expect("small");
                        assert_eq!(
                            q.checked_mul(s).expect("small").checked_add(r).expect("small"),
                            x,
                            "q*s + r != x for x={x:?} s={s:?}"
                        );
                        assert!(
                            4 * i128::from(norm_r) <= 3 * i128::from(norm_s),
                            "the remainder is not under three quarters: {x:?} {s:?}"
                        );
                        cases += 1;
                    }
                }
            }
        }
        assert_eq!(cases, 168 * 441);
    }

    #[test]
    fn a_zero_divisor_is_none_and_not_a_panic() {
        assert_eq!(norm_div(Eis::new(5, -7), Eis::ZERO), None);
        assert_eq!(norm_div(Eis::ZERO, Eis::ZERO), None);
        assert_eq!(rms_divisor(Eis::ZERO, 128), Some(Eis::ZERO));
    }
    /// The bound at the top of the type: the root of `i64::MAX` is `3_037_000_499`, so the
    /// ceiling is one above it and still an `i64` with room to spare. `n - 1` is safe
    /// because the two ends of the domain are answered before it.
    #[test]
    fn the_ceiling_holds_at_the_top_of_the_type() {
        assert_eq!(ceil_sqrt(i64::MAX), Some(3_037_000_500), "one above the root");
        assert_eq!(ceil_sqrt(1), Some(1));
        assert_eq!(ceil_sqrt(0), Some(0), "zero is answered before the subtraction");
        assert_eq!(ceil_sqrt(-1), None, "a negative has no ceiling");
        assert_eq!(ceil_sqrt(i64::MIN), None);
        // `(3_037_000_499)^2 <= i64::MAX < (3_037_000_500)^2`, in `u128` because the
        // second square is exactly the one that leaves `i64`.
        let root = ceil_sqrt(i64::MAX).expect("the top of the type has a ceiling") - 1;
        assert!((root as u128) * (root as u128) <= i64::MAX as u128);
        assert!(((root + 1) as u128) * ((root + 1) as u128) > i64::MAX as u128);
    }

}
