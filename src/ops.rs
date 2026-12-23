//! THE TWO OPERATIONS THAT ARE ARITHMETIC ON A WHOLE NUMBER, and the statements they
//! rest on.
//!
//! `isqrt` is the divisor the norm stage divides by. `quadratic_with_linear` is the
//! polynomial activation, with the scale as the caller's parameter.
//!
//! The division is not here: it is [`crate::eis::Eis::divmod`], written as a relation and
//! not as a quotient, because the kernel this tree answers to has no division node. A
//! second copy of it on `i64` was in this file and nothing called it.
//!
//! BOTH ARE INTEGER. There is no float here, and no rounding but the floor a
//! shift already is.

/// The integer square root of `n`: the largest `r` with `r*r <= n`.
///
/// The statement is the property, not the loop: the answer is the largest `r` whose
/// square does not pass `n`. The loop is how it is found - the range is doubled until
/// `r*r` passes `n` and then halved until one number is left, so `n` costs about twice
/// as many steps as it has bits, not `sqrt(n)` steps. A linear search said "no" to
/// `i64::MAX` after three billion turns; this says it in sixty-three.
///
/// `rmsnorm` divides by this number, and the law it needs is that the divisor is not
/// zero - `division_by_a_successor` at the divisor - so this answers `0` for `0` and for
/// every negative, and the caller skips the division rather than dividing by it.
///
/// It is total: every `i64` has a root that fits, `isqrt(i64::MAX)` is `3037000499`, so
/// there is nothing to refuse. The only square that can leave `i64` is one the search
/// compares and never returns, and when it leaves, the comparison is already decided -
/// a square past `i64::MAX` is past `n` too - so the comparison answers `true` instead of
/// wrapping to a negative that would read as "smaller".
pub fn isqrt(n: i64) -> i64 {
    if n <= 0 {
        return 0;
    }
    // `n` is below `2^bits`, so its root is below `2^ceil(bits/2)`: the search starts at a
    // bound the number itself gives, instead of doubling its way up from one - which was
    // half of the steps this took, and the same half at every size.
    let bits = 64 - n.leading_zeros();
    let mut low = 0i64;
    let mut high = 1i64 << bits.div_ceil(2);
    while high - low > 1 {
        let mid = low + (high - low) / 2;
        if exceeds(mid, n) {
            high = mid;
        } else {
            low = mid;
        }
    }
    low
}

/// Whether `r*r` passes `n`, counting a square that leaves `i64` as past it.
fn exceeds(r: i64, n: i64) -> bool {
    r.checked_mul(r).is_none_or(|square| square > n)
}

/// The polynomial activation `s(t) = t + t*t/2^shift`: a quadratic and its linear term.
///
/// The scale is a parameter and not a constant here: the shift is the caller's, because
/// the caller is the one that knows what one means in its own stream. At `S = 0` this is
/// the product `t*(t + 1)` of consecutive integers, which is the shape the activation's
/// difference factors through.
///
/// `None` when the square leaves `i64`, when the shift is at or past the width of the
/// type, or when the sum does. The shift is not the guard for the first: it decides what
/// one means, not whether the arithmetic is defined, and a stream whose sizes are past
/// `i64` has the wrong shift rather than a wrapped answer.
pub fn quadratic_with_linear(t: i64, shift: u32) -> Option<i64> {
    t.checked_mul(t)?.checked_shr(shift)?.checked_add(t)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The root is the largest `r` with `r*r <= n`, and zero below zero.
    #[test]
    fn the_root_is_the_largest_square_under_it() {
        for &(n, want) in &[
            (0i64, 0i64),
            (1, 1),
            (2, 1),
            (3, 1),
            (4, 2),
            (15, 3),
            (16, 4),
            (17, 4),
            (999_999, 999),
            (1_000_000, 1000),
        ] {
            assert_eq!(isqrt(n), want, "isqrt({n})");
        }
        for &n in &[1i64, 2, 15, 16, 17, 999, 1_000_000, 4_611_686_018_427_387_903] {
            let r = isqrt(n);
            assert!(r.checked_mul(r).is_some_and(|square| square <= n), "r*r <= n at {n}");
            assert!(exceeds(r + 1, n), "(r+1)^2 > n at {n}");
        }
        assert_eq!(isqrt(-5), 0, "a negative has no root and does not divide");
    }

    /// The top of the range answers rather than refusing: its root is `3037000499`, and
    /// the square of the next one is the square that leaves `i64`.
    #[test]
    fn the_top_of_the_range_answers() {
        assert_eq!(isqrt(i64::MAX), 3_037_000_499, "the root of the largest i64");
        assert_eq!(isqrt(4_611_686_018_427_387_903), 2_147_483_647, "the root below 2^62");
        assert!(exceeds(3_037_000_500, i64::MAX), "one past the root leaves i64");
    }

    /// The activation is `t*t + t` at the scale, and the scale is the caller's.
    #[test]
    fn the_activation_is_the_quadratic_at_the_callers_scale() {
        assert_eq!(quadratic_with_linear(7, 0), Some(56), "7*8 at scale zero");
        assert_eq!(quadratic_with_linear(-7, 0), Some(42), "-7 * -6 at scale zero");
        assert_eq!(quadratic_with_linear(4096, 12), Some(8192), "one at scale 2^12 is one plus one");
    }

    /// The square and the sum are checked, and a shift past the type is not a shift.
    #[test]
    fn an_activation_that_leaves_i64_is_none() {
        assert_eq!(quadratic_with_linear(i64::MAX, 0), None, "the square leaves i64");
        assert_eq!(
            quadratic_with_linear(i64::MIN, 0),
            None,
            "the square of the most negative leaves i64"
        );
        assert_eq!(quadratic_with_linear(i64::MAX / 2, 0), None, "the square still leaves it");
        assert_eq!(quadratic_with_linear(3, 64), None, "a shift past the width is not a shift");
        assert_eq!(quadratic_with_linear(3, 63), Some(3), "the widest shift that is one");
    }



}
