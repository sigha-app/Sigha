//! THE THREE OPERATIONS THAT ARE ARITHMETIC ON A WHOLE NUMBER, and the statements they
//! rest on.
//!
//! `isqrt` is the divisor `rmsnorm` divides by. `quadratic_with_linear` is the polynomial
//! activation, with the scale as the caller's parameter.
//! `divmod` is the division, written as a relation and not as a quotient, because the
//! kernel this tree answers to has no division node: `a = q*b + r` with `r < b` is the
//! whole of what a division says, and a caller that carries `q` and `r` has the quotient
//! without a division being a total function.
//!
//! EVERY ONE OF THEM IS INTEGER. There is no float here, and no rounding but the floor a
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

/// The division as a relation: `(q, r)` with `a = q*b + r` and `0 <= r < b`.
///
/// `None` when `b` is zero, which is the only input the relation does not cover. The
/// quotient truncates toward zero, so a negative `a` gives a negative `r`; a caller that
/// wants the floor adds one to `q` and subtracts `b` from `r`, which is the correction
/// the shift carries.
pub fn divmod(a: i64, b: i64) -> Option<(i64, i64)> {
    if b == 0 {
        return None;
    }
    // `i64::MIN / -1` is the one pair the division has no answer for: the quotient is one
    // past the top of the type, and plain `/` panics in a debug build and wraps in a
    // release one. It is `None` here, the same answer a zero divisor gets, because the
    // relation has no `q` for it either.
    // One division and the relation, not two: the remainder is `a - q*b`, which is exact
    // because `q` is the truncating quotient, and `|q*b| <= |a|` so neither step leaves the
    // type. `i64::MIN / -1` is still the pair with no answer, and `checked_div` is what
    // refuses it before the arithmetic below is reached.
    let q = a.checked_div(b)?;
    Some((q, a - q * b))
}

/// The same division with the remainder in `[0, b)`, which is the one a shift is.
pub fn divmod_floor(a: i64, b: i64) -> Option<(i64, i64)> {
    let (q, r) = divmod(a, b)?;
    // `b.abs()` at `i64::MIN` is the value with no positive counterpart: it panicked in a
    // debug build and came back as `i64::MIN` in a release one, which put the remainder
    // outside `[0, b)` without saying so. The correction's own two steps are checked for
    // the same reason - `q - 1` at the bottom of the type and `r + b` at the top are both
    // past it.
    let b = b.checked_abs()?;
    if r < 0 {
        Some((q.checked_sub(1)?, r.checked_add(b)?))
    } else {
        Some((q, r))
    }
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

    /// The relation holds at every pair it covers, and zero is the one it does not.
    #[test]
    fn the_division_is_a_relation_and_zero_is_the_gap() {
        assert_eq!(divmod(7, 2), Some((3, 1)));
        assert_eq!(divmod(0, 5), Some((0, 0)));
        assert_eq!(divmod(5, 5), Some((1, 0)));
        assert_eq!(divmod(1, 0), None, "the relation does not cover a zero divisor");
        for &(a, b) in &[(7i64, 2i64), (0, 5), (5, 5), (-5, 2), (1234, 37)] {
            let (q, r) = divmod(a, b).expect("a nonzero divisor");
            assert_eq!(q * b + r, a, "{a} = {q}*{b} + {r}");
        }
    }

    /// The floor form puts the remainder in `[0, b)`, which is the shift's remainder.
    #[test]
    fn the_floor_division_is_the_shift() {
        assert_eq!(divmod_floor(-5, 2), Some((-3, 1)), "-5 >> 1 is -3 with one left");
        assert_eq!(divmod_floor(-4, 2), Some((-2, 0)), "an exact negative needs no correction");
        assert_eq!(divmod_floor(5, 2), Some((2, 1)));
        for &(a, b) in &[(-5i64, 2i64), (-4, 2), (5, 2), (-1, 3), (0, 7)] {
            let (q, r) = divmod_floor(a, b).expect("a nonzero divisor");
            assert_eq!(q * b + r, a, "{a} = {q}*{b} + {r}");
            assert!((0..b).contains(&r), "0 <= {r} < {b}");
        }
    }
    /// The division at the pair the type has no quotient for, and at the divisor whose
    /// size has no positive counterpart. Every one of these is a result or `None` - the
    /// four were a panic in a debug build and a wrapped number in a release one.
    #[test]
    fn the_division_refuses_the_pairs_it_cannot_state() {
        assert_eq!(divmod(i64::MIN, -1), None, "the quotient is one past the top");
        assert_eq!(divmod_floor(i64::MIN, -1), None);
        assert_eq!(divmod(i64::MIN, 1), Some((i64::MIN, 0)));
        assert_eq!(divmod(i64::MAX, -1), Some((-i64::MAX, 0)));
        assert_eq!(divmod(i64::MAX, i64::MAX), Some((1, 0)));
        assert_eq!(divmod(0, i64::MIN), Some((0, 0)));
        assert_eq!(divmod_floor(7, i64::MIN), None, "a divisor with no positive size");
        assert_eq!(divmod_floor(i64::MIN, i64::MIN), None);
        // A floor correction that stays inside the type, at the bottom of it.
        assert_eq!(divmod_floor(i64::MIN, 2), Some((-4_611_686_018_427_387_904, 0)));
        assert_eq!(divmod_floor(i64::MIN + 1, 2), Some((-4_611_686_018_427_387_904, 1)));
    }

}
