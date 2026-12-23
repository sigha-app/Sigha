//! THE THREE OPERATIONS THAT ARE ARITHMETIC ON A WHOLE NUMBER, and the statements they
//! rest on.
//!
//! `isqrt` is the divisor `rmsnorm` divides by. `act` is the polynomial activation.
//! `divmod` is the division, written as a relation and not as a quotient, because the
//! kernel this tree answers to has no division node: `a = q*b + r` with `r < b` is the
//! whole of what a division says, and a caller that carries `q` and `r` has the quotient
//! without a division being a total function.
//!
//! EVERY ONE OF THEM IS INTEGER. There is no float here, and no rounding but the floor a
//! shift already is.

/// The integer square root of `n`: the largest `r` with `r*r <= n`, by search.
///
/// The search is the statement. `rmsnorm` divides by this number, and the law it needs is
/// that the divisor is not zero - `division_by_a_successor` at the divisor - so this
/// returns `0` for `0` and for every negative, and the caller skips the division rather
/// than dividing by it.
pub fn isqrt(n: i64) -> i64 {
    if n <= 0 {
        return 0;
    }
    let mut r = 0i64;
    while (r + 1) * (r + 1) <= n {
        r += 1;
    }
    r
}

/// The polynomial activation `s(t) = t*t + t`, at the activation scale `2^-S`.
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
pub fn act(t: i64, shift: u32) -> Option<i64> {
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
    Some((a / b, a % b))
}

/// The same division with the remainder in `[0, b)`, which is the one a shift is.
pub fn divmod_floor(a: i64, b: i64) -> Option<(i64, i64)> {
    let (q, r) = divmod(a, b)?;
    let b = b.abs();
    if r < 0 {
        Some((q - 1, r + b))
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
        for &(n, want) in &[(0i64, 0i64), (1, 1), (3, 1), (4, 2), (15, 3), (16, 4), (17, 4)] {
            assert_eq!(isqrt(n), want, "isqrt({n})");
            assert!(isqrt(n) * isqrt(n) <= n, "r*r <= n at {n}");
            assert!((isqrt(n) + 1) * (isqrt(n) + 1) > n, "(r+1)^2 > n at {n}");
        }
        assert_eq!(isqrt(-5), 0, "a negative has no root and does not divide");
    }

    /// The activation is `t*t + t` at the scale, and the scale is the caller's.
    #[test]
    fn the_activation_is_the_quadratic_at_the_callers_scale() {
        assert_eq!(act(7, 0), Some(56), "7*8 at scale zero");
        assert_eq!(act(-7, 0), Some(42), "-7 * -6 at scale zero");
        assert_eq!(act(4096, 12), Some(8192), "one at scale 2^12 is one plus one");
    }

    /// The square and the sum are checked, and a shift past the type is not a shift.
    #[test]
    fn an_activation_that_leaves_i64_is_none() {
        assert_eq!(act(i64::MAX, 0), None, "the square leaves i64");
        assert_eq!(act(i64::MIN, 0), None, "the square of the most negative leaves i64");
        assert_eq!(act(i64::MAX / 2, 0), None, "the square still leaves it");
        assert_eq!(act(3, 64), None, "a shift past the width is not a shift");
        assert_eq!(act(3, 63), Some(3), "the widest shift that is one");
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
}
