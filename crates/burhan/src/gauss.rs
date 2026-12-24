//! The Gaussian integers `Z[i]`, built the way `Z[omega]` is built.
//!
//! `Z[omega]` is a pair `(a, b)` meaning `a + b*omega` with `omega^2 = -1 - omega`; `Z[i]` is
//! the same pair meaning `a + b*i` with `i^2 = -1`. Nothing else changes: a point is a pair of
//! integers, a product is two whole equations, the norm is `a*a + b*b`, and the division's
//! nearest point is the nearest Gaussian integer to a quotient. **No kernel rule is added
//! here**: this is arithmetic on whole numbers, exactly like [`crate::eisenstein`], and the
//! statements about it live in [`crate::defs`] as relations between naturals.
//!
//! Why `Z[i]` and not `Z[omega]` for the complex plane: a complex function needs a fourth root
//! of unity, and `Z[omega]` has the third. The construction is the same one, with the root
//! changed and the sign of the cross term changed with it.
//!
//! # What is counted here, and what is not
//!
//! The scan checks that `2*N(r) <= N(alpha)` for every pair in a box, and that the bound is
//! attained, so the constant cannot be lowered. **This is a scan and not a proof**: it can
//! falsify and it can show a constant is reached, and it says nothing about a pair outside the
//! box. The proof is a library script and is not in this file.

/// How far the scan's box reaches in each coordinate: `[-8, 8]`.
pub const BOX_HALF: i64 = 8;

/// The norm form of `Z[i]`: `N(a, b) = a*a + b*b`.
pub fn norm(a: i64, b: i64) -> i64 {
    a * a + b * b
}

/// `(a + b*i) * (c + d*i)`, with `i^2 = -1`.
pub fn mul((a, b): (i64, i64), (c, d): (i64, i64)) -> (i64, i64) {
    (a * c - b * d, a * d + b * c)
}

/// `(a + b*i) + (c + d*i)`.
pub fn add((a, b): (i64, i64), (c, d): (i64, i64)) -> (i64, i64) {
    (a + c, b + d)
}

/// `(a + b*i) - (c + d*i)`.
pub fn sub((a, b): (i64, i64), (c, d): (i64, i64)) -> (i64, i64) {
    (a - c, b - d)
}

/// The nearest whole number to `num/den`, with `den > 0` and ties rounded up.
fn round_div(num: i64, den: i64) -> i64 {
    let q = num.div_euclid(den);
    let r = num.rem_euclid(den);
    if 2 * r >= den { q + 1 } else { q }
}

/// The nearest Gaussian integer to `beta / alpha`, which is the rounding of each coordinate.
///
/// `beta/alpha = (beta * conj(alpha)) / N(alpha)`, and in `Z[i]` the nearest lattice point to
/// a point of the plane is the rounding of its two coordinates: the cell is a unit square and
/// the nearest corner is the one the point is in. That is the whole of the division's search,
/// where `Z[omega]` has to choose between two diagonals.
pub fn nearest(beta: (i64, i64), alpha: (i64, i64)) -> Option<(i64, i64)> {
    let n = norm(alpha.0, alpha.1);
    if n == 0 {
        return None;
    }
    let re = beta.0 * alpha.0 + beta.1 * alpha.1;
    let im = beta.1 * alpha.0 - beta.0 * alpha.1;
    Some((round_div(re, n), round_div(im, n)))
}

/// What the scan found: the widest ratio `N(r)/N(alpha)` in the box, and whether `1/2` is hit.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Scan {
    /// How many pairs were walked.
    pub pairs: usize,
    /// The largest `2*N(r) - N(alpha)` seen; zero or below means the bound holds.
    pub slack: i64,
    /// Whether `2*N(r) = N(alpha)` somewhere in the box, which is the bound attained.
    pub attained: bool,
}

/// Walk the box and report the division's bound.
pub fn scan(half: i64) -> Scan {
    let mut out = Scan { slack: i64::MIN, ..Scan::default() };
    for a0 in -half..=half {
        for a1 in -half..=half {
            let alpha = (a0, a1);
            if norm(alpha.0, alpha.1) == 0 {
                continue;
            }
            for b0 in -half..=half {
                for b1 in -half..=half {
                    let beta = (b0, b1);
                    let Some(q) = nearest(beta, alpha) else {
                        continue;
                    };
                    let r = sub(beta, mul(q, alpha));
                    let slack = 2 * norm(r.0, r.1) - norm(alpha.0, alpha.1);
                    out.pairs += 1;
                    if slack > out.slack {
                        out.slack = slack;
                    }
                    if slack == 0 {
                        out.attained = true;
                    }
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The norm is multiplicative: `N(xy) = N(x) N(y)`, over a box.
    #[test]
    fn the_norm_is_multiplicative() {
        for a in -6i64..=6 {
            for b in -6i64..=6 {
                for c in -6i64..=6 {
                    for d in -6i64..=6 {
                        let p = mul((a, b), (c, d));
                        assert_eq!(
                            norm(p.0, p.1),
                            norm(a, b) * norm(c, d),
                            "N(({a} + {b}i)({c} + {d}i))"
                        );
                    }
                }
            }
        }
    }

    /// The product is commutative and associative on a box, and `i*i = -1`.
    #[test]
    fn the_ring_is_a_ring() {
        for a in -4i64..=4 {
            for b in -4i64..=4 {
                for c in -4i64..=4 {
                    for d in -4i64..=4 {
                        let x = (a, b);
                        let y = (c, d);
                        assert_eq!(mul(x, y), mul(y, x), "commutative at {x:?} {y:?}");
                        for e in -2i64..=2 {
                            for f in -2i64..=2 {
                                let z = (e, f);
                                assert_eq!(
                                    mul(mul(x, y), z),
                                    mul(x, mul(y, z)),
                                    "associative at {x:?} {y:?} {z:?}"
                                );
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(mul((0, 1), (0, 1)), (-1, 0), "i*i = -1");
    }

    /// The division's bound: `2*N(r) <= N(alpha)` everywhere in the box, and attained.
    #[test]
    fn the_division_bound_holds_and_is_attained() {
        let scan = scan(BOX_HALF);
        assert!(scan.pairs > 0, "the box was walked");
        assert!(scan.slack <= 0, "2*N(r) <= N(alpha), slack {}", scan.slack);
        assert!(scan.attained, "the constant is reached in the box");
    }

    /// The relation `defs::gauss_mul` states is the arithmetic here: its two equations, read
    /// with the numbers this module computes, are the product's coordinates.
    #[test]
    fn the_relation_is_the_arithmetic() {
        for a in -3i64..=3 {
            for b in -3i64..=3 {
                for c in -3i64..=3 {
                    for d in -3i64..=3 {
                        let (x, y) = mul((a, b), (c, d));
                        let pair = |v: i64| if v >= 0 { (v, 0) } else { (0, -v) };
                        let (a0, a1) = pair(a);
                        let (a2, a3) = pair(b);
                        let (c0, c1) = pair(c);
                        let (c2, c3) = pair(d);
                        let (x0, x1) = pair(x);
                        let (x2, x3) = pair(y);
                        let real_negative = a0 * c1 + a1 * c0 + a2 * c2 + a3 * c3;
                        let real_positive = a0 * c0 + a1 * c1 + a2 * c3 + a3 * c2;
                        assert_eq!(
                            x0 + real_negative,
                            real_positive + x1,
                            "the real part at {a} {b} {c} {d}"
                        );
                        let imag_negative = a0 * c3 + a1 * c2 + a2 * c1 + a3 * c0;
                        let imag_positive = a0 * c2 + a1 * c3 + a2 * c0 + a3 * c1;
                        assert_eq!(
                            x2 + imag_negative,
                            imag_positive + x3,
                            "the i part at {a} {b} {c} {d}"
                        );
                    }
                }
            }
        }
    }
}
