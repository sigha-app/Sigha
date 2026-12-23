//! The same rules, run backwards: the transpose of every slope the pass carries.
//!
//! A [`crate::dual::Dual`] carries `J*v` - the slope of one value with respect to one input -
//! and every rule that produces it is linear in `v`. So the backward pass is not a second set
//! of rules: it is the same rules read as `J^T*u`, and the test that says it is right is an
//! equality and not a resemblance:
//!
//!   `<J*v, u> = <v, J^T*u>`
//!
//! in the whole numbers of `Z[w]`, for random `v` and `u`, on every rule the pass spends. A
//! rule that is wrong fails that test immediately; a rule that is right passes it exactly.
//!
//! # The product
//!
//! `z -> z*c` is linear, and its transpose is not `z -> z*conj(c)`: multiplication by a
//! conjugate moves the `1` coefficient as well - `conj(a + b*w) = (a - b) - b*w` - so the
//! transpose is the map `train.rs` already had as `operand_gradient`, and it is written here
//! once for both.
//!
//! # The norm
//!
//! `N(v) = a^2 - a*b + b^2` has the whole-number slope `(2a - b, 2b - a)`, so the transpose of
//! a scalar `u` coming back is that vector scaled by `u`.

use crate::eis::Eis;

/// The transpose of `z -> z * c`: what comes back for an incoming `u`.
///
/// `u = (ga, gb)` and `c = (p, q)` answer `(ga*p + gb*q, gb*p - ga*q - gb*q)`. This is the
/// adjoint of multiplication by `c` under the coordinate inner product, and it is not
/// multiplication by any element of the ring unless `q` is zero.
pub fn adjoint_times(u: Eis, c: Eis) -> Option<Eis> {
    let du = u.a.checked_mul(c.a)?.checked_add(u.b.checked_mul(c.b)?)?;
    let dv = u
        .b
        .checked_mul(c.a)?
        .checked_sub(u.a.checked_mul(c.b)?)?
        .checked_sub(u.b.checked_mul(c.b)?)?;
    Some(Eis::new(du, dv))
}

/// The transpose of the norm at `v`, for an incoming scalar `u`.
///
/// `N(v + d) - N(v)` is `d*conj(v) + v*conj(d)`, which is the coordinate inner product of `d`
/// with `(2a - b, 2b - a)`; so the transpose of `u` is that vector scaled by `u`.
pub fn adjoint_norm(u: i64, v: Eis) -> Option<Eis> {
    let da = v.a.checked_mul(2)?.checked_sub(v.b)?;
    let db = v.b.checked_mul(2)?.checked_sub(v.a)?;
    Some(Eis::new(da.checked_mul(u)?, db.checked_mul(u)?))
}

/// The transpose of the activation `t + t*t/2^s` at `t`, for an incoming scalar `u`.
///
/// The slope is `1 + 2t/2^s`, so the transpose is a multiplication by that slope - the same
/// number, because a scalar's transpose is itself.
pub fn adjoint_activation(u: i64, t: i64, shift: u32) -> Option<i64> {
    let slope = t.checked_mul(2)?.checked_shr(shift)?.checked_add(1)?;
    u.checked_mul(slope)
}

/// The transpose of the quotient's slope: `(d_self - q*d_other)/d` read backwards.
///
/// The forward slope is multiplication by `1/d` of a difference, so the incoming `u` goes
/// through the adjoint of multiplication by `1/d` first, and the divisor's side then goes
/// through the adjoint of multiplication by `q`. The first step is the one that is easy to
/// leave out, and leaving it out is silent: the divisor's gradient becomes a flat zero, the
/// pass looks like it is learning, and only a model that refuses to train shows it.
///
/// Returns `(for_self, for_other)`. `1/d` here is the same rounded `1/d` the forward slope
/// used - the map being transposed is multiplication by that element, and `<J*v, u>` equals
/// `<v, J^T*u>` exactly for it.
pub fn adjoint_divide(u: Eis, q: Eis, d: Eis) -> Option<(Eis, Eis)> {
    let (inv, _) = Eis::ONE.divmod(d)?;
    let for_self = adjoint_times(u, inv)?;
    let for_other = adjoint_times(for_self, q)?.checked_neg()?;
    Some((for_self, for_other))
}

/// The coordinate inner product of two points: `a*c + b*d`.
pub fn inner(p: Eis, q: Eis) -> Option<i64> {
    p.a.checked_mul(q.a)?.checked_add(p.b.checked_mul(q.b)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dual::Dual;

    fn seeded(seed: u64) -> u64 {
        seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407)
    }

    /// The product's transpose: `<J*v, u> = <v, J^T*u>` exactly, over twenty random pairs.
    #[test]
    fn the_products_transpose_is_exact() {
        let mut s = 7u64;
        for _ in 0..20 {
            s = seeded(s);
            let v = Eis::new(i64::from((s >> 33) as u32 % 61) - 30, i64::from((s >> 11) as u32 % 61) - 30);
            s = seeded(s);
            let c = Eis::new(i64::from((s >> 33) as u32 % 41) - 20, i64::from((s >> 11) as u32 % 41) - 20);
            s = seeded(s);
            let u = Eis::new(i64::from((s >> 33) as u32 % 51) - 25, i64::from((s >> 11) as u32 % 51) - 25);
            let forward = Dual::new(v, v).times(Dual::constant(c)).expect("a product").d;
            let backward = adjoint_times(u, c).expect("a transpose");
            assert_eq!(inner(forward, u), inner(v, backward), "v {v:?} c {c:?} u {u:?}");
        }
    }

    /// The norm's transpose, the same way, and the forward side is the dual's own slope.
    #[test]
    fn the_norms_transpose_is_exact() {
        let mut s = 11u64;
        for _ in 0..20 {
            s = seeded(s);
            let v = Eis::new(i64::from((s >> 33) as u32 % 61) - 30, i64::from((s >> 11) as u32 % 61) - 30);
            s = seeded(s);
            let u = i64::from((s >> 33) as u32 % 31) - 15;
            let forward = Dual::new(v, v).norm().expect("a norm").d;
            let backward = adjoint_norm(u, v).expect("a transpose");
            assert_eq!(inner(forward, Eis::new(u, 0)), inner(v, backward), "v {v:?} u {u}");
        }
    }

    /// The activation's transpose is its slope, and a scalar's transpose is itself.
    #[test]
    fn the_activations_transpose_is_its_slope() {
        for t in [-9i64, -1, 0, 1, 7, 100] {
            let forward = Dual::input(Eis::new(t, 0)).activation(6).expect("an activation").d;
            assert_eq!(forward, Eis::new(1 + ((2 * t) >> 6), 0), "the slope at {t}");
            assert_eq!(adjoint_activation(1, t, 6), Some(1 + ((2 * t) >> 6)), "and its transpose");
        }
    }

    /// The quotient's transpose carries `1/d`, and the divisor is not flat.
    ///
    /// `d = 1 + w` is chosen because `1/(1 + w)` is `-w` and not zero, so a transpose that
    /// forgot the `1/d` would be caught here as a zero on every case.
    #[test]
    fn the_quotients_transpose_carries_one_over_d() {
        let d = Eis::new(1, 1);
        let (inv, _) = Eis::ONE.divmod(d).expect("one over d");
        assert_eq!(inv, Eis::new(0, -1), "one over 1+w is -w");
        let q = Eis::new(2, -1);
        let mut s = 17u64;
        let mut moved = 0;
        let mut cases = 0;
        for _ in 0..20 {
            s = seeded(s);
            let s1 = Eis::new(i64::from((s >> 33) as u32 % 41) - 20, i64::from((s >> 11) as u32 % 41) - 20);
            s = seeded(s);
            let s2 = Eis::new(i64::from((s >> 33) as u32 % 41) - 20, i64::from((s >> 11) as u32 % 41) - 20);
            s = seeded(s);
            let u = Eis::new(i64::from((s >> 33) as u32 % 21) - 10, i64::from((s >> 11) as u32 % 21) - 10);
            let forward = s1
                .checked_sub(q.checked_mul(s2).expect("a product"))
                .expect("a difference")
                .checked_mul(inv)
                .expect("a product");
            let (for_self, for_other) = adjoint_divide(u, q, d).expect("a transpose");
            let left = inner(forward, u).expect("an inner product");
            let right = inner(s1, for_self)
                .expect("an inner product")
                .checked_add(inner(s2, for_other).expect("an inner product"))
                .expect("a sum");
            assert_eq!(left, right, "s1 {s1:?} s2 {s2:?} u {u:?}");
            if u != Eis::ZERO {
                cases += 1;
                if for_other != Eis::ZERO {
                    moved += 1;
                }
            }
        }
        assert!(cases >= 19, "twenty random cases, at most one a zero direction: {cases}");
        assert_eq!(moved, cases, "the divisor carries a gradient whenever u is not zero");
    }
}
