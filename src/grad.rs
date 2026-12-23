//! The feed-forward half of a block, written once and run twice: forward for the pass,
//! backward for the transpose.
//!
//! The forward here is generic over the number. `i64` is the pass; [`Dyad`] is the same
//! pass with one weight seeded as a direction, which gives the slope of every logit with
//! respect to that one weight - forward mode, one input per pass, exactly as
//! [`crate::dual`] states it. The backward is not a second set of rules: it is
//! [`crate::back`]'s adjoints composed in the reverse order, and the test that settles it
//! is an equality and not a resemblance:
//!
//! ```text
//! <J*v, u> = <v, J^T*u>
//! ```
//!
//! for a random cotangent `u` over the logits, on every one of the two thousand and
//! forty-eight weights of `wu` and `wd`, exactly - the two sides are brought to one scale
//! and compared as whole numbers.
//!
//! # The rule the slopes are carried by
//!
//! **Every rounding operation carries its scale in the slope.** The pass shifts, and a
//! shift rounds; a whole-number slope is therefore zero on the far side of it (`12 >> 6` is
//! zero), and a weight whose slope is zero never moves while the rest of the pass looks
//! right. [`crate::dyad`] carries the scale: `t >> s` is `t * 2^-s`, so the exponent takes
//! the `s` and the numerator does not move. The transpose of that scale is the same scale,
//! and the backward applies it in reverse.
//!
//! # What this does not cover yet
//!
//! The four attention projections of the same block, and the quotient between them. The
//! quotient rounds too, and [`crate::dyad::Dyad::divide`] carries its scale the same way;
//! the projections are the next pass to put through this equality.

use crate::dyad::Dyad;
use crate::eis::Eis;
use crate::model::{token_address, QMat, D, F, S, SLOTS};

/// How many weights the feed-forward half of a block has: `wu` and `wd` together.
pub const FF: usize = F * D + D * F;

/// The number the pass is written over: a whole number, or a whole number and its slope.
pub trait Num: Copy {
    /// `self + other`.
    fn add(self, other: Self) -> Option<Self>;
    /// `self * other`.
    fn mul(self, other: Self) -> Option<Self>;
    /// `self >> shift`, with the slope's scale carried.
    fn shr(self, shift: u32) -> Option<Self>;
    /// The model's activation, [`crate::model::activation`].
    fn act(self) -> Option<Self>;
    /// A whole number as this type: a constant, with no slope.
    fn of(v: i64) -> Self;
    /// The value, when the number is a whole one.
    fn value(self) -> i64;
}

impl Num for i64 {
    fn add(self, other: Self) -> Option<Self> {
        self.checked_add(other)
    }
    fn mul(self, other: Self) -> Option<Self> {
        self.checked_mul(other)
    }
    fn shr(self, shift: u32) -> Option<Self> {
        self.checked_shr(shift)
    }
    fn act(self) -> Option<Self> {
        crate::model::activation(self)
    }
    fn of(v: i64) -> Self {
        v
    }
    fn value(self) -> i64 {
        self
    }
}

impl Num for Dyad {
    fn add(self, other: Self) -> Option<Self> {
        self.plus(other)
    }
    fn mul(self, other: Self) -> Option<Self> {
        self.times(other)
    }
    /// A shift rounds the value and scales the slope: the exponent takes the shift.
    fn shr(self, shift: u32) -> Option<Self> {
        Dyad::halved(self, shift)
    }
    fn act(self) -> Option<Self> {
        self.act(S)
    }
    fn of(v: i64) -> Self {
        Dyad::constant(Eis::new(v, 0))
    }
    fn value(self) -> i64 {
        self.v.a
    }
}

/// The weights of a [`QMat`] as numbers the pass can carry, row-major.
pub fn weights_of(w: &QMat) -> Vec<i64> {
    w.q.iter().map(|&q| i64::from(q)).collect()
}

/// One matrix against a stream: `out[r] = (sum_c weights[r][c] * x[c]) >> shifts[r]`.
///
/// `None` when the table is not `rows * cols`, when a product or a sum leaves the type,
/// and when a shift is not one the type has - the same refusals [`QMat::matmul`] makes,
/// in the same order, so a pass through here and a pass through the model agree.
pub fn matvec<X: Num>(
    weights: &[X],
    rows: usize,
    cols: usize,
    shifts: &[u32],
    x: &[X],
) -> Option<Vec<X>> {
    if weights.len() != rows.checked_mul(cols)? || x.len() < cols {
        return None;
    }
    let mut out = Vec::with_capacity(rows);
    for r in 0..rows {
        let mut acc = X::of(0);
        for c in 0..cols {
            let weight = *weights.get(r.checked_mul(cols)?.checked_add(c)?)?;
            acc = acc.add(weight.mul(*x.get(c)?)?)?;
        }
        out.push(acc.shr(*shifts.get(r)?)?);
    }
    Some(out)
}

/// The feed-forward half of a block: `down = wd * act(wu * x)`, at the model's shift.
///
/// Not a path to a number: this is here for its test, which compares it weight for weight
/// with the model's own product. The one path that produces logits is
/// [`crate::model::Model::forward`] (`src/model.rs:406`), and nothing here should be built
/// on as if it were a second one.
pub fn forward<X: Num>(
    x: &[X],
    wu: &[X],
    wd: &[X],
    wu_shift: &[u32],
    wd_shift: &[u32],
) -> Option<(Vec<X>, Vec<X>)> {
    let hvec = matvec(wu, F, D, wu_shift, x)?;
    let act = hvec.iter().map(|&t| t.act()).collect::<Option<Vec<X>>>()?;
    let down = matvec(wd, D, F, wd_shift, &act)?;
    Some((hvec, down))
}

/// The readout: the state's distance to every token's address, as the bilinear form.
///
/// `logit[r] = sum_j (2c_j - d_j) x_j + (2d_j - c_j) y_j - N(a_r)`, which is
/// `-sum_j N(x_j - a_j)` with the term that does not depend on `r` left out.
pub fn logits<X: Num>(x: &[X], vocab: usize) -> Option<Vec<X>> {
    let mut out = Vec::with_capacity(vocab);
    for r in 0..vocab {
        let address = token_address(r)?;
        let mut sum = X::of(0);
        let mut address_norm = 0i64;
        for j in 0..SLOTS {
            let ca = *address.get(2 * j)?;
            let cb = *address.get(2 * j + 1)?;
            let wa = ca.checked_mul(2)?.checked_sub(cb)?;
            let wb = cb.checked_mul(2)?.checked_sub(ca)?;
            sum = sum.add(x.get(2 * j)?.mul(X::of(wa))?)?;
            sum = sum.add(x.get(2 * j + 1)?.mul(X::of(wb))?)?;
            address_norm = address_norm.checked_add(Eis::new(ca, cb).norm()?)?;
        }
        out.push(sum.add(X::of(address_norm.checked_neg()?))?);
    }
    Some(out)
}

/// The whole pass this file checks: the state, the feed-forward, the residual, the readout.
pub fn pass<X: Num>(
    x: &[X],
    wu: &[X],
    wd: &[X],
    wu_shift: &[u32],
    wd_shift: &[u32],
    vocab: usize,
) -> Option<(Vec<X>, Vec<X>, Vec<X>)> {
    let (hvec, down) = forward(x, wu, wd, wu_shift, wd_shift)?;
    let mut out = Vec::with_capacity(x.len());
    for (c, carried) in x.iter().enumerate() {
        out.push(carried.add(*down.get(c)?)?);
    }
    let act = hvec.iter().map(|&t| t.act()).collect::<Option<Vec<X>>>()?;
    let logits = logits(&out, vocab)?;
    Some((act, down, logits))
}

/// A cotangent: a whole number and the scale it is carried at, `n / 2^e`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Slope {
    /// The numerator.
    pub n: i64,
    /// The scale.
    pub e: i32,
}

impl Slope {
    /// The cotangent brought to the scale `e`.
    fn at(self, e: i32) -> Option<i64> {
        let shift = u32::try_from(e.checked_sub(self.e)?).ok()?;
        if shift >= 63 {
            return None;
        }
        self.n.checked_shl(shift)
    }

    /// `self + other`, at the coarser scale.
    fn plus(self, other: Slope) -> Option<Slope> {
        let e = self.e.max(other.e);
        Some(Slope { n: self.at(e)?.checked_add(other.at(e)?)?, e })
    }

    /// `self * k`, at the same scale.
    fn scale(self, k: i64) -> Option<Slope> {
        Some(Slope { n: self.n.checked_mul(k)?, e: self.e })
    }
}

/// The transpose: the gradient of `sum_r u[r] * logit[r]` with respect to every weight,
/// each with the scale it is carried at.
///
/// The order is the pass's: `wu` row-major first, then `wd` row-major. Every rule is
/// [`crate::back`]'s, composed backwards, and a shift's transpose is the same shift on the
/// cotangent's scale - which is why the cotangent carries one.
pub fn backward(
    x: &[i64],
    wu: &[i64],
    wd: &[i64],
    wu_shift: &[u32],
    wd_shift: &[u32],
    u: &[i64],
) -> Option<Vec<Slope>> {
    let hvec = matvec(wu, F, D, wu_shift, x)?;
    let act = hvec.iter().map(|&t| crate::model::activation(t)).collect::<Option<Vec<i64>>>()?;

    // The readout's transpose: the cotangent `u[r]` lands on the state's coordinates with
    // the same coefficients the forward multiplied by.
    let mut g_out = vec![Slope::default(); D];
    for (r, &ur) in u.iter().enumerate() {
        if ur == 0 {
            continue;
        }
        let address = token_address(r)?;
        for j in 0..SLOTS {
            let ca = *address.get(2 * j)?;
            let cb = *address.get(2 * j + 1)?;
            let wa = ca.checked_mul(2)?.checked_sub(cb)?;
            let wb = cb.checked_mul(2)?.checked_sub(ca)?;
            g_out[2 * j] = g_out[2 * j].plus(Slope { n: ur.checked_mul(wa)?, e: 0 })?;
            g_out[2 * j + 1] = g_out[2 * j + 1].plus(Slope { n: ur.checked_mul(wb)?, e: 0 })?;
        }
    }

    // `wd`: `down[r] = (sum_t w[r][t] * act[t]) >> shift`, so the cotangent keeps the
    // shift's scale and the weight takes the inner product with the shifted numerator.
    let mut g_act = vec![Slope::default(); F];
    let mut g_wd = vec![Slope::default(); D * F];
    for r in 0..D {
        let shift = *wd_shift.get(r)?;
        let acc = Slope { n: g_out[r].n, e: g_out[r].e.checked_add(i32::try_from(shift).ok()?)? };
        for t in 0..F {
            let w = *wd.get(r.checked_mul(F)?.checked_add(t)?)?;
            g_act[t] = g_act[t].plus(acc.scale(w)?)?;
            g_wd[r * F + t] = acc.scale(act[t])?;
        }
    }

    // the activation: `2^S + 2t` at the scale the shift added
    let mut g_hvec = vec![Slope::default(); F];
    for t in 0..F {
        let one = 1i64.checked_shl(S)?;
        let slope = hvec[t].checked_mul(2)?.checked_add(one)?;
        g_hvec[t] = Slope {
            n: g_act[t].n.checked_mul(slope)?,
            e: g_act[t].e.checked_add(i32::try_from(S).ok()?)?,
        };
    }

    // `wu`, and the state's own gradient through it.
    let mut g_wu = vec![Slope::default(); F * D];
    for r in 0..F {
        let shift = *wu_shift.get(r)?;
        let acc = Slope { n: g_hvec[r].n, e: g_hvec[r].e.checked_add(i32::try_from(shift).ok()?)? };
        for c in 0..D {
            let _ = *wu.get(r.checked_mul(D)?.checked_add(c)?)?;
            g_wu[r * D + c] = acc.scale(x[c])?;
        }
    }

    let mut out = g_wu;
    out.extend_from_slice(&g_wd);
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::Model;

    fn seeded(seed: u64) -> u64 {
        seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407)
    }

    /// The pass here is the model's own feed-forward: the same product, the same shift,
    /// the same activation. A divergence is a second model and this is the test that says
    /// there is not one.
    #[test]
    fn the_forward_is_the_models_own() {
        let m = Model::seeded(7, 256, 1);
        let blk = m.blocks.first().expect("one block");
        let x = m.embed.row(0).expect("a row");
        let wu = weights_of(&blk.wu);
        let wd = weights_of(&blk.wd);
        let (_, down) = forward(&x[..], &wu, &wd, &blk.wu.e, &blk.wd.e).expect("a pass");
        let model_down = blk.wd.matmul(&{
            let h = blk.wu.matmul(&x[..]).expect("a product");
            h.iter().map(|&t| crate::model::activation(t).expect("an activation")).collect::<Vec<i64>>()
        }).expect("a product");
        assert_eq!(down, model_down, "the same feed-forward, weight for weight");
    }

    /// Every one of the two thousand and forty-eight weights: the dual's slope against the
    /// backward's gradient, for a random cotangent `u`, brought to one scale and compared
    /// as whole numbers. One weight that disagrees fails the test and is named.
    #[test]
    fn every_feed_forward_weight_agrees_with_the_dual() {
        let m = Model::seeded(7, 256, 1);
        let blk = m.blocks.first().expect("one block");
        let x = m.embed.row(0).expect("a row");
        let wu = weights_of(&blk.wu);
        let wd = weights_of(&blk.wd);

        let mut s = 23u64;
        let mut u = Vec::with_capacity(m.vocab);
        for _ in 0..m.vocab {
            s = seeded(s);
            u.push(i64::from((s >> 33) as u32 % 5) - 2);
        }

        let back = backward(&x[..], &wu, &wd, &blk.wu.e, &blk.wd.e, &u).expect("a backward");
        let x_dual = x.iter().map(|&v| Dyad::constant(Eis::new(v, 0))).collect::<Vec<Dyad>>();

        for (p, &right) in back.iter().enumerate() {
            let (which, idx) = if p < F * D { (0usize, p) } else { (1usize, p - F * D) };
            let mut wu_seeded = wu.iter().map(|&w| Dyad::constant(Eis::new(w, 0))).collect::<Vec<Dyad>>();
            let mut wd_seeded = wd.iter().map(|&w| Dyad::constant(Eis::new(w, 0))).collect::<Vec<Dyad>>();
            {
                let table = if which == 0 { &mut wu_seeded } else { &mut wd_seeded };
                let slot = table.get_mut(idx).expect("a weight");
                *slot = Dyad::seeded(slot.v, Eis::ONE);
            }
            let (_, _, dual_logits) =
                pass(&x_dual, &wu_seeded, &wd_seeded, &blk.wu.e, &blk.wd.e, m.vocab).expect("a dual pass");

            // `<J*v, u>` at one scale: every logit's slope is `n / 2^e`, so the sum is
            // brought to the largest `e` the logits use.
            let e = dual_logits.iter().map(|l| l.e).max().unwrap_or(0);
            let mut left = 0i64;
            for (r, l) in dual_logits.iter().enumerate() {
                let scale = 1i64.checked_shl(u32::try_from(e - l.e).expect("a scale")).expect("a scale");
                let term = l.n.a.checked_mul(u[r]).expect("a product").checked_mul(scale).expect("a scale");
                left = left.checked_add(term).expect("a sum");
            }
            let right_at = right.at(e).expect("the backward's scale");
            assert_eq!(left, right_at, "weight {p} (table {which}, index {idx}) at scale 2^{e}");
        }
    }
}
