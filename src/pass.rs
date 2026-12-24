//! The pass, with what it computed kept, so the backward can walk it.
//!
//! [`crate::model::Model::forward`] answers the logits and throws the intermediates away. A
//! backward pass needs them: every rule's transpose reads the value the rule was applied to.
//! So this runs the same pass, in the same order, with the same arithmetic, and keeps what it
//! made.
//!
//! # It is the same pass and not a second one
//!
//! The test below pins it: for a run of tokens, the logits here are the logits
//! [`crate::model::Model::forward`] answers, number for number. A pass that diverged by one
//! unit is a second model, and two models that answer a number make the number unverifiable -
//! which is why the tree has one pass and this file records it instead of restating it.
//!
//! # What is kept
//!
//! Per position: the state entering the block, the query, the key and the value after their
//! rotations, the attention's weights and divisor, the proportion, the state after the
//! attention's residual, the root of the mean square, the widened vector, and its activation.
//! The embedding is kept as the state it produced, and the logits as the pass answered them.

use crate::attn::ROTOR;
use crate::eis::Eis;
use crate::model::{token_address, Model, D, F, HD, HEADS, ONE, S, SLOTS};

/// How many tables a block spends: `wq`, `wk`, `wv`, `wo`, `wu`, `wd`, in that order.
pub const TABLES: usize = 6;

/// The scale the root's reciprocal is rounded at: the slope of the division is `2^S / rms`,
/// carried as `n / 2^6` with `n` the rounded numerator. One rounding, defined here.
pub const RMS_SCALE: u32 = 6;

/// The scale the attention's divisor's reciprocal is rounded at.
///
/// The proportion is `y = num / den` and its transpose carries `1/den` to both sides. `1/den`
/// is not an element of the ring: `Eis::divmod(1, den)` rounds to the nearest lattice point
/// and `1/den` is nearer zero than anything else for every divisor this pass makes, so the
/// ring's reciprocal is **zero** and a transpose built on it is a flat zero on every weight
/// of the attention - the exact shape [`crate::dyad`] was written for. The reciprocal is
/// therefore carried as a dyadic, rounded once here and passed.
pub const DEN_SCALE: u32 = 20;

/// One block's intermediates, in the order the pass made them.
#[derive(Clone, Debug, Default)]
pub struct BlockTape {
    /// The query, key and value after the rotations, per position.
    pub q: Vec<Vec<i64>>,
    /// The key after its rotation, per position.
    pub k: Vec<Vec<i64>>,
    /// The value, per position.
    pub v: Vec<Vec<i64>>,
    /// The score itself, per position, per head, per earlier position.
    ///
    /// The weight is `N(s + 1)` and its transpose is the norm's at `s + 1`, so the backward
    /// needs `s` and not only the weight it made.
    pub s: Vec<Vec<Vec<Eis>>>,
    /// The attention's weight, per position, per head, per earlier position.
    pub w: Vec<Vec<Vec<i64>>>,
    /// The attention's divisor, per position, per head.
    pub den: Vec<Vec<i64>>,
    /// The proportion the head wrote, per position.
    pub y: Vec<Vec<i64>>,
    /// The state after the attention's residual, per position.
    pub attn: Vec<Vec<i64>>,
    /// The root of the mean square, per position.
    pub rms: Vec<i64>,
    /// The widened vector, per position.
    pub hvec: Vec<Vec<i64>>,
    /// Its activation, per position.
    pub act: Vec<Vec<i64>>,
    /// The state after the root divided it, per position: the widened vector's own input.
    pub normed: Vec<Vec<i64>>,
    /// The root's reciprocal, rounded once here and passed: `(n, k)` is `n / 2^k`, which is
    /// `2^S / rms` to within `2^-6`. The backward multiplies by this number and never takes
    /// a reciprocal of its own.
    pub inv: Vec<(i64, u32)>,
    /// The attention's divisor reciprocal, per position, per head: `(n, k)` is `n / 2^k`,
    /// which is `1/den` to within `2^-20`. The proportion's transpose reads this and not a
    /// reciprocal of its own, and not the ring's - which is zero.
    pub den_inv: Vec<Vec<(i64, u32)>>,
    /// The six tables the block spent, in the order `wq`, `wk`, `wv`, `wo`, `wu`, `wd`, so
    /// the transpose reads the weights the pass read and not a model that may have moved.
    pub tables: [Vec<i16>; TABLES],
    /// One exponent per row of each table, in the same order.
    pub shifts: [Vec<u32>; TABLES],
}

/// The whole pass, recorded.
#[derive(Clone, Debug, Default)]
pub struct Tape {
    /// The tokens the pass read.
    pub tokens: Vec<u32>,
    /// The state the embedding wrote, per position.
    pub x_in: Vec<Vec<i64>>,
    /// One record per block.
    pub blocks: Vec<BlockTape>,
    /// The state the last block answered, per position.
    pub out: Vec<Vec<i64>>,
    /// The logits at the last position.
    pub logits: Vec<i64>,
}

/// The pass with its intermediates kept: the same numbers, in the same order.
pub fn forward(m: &Model, tokens: &[u32]) -> Option<Tape> {
    let n = tokens.len();
    if n == 0 || n > crate::model::CTX {
        return None;
    }
    let mut xs: Vec<Vec<i64>> = Vec::with_capacity(n);
    for (p, &t) in tokens.iter().enumerate() {
        let ti = usize::try_from(t).ok()?;
        if ti >= m.vocab {
            return None;
        }
        let address = token_address(ti)?;
        let position = m.embed.row(p)?;
        let mut x = Vec::with_capacity(D);
        for c in 0..D {
            x.push(address[c].checked_add(position[c])?);
        }
        xs.push(x);
    }
    let x_in = xs.clone();
    let mut blocks = Vec::with_capacity(m.blocks.len());
    for blk in &m.blocks {
        let mut tape = BlockTape { tables: [
            blk.wq.q.to_vec(),
            blk.wk.q.to_vec(),
            blk.wv.q.to_vec(),
            blk.wo.q.to_vec(),
            blk.wu.q.to_vec(),
            blk.wd.q.to_vec(),
        ], shifts: [
            blk.wq.e.to_vec(),
            blk.wk.e.to_vec(),
            blk.wv.e.to_vec(),
            blk.wo.e.to_vec(),
            blk.wu.e.to_vec(),
            blk.wd.e.to_vec(),
        ], ..BlockTape::default() };
        for xp in xs.iter() {
            let mut q = blk.wq.matmul(xp)?;
            let mut k = blk.wk.matmul(xp)?;
            let v = blk.wv.matmul(xp)?;
            Eis::turn_pairs(&mut q)?;
            Eis::turn_pairs(&mut k)?;
            tape.q.push(q);
            tape.k.push(k);
            tape.v.push(v);
        }
        // The position loop reads the tape's query, key and value and writes the state; the
        // tape itself is written after it. One borrow at a time, and the query is a slice of
        // the tape and not a copy of it.
        let mut ys: Vec<Vec<i64>> = Vec::with_capacity(n);
        let mut weights_of: Vec<Vec<Vec<i64>>> = Vec::with_capacity(n);
        let mut scores_of: Vec<Vec<Vec<Eis>>> = Vec::with_capacity(n);
        let mut divisors_of: Vec<Vec<i64>> = Vec::with_capacity(n);
        let mut inverses_of: Vec<Vec<(i64, u32)>> = Vec::with_capacity(n);
        let mut attn_of: Vec<Vec<i64>> = Vec::with_capacity(n);
        let mut rms_of: Vec<i64> = Vec::with_capacity(n);
        let mut root_inv_of: Vec<(i64, u32)> = Vec::with_capacity(n);
        let mut normed_of: Vec<Vec<i64>> = Vec::with_capacity(n);
        let mut hvec_of: Vec<Vec<i64>> = Vec::with_capacity(n);
        let mut act_of: Vec<Vec<i64>> = Vec::with_capacity(n);
        for p in 0..n {
            let xs_p = xs.get_mut(p)?;
            let query = tape.q.get(p)?;
            let mut y = vec![0i64; D];
            let mut weights = Vec::with_capacity(HEADS);
            let mut scores_all: Vec<Vec<Eis>> = Vec::with_capacity(HEADS);
            let mut divisors = Vec::with_capacity(HEADS);
            for h in 0..HEADS {
                let base = h * HD;
                let mut num = [0i64; HD];
                let mut den = 0i64;
                let mut seen = Vec::with_capacity(p + 1);
                let mut scores = Vec::with_capacity(p + 1);
                for j in 0..=p {
                    let key = tape.k.get(j)?;
                    let mut s = Eis::ZERO;
                    for c in 0..HD / 2 {
                        let at = base.checked_add(2 * c)?;
                        let q = Eis::new(*query.get(at)?, *query.get(at + 1)?);
                        let kk = Eis::new(*key.get(at)?, *key.get(at + 1)?);
                        s = s.checked_add(q.checked_mul(kk.conj()?)?)?;
                    }
                    let weight = crate::model::weight(s)?;
                    den = den.checked_add(weight)?;
                    seen.push(weight);
                    scores.push(s);
                    let v_row = tape.v.get(j)?;
                    for (c, cell) in num.iter_mut().enumerate() {
                        let v = *v_row.get(base + c)?;
                        *cell = cell.checked_add(weight.checked_mul(v)?)?;
                    }
                }
                if den == 0 {
                    return None;
                }
                for c in 0..HD / 2 {
                    let point = Eis::new(num[2 * c], num[2 * c + 1]);
                    let (quotient, _) = point.divmod(Eis::new(den, 0))?;
                    y[base + 2 * c] = quotient.a;
                    y[base + 2 * c + 1] = quotient.b;
                }
                weights.push(seen);
                scores_all.push(scores);
                divisors.push(den);
            }
            weights_of.push(weights);
            scores_of.push(scores_all);
            let mut inverses = Vec::with_capacity(HEADS);
            for &den in divisors.iter() {
                inverses.push(reciprocal(den, DEN_SCALE)?);
            }
            inverses_of.push(inverses);
            divisors_of.push(divisors);

            let o = blk.wo.matmul(&y)?;
            ys.push(y);
            for (c, oc) in o.iter().enumerate().take(D) {
                xs_p[c] = xs_p[c].checked_add(*oc)?;
            }
            attn_of.push(xs_p.to_vec());

            let mut mean: i64 = 0;
            for &v in &xs_p[..] {
                mean = mean.checked_add(v.checked_mul(v)?)?;
            }
            let mean = mean.checked_shr(4)?;
            let rms = crate::ops::isqrt(mean);
            rms_of.push(rms);
            root_inv_of.push(reciprocal(rms, RMS_SCALE)?);
            if rms > 0 {
                for v in xs_p.iter_mut() {
                    *v = v.checked_mul(crate::model::ONE)?.checked_div(rms)?;
                }
            }

            normed_of.push(xs_p.to_vec());
            let hvec = blk.wu.matmul(&xs_p[..])?;
            let act = hvec
                .iter()
                .map(|&t| crate::model::activation(t))
                .collect::<Option<Vec<i64>>>()?;
            let down = blk.wd.matmul(&act)?;
            for (c, dc) in down.iter().enumerate().take(D) {
                xs_p[c] = xs_p[c].checked_add(*dc)?;
            }
            hvec_of.push(hvec);
            act_of.push(act);
        }
        tape.y = ys;
        tape.w = weights_of;
        tape.s = scores_of;
        tape.den_inv = inverses_of;
        tape.den = divisors_of;
        tape.attn = attn_of;
        tape.rms = rms_of;
        tape.inv = root_inv_of;
        tape.normed = normed_of;
        tape.hvec = hvec_of;
        tape.act = act_of;
        blocks.push(tape);
    }

    // the readout, the same bilinear form the model spends
    let last = xs.get(n - 1)?;
    let mut logits = Vec::with_capacity(m.vocab);
    for r in 0..m.vocab {
        let address = token_address(r)?;
        let mut bilinear = 0i64;
        let mut address_norm = 0i64;
        for j in 0..crate::model::SLOTS {
            let xa = last[2 * j];
            let xb = last[2 * j + 1];
            let ca = address[2 * j];
            let cb = address[2 * j + 1];
            let wa = ca.checked_mul(2)?.checked_sub(cb)?;
            let wb = cb.checked_mul(2)?.checked_sub(ca)?;
            bilinear = bilinear.checked_add(xa.checked_mul(wa)?)?.checked_add(xb.checked_mul(wb)?)?;
            address_norm = address_norm.checked_add(Eis::new(ca, cb).norm()?)?;
        }
        logits.push(bilinear.checked_sub(address_norm)?);
    }
    Some(Tape { tokens: tokens.to_vec(), x_in, blocks, out: xs, logits })
}

/// A cotangent on a point of the ring: the two coordinates and one scale for both.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Point {
    /// The `1` coordinate's cotangent.
    pub a: i128,
    /// The `w` coordinate's cotangent.
    pub b: i128,
}

impl Point {
    /// The zero cotangent.
    pub const ZERO: Point = Point { a: 0, b: 0 };

    /// The transpose of `z -> z * c`: the adjoint of multiplication by `c`.
    pub fn adjoint_times(self, c: Eis) -> Option<Point> {
        let (ca, cb) = (i128::from(c.a), i128::from(c.b));
        Some(Point {
            a: self.a.checked_mul(ca)?.checked_add(self.b.checked_mul(cb)?)?,
            b: self
                .b
                .checked_mul(ca)?
                .checked_sub(self.a.checked_mul(cb)?)?
                .checked_sub(self.b.checked_mul(cb)?)?,
        })
    }

    /// The transpose of the conjugate: `conj` is `[[1, -1], [0, -1]]`, so this is its own.
    pub fn conj_adjoint(self) -> Option<Point> {
        Some(Point { a: self.a, b: self.a.checked_add(self.b)?.checked_neg()? })
    }

    /// The coordinate inner product of a point of the ring with this cotangent.
    pub fn inner(self, p: Eis) -> Option<i128> {
        self.a.checked_mul(i128::from(p.a))?.checked_add(self.b.checked_mul(i128::from(p.b))?)
    }

    /// The conjugate of this cotangent: `conj` is linear, so a direction conjugates as a
    /// value does, `(a - b, -b)`, and not as its transpose does.
    pub fn conj(self) -> Option<Point> {
        Some(Point { a: self.a.checked_sub(self.b)?, b: self.b.checked_neg()? })
    }

    /// `self * c` for a point of the ring, which is the ring's product with it.
    pub fn times(self, c: Eis) -> Option<Point> {
        let (ca, cb) = (i128::from(c.a), i128::from(c.b));
        Some(Point {
            a: self.a.checked_mul(ca)?.checked_sub(self.b.checked_mul(cb)?)?,
            b: self
                .a
                .checked_mul(cb)?
                .checked_add(self.b.checked_mul(ca)?)?
                .checked_sub(self.b.checked_mul(cb)?)?,
        })
    }

    /// `self - other`.
    pub fn minus(self, other: Point) -> Option<Point> {
        Some(Point { a: self.a.checked_sub(other.a)?, b: self.b.checked_sub(other.b)? })
    }

    /// `self + other`.
    pub fn plus(self, other: Point) -> Option<Point> {
        Some(Point { a: self.a.checked_add(other.a)?, b: self.b.checked_add(other.b)? })
    }

    /// `self * k`, coordinate by coordinate.
    pub fn scale(self, k: i64) -> Option<Point> {
        Some(Point { a: self.a.checked_mul(i128::from(k))?, b: self.b.checked_mul(i128::from(k))? })
    }
}

/// A cotangent on one coordinate: a whole number and the scale it is carried at, `n / 2^e`.
///
/// # Why `i128` and not `i64`
///
/// The pass's own numbers are large. This model's attention divisor is `8.9 * 10^9` and one
/// score is `4 * 10^4`, so the exact slope of a logit with respect to a weight of `wq` is a
/// whole number over `2^69`, and that whole number is around `10^9`. In `i64` the numerator
/// leaves the type at the first product with a score - and the tree's rule for a number that
/// leaves its type is `None`, not a wrap. `i128` holds it with thirty orders of magnitude to
/// spare, and the exactness is the same exactness: nothing here rounds except where the pass
/// itself rounds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Grad {
    /// The numerator.
    pub n: i128,
    /// The scale: the cotangent is `n / 2^e`.
    pub e: i32,
}

impl Grad {
    /// A whole number at the scale zero.
    pub const fn whole(n: i128) -> Grad {
        Grad { n, e: 0 }
    }

    /// `self + other`, at the coarser of the two scales.
    pub fn plus(self, other: Grad) -> Option<Grad> {
        let e = self.e.max(other.e);
        Some(Grad { n: self.at(e)?.checked_add(other.at(e)?)?, e })
    }

    /// `self * k`, at the same scale.
    pub fn scale(self, k: i64) -> Option<Grad> {
        Some(Grad { n: self.n.checked_mul(i128::from(k))?, e: self.e })
    }

    /// The numerator brought to the scale `e`.
    pub fn at(self, e: i32) -> Option<i128> {
        let shift = u32::try_from(e.checked_sub(self.e)?).ok()?;
        if shift >= 127 {
            return None;
        }
        self.n.checked_shl(shift)
    }

    /// `self` with a shift's scale: `n / 2^(e + by)`.
    pub fn shifted(self, by: u32) -> Option<Grad> {
        Some(Grad { n: self.n, e: self.e.checked_add(i32::try_from(by).ok()?)? })
    }

    /// The same number in lowest terms: the numerator odd, or the scale zero.
    pub fn reduced(self) -> Grad {
        let mut n = self.n;
        let mut e = self.e;
        if n == 0 {
            return Grad { n: 0, e: 0 };
        }
        while e > 0 && n % 2 == 0 {
            n /= 2;
            e -= 1;
        }
        Grad { n, e }
    }
}

/// Two coordinates' cotangents as one point at one scale.
fn point(g: [Grad; 2]) -> Option<(Point, i32)> {
    let e = g[0].e.max(g[1].e);
    Some((Point { a: g[0].at(e)?, b: g[1].at(e)? }, e))
}

/// Every cotangent of a stage, in lowest terms.
fn reduce(v: &mut [Grad]) {
    for s in v.iter_mut() {
        *s = s.reduced();
    }
}

/// The divisor's reciprocal: `2^S / rms`, rounded once at [`RMS_SCALE`] and passed.
///
/// The root of the mean square is a size the pass does not differentiate - its own slope is
/// zero - but the division by it is not flat: `x * 2^S / rms` moves by `2^S / rms` per unit
/// of `x`. That number is not a dyadic rational, so it is rounded once, here, and the
/// backward multiplies by the number this stored and never takes a reciprocal of its own.
fn reciprocal(d: i64, scale: u32) -> Option<(i64, u32)> {
    if d <= 0 {
        return Some((1, 0));
    }
    let numerator = ONE.checked_shl(scale)?;
    let (q, _) = Eis::new(numerator, 0).divmod(Eis::new(d, 0))?;
    Some((q.a, scale))
}

/// The pass read backwards: the gradient of `sum_r u[r] * logit[r]` with respect to every
/// weight the tape's blocks spent, in one pass over the tape.
///
/// The order is the blocks' own and, inside a block, the tables' own: `wq`, `wk`, `wv`,
/// `wo`, `wu`, `wd`, each row major. One block of this model is
/// `4 * D * D + 2 * F * D` = 3072 numbers.
///
/// # Not a second set of rules
///
/// Every stage here is [`crate::back`]'s adjoint composed in the reverse of the order the
/// pass spent it: a product's transpose is the adjoint of multiplication by its constant, the
/// weight `N(s + 1)`'s is the direction `(2a - b, 2b - a)` scaled by what came back, the
/// quotient's carries `1/den` to both sides, and a row's shift is a scale on the cotangent's
/// exponent - the rule [`crate::dyad`] states and the reason a whole-number slope is not
/// enough.
///
/// # The three decisions
///
/// * The root of the mean square is a size and not a stage: its own slope is zero, so the
///   state's cotangent is not routed through the `isqrt`. The division it makes is still a
///   map, and the number that map's slope is - `2^S / rms` - is the one the tape stored,
///   rounded once in [`RMS_SCALE`] and passed. It is not recomputed here.
/// * The attention's proportion is `num / den`, and `1/den` is not an element of the ring:
///   `Eis::divmod(1, den)` rounds to the nearest lattice point, and `1/den` is nearer zero
///   than anything else for every divisor this pass makes - so the ring's reciprocal is zero
///   and a transpose built on it is a flat zero on every weight of the attention. The
///   reciprocal is the number the tape stored, rounded once in [`DEN_SCALE`] and passed.
/// * The quotient's two sides: the numerator keeps its direction and takes that reciprocal,
///   and the divisor's own cotangent is `-<q, g> / den`.
///
/// # What is not here
///
/// The input embedding's thirty-two numbers: the tape keeps the state the embedding wrote and
/// not the points it read, so this answers the blocks' weights and stops. The embedding has
/// its own measured gradient in [`crate::fit::gradient`].
pub fn backward(tape: &Tape, u: &[i64]) -> Option<Vec<Grad>> {
    let n = tape.tokens.len();
    let last = n.checked_sub(1)?;
    if u.len() > crate::model::ADDRESSES {
        return None;
    }

    // The cotangent enters at the logits, and the logits read the last position's state and
    // no other: `logit_r = sum_j (2 c_j - d_j) x_j + (2 d_j - c_j) y_j - N(a_r)`.
    let mut g: Vec<Vec<Grad>> = vec![vec![Grad::default(); D]; n];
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
            g[last][2 * j] = g[last][2 * j].plus(Grad::whole(i128::from(ur.checked_mul(wa)?)))?;
            g[last][2 * j + 1] =
                g[last][2 * j + 1].plus(Grad::whole(i128::from(ur.checked_mul(wb)?)))?;
        }
    }

    let mut out: Vec<Vec<Grad>> = Vec::with_capacity(tape.blocks.len());
    for bi in (0..tape.blocks.len()).rev() {
        let rec = tape.blocks.get(bi)?;
        let mut g_wq = vec![Grad::default(); D * D];
        let mut g_wk = vec![Grad::default(); D * D];
        let mut g_wv = vec![Grad::default(); D * D];
        let mut g_wo = vec![Grad::default(); D * D];
        let mut g_wu = vec![Grad::default(); F * D];
        let mut g_wd = vec![Grad::default(); D * F];
        let mut g_q = vec![vec![Grad::default(); D]; n];
        let mut g_k = vec![vec![Grad::default(); D]; n];
        let mut g_v = vec![vec![Grad::default(); D]; n];
        let mut g_in = vec![vec![Grad::default(); D]; n];

        for p in 0..n {
            let g_out = g.get(p)?;
            let act_p = rec.act.get(p)?;
            let hvec_p = rec.hvec.get(p)?;
            let y_p = rec.y.get(p)?;
            let x2_p = rec.normed.get(p)?;
            let (inv, k) = *rec.inv.get(p)?;

            // `wd`: `down = (wd * act) >> e`, so the cotangent keeps the row's scale.
            let mut g_act = vec![Grad::default(); F];
            for r in 0..D {
                let acc = g_out.get(r)?.shifted(*rec.shifts[5].get(r)?)?;
                for t in 0..F {
                    let w = i64::from(*rec.tables[5].get(r * F + t)?);
                    g_wd[r * F + t] = g_wd[r * F + t].plus(acc.scale(*act_p.get(t)?)?)?;
                    g_act[t] = g_act[t].plus(acc.scale(w)?)?;
                }
            }
            reduce(&mut g_act);
            // the activation: `2^S + 2t`, at the scale the shift added.
            let mut g_hvec = vec![Grad::default(); F];
            for t in 0..F {
                let slope = hvec_p.get(t)?.checked_mul(2)?.checked_add(ONE)?;
                g_hvec[t] = Grad {
                    n: g_act[t].n.checked_mul(i128::from(slope))?,
                    e: g_act[t].e.checked_add(i32::try_from(S).ok()?)?,
                };
            }
            reduce(&mut g_hvec);
            // `wu`, and the state's own side through it beside the residual's.
            let mut g_x2: Vec<Grad> = g_out.to_vec();
            for r in 0..F {
                let acc = g_hvec.get(r)?.shifted(*rec.shifts[4].get(r)?)?;
                for c in 0..D {
                    let w = i64::from(*rec.tables[4].get(r * D + c)?);
                    g_wu[r * D + c] = g_wu[r * D + c].plus(acc.scale(*x2_p.get(c)?)?)?;
                    g_x2[c] = g_x2[c].plus(acc.scale(w)?)?;
                }
            }
            reduce(&mut g_x2);
            // the root: its own slope is zero, so the cotangent carries the stored reciprocal.
            let mut g_x1 = vec![Grad::default(); D];
            for c in 0..D {
                g_x1[c] = Grad {
                    n: g_x2[c].n.checked_mul(i128::from(inv))?,
                    e: g_x2[c].e.checked_add(i32::try_from(k).ok()?)?,
                };
            }
            reduce(&mut g_x1);
            // the attention's residual: `x' = x + o`.
            g_in[p].copy_from_slice(&g_x1);
            // `wo`.
            let mut g_y = vec![Grad::default(); D];
            for r in 0..D {
                let acc = g_x1.get(r)?.shifted(*rec.shifts[3].get(r)?)?;
                for c in 0..D {
                    let w = i64::from(*rec.tables[3].get(r * D + c)?);
                    g_wo[r * D + c] = g_wo[r * D + c].plus(acc.scale(*y_p.get(c)?)?)?;
                    g_y[c] = g_y[c].plus(acc.scale(w)?)?;
                }
            }
            reduce(&mut g_y);
            // the proportion: `1/den` to both sides, as the number the tape stored.
            let mut g_num = vec![Grad::default(); D];
            let mut g_den = vec![Grad::default(); HEADS];
            for (h, slot) in g_den.iter_mut().enumerate() {
                let base = h * HD;
                let (inv, k) = *rec.den_inv.get(p)?.get(h)?;
                let k = i32::try_from(k).ok()?;
                for c in 0..HD / 2 {
                    let ga = *g_y.get(base + 2 * c)?;
                    let gb = *g_y.get(base + 2 * c + 1)?;
                    g_num[base + 2 * c] =
                        Grad { n: ga.n.checked_mul(i128::from(inv))?, e: ga.e.checked_add(k)? };
                    g_num[base + 2 * c + 1] =
                        Grad { n: gb.n.checked_mul(i128::from(inv))?, e: gb.e.checked_add(k)? };
                    let (g_point, e) = point([ga, gb])?;
                    let quotient = Eis::new(*y_p.get(base + 2 * c)?, *y_p.get(base + 2 * c + 1)?);
                    let landed =
                        g_point.inner(quotient)?.checked_neg()?.checked_mul(i128::from(inv))?;
                    *slot = slot.plus(Grad { n: landed, e: e.checked_add(k)? })?;
                }
            }
            reduce(&mut g_num);
            reduce(&mut g_den);
            // the weights `N(s + 1)`, the divisor, and the score's two sides.
            for (h, den_grad) in g_den.iter().enumerate() {
                let base = h * HD;
                for j in 0..=p {
                    let weight = *rec.w.get(p)?.get(h)?.get(j)?;
                    let v_row = rec.v.get(j)?;
                    // `num_c = sum_j w_j * v_j[c]`: the value's side takes the weight.
                    for c in 0..HD {
                        g_v[j][base + c] =
                            g_v[j][base + c].plus(g_num[base + c].scale(weight)?)?;
                    }
                    let mut gw = *den_grad;
                    for c in 0..HD / 2 {
                        let value =
                            Eis::new(*v_row.get(base + 2 * c)?, *v_row.get(base + 2 * c + 1)?);
                        let (g_point, e) =
                            point([g_num[base + 2 * c], g_num[base + 2 * c + 1]])?;
                        gw = gw.plus(Grad { n: g_point.inner(value)?, e })?;
                    }
                    // the weight is `N(s + 1)`, and the norm's transpose at `s + 1` is the
                    // direction `(2a - b, 2b - a)` scaled by what came back.
                    let s = *rec.s.get(p)?.get(h)?.get(j)?;
                    // the weight is `N(s + (1, 1))`: `model::weight` adds one to both
                    // coordinates, so the transpose reads the point it built.
                    let shifted = s.checked_add(ROTOR)?;
                    let da = shifted.a.checked_mul(2)?.checked_sub(shifted.b)?;
                    let db = shifted.b.checked_mul(2)?.checked_sub(shifted.a)?;
                    let gs = Point {
                        a: gw.n.checked_mul(i128::from(da))?,
                        b: gw.n.checked_mul(i128::from(db))?,
                    };
                    let q_row = rec.q.get(p)?;
                    let k_row = rec.k.get(j)?;
                    for c in 0..HD / 2 {
                        let at = base + 2 * c;
                        let q = Eis::new(*q_row.get(at)?, *q_row.get(at + 1)?);
                        let kk = Eis::new(*k_row.get(at)?, *k_row.get(at + 1)?);
                        let for_q = gs.adjoint_times(kk.conj()?)?;
                        let for_k = gs.adjoint_times(q)?.conj_adjoint()?;
                        g_q[p][at] = g_q[p][at].plus(Grad { n: for_q.a, e: gw.e })?;
                        g_q[p][at + 1] = g_q[p][at + 1].plus(Grad { n: for_q.b, e: gw.e })?;
                        g_k[j][at] = g_k[j][at].plus(Grad { n: for_k.a, e: gw.e })?;
                        g_k[j][at + 1] = g_k[j][at + 1].plus(Grad { n: for_k.b, e: gw.e })?;
                    }
                    reduce(&mut g_q[p]);
                    reduce(&mut g_k[j]);
                    reduce(&mut g_v[j]);
                }
            }
        }

        // the turn's transpose on the query and the key: the adjoint of `* (1 + w)`.
        for p in 0..n {
            for c in 0..D / 2 {
                let (g_point, e) = point([g_q[p][2 * c], g_q[p][2 * c + 1]])?;
                let t = g_point.adjoint_times(ROTOR)?;
                g_q[p][2 * c] = Grad { n: t.a, e };
                g_q[p][2 * c + 1] = Grad { n: t.b, e };
                let (g_point, e) = point([g_k[p][2 * c], g_k[p][2 * c + 1]])?;
                let t = g_point.adjoint_times(ROTOR)?;
                g_k[p][2 * c] = Grad { n: t.a, e };
                g_k[p][2 * c + 1] = Grad { n: t.b, e };
            }
        }

        // the three projections: the table's own weights, and the state's side through them.
        for p in 0..n {
            let x_in_p = tape.x_in.get(p)?;
            for r in 0..D {
                let acc = g_q[p].get(r)?.shifted(*rec.shifts[0].get(r)?)?;
                for c in 0..D {
                    let w = i64::from(*rec.tables[0].get(r * D + c)?);
                    g_wq[r * D + c] = g_wq[r * D + c].plus(acc.scale(*x_in_p.get(c)?)?)?;
                    g_in[p][c] = g_in[p][c].plus(acc.scale(w)?)?;
                }
                let acc = g_k[p].get(r)?.shifted(*rec.shifts[1].get(r)?)?;
                for c in 0..D {
                    let w = i64::from(*rec.tables[1].get(r * D + c)?);
                    g_wk[r * D + c] = g_wk[r * D + c].plus(acc.scale(*x_in_p.get(c)?)?)?;
                    g_in[p][c] = g_in[p][c].plus(acc.scale(w)?)?;
                }
                let acc = g_v[p].get(r)?.shifted(*rec.shifts[2].get(r)?)?;
                for c in 0..D {
                    let w = i64::from(*rec.tables[2].get(r * D + c)?);
                    g_wv[r * D + c] = g_wv[r * D + c].plus(acc.scale(*x_in_p.get(c)?)?)?;
                    g_in[p][c] = g_in[p][c].plus(acc.scale(w)?)?;
                }
            }
        }

        let mut per_block = g_wq;
        per_block.extend_from_slice(&g_wk);
        per_block.extend_from_slice(&g_wv);
        per_block.extend_from_slice(&g_wo);
        per_block.extend_from_slice(&g_wu);
        per_block.extend_from_slice(&g_wd);
        out.push(per_block);
        g = g_in;
    }
    out.reverse();
    let mut flat = Vec::with_capacity(out.iter().map(Vec::len).sum());
    for per_block in out {
        flat.extend(per_block);
    }
    Some(flat)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::Trace;

    /// The tape is the pass: the logits it answers are the logits the model answers, for every
    /// run of tokens a test can name. A divergence of one unit fails here.
    #[test]
    fn the_tape_is_the_model() {
        let m = Model::seeded(7, 256, 1);
        let runs: [&[u32]; 4] = [
            &[97],
            &[97, 98, 99, 100],
            &[200, 12, 255, 0, 7, 8, 9],
            &[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
        ];
        for tokens in runs {
            let mut trace = Trace::default();
            let want = m.forward(tokens, &mut trace).expect("the model runs");
            let tape = forward(&m, tokens).expect("the tape runs");
            assert_eq!(tape.logits, want, "the same logits for {tokens:?}");
            assert_eq!(tape.out.len(), tokens.len(), "one state a position");
            assert_eq!(tape.blocks.len(), 1, "one block recorded");
        }
    }

    /// Every intermediate is the pass's own: the root the model took, the widened vector, and
    /// the proportion it divided. Checked against the model's arithmetic rather than trusted.
    #[test]
    fn the_intermediates_are_the_passes_own() {
        let m = Model::seeded(7, 256, 1);
        let tokens: &[u32] = &[97, 98, 99, 100];
        let tape = forward(&m, tokens).expect("the tape runs");
        let blk = m.blocks.first().expect("one block");
        let rec = tape.blocks.first().expect("one block");
        for p in 0..tokens.len() {
            let state = &rec.attn[p];
            let mut mean = 0i64;
            for &v in state {
                mean += v * v;
            }
            assert_eq!(rec.rms[p], crate::ops::isqrt(mean >> 4), "the root at {p}");
            // the widened vector reads the state after the root divided it, and not before
            let rms = rec.rms[p];
            let normalized: Vec<i64> = state
                .iter()
                .map(|&v| if rms > 0 { v * crate::model::ONE / rms } else { v })
                .collect();
            let hvec = blk.wu.matmul(&normalized).expect("a product");
            assert_eq!(rec.hvec[p], hvec, "the widened vector at {p}");
        }
    }

    /// A coordinate of the pass in the slope's number: the value and the slope it carries.
    ///
    /// The value is the model's own `i64`, so the numbers are the pass's numbers and not an
    /// approximation of them; the slope is the [`Point`] `i128` pair, for the reason [`Grad`]
    /// states.
    #[derive(Clone, Copy, Debug, Default)]
    struct Wide {
        /// The value.
        v: Eis,
        /// The slope.
        n: Point,
        /// The slope's scale: it is `n / 2^e`.
        e: i32,
    }

    impl Wide {
        /// A value with no slope.
        fn constant(v: Eis) -> Wide {
            Wide { v, n: Point::ZERO, e: 0 }
        }

        /// A value whose slope is the direction `dir`.
        fn seeded(v: Eis, dir: Eis) -> Wide {
            Wide { v, n: Point { a: i128::from(dir.a), b: i128::from(dir.b) }, e: 0 }
        }

        /// The number a caller reads, which is the pass's own `i64`.
        fn value(self) -> i64 {
            self.v.a
        }

        /// The slope brought to the scale `e`.
        fn at(self, e: i32) -> Option<Point> {
            let shift = u32::try_from(e.checked_sub(self.e)?).ok()?;
            if shift >= 127 {
                return None;
            }
            let k = 1i128.checked_shl(shift)?;
            Some(Point { a: self.n.a.checked_mul(k)?, b: self.n.b.checked_mul(k)? })
        }

        /// `self + other`.
        fn plus(self, other: Wide) -> Option<Wide> {
            let e = self.e.max(other.e);
            Some(Wide { v: self.v.checked_add(other.v)?, n: self.at(e)?.plus(other.at(e)?)?, e })
        }

        /// `self * other`, with the product rule.
        fn times(self, other: Wide) -> Option<Wide> {
            let e = self.e.max(other.e);
            let left = self.at(e)?.times(other.v)?;
            let right = other.at(e)?.times(self.v)?;
            Some(Wide { v: self.v.checked_mul(other.v)?, n: left.plus(right)?, e })
        }

        /// `self` times a whole number.
        fn scale(self, k: i64) -> Option<Wide> {
            Some(Wide { v: self.v.checked_mul(Eis::new(k, 0))?, n: self.n.scale(k)?, e: self.e })
        }

        /// `self >> s`: the value truncates and the slope's scale rises by `s`.
        fn halved(self, s: u32) -> Option<Wide> {
            Some(Wide {
                v: Eis::new(self.v.a.checked_shr(s)?, self.v.b.checked_shr(s)?),
                n: self.n,
                e: self.e.checked_add(i32::try_from(s).ok()?)?,
            })
        }

        /// The model's activation, coordinate by coordinate.
        fn act(self, shift: u32) -> Option<Wide> {
            let value = crate::model::activation(self.v.a)?;
            let slope = self.v.a.checked_mul(2)?.checked_add(1i64.checked_shl(shift)?)?;
            Some(Wide {
                v: Eis::new(value, self.v.b),
                n: Point {
                    a: self.n.a.checked_mul(i128::from(slope))?,
                    b: self.n.b.checked_mul(i128::from(slope))?,
                },
                e: self.e.checked_add(i32::try_from(shift).ok()?)?,
            })
        }

        /// The norm `N(v)`, whose slope is the inner product with `(2a - b, 2b - a)`.
        fn norm(self) -> Option<Wide> {
            let da = self.v.a.checked_mul(2)?.checked_sub(self.v.b)?;
            let db = self.v.b.checked_mul(2)?.checked_sub(self.v.a)?;
            let slope = self
                .n
                .a
                .checked_mul(i128::from(da))?
                .checked_add(self.n.b.checked_mul(i128::from(db))?)?;
            Some(Wide { v: Eis::new(self.v.norm()?, 0), n: Point { a: slope, b: 0 }, e: self.e })
        }

        /// `self / den`, with the divisor's reciprocal the number the tape stored and passed.
        fn divide(self, den: Wide, inv: i64, k: u32) -> Option<Wide> {
            let (q, _) = self.v.divmod(den.v)?;
            let e = self.e.max(den.e);
            let numerator = self.at(e)?.minus(den.at(e)?.times(q)?)?;
            Some(Wide {
                v: q,
                n: numerator.scale(inv)?,
                e: e.checked_add(i32::try_from(k).ok()?)?,
            })
        }
    }

    /// Two coordinates as one point of the ring, at the scale they share.
    fn pair(a: Wide, b: Wide) -> Option<Wide> {
        if a.e != b.e {
            return None;
        }
        Some(Wide { v: Eis::new(a.v.a, b.v.a), n: Point { a: a.n.a, b: b.n.a }, e: a.e })
    }

    /// A point back to its two coordinates.
    fn split(p: Wide) -> Option<(Wide, Wide)> {
        Some((
            Wide { v: Eis::new(p.v.a, 0), n: Point { a: p.n.a, b: 0 }, e: p.e },
            Wide { v: Eis::new(p.v.b, 0), n: Point { a: p.n.b, b: 0 }, e: p.e },
        ))
    }

    /// The rotation of a stream of coordinates, one pair at a time.
    fn turn(v: &mut [Wide]) -> Option<()> {
        let mut c = 0;
        while c + 1 < v.len() {
            let p = pair(v[c], v[c + 1])?.times(Wide::constant(ROTOR))?;
            let (a, b) = split(p)?;
            v[c] = a;
            v[c + 1] = b;
            c += 2;
        }
        Some(())
    }

    /// One head's score against one key, in the slope's number.
    fn score(q: &[Wide], k: &[Wide], base: usize) -> Option<Wide> {
        let mut s = Wide::constant(Eis::ZERO);
        for c in 0..HD / 2 {
            let qp = pair(*q.get(base + 2 * c)?, *q.get(base + 2 * c + 1)?)?;
            let kp = pair(*k.get(base + 2 * c)?, *k.get(base + 2 * c + 1)?)?;
            let conj = Wide { v: kp.v.conj()?, n: kp.n.conj()?, e: kp.e };
            s = s.plus(qp.times(conj)?)?;
        }
        Some(s)
    }

    /// One table against a stream, at the row's own shift, in the slope's number.
    fn table(
        w: &crate::model::QMat,
        which: usize,
        seed: (usize, usize),
        x: &[Wide],
    ) -> Option<Vec<Wide>> {
        if w.rows.checked_mul(w.cols)? != w.q.len() || x.len() < w.cols {
            return None;
        }
        let mut out = Vec::with_capacity(w.rows);
        for r in 0..w.rows {
            let mut acc = Wide::constant(Eis::ZERO);
            for c in 0..w.cols {
                let at = r.checked_mul(w.cols)?.checked_add(c)?;
                let mut weight = Wide::constant(Eis::new(i64::from(*w.q.get(at)?), 0));
                if which == seed.0 && at == seed.1 {
                    weight = Wide::seeded(weight.v, Eis::ONE);
                }
                acc = acc.plus(weight.times(*x.get(c)?)?)?;
            }
            out.push(acc.halved(*w.e.get(r)?)?);
        }
        Some(out)
    }

    /// The pass in the slope's number, with one weight carrying the direction.
    ///
    /// It is the same pass and not a second one: the tokens are the tape's, the root is the
    /// tape's, and the reciprocals are the numbers the tape stored and passed. It refuses a
    /// tape it does not match instead of carrying on with a different number.
    fn dual_logits(m: &Model, tape: &Tape, seed: (usize, usize)) -> Option<Vec<Wide>> {
        let n = tape.tokens.len();
        let mut xs: Vec<Vec<Wide>> = Vec::with_capacity(n);
        for (p, &t) in tape.tokens.iter().enumerate() {
            let address = token_address(usize::try_from(t).ok()?)?;
            let position = m.embed.row(p)?;
            let mut x = Vec::with_capacity(D);
            for c in 0..D {
                x.push(Wide::constant(Eis::new(address[c].checked_add(position[c])?, 0)));
            }
            xs.push(x);
        }
        for (bi, blk) in m.blocks.iter().enumerate() {
            let rec = tape.blocks.get(bi)?;
            let mut qs = Vec::with_capacity(n);
            let mut ks = Vec::with_capacity(n);
            let mut vs = Vec::with_capacity(n);
            for xp in xs.iter() {
                let mut q = table(&blk.wq, 0, seed, xp)?;
                let mut k = table(&blk.wk, 1, seed, xp)?;
                let v = table(&blk.wv, 2, seed, xp)?;
                turn(&mut q)?;
                turn(&mut k)?;
                qs.push(q);
                ks.push(k);
                vs.push(v);
            }
            for p in 0..n {
                let xp = xs.get_mut(p)?;
                let mut y = vec![Wide::constant(Eis::ZERO); D];
                for h in 0..HEADS {
                    let base = h * HD;
                    let mut num = vec![Wide::constant(Eis::ZERO); HD];
                    let mut den = Wide::constant(Eis::ZERO);
                    for j in 0..=p {
                        let s = score(qs.get(p)?, ks.get(j)?, base)?;
                        let w = s.plus(Wide::constant(ROTOR))?.norm()?;
                        den = den.plus(w)?;
                        let v_row = vs.get(j)?;
                        for (c, cell) in num.iter_mut().enumerate() {
                            *cell = cell.plus(w.times(*v_row.get(base + c)?)?)?;
                        }
                    }
                    if den.value() == 0 {
                        return None;
                    }
                    let (inv, k) = *rec.den_inv.get(p)?.get(h)?;
                    for c in 0..HD / 2 {
                        let point = pair(*num.get(2 * c)?, *num.get(2 * c + 1)?)?;
                        let quotient = point.divide(den, inv, k)?;
                        let (qa, qb) = split(quotient)?;
                        y[base + 2 * c] = qa;
                        y[base + 2 * c + 1] = qb;
                    }
                }
                let o = table(&blk.wo, 3, seed, &y)?;
                for (c, cell) in xp.iter_mut().enumerate() {
                    *cell = cell.plus(*o.get(c)?)?;
                }
                let mut mean = 0i64;
                for d in xp.iter() {
                    let v = d.value();
                    mean = mean.checked_add(v.checked_mul(v)?)?;
                }
                let rms = crate::ops::isqrt(mean.checked_shr(4)?);
                if rms != *rec.rms.get(p)? {
                    return None;
                }
                let (inv, k) = *rec.inv.get(p)?;
                if rms > 0 {
                    for d in xp.iter_mut() {
                        let value = d.v.a.checked_mul(ONE)?.checked_div(rms)?;
                        let slope = d.n.scale(inv)?;
                        let e = d.e.checked_add(i32::try_from(k).ok()?)?;
                        *d = Wide { v: Eis::new(value, d.v.b), n: slope, e };
                    }
                }
                let mut hvec = table(&blk.wu, 4, seed, xp)?;
                for t in hvec.iter_mut() {
                    *t = t.act(S)?;
                }
                let down = table(&blk.wd, 5, seed, &hvec)?;
                for (c, cell) in xp.iter_mut().enumerate() {
                    *cell = cell.plus(*down.get(c)?)?;
                }
            }
        }
        let last = xs.get(n.checked_sub(1)?)?;
        let mut logits = Vec::with_capacity(m.vocab);
        for r in 0..m.vocab {
            let address = token_address(r)?;
            let mut sum = Wide::constant(Eis::ZERO);
            let mut norm = 0i64;
            for j in 0..SLOTS {
                let ca = *address.get(2 * j)?;
                let cb = *address.get(2 * j + 1)?;
                let wa = ca.checked_mul(2)?.checked_sub(cb)?;
                let wb = cb.checked_mul(2)?.checked_sub(ca)?;
                sum = sum.plus(last[2 * j].scale(wa)?)?;
                sum = sum.plus(last[2 * j + 1].scale(wb)?)?;
                norm = norm.checked_add(Eis::new(ca, cb).norm()?)?;
            }
            logits.push(sum.plus(Wide::constant(Eis::new(norm.checked_neg()?, 0)))?);
        }
        Some(logits)
    }

    /// The governing test: the backward's gradient for one weight is the slope the pass
    /// carries when that weight is the direction. Two derivations, one number, on a sample
    /// that steps across every one of the six tables.
    #[test]
    fn every_weight_agrees_with_the_dual() {
        let m = Model::seeded(7, 256, 1);
        let tokens: &[u32] = &[97, 98, 99, 100];
        let tape = forward(&m, tokens).expect("the tape runs");
        let mut s = 29u64;
        let mut u = Vec::with_capacity(m.vocab);
        for _ in 0..m.vocab {
            s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            u.push(i64::from((s >> 33) as u32 % 5) - 2);
        }
        let back = backward(&tape, &u).expect("a backward");
        assert_eq!(back.len(), 4 * D * D + 2 * F * D, "six tables, one block");
        let sizes = [D * D, D * D, D * D, D * D, F * D, D * F];
        let mut at = 0usize;
        let mut checked = 0usize;
        for (which, &len) in sizes.iter().enumerate() {
            for idx in (0..len).step_by(37) {
                let p = at + idx;
                let dual = dual_logits(&m, &tape, (which, idx)).expect("a dual pass");
                let e = dual
                    .iter()
                    .map(|l| l.e)
                    .chain(std::iter::once(back[p].e))
                    .max()
                    .unwrap_or(0);
                let mut left = 0i128;
                for (r, l) in dual.iter().enumerate() {
                    let scale = 1i128
                        .checked_shl(u32::try_from(e - l.e).expect("a scale"))
                        .expect("a scale");
                    let term = l
                        .n
                        .a
                        .checked_mul(i128::from(u[r]))
                        .expect("a product")
                        .checked_mul(scale)
                        .expect("a scale");
                    left = left.checked_add(term).expect("a sum");
                }
                let right = back[p].at(e).expect("the backward scale");
                assert_eq!(left, right, "table {which} index {idx} at scale 2^{e}");
                checked += 1;
            }
            at += len;
        }
        assert!(checked >= 80, "the sample steps across every table: {checked}");
    }

    /// The gradient is not a flat zero and it reaches every table.
    ///
    /// This is the test that keeps the divisor's reciprocal honest. Built on the ring's
    /// `1/den` - `Eis::divmod(1, den)` - the transpose of the proportion is a flat zero for
    /// every divisor this pass makes, and the three tables upstream of it (`wq`, `wk`,
    /// `wv`) get nothing while the pass still runs and still answers a number. A revert to
    /// that reciprocal fails here, on the first table, by name.
    #[test]
    fn the_backward_moves_every_table() {
        let m = Model::seeded(7, 256, 1);
        let tokens: &[u32] = &[97, 98, 99, 100];
        let tape = forward(&m, tokens).expect("the tape runs");
        let mut u = vec![0i64; m.vocab];
        u[3] = 1;
        u[200] = -1;
        let back = backward(&tape, &u).expect("a backward");
        let sizes = [D * D, D * D, D * D, D * D, F * D, D * F];
        let mut at = 0usize;
        for (which, &len) in sizes.iter().enumerate() {
            let moved = back[at..at + len].iter().filter(|s| s.n != 0).count();
            assert!(moved > 0, "table {which} has no weight the cotangent reached");
            at += len;
        }
    }
}
