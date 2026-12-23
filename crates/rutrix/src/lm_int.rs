//! The model's forward in the integers: the ops `lm_laws::Op` lists, in that order.
//!
//! Every number here is an integer at a fixed scale, and every operation is one of the
//! eight `crates/rutrix/src/lm_laws.rs` states. There is no float in the forward, no square
//! root, no `relu`, no `silu` and no softmax: the activation is a quadratic, the attention
//! weight is a square plus a constant, and the weights are normalized by their own sum with
//! one integer division per coordinate.
//!
//! THE SCALE. An activation is an `i16` at scale `2^S` with `S = 12`, so the values the
//! model computes in are within `+-8`. That is a claim about the trained weights and not a
//! theorem: `S` is chosen so the largest activation a calibration text produces fits.
//! Nothing in the forward renormalizes the stream, so a model whose activations leave the
//! range is a model whose scale is wrong, and [`narrow`] says so instead of quietly
//! computing a different function.
//!
//! THE WEIGHT SCALE IS A POWER OF TWO. A row of weights is `q_i * 2^-e` with `q_i` an `i8`
//! and `e` a per-row exponent, so dequantizing is a shift and the row's contribution to the
//! dot is the integer dot shifted once, which is the entry
//! `rutrix_dequant_linear_at_block`. The three accumulators are bounded by entries:
//! `lm_accumulator_bound` for a linear row, `lm_score_fits_in_i64` for a head's dot, and
//! `lm_weighted_sum_fits_in_i64` for the attention's weighted sum.
//!
//! THE SCALE IS MEASURED, NOT ASSUMED. `XMAX` is 9716 because the activation `s(t) =
//! (t*t >> 12) + t` leaves an `i16` at 9717, so the model's activations have to stay inside
//! +-2.37 in value. Nothing in a comment stops that from being false: the trainer has to
//! measure it. [`Trace::widest_activation`] and [`Trace::scale_permille`] are that
//! measurement, and the contract for the trainer is three lines - call the forward on the
//! first batch, print `scale_permille` beside the loss every step, and stop the run at 1000
//! with the op and the magnitude in the message. A training run that passes 1000 is a run
//! whose scale is wrong: `narrow` truncates past it in a release build, so the model would
//! go on computing a different function and the loss would go on looking like a loss.
//!
//! THE TRACE IS THE OTHER HALF OF THE TEST. [`Model::forward`] records every op it spends,
//! in order, and the range of the numbers it produced. `crates/rutrix/tests/lm_int.rs`
//! compares that list with `Op::ALL` in both directions - an op the forward never spends,
//! and an op the list does not carry - and compares each op's measured range with the bound
//! its law states.

use crate::lm_laws::{Op, CTX, D, HD, QMAX, S, WMAX, XMAX};

/// One at the activation scale: `1.0` as an integer.
pub const ONE: i64 = 1 << S;

/// The exp the sampler uses: `e^x` at scale `2^24` by reduction and a degree-five
/// polynomial.
///
/// `x = m*ln2 + r` with `m` the nearest integer to `x/ln2`, so `e^x = 2^m * e^r` and `2^m`
/// is a shift and never a multiplication. The coefficients are the Chebyshev interpolation
/// of `e^r` on `[-0.347, 0.347]` at scale `2^24`. MEASURED, NOT PROVEN: the largest
/// `|p(r) - e^r|` this arithmetic produces over `[-18.802, 0]` is 1.61e-07, and
/// `crates/rutrix/tests/lm_int.rs` re-measures it. `e^-18.802` underflows to zero at `2^24`,
/// which is a token with a probability below 6e-8 and not an error.
pub const EXP_COEF_Q24: [i64; 6] = [16_777_217, 16_777_216, 8_388_417, 2_796_175, 703_269, 140_412];

/// `ln2` at scale `2^24`: the multiplier the reduction subtracts `m` times.
pub const LN2_Q24: i64 = 11_629_080;

/// `1/ln2` at scale `2^24`: the multiplier that finds `m`. `x * INV_LN2_Q24` is at `2^48`,
/// which is why the reduction shifts by 48 and not by 24.
pub const INV_LN2_Q24: i64 = 24_204_406;

/// The largest `|m|` the reduction allows, so an argument out of range saturates instead of
/// shifting an `i64` out of its width.
pub const EXP_MAX_M: i64 = 30;

/// A weight matrix: `rows` rows of `cols` `i8` weights, each row with its own power of two.
pub struct QMat {
    pub rows: usize,
    pub cols: usize,
    pub q: Vec<i8>,
    pub e: Vec<u8>,
}

impl QMat {
    /// Quantize `rows x cols` floats into `i8` with a power-of-two scale per row.
    ///
    /// The exponent is the largest one that keeps every weight of the row inside `i8`, so
    /// every row uses the resolution the type can carry. That is what makes the row's scale
    /// a shift and the quantization error uniform across the row.
    pub fn quantize(w: &[f32], rows: usize, cols: usize) -> QMat {
        assert_eq!(w.len(), rows * cols, "the weights are one row per row and one column per column");
        let mut q = vec![0i8; rows * cols];
        let mut e = vec![0u8; rows];
        for r in 0..rows {
            let row = &w[r * cols..(r + 1) * cols];
            let m = row.iter().fold(0f32, |a, &b| a.max(b.abs()));
            let mut ex = 0u32;
            if m > 0.0 {
                while ex < 30 && m * (1u64 << (ex + 1)) as f32 <= QMAX as f32 {
                    ex += 1;
                }
            }
            e[r] = ex as u8;
            let scale = (1u64 << ex) as f32;
            for (i, &v) in row.iter().enumerate() {
                q[r * cols + i] = (v * scale).round().clamp(-(QMAX as f32), QMAX as f32) as i8;
            }
        }
        QMat { rows, cols, q, e }
    }

    /// One weight as the integer it is, without its row's scale.
    pub fn at(&self, row: usize, col: usize) -> i8 {
        self.q[row * self.cols + col]
    }
}

/// The widest a row of this matrix can reach in a dot against an activation bounded by
/// `XMAX`, before the shift: the quantity `lm_accumulator_bound` is about.
pub fn widest_row(m: &QMat) -> i64 {
    let mut worst = 0i64;
    for r in 0..m.rows {
        let mut acc = 0i64;
        for c in 0..m.cols {
            acc += (m.at(r, c) as i64).abs();
        }
        worst = worst.max(acc);
    }
    worst * XMAX as i64
}

/// One block: the four attention projections and the two the MLP needs.
pub struct Block {
    pub wq: QMat,
    pub wk: QMat,
    pub wv: QMat,
    pub wo: QMat,
    pub wu: QMat,
    pub wd: QMat,
}

/// The model: a table, a position row per position, and the blocks.
pub struct Model {
    pub vocab: usize,
    pub d: usize,
    pub heads: usize,
    pub ctx: usize,
    pub n_ff: usize,
    pub table: QMat,
    pub pos: QMat,
    pub blocks: Vec<Block>,
}

/// What the forward spent, in the order it spent it, and the range of what it produced.
///
/// One record per spend and not per number: a block over eight positions spends `Linear`
/// two dozen times, and a list of every value would be a list of the model's arithmetic
/// rather than a list of its steps.
pub struct Trace {
    /// One entry per spend, in order.
    pub ops: Vec<Op>,
    lo: [i64; 8],
    hi: [i64; 8],
    acc_lo: [i64; 8],
    acc_hi: [i64; 8],
    seen: [bool; 8],
}

impl Default for Trace {
    fn default() -> Self {
        Trace::new()
    }
}

impl Trace {
    pub fn new() -> Trace {
        Trace {
            ops: Vec::new(),
            lo: [i64::MAX; 8],
            hi: [i64::MIN; 8],
            acc_lo: [i64::MAX; 8],
            acc_hi: [i64::MIN; 8],
            seen: [false; 8],
        }
    }

    /// The slot an op occupies, which is its position in the forward's own list.
    fn slot(op: Op) -> usize {
        Op::ALL.iter().position(|o| *o == op).expect("the op is in Op::ALL")
    }

    /// Record one spend of `op` and the values it produced.
    pub fn spend(&mut self, op: Op, values: &[i64]) {
        let i = Trace::slot(op);
        self.ops.push(op);
        self.seen[i] = true;
        for &v in values {
            self.lo[i] = self.lo[i].min(v);
            self.hi[i] = self.hi[i].max(v);
        }
    }

    /// Record one value of an accumulator, which is what a bound is about and not what the
    /// op produced: a linear row's accumulator is the number `lm_accumulator_bound` bounds,
    /// and the value after the shift is bounded by the type instead.
    pub fn accumulator(&mut self, op: Op, v: i64) {
        let i = Trace::slot(op);
        self.acc_lo[i] = self.acc_lo[i].min(v);
        self.acc_hi[i] = self.acc_hi[i].max(v);
    }

    /// The ops in the order the forward first spent them.
    pub fn distinct(&self) -> Vec<Op> {
        let mut out: Vec<Op> = Vec::new();
        for op in &self.ops {
            if !out.contains(op) {
                out.push(*op);
            }
        }
        out
    }

    /// How many times the forward spent this op.
    pub fn spends(&self, op: Op) -> usize {
        self.ops.iter().filter(|o| **o == op).count()
    }

    /// Whether the forward spent this op at all.
    pub fn spent(&self, op: Op) -> bool {
        self.seen[Trace::slot(op)]
    }

    /// The smallest and largest value this op produced, or `None` if it was never spent.
    pub fn produced(&self, op: Op) -> Option<(i64, i64)> {
        let i = Trace::slot(op);
        if self.lo[i] == i64::MAX {
            None
        } else {
            Some((self.lo[i], self.hi[i]))
        }
    }

    /// The op that produced the largest activation in magnitude, and that magnitude.
    ///
    /// Only the ops whose output is narrowed to the activation type: `Score`, `Weight` and
    /// `WeightedSum` produce `i64` and are bounded by their own entries, so a value of theirs
    /// is not an activation and its size says nothing about `XMAX`.
    pub fn widest_activation(&self) -> (Op, i64) {
        let mut worst = (Op::Embed, 0i64);
        for op in [Op::Embed, Op::Linear, Op::Activation, Op::Residual, Op::Normalize] {
            if let Some((lo, hi)) = self.produced(op) {
                let m = lo.abs().max(hi.abs());
                if m > worst.1 {
                    worst = (op, m);
                }
            }
        }
        worst
    }

    /// The largest activation as a fraction of `XMAX`, in thousandths.
    ///
    /// 1000 is the bound itself, and it is the line a training step must not reach: past it
    /// the value is truncated in a release build and the model is computing a different
    /// function without saying so.
    pub fn scale_permille(&self) -> i64 {
        let (_, m) = self.widest_activation();
        m * 1000 / XMAX as i64
    }

    /// The smallest and largest accumulator this op summed into, or `None` if it has none.
    pub fn accumulated(&self, op: Op) -> Option<(i64, i64)> {
        let i = Trace::slot(op);
        if self.acc_lo[i] == i64::MAX {
            None
        } else {
            Some((self.acc_lo[i], self.acc_hi[i]))
        }
    }
}

/// The narrow from an `i64` to the `i16` an activation is.
///
/// A `debug_assert` and a truncation, not a saturation: a value that does not fit is a model
/// whose scale is wrong, and the run has to say so rather than quietly compute a different
/// function. Release builds keep the truncation because a model that fits pays nothing for
/// the check.
#[inline]
fn narrow(y: i64) -> i16 {
    debug_assert!(
        y >= i16::MIN as i64 && y <= XMAX as i64,
        "an activation left the scale: {y} is outside [{}, {XMAX}]",
        i16::MIN
    );
    y as i16
}

/// One row of a linear layer: the integer dot, then the row's shift.
fn linear_row(m: &QMat, row: usize, x: &[i16], trace: &mut Trace) -> i64 {
    let mut acc = 0i64;
    for c in 0..m.cols {
        acc += m.at(row, c) as i64 * x[c] as i64;
    }
    trace.accumulator(Op::Linear, acc);
    acc >> m.e[row]
}

/// A whole linear layer into `i16`, recording the values it produced.
fn linear_into(m: &QMat, x: &[i16], out: &mut [i16], trace: &mut Trace) {
    assert_eq!(x.len(), m.cols, "the activation has one entry per column");
    assert_eq!(out.len(), m.rows, "the output has one entry per row");
    let mut vals = Vec::with_capacity(m.rows);
    for r in 0..m.rows {
        let v = linear_row(m, r, x, trace);
        vals.push(v);
        out[r] = narrow(v);
    }
    trace.spend(Op::Linear, &vals);
}

/// The activation `s(t) = t*t + t` at the activation scale.
///
/// `t*t` is at `2^(2S)` and the shift brings it back to `2^S`, so this is the polynomial
/// `lm_activation_is_the_quadratic` states with `c = 1`, evaluated at the fixed scale.
#[inline]
fn activate(t: i16) -> i16 {
    let t = t as i64;
    narrow(((t * t) >> S) + t)
}

/// The attention weight `w(s) = s*s + 1` at the activation scale: never below `ONE`, which
/// is what keeps the normalizer's divisor positive.
#[inline]
fn weight(s: i64) -> i64 {
    ((s * s) >> S) + ONE
}

/// `e^x` at scale `2^24`, by the reduction and the degree-five polynomial.
pub fn exp_reduced(x_q24: i64) -> i64 {
    let m = ((x_q24 * INV_LN2_Q24) + (1 << 47)) >> 48;
    let m = m.clamp(-EXP_MAX_M, EXP_MAX_M);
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

impl Model {
    /// The forward over a window, recording every op it spends.
    ///
    /// It recomputes the window on every call instead of keeping a cache: the model is small
    /// enough that the difference is not worth a second code path, and a cache would be a
    /// second implementation of the same laws that has to be kept in step with this one.
    pub fn forward(&self, tokens: &[u32], trace: &mut Trace) -> Vec<i64> {
        assert!(!tokens.is_empty(), "the forward needs at least one token");
        assert!(self.heads > 0 && self.d % self.heads == 0, "d splits into heads");
        let n = tokens.len().min(self.ctx);
        let ids = &tokens[tokens.len() - n..];
        let d = self.d;
        let hd = d / self.heads;

        // Embed: the token's row plus the position's row, both at the activation scale.
        let mut xs: Vec<Vec<i16>> = Vec::with_capacity(n);
        for p in 0..n {
            let t = ids[p] as usize;
            assert!(t < self.vocab, "token {t} is outside the vocabulary");
            let mut x = vec![0i16; d];
            for c in 0..d {
                let a = ((self.table.at(t, c) as i64) << S) >> self.table.e[t];
                let b = ((self.pos.at(p, c) as i64) << S) >> self.pos.e[p];
                x[c] = narrow(a + b);
            }
            let vals: Vec<i64> = x.iter().map(|&v| v as i64).collect();
            trace.spend(Op::Embed, &vals);
            xs.push(x);
        }

        for blk in &self.blocks {
            // The projections of every position in the window.
            let mut qs: Vec<Vec<i16>> = Vec::with_capacity(n);
            let mut ks: Vec<Vec<i16>> = Vec::with_capacity(n);
            let mut vs: Vec<Vec<i16>> = Vec::with_capacity(n);
            for p in 0..n {
                let (mut q, mut k, mut v) = (vec![0i16; d], vec![0i16; d], vec![0i16; d]);
                linear_into(&blk.wq, &xs[p], &mut q, trace);
                linear_into(&blk.wk, &xs[p], &mut k, trace);
                linear_into(&blk.wv, &xs[p], &mut v, trace);
                qs.push(q);
                ks.push(k);
                vs.push(v);
            }

            for p in 0..n {
                let mut y = vec![0i16; d];
                for h in 0..self.heads {
                    let base = h * hd;
                    let mut scores = Vec::with_capacity(p + 1);
                    for j in 0..=p {
                        let mut acc = 0i64;
                        for c in 0..hd {
                            acc += qs[p][base + c] as i64 * ks[j][base + c] as i64;
                        }
                        trace.accumulator(Op::Score, acc);
                        scores.push(acc >> S);
                    }
                    trace.spend(Op::Score, &scores);

                    let mut ws = Vec::with_capacity(p + 1);
                    let mut den = 0i64;
                    for &s in &scores {
                        let w = weight(s);
                        den += w;
                        ws.push(w);
                    }
                    trace.spend(Op::Weight, &ws);
                    assert!(den > 0, "the normalizer's divisor is not positive: {den}");
                    trace.accumulator(Op::Normalize, den);

                    let mut ns = Vec::with_capacity(hd);
                    for c in 0..hd {
                        let mut acc = 0i64;
                        for j in 0..=p {
                            acc += ws[j] * vs[j][base + c] as i64;
                        }
                        trace.accumulator(Op::WeightedSum, acc);
                        ns.push(acc);
                    }
                    trace.spend(Op::WeightedSum, &ns);

                    let mut out = Vec::with_capacity(hd);
                    for &num in &ns {
                        out.push(num / den);
                    }
                    trace.spend(Op::Normalize, &out);
                    for c in 0..hd {
                        y[base + c] = narrow(out[c]);
                    }
                }

                let mut o = vec![0i16; d];
                linear_into(&blk.wo, &y, &mut o, trace);
                for c in 0..d {
                    let s = xs[p][c] as i64 + o[c] as i64;
                    xs[p][c] = narrow(s);
                }
                let vals: Vec<i64> = xs[p].iter().map(|&v| v as i64).collect();
                trace.spend(Op::Residual, &vals);

                let mut hvec = vec![0i16; self.n_ff];
                linear_into(&blk.wu, &xs[p], &mut hvec, trace);
                let mut a = vec![0i16; self.n_ff];
                for c in 0..self.n_ff {
                    a[c] = activate(hvec[c]);
                }
                let vals: Vec<i64> = a.iter().map(|&v| v as i64).collect();
                trace.spend(Op::Activation, &vals);

                let mut down = vec![0i16; d];
                linear_into(&blk.wd, &a, &mut down, trace);
                for c in 0..d {
                    let s = xs[p][c] as i64 + down[c] as i64;
                    xs[p][c] = narrow(s);
                }
                let vals: Vec<i64> = xs[p].iter().map(|&v| v as i64).collect();
                trace.spend(Op::Residual, &vals);
            }
        }

        // The head: the same table the embedding read, with the stream as its left operand.
        let last = xs[n - 1].clone();
        let mut logits = Vec::with_capacity(self.vocab);
        for v in 0..self.vocab {
            logits.push(linear_row(&self.table, v, &last, trace));
        }
        trace.spend(Op::Linear, &logits);
        logits
    }

    /// A model of the given shape with weights drawn from a seeded generator.
    ///
    /// The generator is a linear congruential one, written here so that a test has a model
    /// without a corpus, a checkpoint or a second crate. The magnitudes are the ones a
    /// trained model of this shape has: the table around +-0.4 and the projections around
    /// +-0.05, which is what keeps the activations inside `+-8` at scale `2^S`.
    pub fn seeded(seed: u64, vocab: usize, d: usize, heads: usize, ctx: usize, n_ff: usize, blocks: usize) -> Model {
        let mut s = seed.wrapping_mul(2_862_933_555_777_941_757).wrapping_add(3_037_000_493);
        let mut draw = |n: usize, scale: f32| -> Vec<f32> {
            let mut out = Vec::with_capacity(n);
            for _ in 0..n {
                s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
                let u = ((s >> 40) as f32) / 16_777_216.0;
                out.push((u * 2.0 - 1.0) * scale);
            }
            out
        };
        let table = QMat::quantize(&draw(vocab * d, 0.4), vocab, d);
        let pos = QMat::quantize(&draw(ctx * d, 0.4), ctx, d);
        let mut layer = Vec::with_capacity(blocks);
        for _ in 0..blocks {
            layer.push(Block {
                wq: QMat::quantize(&draw(d * d, 0.05), d, d),
                wk: QMat::quantize(&draw(d * d, 0.05), d, d),
                wv: QMat::quantize(&draw(d * d, 0.05), d, d),
                wo: QMat::quantize(&draw(d * d, 0.05), d, d),
                wu: QMat::quantize(&draw(n_ff * d, 0.05), n_ff, d),
                wd: QMat::quantize(&draw(d * n_ff, 0.05), d, n_ff),
            });
        }
        Model { vocab, d, heads, ctx, n_ff, table, pos, blocks: layer }
    }
}

/// The four numbers the accumulator bounds are stated with, so a test can compare a
/// measured range with the bound its entry states without restating either.
pub fn bounds() -> [(Op, i64); 3] {
    [
        (Op::Linear, (D as i64) * (QMAX as i64) * (XMAX as i64)),
        (Op::Score, (HD as i64) * (XMAX as i64) * (XMAX as i64)),
        (Op::WeightedSum, (CTX as i64) * (WMAX as i64) * (XMAX as i64)),
    ]
}
