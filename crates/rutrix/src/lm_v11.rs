//! The forward, in the integers, with a weight that is fixed by law.
//!
//! THE WEIGHT IS `w(s) = 1 + s` AND NOTHING IN IT LEARNS. There is no softmax, no `exp`, no
//! logarithm, no square root, no division except the normalizer's own, and no coefficient that a
//! gradient can reach: the kernel is fixed and the reader is learned. The two numbers in the
//! weight are one and one.
//!
//! THE SCORE IS NEVER NEGATIVE, BY CONSTRUCTION AND NOT BY A CHECK. `q_c = (a_c*a_c) >> S` and
//! `k_c = (b_c*b_c) >> S` are shifted squares, so every coordinate is a natural, so the score is
//! a sum of products of naturals, so `w = 1 + s >= 1`. That is the whole of why the divisor cannot
//! be zero: `den` is a sum of `p+1` terms each at least one, so it is at least `p+1`, so `num/den`
//! is a division by something at least one. THERE IS NO `assert!` FOR IT HERE, because there is
//! nothing for one to catch - the argument is `lm_the_weight_is_one_plus_a_natural` and
//! `lm_the_divisor_is_a_position_count_plus_a_natural`, and a check would only be a way of saying
//! that the proof is not trusted.
//!
//! `v` KEEPS ITS SIGN. The square is on the query's and the key's path only: a value is content
//! being averaged and not a direction being compared, and a similarity whose floor is one has no
//! negative direction to express.
//!
//! THE DEAD BAND IS MEASURED AND NOT ASSUMED. The derivative of the square is `2a >> S`, which is
//! zero for `|a| < 2048`; the chain rule still carries the gradient as `2a * dL/dq` in the wide
//! accumulator, so the band costs resolution near zero and not the gradient itself.
//! [`Trace::small_permille`] is the share of pre-square activations below `DEAD`. It is not the
//! derivative counter: that one is `2a * dq >> S == 0`, and it is counted where the chain rule is.

use crate::lm_prim::{add, add_t, div_t, mul, mul_t, shl_t, shr, shr_t, sub, Int, Prim};

/// The activation scale: one integer unit is `2^-12`.
pub const S: u32 = 12;
/// One at the activation scale.
pub const ONE: i64 = 1 << S;
/// The largest magnitude an activation carries.
pub const XMAX: i64 = 9_716;
/// The model's width.
pub const D: usize = 128;
/// The heads one block runs.
pub const HEADS: usize = 4;
/// One head's width.
pub const HD: usize = D / HEADS;
/// The positions one run sees.
pub const CTX: usize = 256;
/// The largest magnitude an `i8` weight carries.
pub const QMAX: i64 = 127;
/// The band below which the square contributes no gradient: `2a >> S` is zero for `|a| < 2^(S-1)`.
pub const DEAD: i64 = 1 << (S - 1);
/// The largest a shifted square reaches: `(9716*9716) >> 12`.
pub const QMAX_SHIFTED: i64 = 23_047;

/// One operation of the forward, in the order the forward first runs it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    /// The table row a token reads, plus its position's row.
    Embed,
    /// One projection: an `i8` weight row against the stream, shifted by the row's exponent.
    Linear,
    /// The square of a coordinate, at the activation scale.
    Square,
    /// `q.k` over one head's width.
    Score,
    /// `w = 1 + s`: the fixed weight.
    Weight,
    /// `sum_j w_j v_j` and `sum_j w_j`, over the positions a token may see.
    WeightedSum,
    /// The weighted sum divided by the weights' own sum.
    Normalize,
    /// The result added back into the stream.
    Residual,
    /// The quadratic activation `s(t) = (t*t >> S) + t`.
    Activation,
}

impl Op {
    /// Every op, in the order the forward spends it.
    pub const ALL: [Op; 9] = [
        Op::Embed,
        Op::Linear,
        Op::Square,
        Op::Score,
        Op::Weight,
        Op::WeightedSum,
        Op::Normalize,
        Op::Residual,
        Op::Activation,
    ];

    /// The name the trace and the two-way test use.
    pub fn name(self) -> &'static str {
        match self {
            Op::Embed => "embed",
            Op::Linear => "linear",
            Op::Square => "square",
            Op::Score => "score",
            Op::Weight => "weight",
            Op::WeightedSum => "weighted_sum",
            Op::Normalize => "normalize",
            Op::Residual => "residual",
            Op::Activation => "activation",
        }
    }

    /// The library entries that state what this op may do.
    ///
    /// Every one of them is an entry the library carries, and `laws_are_in_the_library` is what
    /// says so; `every_law_the_library_states_for_these_ops_is_spent` is the other direction.
    pub fn laws(self) -> &'static [&'static str] {
        match self {
            Op::Embed => &["03_distrib"],
            Op::Linear => &["02_assoc_add", "03_distrib", "rutrix_q8_accumulator_bound"],
            Op::Square => &["07_assoc_mul", "lm_the_squared_coordinate_fits_in_i16"],
            Op::Score => &["distrib_right"],
            Op::Weight => &["lm_the_weight_is_one_plus_a_natural"],
            Op::WeightedSum => &["02_assoc_add"],
            Op::Normalize => &["lm_the_divisor_is_a_position_count_plus_a_natural"],
            Op::Residual => &["02_assoc_add"],
            Op::Activation => &["lm_the_activation_is_a_quadratic"],
        }
    }
}

/// Every entry this forward names, once each, sorted.
pub const ENTRIES: [&str; 9] = [
    "02_assoc_add",
    "03_distrib",
    "07_assoc_mul",
    "distrib_right",
    "lm_the_activation_is_a_quadratic",
    "lm_the_divisor_is_a_position_count_plus_a_natural",
    "lm_the_squared_coordinate_fits_in_i16",
    "lm_the_weight_is_one_plus_a_natural",
    "rutrix_q8_accumulator_bound",
];

#[derive(Clone)]
/// A weight matrix: `rows` rows of `cols` `i8` weights, each row with its own power of two.
pub struct QMat {
    pub rows: usize,
    pub cols: usize,
    pub q: Vec<i8>,
    pub e: Vec<u8>,
}

impl QMat {
    /// The weights as the integers they are, with the row's exponent kept beside them.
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
    #[inline]
    pub fn at(&self, row: usize, col: usize) -> i8 {
        self.q[row * self.cols + col]
    }
}

#[derive(Clone)]
/// One block: the three projections the attention reads, the one it writes, and the two the
/// feed-forward widens and narrows with.
pub struct Block {
    pub wq: QMat,
    pub wk: QMat,
    pub wv: QMat,
    pub wo: QMat,
    pub wu: QMat,
    pub wd: QMat,
}

#[derive(Clone)]
/// The model: a table, a positional table and the blocks.
pub struct Model {
    pub vocab: usize,
    pub table: QMat,
    pub pos: QMat,
    pub blocks: Vec<Block>,
}

/// What the forward spent, and the two numbers the dead band is measured by.
#[derive(Default)]
pub struct Trace {
    /// One entry per op spend, in order.
    pub ops: Vec<Op>,
    /// One entry per primitive spend, in order. Recorded inside the primitive's traced form,
    /// so an arithmetic step cannot happen without a record.
    pub prims: Vec<Prim>,
    /// The largest score one head reached.
    pub widest_score: i64,
    /// The smallest divisor the normalizer saw.
    pub tightest_divisor: i64,
    /// Pre-square coordinates whose magnitude is below `DEAD`. This is not the derivative
    /// counter: a small activation can still carry a gradient, and the derivative one lives
    /// where the chain rule is applied (`2a * dq >> S == 0`, counted by the training run).
    pub small: usize,
    /// Pre-square coordinates seen.
    pub seen: usize,
    /// The smallest `den - (p+1)` any position produced, which the divisor's law says is not
    /// negative.
    pub tightest_margin: i64,
}

impl Trace {
    pub fn new() -> Trace {
        Trace {
            ops: Vec::new(),
            prims: Vec::new(),
            widest_score: 0,
            tightest_divisor: i64::MAX,
            small: 0,
            seen: 0,
            tightest_margin: i64::MAX,
        }
    }

    /// The share of pre-square coordinates the square cannot move, in parts per thousand.
    ///
    /// THIS IS THE NUMBER THAT DECIDES THE SQUARE. If it stays high and does not fall as the
    /// loss falls, the square is the wrong reader and the design changes - the number says so,
    /// not an opinion about it.
    pub fn small_permille(&self) -> u64 {
        if self.seen == 0 {
            return 0;
        }
        (1000 * self.small as u64) / self.seen as u64
    }

    fn spend(&mut self, op: Op) {
        self.ops.push(op);
    }

    /// Record one primitive spend. Called from `lm_prim`'s traced forms and from nowhere else,
    /// which is what makes the record complete rather than a list someone maintains.
    pub(crate) fn spend_prim(&mut self, p: Prim) {
        self.prims.push(p);
    }
}

/// A value narrowed into the activation's own type, refusing rather than wrapping.
#[inline]
fn narrow(v: i64) -> i16 {
    assert!(v <= i16::MAX as i64 && v >= i16::MIN as i64, "an activation left the i16: {v}");
    v as i16
}

/// The Eisenstein norm of `a + b*w`, `w^2 = w - 1`: `N(a + b w) = a^2 - a b + b^2`.
///
/// This is the term the algebra replaces the square with. It is a natural (never negative),
/// it is multiplicative, and `N(a + b w) = (a - b/2)^2 + 3 b^2 / 4` shows it is the squared
/// distance in the hexagonal lattice - which is the point: the same number of bits covers a
/// disc of the same area with a shorter radius than the square lattice does.
///
/// Returns `None` when the norm leaves `i32`, which is the ceiling the entry states.
pub fn norm(a: i64, b: i64) -> Option<i32> {
    let (a, b) = (Int::of(a), Int::of(b));
    let n = add(sub(mul(a, a), mul(a, b)), mul(b, b)).get();
    i32::try_from(n).ok()
}

/// The norm shifted by `S`, the way `squared` shifts the square.
///
/// The largest `|a|, |b|` the activations hold is `XMAX`; `N` at that corner is `XMAX^2`, and
/// shifted by `S` it is `69,141` - inside `i32` with room, which is why the norm path needs a
/// wider type than the square path did.
pub fn norm_shifted(a: i64, b: i64) -> Option<i32> {
    norm(a, b).map(|n| shr(Int::of(n as i64), S).get() as i32)
}

/// The square of every coordinate, at the activation scale: a natural, never negative.
fn squared(x: &[i16], out: &mut [i16], trace: &mut Trace) {
    for i in 0..x.len() {
        let a = Int::of(x[i] as i64);
        if a.get().abs() < DEAD {
            trace.small += 1;
        }
        trace.seen += 1;
        let q = shr_t(mul_t(a, a, trace), S, trace).get();
        // AN ASSERT, NOT A DEBUG ASSERT. The bound is the library's - `a` is inside the box at
        // XMAX 9_716, so `a * a >> S` is at most QMAX_SHIFTED 23_047, which is inside the i16 -
        // and a build that leaves it must say so rather than wrap into a small negative number.
        assert!(q <= QMAX_SHIFTED, "a shifted square left the bound the entry states: {q}");
        out[i] = q as i16;
    }
}

impl Model {
    /// One projection row against the stream, at the row's own scale.
    #[inline]
    fn row(&self, m: &QMat, r: usize, x: &[i16], t: &mut Trace) -> i64 {
        let mut acc = Int::of(0);
        for (c, &xc) in x.iter().enumerate().take(m.cols) {
            acc = add_t(acc, mul_t(Int::of(m.at(r, c) as i64), Int::of(xc as i64), t), t);
        }
        shr_t(acc, m.e[r] as u32, t).get()
    }

    /// The whole projection: one row per output coordinate.
    fn linear(&self, m: &QMat, x: &[i16], t: &mut Trace) -> Vec<i16> {
        (0..m.rows).map(|r| narrow(self.row(m, r, x, t))).collect()
    }

    /// The forward over a run of tokens, returning the logits at the last one.
    pub fn forward(&self, tokens: &[u32], trace: &mut Trace) -> Vec<i64> {
        let n = tokens.len();
        assert!(n > 0 && n <= CTX, "the run is between one token and the context");

        let mut xs: Vec<Vec<i16>> = Vec::with_capacity(n);
        for (p, &t) in tokens.iter().enumerate() {
            let ti = t as usize;
            assert!(ti < self.vocab, "token {ti} is outside the vocabulary");
            let mut x = vec![0i16; D];
            for (c, xc) in x.iter_mut().enumerate() {
                let a = shr_t(shl_t(Int::of(self.table.at(ti, c) as i64), S, trace), self.table.e[ti] as u32, trace);
                let b = shr_t(shl_t(Int::of(self.pos.at(p, c) as i64), S, trace), self.pos.e[p] as u32, trace);
                *xc = narrow(add_t(a, b, trace).get());
            }
            trace.spend(Op::Embed);
            xs.push(x);
        }

        for blk in &self.blocks {
            let mut qs: Vec<Vec<i16>> = Vec::with_capacity(n);
            let mut ks: Vec<Vec<i16>> = Vec::with_capacity(n);
            let mut vs: Vec<Vec<i16>> = Vec::with_capacity(n);
            for p in 0..n {
                let aq = self.linear(&blk.wq, &xs[p], trace);
                let ak = self.linear(&blk.wk, &xs[p], trace);
                let v = self.linear(&blk.wv, &xs[p], trace);
                trace.spend(Op::Linear);
                trace.spend(Op::Linear);
                trace.spend(Op::Linear);
                let mut q = vec![0i16; D];
                let mut k = vec![0i16; D];
                squared(&aq, &mut q, trace);
                squared(&ak, &mut k, trace);
                trace.spend(Op::Square);
                qs.push(q);
                ks.push(k);
                vs.push(v);
            }

            for p in 0..n {
                let mut y = vec![0i16; D];
                for h in 0..HEADS {
                    let base = h * HD;
                    let mut num = vec![Int::of(0); HD];
                    let mut den = Int::of(0);
                    for j in 0..=p {
                        let mut s = Int::of(0);
                        for c in 0..HD {
                            s = add_t(
                                s,
                                mul_t(Int::of(qs[p][base + c] as i64), Int::of(ks[j][base + c] as i64), trace),
                                trace,
                            );
                        }
                        trace.widest_score = trace.widest_score.max(s.get());
                        trace.spend(Op::Score);
                        // `s >= 0` by construction, so `w >= 1` and the divisor below is at least
                        // `p+1`. Nothing here checks it: the two entries prove it.
                        // THE CONSTANT COORDINATE. `q` and `k` each carry a one, so the score has
                        // a `1*1` term of its own and the weight's floor is `1 + ONE` rather than
                        // one - the divisor's floor stops depending on how small a score can get,
                        // and it is a term of the sum, not a check on it.
                        s = add_t(s, Int::of(ONE), trace);
                        let w = add_t(Int::of(1), s, trace);
                        trace.spend(Op::Weight);
                        den = add_t(den, w, trace);
                        for c in 0..HD {
                            num[c] = add_t(num[c], mul_t(w, Int::of(vs[j][base + c] as i64), trace), trace);
                        }
                    }
                    trace.tightest_divisor = trace.tightest_divisor.min(den.get());
                    // the divisor's law as a measurement: `den` is `p+1` plus a natural
                    trace.tightest_margin = trace.tightest_margin.min(den.get() - (p as i64 + 1));
                    trace.spend(Op::WeightedSum);
                    for c in 0..HD {
                        y[base + c] = narrow(div_t(num[c], den, trace).get());
                    }
                    trace.spend(Op::Normalize);
                }

                let o = self.linear(&blk.wo, &y, trace);
                trace.spend(Op::Linear);
                for c in 0..D {
                    xs[p][c] = narrow(add_t(Int::of(xs[p][c] as i64), Int::of(o[c] as i64), trace).get());
                }
                trace.spend(Op::Residual);

                let hvec = self.linear(&blk.wu, &xs[p], trace);
                trace.spend(Op::Linear);
                let mut act = vec![0i16; hvec.len()];
                for c in 0..hvec.len() {
                    let t = Int::of(hvec[c] as i64);
                    act[c] = narrow(add_t(shr_t(mul_t(t, t, trace), S, trace), t, trace).get());
                }
                trace.spend(Op::Activation);
                let down = self.linear(&blk.wd, &act, trace);
                trace.spend(Op::Linear);
                for c in 0..D {
                    xs[p][c] = narrow(add_t(Int::of(xs[p][c] as i64), Int::of(down[c] as i64), trace).get());
                }
                trace.spend(Op::Residual);
            }
        }

        let last = &xs[n - 1];
        let mut logits = Vec::with_capacity(self.vocab);
        for r in 0..self.vocab {
            logits.push(self.row(&self.table, r, last, trace));
        }
        trace.spend(Op::Linear);
        logits
    }

    /// A model of the given shape with weights drawn from a seeded generator.
    ///
    /// The generator is the one `lm_int` uses, written here so a test has a model without a
    /// corpus or a checkpoint. The magnitudes are the ones a trained model of this shape has.
    pub fn seeded(seed: u64, vocab: usize, blocks: usize) -> Model {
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
        let table = QMat::quantize(&draw(vocab * D, 0.4), vocab, D);
        let pos = QMat::quantize(&draw(CTX * D, 0.4), CTX, D);
        let n_ff = 4 * D;
        let mut layers = Vec::with_capacity(blocks);
        for _ in 0..blocks {
            layers.push(Block {
                wq: QMat::quantize(&draw(D * D, 0.05), D, D),
                wk: QMat::quantize(&draw(D * D, 0.05), D, D),
                wv: QMat::quantize(&draw(D * D, 0.05), D, D),
                wo: QMat::quantize(&draw(D * D, 0.05), D, D),
                wu: QMat::quantize(&draw(n_ff * D, 0.05), n_ff, D),
                wd: QMat::quantize(&draw(D * n_ff, 0.05), D, n_ff),
            });
        }
        Model { vocab, table, pos, blocks: layers }
    }
}

/// Every entry this forward names exists in the library.
pub fn laws_are_in_the_library() -> Result<(), String> {
    for op in Op::ALL {
        if op.laws().is_empty() {
            return Err(format!("op `{}` names no law", op.name()));
        }
        for law in op.laws() {
            if burhan::library::script(law).is_none() {
                return Err(format!("op `{}` names `{law}`, and library.proofs has no entry of that name", op.name()));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod norm_tests {
    use super::*;

    /// The norm at the corner of the activation box, shifted, is the number the entry states.
    #[test]
    fn the_shifted_norm_fits_in_i32() {
        let corner = norm_shifted(XMAX, -XMAX).expect("the corner fits");
        assert_eq!(corner, 69_141, "the corner of the box, N(9716 - 9716 w) >> S");
        assert_eq!(norm_shifted(XMAX, 0).expect("the axis fits"), 23_047);
    }

    /// `N(z w) = N(z) N(w)`: the norm is multiplicative, which is what makes it a norm.
    #[test]
    fn the_norm_is_multiplicative() {
        for &(a, b) in &[(1i64, 0i64), (2, 3), (-4, 5), (7, -2)] {
            for &(c, d) in &[(1i64, 0i64), (3, -1), (-2, 6)] {
                // w^2 = -1 - w, so (a + b w)(c + d w) = (ac - bd) + (ad + bc - bd) w.
                let (ra, rb) = (a * c - b * d, a * d + b * c - b * d);
                let left = norm(ra, rb).expect("fits");
                let right = (norm(a, b).expect("fits") as i64 * norm(c, d).expect("fits") as i64) as i32;
                assert_eq!(left, right, "N({a}+{b}w)N({c}+{d}w)");
            }
        }
    }
}
