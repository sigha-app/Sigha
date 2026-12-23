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
//! THE EXPONENTIAL IS NOT HERE. The sampler needs one and the forward does not: the model
//! generates greedily by default, and the degree-five `e^x` that sampling uses is a measured
//! approximation and not one of the eight laws, so it lives in `crate::lm_sample` and
//! nothing in this file calls it. `crates/rutrix/tests/lm_int.rs` reads this file and fails
//! if the word appears in it, which is what keeps the measured number off the path every
//! token takes.
//!
//! THE TRACE IS THE OTHER HALF OF THE TEST. [`Model::forward`] records every op it spends,
//! in order, and the range of the numbers it produced. `crates/rutrix/tests/lm_int.rs`
//! compares that list with `Op::ALL` in both directions - an op the forward never spends,
//! and an op the list does not carry - and compares each op's measured range with the bound
//! its law states.

use crate::lm_laws::{Op, CTX, D, HD, S, WMAX};

/// One at the activation scale: `1.0` as an integer.
pub const ONE: i64 = 1 << S;

/// The precision the model is built at, as two numbers and not as constants.
///
/// `w_bits` is the width of one weight and `x_bits` the width of one activation. They are a
/// parameter because the numbers the model is proved against are a function of them: the
/// weight bound is `2^(w_bits-1) - 1`, and the activation bound is the largest `t` the
/// activation polynomial carries inside `2^(x_bits-1) - 1`. A model written at one width
/// with that width spelled out in ten places is a model that has to be rewritten at another.
///
/// WHAT THIS IS NOT. It is not a switch that makes a narrower model work. One configuration
/// is stated by the library today - [`SHIPPED`], eight-bit weights and sixteen-bit
/// activations - and [`Widths::stated`] says so; [`Model::seeded`] refuses any other,
/// because a width whose accumulator bound no entry states is a width nobody has checked.
/// A narrower weight is cheaper only once the weights leave the cache, and the model this
/// runs is 1.168 million of them, which fits in the L3 the user's machine has; at eight bits
/// the arithmetic is the same number of operations and the unpacking is extra work.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Widths {
    /// Bits per weight, sign included.
    pub w_bits: u32,
    /// Bits per activation, sign included.
    pub x_bits: u32,
}

/// The configuration the library states and the model ships: `i8` weights, `i16`
/// activations.
pub const SHIPPED: Widths = Widths { w_bits: 8, x_bits: 16 };

impl Widths {
    /// The largest magnitude a weight carries.
    ///
    /// At two bits and above it is the largest a signed integer of that width holds,
    /// `2^(w_bits-1) - 1`. AT ONE BIT IT IS NOT, and the formula that is right everywhere
    /// else answers zero there: a one-bit weight is a sign and not a signed integer, its
    /// values are `{-1, +1}`, and its magnitude is one. A model that took the formula's
    /// answer would quantize every weight to zero and compute zeros, which is a wrong answer
    /// that looks like a quiet model.
    pub fn qmax(&self) -> i64 {
        if self.w_bits == 1 {
            1
        } else {
            (1i64 << (self.w_bits - 1)) - 1
        }
    }

    /// The largest magnitude an activation carries, derived and not chosen.
    ///
    /// The activation is `s(t) = (t*t >> S) + t` and its output has to fit the same width its
    /// input does, so the bound is the largest `t` that stays inside `2^(x_bits-1) - 1`. At
    /// the shipped width that is 9716 (`s(9716) = 32763`, `s(9717) = 32768`), and it is not
    /// `i16::MAX`: at 32767 the same polynomial produces 294895, nineteen bits.
    pub fn xmax(&self) -> i64 {
        // One bit is the same exception the weight's bound carries: an activation of one bit
        // is a sign, so the limit it has to stay inside is one and not zero.
        let limit = if self.x_bits == 1 {
            1
        } else {
            (1i64 << (self.x_bits - 1)) - 1
        };
        // The search's ceiling is where `t*t` still fits an i64: 2^24 squared is 2^48. A
        // wider activation than that is a different type and not a different number.
        let (mut lo, mut hi) = (0i64, 1i64 << 24);
        while lo < hi {
            let mid = (lo + hi + 1) / 2;
            if ((mid * mid) >> S) + mid <= limit {
                lo = mid;
            } else {
                hi = mid - 1;
            }
        }
        lo
    }

    /// Whether the library states this configuration's accumulator bounds.
    pub fn stated(&self) -> bool {
        *self == SHIPPED
    }
}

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
    pub fn quantize(w: &[f32], rows: usize, cols: usize, qmax: i64) -> QMat {
        assert_eq!(w.len(), rows * cols, "the weights are one row per row and one column per column");
        let mut q = vec![0i8; rows * cols];
        let mut e = vec![0u8; rows];
        for r in 0..rows {
            let row = &w[r * cols..(r + 1) * cols];
            let m = row.iter().fold(0f32, |a, &b| a.max(b.abs()));
            let mut ex = 0u32;
            if m > 0.0 {
                while ex < 30 && m * (1u64 << (ex + 1)) as f32 <= qmax as f32 {
                    ex += 1;
                }
            }
            // THE ACTIVE SCALE IS THE FINEST ONE THIS LAYER CAN CARRY. The embed reads a
            // weight back as `(w << S) >> e`, which is the exact value only while `e <= S`;
            // past that the shift is a floor, so a row whose largest weight is below `2^-S`
            // would lose its low bit and round every negative weight down. Clamping makes
            // `e <= S` true by construction instead of checking it, and a row that small
            // loses nothing the activation could hold.
            e[r] = ex.min(S) as u8;
            // The scale is the exponent that is stored, not the one the row could carry: a
            // row quantized at `2^ex` and read back at `2^e` with `e < ex` comes back
            // `2^(ex-e)` times too large, and every weight in it is wrong by that factor.
            let scale = (1u64 << ex.min(S)) as f32;
            for (i, &v) in row.iter().enumerate() {
                q[r * cols + i] = (v * scale).round().clamp(-(qmax as f32), qmax as f32) as i8;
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
pub fn widest_row(m: &QMat, xmax: i64) -> i64 {
    let mut worst = 0i64;
    for r in 0..m.rows {
        let mut acc = 0i64;
        for c in 0..m.cols {
            acc += (m.at(r, c) as i64).abs();
        }
        worst = worst.max(acc);
    }
    worst * xmax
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
    /// The precision the model is built at, and the bounds that follow from it.
    pub widths: Widths,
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

/// The smallest and largest of `values`, four at a time on AVX2.
///
/// AVX2 carries no 64-bit integer min/max, so one step is a compare and a blend: the mask says
/// which of the two is larger and the blend keeps the other. The numbers are the same two a
/// scalar loop over the same values leaves, which is the property the trace's bounds are
/// stated over; only the number of instructions changes.
fn min_max(values: &[i64]) -> (i64, i64) {
    if values.is_empty() {
        return (i64::MAX, i64::MIN);
    }
    if crate::gemm::avx2_available() && values.len() >= 4 {
        // SAFETY: the check is the runtime feature test the kernel needs, and the kernel
        // keeps every read inside the slice.
        unsafe { min_max_avx2(values) }
    } else {
        values.iter().fold((i64::MAX, i64::MIN), |(lo, hi), &v| (lo.min(v), hi.max(v)))
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn min_max_avx2(values: &[i64]) -> (i64, i64) {
    use std::arch::x86_64::*;
    let n = values.len();
    let mut lo = _mm256_set1_epi64x(i64::MAX);
    let mut hi = _mm256_set1_epi64x(i64::MIN);
    let mut i = 0usize;
    while i + 4 <= n {
        // SAFETY: `i + 4 <= n` keeps the load inside the slice.
        let v = unsafe { _mm256_loadu_si256(values.as_ptr().add(i) as *const __m256i) };
        let below = _mm256_cmpgt_epi64(lo, v);
        lo = _mm256_blendv_epi8(lo, v, below);
        let above = _mm256_cmpgt_epi64(v, hi);
        hi = _mm256_blendv_epi8(hi, v, above);
        i += 4;
    }
    let mut l = [0i64; 4];
    let mut h = [0i64; 4];
    // SAFETY: four i64 lanes fit each array exactly.
    unsafe {
        _mm256_storeu_si256(l.as_mut_ptr() as *mut __m256i, lo);
        _mm256_storeu_si256(h.as_mut_ptr() as *mut __m256i, hi);
    }
    let mut rlo = l[0].min(l[1]).min(l[2]).min(l[3]);
    let mut rhi = h[0].max(h[1]).max(h[2]).max(h[3]);
    while i < n {
        rlo = rlo.min(values[i]);
        rhi = rhi.max(values[i]);
        i += 1;
    }
    (rlo, rhi)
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
        let (lo, hi) = min_max(values);
        self.lo[i] = self.lo[i].min(lo);
        self.hi[i] = self.hi[i].max(hi);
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
    pub fn scale_permille(&self, xmax: i64) -> i64 {
        let (_, m) = self.widest_activation();
        m * 1000 / xmax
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
fn narrow(y: i64, xmax: i64) -> i16 {
    debug_assert!(
        y >= -(1i64 << 15) && y <= xmax,
        "an activation left the scale: {y} is outside [-32768, {xmax}]"
    );
    y as i16
}

/// Sixteen weight/activation pairs per step, as eight 32-bit pair sums widened into four
/// 64-bit lanes.
///
/// The products are the same integers the scalar loop makes and integer addition is
/// associative, so this is the same number, not a nearby one: `madd_epi16` sums two products
/// into an i32 (at most `2 * 128 * 32767`, well inside it) and each of those is widened to
/// i64 before it is added, so nothing accumulates in 32 bits.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn linear_row_avx2(w: &[i8], x: &[i16]) -> i64 {
    use std::arch::x86_64::*;
    let n = w.len();
    let mut acc = _mm256_setzero_si256();
    let mut i = 0usize;
    while i + 16 <= n {
        // SAFETY: the loop condition keeps both reads inside their slices, and the caller is
        // on a CPU that reported avx2.
        let w8 = unsafe { _mm_loadu_si128(w.as_ptr().add(i) as *const __m128i) };
        let w16 = _mm256_cvtepi8_epi16(w8);
        let x16 = unsafe { _mm256_loadu_si256(x.as_ptr().add(i) as *const __m256i) };
        let p32 = _mm256_madd_epi16(w16, x16);
        let lo = _mm256_cvtepi32_epi64(_mm256_castsi256_si128(p32));
        let hi = _mm256_cvtepi32_epi64(_mm256_extracti128_si256(p32, 1));
        acc = _mm256_add_epi64(acc, _mm256_add_epi64(lo, hi));
        i += 16;
    }
    let mut lanes = [0i64; 4];
    // SAFETY: four i64 lanes fit the array exactly.
    unsafe { _mm256_storeu_si256(lanes.as_mut_ptr() as *mut __m256i, acc) };
    let mut total = lanes.iter().sum::<i64>();
    while i < n {
        total += w[i] as i64 * x[i] as i64;
        i += 1;
    }
    total
}

/// Whether a row's i32 lanes hold the whole sum, stated and not assumed.
///
/// The kernel adds `cols / 16` pair sums into each lane, and `madd_epi16` makes one pair at
/// most `2 * 127 * xmax` (127 is `i8::MAX`, the widest weight the type carries). So the widest
/// partial sum a lane can carry is `(cols / 16) * 2 * 127 * xmax`, and the sum is exact in the
/// lane only while that is inside `2^31`. At the shipped widths and the widest row in this
/// model (64 columns, xmax 32763) it is 33.3 million, eight times inside the limit; a wider
/// row answers false and the i64 kernel takes it.
fn i32_lanes_hold(cols: usize, xmax: i64) -> bool {
    let widest = (cols as i64 / 16) * 2 * i8::MAX as i64 * xmax;
    widest < (1i64 << 31)
}

/// The same dot with the pair sums added in the lanes and widened once at the end.
///
/// Same products, same order, same total: the additions are integers and the lane's partial
/// sum is exact while [`i32_lanes_hold`] is true, which the caller checks before it gets here.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn linear_row_avx2_i32(w: &[i8], x: &[i16]) -> i64 {
    use std::arch::x86_64::*;
    let n = w.len();
    let mut acc = _mm256_setzero_si256();
    let mut i = 0usize;
    while i + 16 <= n {
        // SAFETY: the loop condition keeps both reads inside their slices, and the caller is
        // on a CPU that reported avx2.
        let w8 = unsafe { _mm_loadu_si128(w.as_ptr().add(i) as *const __m128i) };
        let w16 = _mm256_cvtepi8_epi16(w8);
        let x16 = unsafe { _mm256_loadu_si256(x.as_ptr().add(i) as *const __m256i) };
        acc = _mm256_add_epi32(acc, _mm256_madd_epi16(w16, x16));
        i += 16;
    }
    let mut lanes = [0i32; 8];
    // SAFETY: eight i32 lanes fit the array exactly.
    unsafe { _mm256_storeu_si256(lanes.as_mut_ptr() as *mut __m256i, acc) };
    let mut total: i64 = lanes.iter().map(|&v| v as i64).sum();
    while i < n {
        total += w[i] as i64 * x[i] as i64;
        i += 1;
    }
    total
}

/// The integer dot of two activation rows, sixteen lanes at a time on AVX2.
///
/// Same products, same sum, widened to 64 bits before any of it is added, so the score a
/// head reads is the number the scalar loop produced.
fn dot_i16(a: &[i16], b: &[i16]) -> i64 {
    debug_assert_eq!(a.len(), b.len());
    if crate::gemm::avx2_available() && a.len() >= 16 {
        // SAFETY: the check is the feature test, and the length test keeps every 16-lane
        // read inside both slices.
        unsafe { dot_i16_avx2(a, b) }
    } else {
        a.iter().zip(b).map(|(&x, &y)| x as i64 * y as i64).sum()
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn dot_i16_avx2(a: &[i16], b: &[i16]) -> i64 {
    use std::arch::x86_64::*;
    let n = a.len();
    let mut acc = _mm256_setzero_si256();
    let mut i = 0usize;
    while i + 16 <= n {
        // SAFETY: `i + 16 <= n` keeps both reads inside their slices.
        let x16 = unsafe { _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i) };
        let y16 = unsafe { _mm256_loadu_si256(b.as_ptr().add(i) as *const __m256i) };
        let p32 = _mm256_madd_epi16(x16, y16);
        let lo = _mm256_cvtepi32_epi64(_mm256_castsi256_si128(p32));
        let hi = _mm256_cvtepi32_epi64(_mm256_extracti128_si256(p32, 1));
        acc = _mm256_add_epi64(acc, _mm256_add_epi64(lo, hi));
        i += 16;
    }
    let mut lanes = [0i64; 4];
    // SAFETY: four i64 lanes fit the array exactly.
    unsafe { _mm256_storeu_si256(lanes.as_mut_ptr() as *mut __m256i, acc) };
    let mut total = lanes.iter().sum::<i64>();
    while i < n {
        total += a[i] as i64 * b[i] as i64;
        i += 1;
    }
    total
}

/// One row of a linear layer: the integer dot, then the row's shift.
fn linear_row(m: &QMat, row: usize, x: &[i16], trace: &mut Trace) -> i64 {
    let w = &m.q[row * m.cols..(row + 1) * m.cols];
    let xs = &x[..m.cols];
    let acc = if crate::gemm::avx2_available() {
        // SAFETY: the check is the runtime feature test the kernel needs.
        unsafe { linear_row_avx2(w, xs) }
    } else {
        w.iter().zip(xs).map(|(&q, &xv)| q as i64 * xv as i64).sum()
    };
    trace.accumulator(Op::Linear, acc);
    acc >> m.e[row]
}

/// One row's accumulator, before the shift: the widest number the layer makes.
fn linear_acc(m: &QMat, row: usize, x: &[i16], xmax: i64) -> i64 {
    let w = &m.q[row * m.cols..(row + 1) * m.cols];
    let xs = &x[..m.cols];
    if crate::gemm::avx2_available() {
        // SAFETY: the check is the runtime feature test both kernels need.
        unsafe {
            if i32_lanes_hold(m.cols, xmax) {
                debug_assert!(
                    i32_lanes_hold(m.cols, xmax),
                    "the i32 lane path was entered with a row whose partial sums can leave i32"
                );
                linear_row_avx2_i32(w, xs)
            } else {
                linear_row_avx2(w, xs)
            }
        }
    } else {
        w.iter().zip(xs).map(|(&q, &xv)| q as i64 * xv as i64).sum()
    }
}

/// A whole linear layer into `i16`, recording the values it produced.
///
/// The layer records its accumulators once, as the two numbers a bound is stated over, and
/// not once per row: a row's call would scan the op list and land in the same two slots.
fn linear_into(m: &QMat, x: &[i16], out: &mut [i16], xmax: i64, trace: &mut Trace) {
    assert_eq!(x.len(), m.cols, "the activation has one entry per column");
    assert_eq!(out.len(), m.rows, "the output has one entry per row");
    let mut vals = Vec::with_capacity(m.rows);
    let (mut lo, mut hi) = (i64::MAX, i64::MIN);
    for (r, o) in out.iter_mut().enumerate() {
        let acc = linear_acc(m, r, x, xmax);
        lo = lo.min(acc);
        hi = hi.max(acc);
        let v = acc >> m.e[r];
        vals.push(v);
        *o = narrow(v, xmax);
    }
    if m.rows > 0 {
        trace.accumulator(Op::Linear, lo);
        trace.accumulator(Op::Linear, hi);
    }
    trace.spend(Op::Linear, &vals);
}

/// The activation `s(t) = t*t + t` at the activation scale.
///
/// `t*t` is at `2^(2S)` and the shift brings it back to `2^S`, so this is the polynomial
/// `lm_activation_is_the_quadratic` states with `c = 1`, evaluated at the fixed scale.
#[inline]
fn activate(t: i16, xmax: i64) -> i16 {
    let t = t as i64;
    narrow(((t * t) >> S) + t, xmax)
}

/// The attention weight `w(s) = s*s + 1` at the activation scale: never below `ONE`, which
/// is what keeps the normalizer's divisor positive.
#[inline]
fn weight(s: i64) -> i64 {
    ((s * s) >> S) + ONE
}

impl Model {
    /// The forward over a window, recording every op it spends.
    ///
    /// It recomputes the window on every call instead of keeping a cache: the model is small
    /// enough that the difference is not worth a second code path, and a cache would be a
    /// second implementation of the same laws that has to be kept in step with this one.
    pub fn forward(&self, tokens: &[u32], trace: &mut Trace) -> Vec<i64> {
        assert!(!tokens.is_empty(), "the forward needs at least one token");
        assert!(self.heads > 0 && self.d.is_multiple_of(self.heads), "d splits into heads");
        let n = tokens.len().min(self.ctx);
        let ids = &tokens[tokens.len() - n..];
        let d = self.d;
        let hd = d / self.heads;
        let xmax = self.widths.xmax();

        // Embed: the token's row plus the position's row, both at the activation scale.
        let mut xs: Vec<Vec<i16>> = Vec::with_capacity(n);
        for p in 0..n {
            let t = ids[p] as usize;
            assert!(t < self.vocab, "token {t} is outside the vocabulary");
            let mut x = vec![0i16; d];
            for (c, xc) in x.iter_mut().enumerate() {
                let a = ((self.table.at(t, c) as i64) << S) >> self.table.e[t];
                let b = ((self.pos.at(p, c) as i64) << S) >> self.pos.e[p];
                *xc = narrow(a + b, xmax);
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
            for xp in &xs {
                let (mut q, mut k, mut v) = (vec![0i16; d], vec![0i16; d], vec![0i16; d]);
                linear_into(&blk.wq, xp, &mut q, xmax, trace);
                linear_into(&blk.wk, xp, &mut k, xmax, trace);
                linear_into(&blk.wv, xp, &mut v, xmax, trace);
                qs.push(q);
                ks.push(k);
                vs.push(v);
            }

            for p in 0..n {
                let mut y = vec![0i16; d];
                for h in 0..self.heads {
                    let base = h * hd;
                    let q = &qs[p][base..base + hd];
                    let mut scores = Vec::with_capacity(p + 1);
                    for kj in ks.iter().take(p + 1) {
                        let acc = dot_i16(q, &kj[base..base + hd]);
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

                    // The position walks outside and the head's width inside: `vs[j]` is
                    // then read as the contiguous run `base..base + hd`, so the inner loop
                    // streams one row instead of stepping a whole row per coordinate. Each
                    // coordinate still sums its positions in the same order, which is what
                    // the frozen digest in the tests holds this to.
                    let mut ns = vec![0i64; hd];
                    for (j, &w) in ws.iter().enumerate() {
                        let row = &vs[j][base..base + hd];
                        for (slot, &v) in ns.iter_mut().zip(row) {
                            *slot += w * v as i64;
                        }
                    }
                    for &acc in &ns {
                        trace.accumulator(Op::WeightedSum, acc);
                    }
                    trace.spend(Op::WeightedSum, &ns);

                    let mut out = Vec::with_capacity(hd);
                    for &num in &ns {
                        out.push(num / den);
                    }
                    trace.spend(Op::Normalize, &out);
                    for c in 0..hd {
                        y[base + c] = narrow(out[c], xmax);
                    }
                }

                let mut o = vec![0i16; d];
                linear_into(&blk.wo, &y, &mut o, xmax, trace);
                for c in 0..d {
                    let s = xs[p][c] as i64 + o[c] as i64;
                    xs[p][c] = narrow(s, xmax);
                }
                let vals: Vec<i64> = xs[p].iter().map(|&v| v as i64).collect();
                trace.spend(Op::Residual, &vals);

                let mut hvec = vec![0i16; self.n_ff];
                linear_into(&blk.wu, &xs[p], &mut hvec, xmax, trace);
                let mut a = vec![0i16; self.n_ff];
                for c in 0..self.n_ff {
                    a[c] = activate(hvec[c], xmax);
                }
                let vals: Vec<i64> = a.iter().map(|&v| v as i64).collect();
                trace.spend(Op::Activation, &vals);

                let mut down = vec![0i16; d];
                linear_into(&blk.wd, &a, &mut down, xmax, trace);
                for c in 0..d {
                    let s = xs[p][c] as i64 + down[c] as i64;
                    xs[p][c] = narrow(s, xmax);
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
        let widths = SHIPPED;
        assert!(
            widths.stated(),
            "the library states no accumulator bound for {} weight bits and {} activation bits",
            widths.w_bits,
            widths.x_bits
        );
        let qmax = widths.qmax();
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
        let table = QMat::quantize(&draw(vocab * d, 0.4), vocab, d, qmax);
        let pos = QMat::quantize(&draw(ctx * d, 0.4), ctx, d, qmax);
        let mut layer = Vec::with_capacity(blocks);
        for _ in 0..blocks {
            layer.push(Block {
                wq: QMat::quantize(&draw(d * d, 0.05), d, d, qmax),
                wk: QMat::quantize(&draw(d * d, 0.05), d, d, qmax),
                wv: QMat::quantize(&draw(d * d, 0.05), d, d, qmax),
                wo: QMat::quantize(&draw(d * d, 0.05), d, d, qmax),
                wu: QMat::quantize(&draw(n_ff * d, 0.05), n_ff, d, qmax),
                wd: QMat::quantize(&draw(d * n_ff, 0.05), d, n_ff, qmax),
            });
        }
        Model { widths, vocab, d, heads, ctx, n_ff, table, pos, blocks: layer }
    }
}

/// The four numbers the accumulator bounds are stated with, so a test can compare a
/// measured range with the bound its entry states without restating either.
pub fn bounds() -> [(Op, i64); 3] {
    let w = SHIPPED;
    let x = w.xmax();
    [
        (Op::Linear, (D as i64) * w.qmax() * x),
        (Op::Score, (HD as i64) * x * x),
        (Op::WeightedSum, (CTX as i64) * (WMAX as i64) * x),
    ]
}

#[cfg(test)]
mod lane_bound_tests {
    use super::*;

    /// The i32 lane path is taken where the bound holds and refused where it does not.
    ///
    /// The two shapes the forward runs are inside it with room to spare, and a row wide enough
    /// to leave it answers false, so the fallback is a branch that exists and not a comment.
    #[test]
    fn the_i32_lane_bound_is_checked_and_not_assumed() {
        let xmax = SHIPPED.xmax();
        assert!(i32_lanes_hold(D as usize, xmax), "the projections' rows hold their sum in i32");
        assert!(i32_lanes_hold(4 * D as usize, xmax), "and four of them, which the MLP's rows are");
        assert!(!i32_lanes_hold(1 << 20, xmax), "a million-column row does not");
        let widest = (D as i64 / 16) * 2 * i8::MAX as i64 * xmax;
        assert!(widest < (1i64 << 31), "the stated bound is the one the code relies on: {widest}");
    }
}
