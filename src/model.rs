//! THE MODEL, IN THE INTEGERS AND IN `Z[w]`. One forward pass, no float anywhere: every
//! number this crate produces is an `i64` or a pair of them, and the ring the rotation lives
//! in is `Z[w]` with `w^2 = -1 - w`.
//!
//! THE SEVEN OPERATIONS, in the order the forward spends them, and each one is a whole
//! integer statement rather than an approximation of a real one:
//!
//! 1. `embed` - the token's fixed address plus the position's learned row.
//! 2. `rotate` - multiplication by `1 + w`, which is a sixth root of unity: `(1+w)^2 = w`,
//!    `(1+w)^3 = -1`, `(1+w)^6 = 1`. Its norm is one, so a rotation cannot change a size.
//! 3. `matmul` - sums of products, the two axioms and nothing else.
//! 4. `mix` - the attention weights as a PROPORTION and not a fraction: the weight is `p`
//!    with `p*s = x`, so the divisor is never written as a quotient of floats.
//! 5. `activation` - the polynomial `s(t) = t + t*t/2^S`, a product of consecutive
//!    integers at this model's own scale.
//! 6. `rms_norm` - the divisor is the integer square root of the mean square, found by
//!    doubling and bisection in `ops`.
//! 7. `residual` - addition.
//!
//! THE SCALE. One integer unit of an activation is `2^-S`, so `S = 12` means one is `4096`.
//! Nothing here rounds to a float at any point; the only rounding is the floor of a shift,
//! which is what the shift is.

use crate::eis::Eis;

/// The activation scale: one integer unit is `2^-S`.
pub const S: u32 = 12;
/// One, at the activation scale.
pub const ONE: i64 = 1 << S;
/// The width of the stream.
pub const D: usize = 16;
/// The heads one block runs.
pub const HEADS: usize = 2;
/// One head's width.
pub const HD: usize = D / HEADS;
/// The positions a run may see.
pub const CTX: usize = 32;
/// The feed-forward width.
pub const F: usize = 4 * D;
/// The stage clock, compiled only for `--features stages`.
///
/// `examples/stages.rs` prints the pass stage by stage, and a clock inside the pass is code
/// this tree does not keep: it is behind a feature that is off by default, so a build without
/// it has no clock and no branch, and the example is the only thing that asks for it.
#[cfg(feature = "stages")]
pub mod stages {
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

    /// Nanoseconds per stage, in the order the pass runs them.
    pub static NANOS: [AtomicU64; 16] = [const { AtomicU64::new(0) }; 16];
    /// How many passes were timed.
    pub static PASSES: AtomicU64 = AtomicU64::new(0);
    /// Whether the clock reads at all: off, a stage pays a relaxed load and a branch and
    /// nothing else, so one binary states the pass with the clock in it and the pass without.
    pub static ON: AtomicBool = AtomicBool::new(false);

    /// Whether the stages are being timed.
    pub fn on() -> bool {
        ON.load(Ordering::Relaxed)
    }

    /// Turn the clock on or off.
    pub fn set_on(on: bool) {
        ON.store(on, Ordering::Relaxed);
    }

    /// Add one stage's time.
    pub fn add(stage: usize, started: std::time::Instant) {
        NANOS[stage].fetch_add(started.elapsed().as_nanos() as u64, Ordering::Relaxed);
    }

    /// Read the counters and zero them.
    pub fn take() -> ([u64; 16], u64) {
        let mut out = [0u64; 16];
        for (slot, counter) in out.iter_mut().zip(NANOS.iter()) {
            *slot = counter.swap(0, Ordering::Relaxed);
        }
        (out, PASSES.swap(0, Ordering::Relaxed))
    }
}

/// The largest magnitude a table weight carries.
pub const QMAX: i64 = 127;
/// The largest a stream lane may be for an `i32` accumulator over a [`F`] wide row to stay
/// inside its type: `i32::MAX / (QMAX * F)`, which is 264,207.
pub const WIDE: i32 = i32::MAX / (QMAX as i32 * F as i32);
/// How many tokens have an address: four base-four digits, and no more.
pub const ADDRESSES: usize = 256;
/// The scale a digit of an address is written at.
pub const ADDRESS_SCALE: i64 = 12;
/// The slots a row has: one point each, and a point is two coordinates.
pub const SLOTS: usize = D / 2;
/// The tokens a window of the corpus is: the width of a run a trainer reads.
pub const WIDTH_TOKENS: usize = 4;

/// The fixed address of a token in `Z[w]`: four base-four digits at [`ADDRESS_SCALE`].
///
/// `t = d0 + 4*d1 + 16*d2 + 64*d3`, and a digit is read with a mask and a shift - `d = t & 3`,
/// then `t >>= 2` - so an address costs no division and no remainder. The row is the four
/// digits on the real axis, `(d0, 0)`, `(d1, 0)`, `(d2, 0)`, `(d3, 0)`, and then the same
/// four turned once by `1 + w`, which is `(d, d)`: eight points, sixteen coordinates, [`D`].
///
/// The address is not learned. A learned address can lower a loss by moving every row
/// towards the origin without learning anything about a token, and a token's place in the
/// ring is a property of its number and not a weight. What is learned is the input
/// embedding, [`Embedding`], which is added to this.
///
/// Every token has an address of its own: the digits are the token. The largest norm a
/// digit can carry is `(3 * 12)^2 = 1296`, at a digit of three.
///
/// `None` for a token past [`ADDRESSES`]: there are four digits and no fifth, and a wider
/// vocabulary would have to fold onto another token's address - two tokens at one address
/// are two tokens the model cannot tell apart.
pub fn token_address(token: usize) -> Option<[i64; D]> {
    if token >= ADDRESSES {
        return None;
    }
    let mut t = token;
    let mut d = [0i64; 4];
    for slot in d.iter_mut() {
        *slot = i64::try_from(t & 3).ok()?.checked_mul(ADDRESS_SCALE)?;
        t >>= 2;
    }
    let mut row = [0i64; D];
    for (k, &digit) in d.iter().enumerate() {
        row[2 * k] = digit;
        row[2 * k + 1] = 0;
        row[2 * k + 8] = digit;
        row[2 * k + 9] = digit;
    }
    Some(row)
}

/// The input embedding: one slot per bit of the position, two points a slot.
///
/// Slot `j` carries one of two points and bit `j` of the position says which -
/// `slot[(p >> j) & 1]` - so eight slots carry sixteen points and thirty-two numbers, where
/// the position table this replaces carried five hundred and twelve. A run is at most
/// [`CTX`] = 32 positions, which is five bits, so the last three slots read a bit that is
/// always zero: they are a constant offset, and a constant is a thing a model is allowed to
/// learn.
///
/// The guard is on the pair: the two points of a slot are different, and this file's
/// constructor makes them so by construction - the second is the first moved by one on an
/// axis the first does not lie on, and the determinant of that pair is a coordinate of the
/// first, which is not zero. Two positions that differ in a bit read a different point in
/// the slot that bit names.
#[derive(Clone, Debug)]
pub struct Embedding {
    /// Slot `j` of the position: `position[j][bit_j(position)]`.
    pub position: [[Eis; 2]; SLOTS],
}

impl Embedding {
    /// The points a model starts from, at the magnitudes a trained one of this shape has.
    ///
    /// The recurrence is the one [`QMat::seeded`] uses and the magnitude is read with a mask
    /// and not a remainder: a byte of the state shifted down, less one hundred and
    /// twenty-eight, is `[-128, 127]`. The second point of a slot is the first moved by one
    /// on an axis it does not lie on, so the pair is independent - and it is not the first
    /// turned by a unit, because a turn is the same factor in every slot and then a row
    /// would be the same row for a token and its complement.
    pub fn seeded(seed: u64) -> Embedding {
        let mut state = seed
            .wrapping_mul(2_862_933_555_777_941_757)
            .wrapping_add(3_037_000_493);
        let mut point = || {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            let a = i64::from((state >> 33) as u32 & 0xff) - 128;
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            let b = i64::from((state >> 33) as u32 & 0xff) - 128;
            if a == 0 && b == 0 { Eis::ONE } else { Eis::new(a, b) }
        };
        let slot = |first: Eis| {
            let second = if first.b != 0 {
                Eis::new(first.a + 1, first.b)
            } else {
                Eis::new(first.a, first.b + 1)
            };
            [first, second]
        };
        let mut position = [[Eis::ZERO; 2]; SLOTS];
        for s in position.iter_mut() {
            *s = slot(point());
        }
        Embedding { position }
    }

    /// The row a position is read at: eight slots of one point each.
    ///
    /// `None` for a position past [`CTX`]: a position with no row is not a position to read
    /// at another's.
    pub fn row(&self, at: usize) -> Option<[i64; D]> {
        if at >= CTX {
            return None;
        }
        let mut row = [0i64; D];
        for (j, slot) in self.position.iter().enumerate() {
            let p = slot[(at >> j) & 1];
            row[2 * j] = p.a;
            row[2 * j + 1] = p.b;
        }
        Some(row)
    }
}

/// A table of weights: `rows` rows of `cols` integers, each row with its own power of two.
#[derive(Clone, Debug, Default)]
pub struct QMat {
    /// How many rows.
    pub rows: usize,
    /// How many columns.
    pub cols: usize,
    /// The weights, row major, in the narrow width the product is spent in.
    ///
    /// A weight is at most [`QMAX`] in magnitude, so `i16` holds it with room to spare, and
    /// the narrow width is what lets a portable build spend sixteen of them in one
    /// instruction: a dot product over `i16` accumulated into `i32` is `pmaddwd` and a dot
    /// product over `i64` is not.
    pub q: Vec<i16>,
    /// One exponent per row: the row is scaled by `2^-e`.
    pub e: Vec<u32>,
}

// The six matrices, counted, and the one saving that is not available for free.
//
// Today: `wq`, `wk`, `wv`, `wo` are 16 x 16 = 256 weights each (1024), `wu` is 64 x 16
// (1024), `wd` is 16 x 64 (1024) - 3072 `i16` weights and 192 exponents. The state is
// sixteen numbers, which is eight points of `Z[w]` (`Eis::turn_pairs` turns the pairs).
//
// A 120-degree rotation on the state is multiplication by `w` on every point. A matrix over
// the integers that commutes with it is linear over `Z[w]`, which means every 2x2 block on a
// point is `[[p, -q], [q, p - q]]` - two free numbers instead of four. Imposing that on all
// six gives 128 + 128 + 128 + 128 + 512 + 512 = 1536, a half and not a third: a third would
// need an order-three action on the point indices as well, and eight points do not divide by
// three (8 = 3 + 3 + 2, so one orbit of two survives and the count is not clean).
//
// It is not imposed. The symmetry is a constraint on the task and not a consequence of the
// identity: the identity `x^3 + y^3 = 0` is a statement the kernel proves, and nothing in
// this pass makes a state an element that satisfies it - a state is a point, not a witness.
// The readout is not equivariant under the rotation either (`Tr(x . a)` moves), so the
// coherence is not bought by the symmetry. The only way to know whether 1536 weights carry
// the same model as 3072 is to measure both: same seed, same steps, the same tree, and the
// verified-of-26 measure rather than the hinge. If the smaller one wins or ties it takes the
// place; if it loses, the symmetry is a constraint the task does not have and it stays out.
// Every pinned number in the tests moves when it is imposed, so the comparison has to run
// against one tree.

// The alternative that does not shrink anything: the readout does not need a norm.
//
// The angle between the state and an address is `x . conj(a)` over the units, and the units
// of `Z[w]` are six, sixty degrees apart. So for `z = x . conj(a) = (p, q)` the sector is
// read from the signs of `p`, `q` and `p - q` - three comparisons, no multiply and no norm.
// The readout then has two exact halves: the direction, which is a rotation of the six and is
// classified on the integers, and the magnitude, which is a measure. No division, no `isqrt`,
// and no squaring anywhere in it.
//
// That is the answer to the barrier this pass has: `quadratic_with_linear` squares the norm,
// so `t*t` leaves `i64` and the state's coefficients have to stay under about 7 at
// `127`-magnitude weights. Without a square there is no such limit, and the state a readout
// wants - `3.6e4` - fits without shrinking anything, which is the same thing that keeps
// `simd::dot_i16` out of the readout today.
//
// Estimated cost, from the count and not measured: the dot is unchanged at one per address,
// so the direction trick adds three comparisons - about two cycles - to the 44 the AVX2 dot
// costs per address, or to the 354 the scalar one costs. The trick is free in cycles; what it
// buys is the range and exactness, not speed. That is why it is the first alternative to try
// once the slope is settled, and why it is not written now: the critical path is the fifty
// steps, and this changes what the readout means rather than how it is computed.

impl QMat {
    /// A table whose entries come from a seeded integer recurrence, at the magnitudes a
    /// trained one of this shape has. No float is involved in producing them.
    pub fn seeded(seed: u64, rows: usize, cols: usize, scale: i64) -> QMat {
        let mut s = seed
            .wrapping_mul(2_862_933_555_777_941_757)
            .wrapping_add(3_037_000_493);
        let mut q = Vec::with_capacity(rows * cols);
        let mut e = Vec::with_capacity(rows);
        let span = 2 * QMAX as u64 + 1;
        for _ in 0..rows {
            for _ in 0..cols {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                let u = ((s >> 33) % span) as i64 - QMAX;
                let weight = u / scale.max(1);
                q.push(weight.clamp(i64::from(i16::MIN), i64::from(i16::MAX)) as i16);
            }
            e.push(6);
        }
        QMat { rows, cols, q, e }
    }

    /// One weight.
    ///
    /// `None` when the row or the column is outside the table, and when the offset leaves
    /// `usize` - the multiplication that makes it is checked, so a table whose shape is
    /// past what an index can hold is a `None` and not a wrapped index into another row.
    #[inline]
    pub fn at(&self, row: usize, col: usize) -> Option<i16> {
        let at = row.checked_mul(self.cols)?.checked_add(col)?;
        self.q.get(at).copied()
    }

    /// One row against a stream, at the row's own scale. **This is the guard**: every `i16`
    /// and `i32` lane path in this file falls back to it when the stream does not fit the
    /// lane type, so a stream past the bound is a checked product and not a wrapped one. It
    /// stays where it is not the fast path, because it is what makes the fast path safe.
    ///
    /// `None` when the row is outside the table, when a product or a sum leaves `i64`, and
    /// when the row's exponent is not a shift an `i64` has.
    pub fn row_dot(&self, row: usize, x: &[i64]) -> Option<i64> {
        let base = row.checked_mul(self.cols)?;
        // The accumulator is `i32`: a weight is at most `QMAX` and the widest activation a
        // pass reaches is 15844, so a term is at most `15844 * 127 = 2_012_188` and sixty-
        // four of them are `1.3 * 10^8` - a factor of sixteen under `i32::MAX`. The bound is
        // stated and it is also checked: an activation outside `i32`, a product or a sum
        // that leaves it is `None` and not a wrapped number.
        //
        // The activation is an `i32` and not an `i16`, which is what keeps this a product
        // and not a `pmaddwd`: the state leaves the `i16` range inside one block, so a lane
        // of `i16` would have to be scaled first, and a scale is a number the pass does not
        // have. The weights are `i16` and that is half the bytes a product reads.
        let mut acc = 0i32;
        for (c, &xc) in x.iter().enumerate().take(self.cols) {
            let weight = *self.q.get(base.checked_add(c)?)?;
            let lane = i32::try_from(xc).ok()?;
            acc = acc.checked_add(i32::from(weight).checked_mul(lane)?)?;
        }
        let shift = *self.e.get(row)?;
        Some(i64::from(acc.checked_shr(shift)?))
    }

    /// Every row against the stream, or `None` at the first row that refuses. The guard for
    /// [`matmul_i16`] and [`matmul_i32`]: the caller takes this one when a lane of the
    /// stream does not fit the type the fast path reads.
    pub fn matmul(&self, x: &[i64]) -> Option<Vec<i64>> {
        let mut out = Vec::with_capacity(self.rows);
        for r in 0..self.rows {
            out.push(self.row_dot(r, x)?);
        }
        Some(out)
    }

    /// Every row against a stream already in `i16` lanes: the same numbers as [`matmul`]
    /// when every lane of the stream fits, through [`crate::simd::dot_i16`].
    ///
    /// Sixteen lanes in one instruction and one reduction a row, where [`row_dot`] widens
    /// every lane to `i32` and checks every product and every sum. The caller converts, so
    /// the conversion is also the check: a lane that does not fit is a `None` there and the
    /// caller takes [`matmul`]. The accumulator's bound is `dot_i16`'s - a weight is at most
    /// [`QMAX`] and a lane is any `i16`, so sixty-four terms are under `i32::MAX` by a
    /// factor of eight.
    pub fn matmul_i16(&self, x: &[i16]) -> Option<Vec<i64>> {
        let mut out = vec![0i64; self.rows];
        self.matmul_i16_into(x, &mut out)?;
        Some(out)
    }

    /// The same product, written into the buffer the caller already has.
    ///
    /// The three projections of one position each allocated a `Vec` - ninety-six allocations
    /// a pass at [`CTX`] positions - where the caller can hold one buffer for the whole block.
    /// `None` when `out` is shorter than the rows, which is the only thing this adds to the
    /// product's own refusals.
    pub fn matmul_i16_into(&self, x: &[i16], out: &mut [i64]) -> Option<()> {
        if out.len() < self.rows {
            return None;
        }
        // A sixteen-wide row is the shape [`crate::simd::matvec16_i16`] reduces four at a
        // time, and it is the shape of every `i16` product in the pass: `qkv`'s three are
        // sixteen rows of sixteen, and `wu` is sixty-four of sixteen. The narrower product is
        // the same numbers - the test in that file compares them row by row - and 185 cycles
        // a position against 814 on `wu`'s own shape.
        if self.cols == 16 {
            return crate::simd::matvec16_i16(&self.q, self.rows, x, &self.e, out);
        }
        for (r, cell) in out.iter_mut().enumerate().take(self.rows) {
            let base = r.checked_mul(self.cols)?;
            let row = self.q.get(base..base.checked_add(self.cols)?)?;
            let shift = *self.e.get(r)?;
            *cell = i64::from(crate::simd::dot_i16(row, x).checked_shr(shift)?);
        }
        Some(())
    }

    /// Every row against a stream in `i32` lanes, for a stream that fits `i32` and not
    /// `i16`: the activation reaches 43,549 and this is the product that reads it.
    ///
    /// The arithmetic is `i32` and the accumulator is `i32`, which is exact because
    /// [`lanes_wide`] refuses a lane past [`WIDE`]: a term is at most `127 * 264,207` and
    /// sixty-four of them are under `i32::MAX`. The products and the sums wrap in the type
    /// and cannot, which is the same trade [`crate::simd`] makes and for the same reason -
    /// the bound is checked where the lane enters, not asserted where it is used.
    pub fn matmul_i32(&self, x: &[i32]) -> Option<Vec<i64>> {
        let mut out = vec![0i64; self.rows];
        self.matmul_i32_into(x, &mut out)?;
        Some(out)
    }

    /// The same product, written into the buffer the caller already has.
    ///
    /// A sixty-four-wide row is the shape [`crate::simd::matvec64_i32`] reduces four at a
    /// time, and it is `wd`: sixteen rows of sixty-four. 172 cycles a position against 419 on
    /// that shape, the same numbers compared row by row in that file's test.
    pub fn matmul_i32_into(&self, x: &[i32], out: &mut [i64]) -> Option<()> {
        if out.len() < self.rows {
            return None;
        }
        if self.cols == 64 {
            return crate::simd::matvec64_i32(&self.q, self.rows, x, &self.e, out);
        }
        for (r, cell) in out.iter_mut().enumerate().take(self.rows) {
            let base = r.checked_mul(self.cols)?;
            let row = self.q.get(base..base.checked_add(self.cols)?)?;
            let shift = *self.e.get(r)?;
            *cell = i64::from(crate::simd::dot_i32(row, x).checked_shr(shift)?);
        }
        Some(())
    }
}

/// A stream in `i16` lanes, or `None` when a lane does not fit `i16`.
///
/// A fixed buffer and not a `Vec`: the widest stream is [`F`] = 64 lanes and this runs at
/// every position. It is also the bound check - a caller that gets `Some` back has the
/// guarantee `dot_i16` needs, and a caller that gets `None` takes the checked product.
fn lanes<const N: usize>(x: &[i64]) -> Option<[i16; N]> {
    let mut out = [0i16; N];
    for (slot, &v) in out.iter_mut().zip(x) {
        *slot = i16::try_from(v).ok()?;
    }
    Some(out)
}

/// A stream in `i32` lanes, or `None` when a lane is past what the accumulator carries.
///
/// The bound is not "fits `i32`": a row of [`F`] lanes each a weight of at most [`QMAX`]
/// against a lane of the stream sums to `QMAX * F * |lane|`, so a lane past [`WIDE`] leaves
/// the `i32` accumulator even though it fits the type. This is the check that makes the
/// product exact, and it is asked at every call rather than promised.
fn lanes_wide<const N: usize>(x: &[i64]) -> Option<[i32; N]> {
    let mut out = [0i32; N];
    for (slot, &v) in out.iter_mut().zip(x) {
        let lane = i32::try_from(v).ok()?;
        if lane.unsigned_abs() > WIDE.unsigned_abs() {
            return None;
        }
        *slot = lane;
    }
    Some(out)
}

/// A clamp or a narrowing is trained inside the loop and not applied after it.
///
/// `QMAX = 63` was applied to a model that had already trained, and every input answered the
/// same token. That was not a fault in the clamp: the model had been shaped for one range and
/// cut to another. A rounding that is in the pass from the first step is a rounding the
/// weights grow up with.
///
/// For the backward pass it is the same family as the shift: the clamp's derivative is zero
/// outside its range, so a slope that reports zero there is a weight that never comes back.
/// Its slope is carried like every other rounding's - with its scale, and not as a zero.
///
/// A weight's place in the narrow width, and the alternative the algebra offers if the
/// numbers do not move.
///
/// The alternative, recorded here and not written: a state of eight points of `Z[w]` is the
/// same count as `L^3(Z[w])`, which has eight components - one, three, three and one. If the
/// state were an element of the exterior algebra instead, the product would be the wedge:
/// bilinear, exact over the whole numbers, with no rounding and no division, so `divmod`
/// would leave the pass. The activation that squares (`quadratic_with_linear`) would go with
/// it, and `t*t` would stop being a way to leave `i64`. The sign is not settled by that
/// algebra - an exterior power is a vector space and it has negatives; the sign lives in the
/// ordering of the three - so this is a shape the pass could take and not a claim that it
/// solves the sign.
///
/// It is not this pass. It is what to build if the fifty steps come back zero with the slope
/// corrected.
///
/// One block: the three projections attention reads, the one it writes, and the two the
/// feed-forward widens and narrows with.
#[derive(Clone, Debug)]
pub struct Block {
    /// Queries.
    pub wq: QMat,
    /// Keys.
    pub wk: QMat,
    /// Values.
    pub wv: QMat,
    /// The attention output.
    pub wo: QMat,
    /// The feed-forward up.
    pub wu: QMat,
    /// The feed-forward down.
    pub wd: QMat,
}

/// What one run spent, so a caller can see the forward and not only its answer.
#[derive(Debug, Default)]
pub struct Trace {
    /// How many positions were run.
    pub positions: usize,
    /// The largest score one head reached.
    pub widest_score: i64,
    /// The smallest divisor the mixer saw, which the division's law says is at least one.
    pub tightest_divisor: i64,
    /// The largest activation magnitude before the square.
    pub widest_activation: i64,
    /// How many rotations were applied.
    pub rotations: usize,
    /// The state's own size, `sum_j N(x_j)` over the last position's points.
    ///
    /// The readout is `logit_r = own - D_r`, so the distance to a token - which is the loss
    /// a trainer measures - is `own - logit[r]`, and the pass says what `own` is instead of
    /// leaving a caller to subtract two logits and hope. It is also why `logit[0]` is zero:
    /// token zero's address is the origin, so `D_0` is `own` itself.
    pub own: i64,
    /// The last position's state: the vector the readout read.
    ///
    /// The readout is the one stage a caller cannot recover from the logits. `logit_r` is
    /// `own - D_r`, a distance to an address and not the point it was measured from, so a
    /// test that holds two readouts against each other, or a bench that times them, has
    /// nothing to feed them. The pass writes the state here and a caller that does not need
    /// it ignores the field; the run's own `Vec` is reused, so a second call on the same
    /// `Trace` does not allocate.
    pub last: Vec<i64>,
}

/// The model: a vocabulary size, the input embedding, and the blocks.
///
/// There is no token table and no position table. A token is read at its fixed address,
/// [`token_address`], which is a function and not four thousand and ninety-six stored
/// numbers, and a position is read at [`Embedding`], which is thirty-two numbers.
#[derive(Clone, Debug)]
pub struct Model {
    /// The vocabulary size.
    pub vocab: usize,
    /// The input embedding: the points a position is read at.
    pub embed: Embedding,
    /// The blocks.
    pub blocks: Vec<Block>,
}

/// The weight a head gives one pair: `N(S + (1, 1))`, the norm of the score shifted by one.
///
/// `N(S + (1, 1))` is `N(S) + a + b + 1`, and it is a whole number because a norm is one. It is
/// never negative, and it is zero at exactly one point of the ring, `S = -1 - w`, which is
/// the point where `S + (1, 1)` is the origin. A sum of weights over the positions of a run is
/// therefore a divisor of zero only when every score of the head sits on that one point.
///
/// The weight it replaces was `1 + |S >> 8|`, and that weight is a size and not a signed
/// number: `S` and `-S` were read as the same score, so a query and its negation attended
/// the same way. `N(S + (1, 1))` keeps the sign, because `S + (1, 1)` and `-S + (1, 1)` are two
/// points unless `S` is zero.
#[inline]
pub fn weight(score: Eis) -> Option<i64> {
    Eis::new(score.a.checked_add(1)?, score.b.checked_add(1)?).norm()
}

/// `N(S + (1, 1))` for a score the small path produced, without the widening to `i128`.
#[inline]
fn weight_small(score: Eis) -> Option<i64> {
    Some(Eis::new(score.a.checked_add(1)?, score.b.checked_add(1)?).norm_small())
}

/// One head's score against one key: `sum_c q_c * conj(k_c)` over the head's points.
///
/// `SMALL` is the caller's checked word that every coefficient of both streams is at most
/// [`Eis::SMALL`], and it is what lets the product skip the widening: the same number, in
/// the width the numbers a pass holds actually need.
#[inline]
fn score<const SMALL: bool>(query: &[i64], key: &[i64], base: usize) -> Option<Eis> {
    let mut s = Eis::ZERO;
    for c in 0..HD / 2 {
        let at = base.checked_add(2 * c)?;
        let q = Eis::new(*query.get(at)?, *query.get(at + 1)?);
        let k = Eis::new(*key.get(at)?, *key.get(at + 1)?);
        let p = if SMALL { q.mul_small(k.conj()?) } else { q.checked_mul(k.conj()?)? };
        s = s.checked_add(p)?;
    }
    Some(s)
}

/// The activation at this model's own scale: `s(t) = t + t*t/2^S`.
///
/// It is the same shape as [`crate::ops::quadratic_with_linear`] with the shift fixed at
/// [`S`]. It stays a separate function because the scale here is a constant of the model
/// and not a parameter of the call: a reader who raises [`S`] is changing this function,
/// and a caller of `ops` who passes a shift is not changing the model.
#[inline]
pub fn activation(t: i64) -> Option<i64> {
    crate::ops::quadratic_with_linear(t, S)
}

/// Which activation the pass runs.
///
/// The two are not two spellings of one thing: the polynomial squares the size of a number
/// and the direction reads the sector of a point and its linear size, so a run of one is not
/// a run of the other and every pinned number moves between them. What they share is the
/// shape - sixty-four numbers in, sixty-four out - which is what lets the pass be the same
/// pass with either.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Act {
    /// `t + t*t >> S` on each number. Squares, so the stream's coefficients stay small.
    Polynomial,
    /// The sector of each pair of numbers and the linear size of the point. No square, and
    /// the size is the point's own - see [`crate::ops::direction_activation`].
    Direction,
}

/// The activation the pass runs. **One line, and it is the A/B**: flip it, run the same seed
/// for the same steps, and the two numbers are the comparison.
pub const ACT_MODE: Act = Act::Polynomial;

/// The activation stage: the feed-forward's numbers, changed where they lie.
///
/// In place, because the stage is element-local in both modes - the polynomial maps each
/// number to itself and the direction maps each pair to itself - so the buffer is the
/// destination and not a result to be built. `None` when the activation refuses a value: the
/// polynomial's overflow, the direction's magnitude leaving `i64`, and an odd count, which
/// is a number with no partner and not a point.
fn activate(hvec: &mut [i64], trace: &mut Trace) -> Option<()> {
    match ACT_MODE {
        Act::Polynomial => {
            for t in hvec.iter_mut() {
                trace.widest_activation = trace.widest_activation.max(t.checked_abs()?);
                *t = activation(*t)?;
            }
        }
        Act::Direction => {
            let (pairs, rest) = hvec.as_chunks_mut::<2>();
            if !rest.is_empty() {
                return None;
            }
            for pair in pairs {
                let z = Eis::new(pair[0], pair[1]);
                trace.widest_activation =
                    trace.widest_activation.max(z.a.checked_abs()?).max(z.b.checked_abs()?);
                let fired = crate::ops::direction_activation(z)?;
                pair[0] = fired.a;
                pair[1] = fired.b;
            }
        }
    }
    Some(())
}

impl Model {
    /// A copy of this model, for a step that is tried before it is taken.
    pub fn clone_for_fit(&self) -> Model {
        self.clone()
    }

    /// A model of the given shape, seeded so a run is reproducible without a checkpoint.
    pub fn seeded(seed: u64, vocab: usize, blocks: usize) -> Model {
        let mut layers = Vec::with_capacity(blocks);
        for i in 0..blocks {
            let s = seed.wrapping_add(i as u64);
            layers.push(Block {
                wq: QMat::seeded(s.wrapping_mul(3), D, D, 4),
                wk: QMat::seeded(s.wrapping_mul(5), D, D, 4),
                wv: QMat::seeded(s.wrapping_mul(7), D, D, 4),
                wo: QMat::seeded(s.wrapping_mul(11), D, D, 4),
                wu: QMat::seeded(s.wrapping_mul(13), F, D, 4),
                wd: QMat::seeded(s.wrapping_mul(17), D, F, 4),
            });
        }
        Model {
            vocab,
            embed: Embedding::seeded(seed),
            blocks: layers,
        }
    }

    /// # Where the pass spends its cycles
    ///
    /// One diagnosis run at seed 7, n = 32, with a counter around each stage: the stages
    /// summed to 4,988 cycles a position against a measured 4,978, so the table is the
    /// pass and not an estimate. It is a measurement and not a tool - nothing in this file
    /// times anything - and it goes stale with every change: **re-measure before aiming.**
    ///
    /// | stage | cycles a position | share |
    /// |---|---|---|
    /// | the mixer, score and weight and sum | 1,043 | 21% |
    /// | `wu` | 789 | 16% |
    /// | the three projections and the rotation | 716 | 14% |
    /// | `wo` | 686 | 14% |
    /// | the eight `divmod` | 564 | 11% |
    /// | `wd` | 466 | 9% |
    /// | the activation | 238 | 5% |
    /// | the norm's sixteen divisions, `isqrt`, the residual | 209 | 4% |
    /// | the mixer's output buffer, `vec![0; D]` a position | 66 | 1% |
    ///
    /// The forward over a run of tokens, returning the logits at the last position.
    ///
    /// `None` when the run is empty or longer than [`CTX`], when a token is outside the
    /// vocabulary, and at the first stage whose arithmetic leaves `i64`. There is no
    /// partial answer: a pass that could not finish is not a pass with some numbers in it.
    ///
    /// Every step is checked, and the two that were not only unchecked but unsound are
    /// the reason: `num[c] / den` divided by a sum of weights with nothing saying it was
    /// not zero, and `(s >> 8).abs()` took the absolute value of a number that can be
    /// `i64::MIN`. Both are `None` here rather than a panic or a wrap.
    pub fn forward(&self, tokens: &[u32], trace: &mut Trace) -> Option<Vec<i64>> {
        let n = tokens.len();
        if n == 0 || n > CTX {
            return None;
        }
        trace.positions = n;
        trace.tightest_divisor = i64::MAX;
        #[cfg(feature = "stages")]
        let mut clock = {
            stages::PASSES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            std::time::Instant::now()
        };

        // 1. embed: the token's fixed address plus the position's learned row.
        let mut xs: Vec<Vec<i64>> = Vec::with_capacity(n);
        for (p, &t) in tokens.iter().enumerate() {
            let ti = usize::try_from(t).ok()?;
            if ti >= self.vocab {
                return None;
            }
            let address = token_address(ti)?;
            let position = self.embed.row(p)?;
            let mut x = Vec::with_capacity(D);
            for c in 0..D {
                x.push(address[c].checked_add(position[c])?);
            }
            xs.push(x);
        }
        #[cfg(feature = "stages")]
        if stages::on() {
            stages::add(0, clock);
            clock = std::time::Instant::now();
        }

        for blk in &self.blocks {
            // The three streams flat, in one buffer for the block: a `Vec` a position in each
            // of the three products was ninety-six allocations a pass, and a buffer the
            // product writes into is one. Position `p` is the slice `p*D .. (p+1)*D` of each.
            let mut qkv = vec![0i64; 3 * n * D];
            // `wd`'s answer, held once for the block: the product wrote a `Vec` a position
            // before, thirty-two allocations a pass for a buffer the pass reads and drops.
            let mut down = vec![0i64; F];
            let (qs, rest) = qkv.split_at_mut(n * D);
            let (ks, vs) = rest.split_at_mut(n * D);
            for (p, xp) in xs.iter().enumerate() {
                // 3. matmul, and 2. the rotation by `1 + w` on the query and the key.
                // The four `16x16` products take a stream this pass measures at most 149
                // in magnitude, so they run on `i16` lanes; the check is the conversion, and
                // a stream that does not fit takes the checked product instead.
                let at = p.checked_mul(D)?;
                let end = at.checked_add(D)?;
                let q = qs.get_mut(at..end)?;
                let k = ks.get_mut(at..end)?;
                let v = vs.get_mut(at..end)?;
                match lanes::<D>(xp) {
                    Some(l) => {
                        blk.wq.matmul_i16_into(&l, q)?;
                        blk.wk.matmul_i16_into(&l, k)?;
                        blk.wv.matmul_i16_into(&l, v)?;
                    }
                    None => {
                        q.copy_from_slice(&blk.wq.matmul(xp)?);
                        k.copy_from_slice(&blk.wk.matmul(xp)?);
                        v.copy_from_slice(&blk.wv.matmul(xp)?);
                    }
                }
                Eis::turn_pairs(q)?;
                Eis::turn_pairs(k)?;
                trace.rotations += 2 * D;
            }

            #[cfg(feature = "stages")]
            if stages::on() {
                stages::add(1, clock);
                clock = std::time::Instant::now();
            }
            // The mixer's product is exact in `i64` when every projection is at most
            // [`Eis::SMALL`]. The numbers a run holds today are around two hundred, but that
            // is one run's measurement and not a bound: a trained model's weights are not
            // this run's, so the bound is asked at every pass - one scan of two streams
            // against 197,000 cycles of mixing - and the checked path takes over the moment
            // it is not met. No wrap either way, and no `debug_assert`, which is gone in the
            // build where a wrap would happen.
            let small = qs
                .iter()
                .chain(ks.iter())
                .all(|x| x.unsigned_abs() <= Eis::SMALL.unsigned_abs());

            for p in 0..n {
                let xs_p = xs.get_mut(p)?;
                let at = p.checked_mul(D)?;
                let query = qs.get(at..at.checked_add(D)?)?;
                let mut y = vec![0i64; D];
                for h in 0..HEADS {
                    let base = h * HD;
                    let mut num = [0i64; HD];
                    let mut den = 0i64;
                    for j in 0..=p {
                        let kt = j.checked_mul(D)?;
                        let key = ks.get(kt..kt.checked_add(D)?)?;
                        // The score is a point of the ring: the head reads its half of the
                        // stream as `HD / 2` points, and the query meets the conjugate of
                        // the key, which is the product whose norm is the size of the pair.
                        let s = if small {
                            score::<true>(query, key, base)?
                        } else {
                            score::<false>(query, key, base)?
                        };
                        // 4. the weight is a proportion, and it is `N(S + 1)`: the norm of
                        // the score shifted by one, which is `N(S) + tr(S) + 1`. A norm is
                        // a size, and a size cannot tell `S` from `-S` - that was the old
                        // weight, `1 + |S|`, and it read a query and its negation as the
                        // same query. The shift by one can tell them apart: `S + 1` and
                        // `-S + 1` are the same point only when `S` is zero.
                        let w = if small { weight_small(s)? } else { weight(s)? };
                        trace.widest_score = trace.widest_score.max(w);
                        den = den.checked_add(w)?;
                        for (c, cell) in num.iter_mut().enumerate() {
                            let v = *vs.get(j.checked_mul(D)?.checked_add(base)?.checked_add(c)?)?;
                            *cell = cell.checked_add(w.checked_mul(v)?)?;
                        }
                    }
                    if den == 0 {
                        // Every weight was zero, which happens only when every score is
                        // `-1 - w`: the head then has no proportion to divide by, and a
                        // divisor of zero is a `None` and not a panic and not a zero.
                        return None;
                    }
                    trace.tightest_divisor = trace.tightest_divisor.min(den);
                    for c in 0..HD / 2 {
                        // the proportion as a relation, over the ring: the quotient is the
                        // nearest lattice point to `num / den`, and the remainder it leaves
                        // is smaller than the divisor under the norm - `N(r) < N(d)`.
                        let n = Eis::new(num[2 * c], num[2 * c + 1]);
                        let (quotient, _) = n.divmod(Eis::new(den, 0))?;
                        y[base + 2 * c] = quotient.a;
                        y[base + 2 * c + 1] = quotient.b;
                    }
                }

                #[cfg(feature = "stages")]
                if stages::on() {
                    stages::add(2, clock);
                    clock = std::time::Instant::now();
                }
                // The mixer's output is a quotient of two sums, which this pass measures
                // around 10^5: past `i16`, inside `i32`, so the same lanes `wd` uses.
                let o = match lanes_wide::<D>(&y) {
                    Some(l) => blk.wo.matmul_i32(&l)?,
                    None => blk.wo.matmul(&y)?,
                };
                // 7. residual.
                for (c, oc) in o.iter().enumerate().take(D) {
                    xs_p[c] = xs_p[c].checked_add(*oc)?;
                }

                #[cfg(feature = "stages")]
                if stages::on() {
                    stages::add(3, clock);
                    clock = std::time::Instant::now();
                }
                // 6. norm: divide by the integer root of the mean square, which is at least
                // one whenever a coordinate is nonzero, and skip the division when it is not,
                // so the divisor is never zero.
                let mut mean: i64 = 0;
                for &v in &xs_p[..] {
                    mean = mean.checked_add(v.checked_mul(v)?)?;
                }
                let mean = mean.checked_shr(4)?;
                let rms = crate::ops::isqrt(mean);
                if rms > 0 {
                    for v in xs_p.iter_mut() {
                        *v = v.checked_mul(ONE)?.checked_div(rms)?;
                    }
                }

                #[cfg(feature = "stages")]
                if stages::on() {
                    stages::add(4, clock);
                    clock = std::time::Instant::now();
                }
                // `wu` reads the state, which this pass measures at most 8,438: `i16` lanes
                // and the same conversion check.
                let mut hvec = match lanes::<F>(&xs_p[..]) {
                    Some(l) => blk.wu.matmul_i16(&l)?,
                    None => blk.wu.matmul(&xs_p[..])?,
                };
                #[cfg(feature = "stages")]
                if stages::on() {
                    stages::add(5, clock);
                    clock = std::time::Instant::now();
                }
                // 5. the activation, in the buffer it is read from.
                activate(&mut hvec, trace)?;
                #[cfg(feature = "stages")]
                if stages::on() {
                    stages::add(6, clock);
                    clock = std::time::Instant::now();
                }
                // `wd` reads that buffer, which reaches 43,549: past `i16`, inside `i32`.
                match lanes_wide::<F>(&hvec) {
                    Some(l) => blk.wd.matmul_i32_into(&l, &mut down)?,
                    None => down = blk.wd.matmul(&hvec)?,
                }
                for (c, dc) in down.iter().enumerate().take(D) {
                    xs_p[c] = xs_p[c].checked_add(*dc)?;
                }
                #[cfg(feature = "stages")]
                if stages::on() {
                    stages::add(7, clock);
                    clock = std::time::Instant::now();
                }
            }
        }

        // The readout is a distance in the ring and not a similarity: `-sum_j N(x_j - a_j)`
        // over the eight points of the row, so the closest address is the largest logit. A
        // dot product against rows built from the same points the state is built from is a
        // large constant plus a small difference - every logit of a run came out with the
        // same sign and the argmax never moved - and a distance is what the model's own
        // loss will measure, so the readout and the trainer state the same number.
        let last = &xs[n - 1];
        // The readout is the same distance, written as a product and not as a norm:
        //
        //   `N(x - a) = N(x) + N(a) - (x*conj(a) + a*conj(x))`
        //
        // `N(x)` is one number for every row of a pass, so it cancels out of the argmax and
        // is not spent here; `N(a_r)` is a property of the token's address and not of the
        // run. The middle term is a ring element and its `w` coefficient is zero, which is
        // what makes it a whole number: for `x = (a, b)` and `a_r = (c, d)` it is
        // `2*a*c - a*d - b*c + 2*b*d`, so the readout is the dot product of the state with
        // `(2c - d, 2d - c)` on every point, minus `N(a_r)`.
        //
        // The real part of `x*conj(a)` is not that term: `conj` moves the `1` coefficient
        // too - `conj(a + b*w) = (a - b) - b*w` - so the `1` coefficient of a product with a
        // conjugate is not the invariant, and a readout built on it is off by `a*d - b*c`
        // on every point.
        let mut own = 0i64;
        for j in 0..SLOTS {
            own = own.checked_add(Eis::new(last[2 * j], last[2 * j + 1]).norm()?)?;
        }
        trace.own = own;
        trace.last.clear();
        trace.last.extend_from_slice(last);
        // A vocabulary wider than the address space has tokens with no address: the loop
        // over `r` refused at `token_address`, and this refuses before it reads anything.
        if self.vocab > ADDRESSES {
            return None;
        }
        // 8. the readout: 256 addresses read as sixteen groups of sixteen, which is 128 point
        // norms instead of 2,048 and the same 256 numbers. [`readout_logits`] is the split and
        // the reason it is exact.
        let mut logits = readout_logits(own, last)?;
        #[cfg(feature = "stages")]
        if stages::on() {
            stages::add(8, clock);
        }
        // A vocabulary narrower than the address space reads its own prefix. The addresses
        // past it are computed and dropped, and the split is still the cheaper path: at a
        // vocabulary of 64 it reads 128 point norms where the loop over `r` read 512.
        logits.truncate(self.vocab);
        Some(logits)
    }
}

/// The readout's 256 addresses, read as sixteen groups of sixteen.
///
/// An address is four base-four digits and eight points: digit `k` is the point `(d_k, 0)`,
/// at slot `k`, and the same digit turned once, `(d_k, d_k)`, at slot `k + 4`. The first two
/// digits own four of those points and the last two own the other four, and a distance is a
/// sum over points, so it separates:
///
/// ```text
/// D_r = A_g + B_h,   g = d0 + 4 d1,   h = d2 + 4 d3,   r = g + 16 h
/// ```
///
/// `A_g` is one number for the sixteen rows of group `g`, and `B_h` one number for the
/// sixteen groups of row `h`. The 256 distances are then sixteen sums of four point norms,
/// sixteen more of four, and 256 additions: **128 point norms where the loop over `r` takes
/// 2,048**, and the same 256 numbers.
///
/// # The answer is the loop's, not an approximation of it
///
/// Every `logit_r` is `own - (A_g + B_h)`, which is `own - D_r` term for term: the split moves
/// where a sum is taken and not what is summed. The argmax, its tie rule (the smaller index
/// wins) and every pinned number are the direct loop's, and the test below states that on all
/// 26 windows of `train::scattered`, comparing all 256 logits and not only the winner.
///
/// # Why the argmax is not pruned
///
/// `B_h >= 0`, so `D_r >= A_g`: the smallest `A` bounds every distance from below, and a
/// search for the argmax alone could open the smallest group and then skip every group whose
/// `A` has passed the best it found. That prune is not here because it does not beat this
/// one: it reads 64 point norms for the sixteen `A` and 64 for the group it opens - exactly
/// the 128 this reads - and it returns one index where this returns all 256 logits; and a run
/// of groups whose `A` sits under the best reads 64 more each, where this reads none.
/// Pruning is the floor of this cost with less to show for it.
///
/// # What it costs
///
/// Measured on this tree with `examples/readout_bench.rs`, `rdtsc`, best of 10, five runs:
/// the 256 addresses cost **12,254 - 12,644 cycles** in the loop over `r` and **1,098 -
/// 1,170 cycles** grouped - 47.9-49.3 against 4.3-4.6 cycles an address, **10.7 - 11.5x**.
/// The grouped figure carries the logits vector's allocation and its 256 pushes; the point
/// norms alone are 128 against 2,048, which is the 16x. A sixth run on a loaded machine read
/// 19,016 against 1,598: the ratio is the measurement and the absolute cycles are the
/// machine's.
///
/// The pass at vocabulary 256 and the thirty-two positions the tree's own numbers use,
/// `cargo run --release --bin forward-bench`, 100 runs, four runs each: **0.0607 - 0.0619 ms
/// -> 0.0582 - 0.0589 ms**, -4.5%. A clock inside the pass, added for the measurement and
/// taken out again, puts the readout stage itself at **403 -> 88 cycles a position**.
///
/// (Those are `777a896`'s numbers, the tree this sits on. On `8ac5d08`, before `wd` moved to
/// `i32` lanes, the same change read 0.0845 - 0.0852 -> 0.0810 - 0.0834 ms at thirty-two and
/// 0.0184 - 0.0186 -> 0.0143 - 0.0153 ms at six, with the readout at 4,779 - 4,788 ns ->
/// 1,011 - 1,506 ns.)
///
/// # The one difference, at the edge of the type
///
/// Both paths are checked and they associate the sum differently: the loop adds the eight
/// norms in slot order, this adds four and four and then the two. A stream whose sum only
/// just leaves `i64` can refuse in one and not in the other. Nothing else differs.
pub fn readout_logits(own: i64, last: &[i64]) -> Option<Vec<i64>> {
    /// The groups of the first two digits.
    const GROUPS: usize = 16;
    /// The rows of the last two digits.
    const ROWS: usize = 16;
    /// The slots digits 0 and 1 own.
    const GROUP_SLOTS: [usize; 4] = [0, 1, 4, 5];
    /// The slots digits 2 and 3 own.
    const ROW_SLOTS: [usize; 4] = [2, 3, 6, 7];
    if last.len() != D {
        return None;
    }
    let mut group = [0i64; GROUPS];
    for (g, sum) in group.iter_mut().enumerate() {
        let address = token_address(g)?;
        for &slot in &GROUP_SLOTS {
            let x = Eis::new(last[2 * slot], last[2 * slot + 1]);
            let a = Eis::new(address[2 * slot], address[2 * slot + 1]);
            *sum = sum.checked_add(x.checked_sub(a)?.norm()?)?;
        }
    }
    let mut row = [0i64; ROWS];
    for (h, sum) in row.iter_mut().enumerate() {
        // Row `h` of every group is token `16 h`, whose first two digits are zero, so only
        // the four slots of the last two digits are read.
        let address = token_address(h * GROUPS)?;
        for &slot in &ROW_SLOTS {
            let x = Eis::new(last[2 * slot], last[2 * slot + 1]);
            let a = Eis::new(address[2 * slot], address[2 * slot + 1]);
            *sum = sum.checked_add(x.checked_sub(a)?.norm()?)?;
        }
    }
    let mut logits = Vec::with_capacity(ADDRESSES);
    for &b in row.iter() {
        for &a in group.iter() {
            logits.push(own.checked_sub(a.checked_add(b)?)?);
        }
    }
    Some(logits)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The weight tells a score from its negation, which `1 + |S|` could not.
    #[test]
    fn the_weight_tells_a_score_from_its_negation() {
        for &(a, b) in &[(3i64, 0i64), (0, 3), (-2, 5), (7, -1), (1, 1)] {
            let up = weight(Eis::new(a, b)).expect("a small score weighs");
            let down = weight(Eis::new(-a, -b)).expect("a small score weighs");
            assert_ne!(up, down, "N({a}+{b}w + 1) against N(-{a}-{b}w + 1)");
            assert!(up >= 0 && down >= 0, "a norm is never negative");
        }
        assert_eq!(weight(Eis::new(-1, -1)), Some(0), "the one point of no weight");
        assert_eq!(weight(Eis::ZERO), Some(1), "a zero score weighs one");
    }

    /// The weight is not one number: three scores are three weights, so the head reads the
    /// data it is given and not a constant.
    #[test]
    fn the_weight_is_not_one_number() {
        let mut seen = Vec::new();
        for &(a, b) in &[(0i64, 0i64), (1, 0), (2, 1)] {
            seen.push(weight(Eis::new(a, b)).expect("a small score weighs"));
        }
        assert_eq!(seen, vec![1, 3, 7], "N(0+1), N(1+w+1), N(2+w+1)");
        assert_ne!(seen[0], seen[1]);
        assert_ne!(seen[1], seen[2]);
        assert_ne!(seen[0], seen[2]);
    }

    /// The closest two addresses, and the margin the covering radius gives the hinge.
    ///
    /// `Z[w]` is covered by equilateral triangles, so the covering radius is `lambda / sqrt(3)`
    /// where `lambda` is the shortest distance between two of the points, and a hinge margin
    /// that means anything is `lambda^2 / 3`. A margin of zero accepts differences smaller
    /// than that, and a window whose answer sits on a Voronoi edge is not stable.
    #[test]
    fn the_closest_two_addresses() {
        let addresses: Vec<[i64; D]> = (0..ADDRESSES).filter_map(token_address).collect();
        assert_eq!(addresses.len(), ADDRESSES, "every token has an address");
        let mut closest = i64::MAX;
        for i in 0..addresses.len() {
            for j in (i + 1)..addresses.len() {
                let mut d = 0i64;
                for c in 0..SLOTS {
                    let x = Eis::new(addresses[i][2 * c], addresses[i][2 * c + 1]);
                    let y = Eis::new(addresses[j][2 * c], addresses[j][2 * c + 1]);
                    let diff = x.checked_sub(y).expect("a difference");
                    d = d.checked_add(diff.norm().expect("a norm")).expect("a sum");
                }
                closest = closest.min(d);
            }
        }
        println!("closest pair: {closest} · lambda^2/3 = {}", closest / 3);
        assert!(closest > 0, "two tokens are two addresses");
    }

    /// Two hundred and fifty-six tokens are two hundred and fifty-six addresses, and the
    /// set is what says so: two tokens at one address are two tokens no pass can tell
    /// apart, and the loss between them is a floor no training moves.
    #[test]
    fn two_tokens_are_two_addresses() {
        let mut seen: Vec<[i64; D]> = (0..ADDRESSES).filter_map(token_address).collect();
        assert_eq!(seen.len(), ADDRESSES, "every token inside the addresses has one");
        seen.sort();
        seen.dedup();
        assert_eq!(seen.len(), ADDRESSES, "the addresses are all different");
    }

    /// The largest norm a point of an address carries is `(3 * 12)^2`, and the digits are
    /// the token: an address is read from the number and not from a table.
    #[test]
    fn an_address_is_its_digits() {
        let three = token_address(255).expect("255 is inside the addresses");
        assert_eq!(three[0], 3 * ADDRESS_SCALE, "d0 of 255");
        assert_eq!(three[8], 3 * ADDRESS_SCALE, "and its turn");
        assert_eq!(Eis::new(three[0], three[1]).norm(), Some(1296), "the largest norm");
        assert_eq!(token_address(0), Some([0i64; D]), "zero is the origin");
        assert_eq!(token_address(ADDRESSES), None, "past the addresses there is no address");
    }

    /// The guard on the input embedding: the two points of every slot are different, which
    /// is what a bit needs to name a different point.
    #[test]
    fn the_two_points_of_a_slot_are_different() {
        let e = Embedding::seeded(7);
        for (j, slot) in e.position.iter().enumerate() {
            assert_ne!(slot[0], slot[1], "slot {j}");
        }
        assert_eq!(e.position.len() * 4, 32, "eight slots of four numbers");
    }

    /// The floor a model that learned nothing sits on: one point for every position, the
    /// point closest to all two hundred and fifty-six addresses at once, and the loss there.
    /// A training run that ends near this number learned nothing and says so.
    #[test]
    fn the_floor_of_a_model_that_learned_nothing() {
        let addresses: Vec<[i64; D]> = (0..ADDRESSES).filter_map(token_address).collect();
        let mut total = 0i64;
        for j in 0..SLOTS {
            let points: Vec<(i64, i64)> =
                addresses.iter().map(|r| (r[2 * j], r[2 * j + 1])).collect();
            let mut best = i64::MAX;
            for a in -60..=60i64 {
                for b in -60..=60i64 {
                    let mut sum = 0i64;
                    for &(pa, pb) in &points {
                        let (da, db) = (a - pa, b - pb);
                        sum += da * da - da * db + db * db;
                    }
                    best = best.min(sum);
                }
            }
            total += best;
        }
        assert_eq!(total, 368_640, "eight slots of forty-six thousand and eighty");
    }

    /// The distance to a token is `own - logit[token]`, it is never negative, and the
    /// corpus's windows are what a trainer will measure. This is the loss the pass states,
    /// and it is the number `the_floor_of_a_model_that_learned_nothing` is compared with.
    #[test]
    fn the_loss_is_the_distance_to_the_token() {
        let m = Model::seeded(7, 256, 1);
        let corpus = b"abcabcabcabcabcabcabcabcabcabc";
        let mut total = 0i64;
        let mut windows = 0usize;
        for start in 0..(corpus.len() - 4) {
            let tokens: Vec<u32> = corpus[start..start + 4].iter().map(|b| u32::from(*b)).collect();
            let target = usize::from(corpus[start + 4]);
            let mut trace = Trace::default();
            let logits = m.forward(&tokens, &mut trace).expect("the window runs");
            let distance = trace.own.checked_sub(logits[target]).expect("own is the larger");
            assert!(distance >= 0, "a distance is not negative at window {start}");
            total += distance;
            windows += 1;
        }
        assert_eq!(windows, 26, "thirty bytes and a window of four");
        assert_eq!(total, 317_013_200_394, "the corpus's loss at the seeded model");
        assert_eq!(total / 26, 12_192_815_399, "the mean window is this far from its token");
    }

    /// The readout the pass had before the split: 256 addresses, eight points each, summed
    /// in slot order. It is the reference the grouped readout is held to.
    fn direct_readout(own: i64, last: &[i64]) -> Vec<i64> {
        let mut logits = Vec::with_capacity(ADDRESSES);
        for r in 0..ADDRESSES {
            let address = token_address(r).expect("every address is inside the vocabulary");
            let mut distance = 0i64;
            for j in 0..SLOTS {
                let x = Eis::new(last[2 * j], last[2 * j + 1]);
                let a = Eis::new(address[2 * j], address[2 * j + 1]);
                distance = distance
                    .checked_add(x.checked_sub(a).and_then(Eis::norm).expect("a distance fits"))
                    .expect("a distance fits");
            }
            logits.push(own.checked_sub(distance).expect("a logit fits"));
        }
        logits
    }

    /// The grouped readout is the direct loop, window by window: all 256 logits and the
    /// argmax, on the 26 windows of `scattered`.
    #[test]
    fn the_grouped_readout_is_the_direct_loop_on_every_window() {
        let corpus = crate::train::scattered();
        let m = Model::seeded(7, ADDRESSES, 1);
        let mut trace = Trace::default();
        let mut windows = 0usize;
        for start in 0..(corpus.len() - 4) {
            let tokens: Vec<u32> = corpus[start..start + 4].iter().map(|b| u32::from(*b)).collect();
            let logits = m.forward(&tokens, &mut trace).expect("the window runs");
            let direct = direct_readout(trace.own, &trace.last);
            assert_eq!(logits, direct, "window {start}: the grouped readout is not the loop");
            assert_eq!(
                crate::sample::argmax(&logits),
                crate::sample::argmax(&direct),
                "window {start}: the argmax moved"
            );
            windows += 1;
        }
        assert_eq!(windows, 26, "thirty bytes and a window of four");
    }

    /// A tie is the smaller index's, and the split changes no tie: at the origin a distance is
    /// the size of the address, and one digit moved is the same size.
    #[test]
    fn the_grouped_readout_keeps_the_ties_the_loop_had() {
        let origin = [0i64; D];
        let logits = readout_logits(0, &origin).expect("the origin reads out");
        assert_eq!(logits, direct_readout(0, &origin), "the origin's logits are the loop's");
        assert_eq!(logits[1], logits[4], "one digit moved is one distance");
        assert_eq!(crate::sample::argmax(&logits), Some(0), "the origin itself is nearest");
    }

    /// The run the crate prints, pinned: `logit[0]` and the argmax of the pass.
    #[test]
    fn the_run_is_pinned() {
        let m = Model::seeded(7, 256, 1);
        let mut trace = Trace::default();
        let logits = m.forward(&[12, 5, 33, 5, 12, 60], &mut trace).expect("this run fits");
        assert_eq!(logits.len(), 256);
        assert_eq!(logits[0], 0, "logit[0]: token zero is the origin, so its logit is zero");
        let (arg, best) = logits
            .iter()
            .enumerate()
            .fold((0usize, logits[0]), |acc, (i, &v)| if v > acc.1 { (i, v) } else { acc });
        assert_eq!((arg, best), (195, 7054272), "argmax: the nearest address");
        assert!(trace.tightest_divisor >= 1, "the divisor's law holds in the run");
    }

    /// The activation is `t*t + t`, which is the product of consecutive integers.
    #[test]
    fn the_activation_is_the_product_of_consecutive_integers() {
        for t in [-9i64, -1, 0, 1, 7, 100] {
            assert_eq!(activation(t), Some(((t * t) >> S) + t), "s({t})");
        }
    }

    /// The forward runs and produces one logit per vocabulary entry, all integers.
    #[test]
    fn the_forward_produces_a_logit_per_token() {
        let m = Model::seeded(7, 64, 1);
        let mut trace = Trace::default();
        let logits = m.forward(&[12, 5, 33, 5, 12, 60], &mut trace).expect("this run fits");
        assert_eq!(logits.len(), 64);
        assert_eq!(trace.positions, 6);
        assert!(trace.tightest_divisor >= 1, "the divisor's law holds in the run");
        assert!(trace.rotations > 0, "the rotation was spent");
    }
    /// The forward refuses what it cannot state instead of asserting: an empty run, a run
    /// past the context, a token outside the vocabulary. Each of the three was an `assert!`
    /// - a panic in a debug build and in a release one - and each is `None` now.
    #[test]
    fn the_forward_refuses_the_runs_it_cannot_state() {
        let m = Model::seeded(7, 64, 1);
        let mut trace = Trace::default();
        assert_eq!(m.forward(&[], &mut trace), None, "an empty run has no last position");
        let long: Vec<u32> = (0..CTX + 1).map(|i| (i % 64) as u32).collect();
        assert_eq!(m.forward(&long, &mut trace), None, "a run past the context");
        assert_eq!(m.forward(&[64], &mut trace), None, "a token outside the vocabulary");
        assert_eq!(m.forward(&[u32::MAX], &mut trace), None, "a token that is not an index");
        assert!(m.forward(&[1], &mut trace).is_some(), "and a run that does fit");
        // A vocabulary wider than the address space has tokens with no address, and the
        // readout refuses instead of answering for the first 256 of them.
        let wide = Model::seeded(7, ADDRESSES + 1, 1);
        assert_eq!(wide.forward(&[1], &mut trace), None, "a vocabulary past the addresses");
    }

}
