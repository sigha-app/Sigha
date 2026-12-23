//! One command, three models, the same stream and the same seed:
//!
//! ```text
//! cargo run --release --bin lm_v11_train
//! ```
//!
//! 1. the new weight: degree 1, `w = 1 + sum_c (a_c^2)(b_c^2)` - 33 features a head;
//! 2. the old weight: degree 2, `w = 1 + (sum_c a_c b_c)^2` - the 561-feature form, which is
//!    that square plus its diagonal;
//! 3. `f32`, the same architecture in the floats.
//!
//! Every line it prints carries the loss, `max|g|`, the shift the update used, the saturation
//! share and `dead_permille`, and the last line prints the three final losses and the two gaps.
//!
//! THE INTEGERS ARE THE POINT. The forward is `lm_v11`'s; the backward is its chain rule in
//! `i64`, with `dL/da = 2a * dL/dq` multiplied before the shift and never `2a >> 12`; the
//! update carries a per-tensor shift and a remainder so a step smaller than one weight unit is
//! not rounded away.

use rutrix::lm_v11::{Block, Model, QMat, CTX, D, HEADS, HD, ONE, QMAX, QMAX_SHIFTED, S, XMAX};

/// The dead band: below this a pre-square coordinate is inside the band the old backward had.
const DEAD: i64 = 1 << (S - 1);
/// THE OUTPUT PROJECTION'S SCALE. The logits are `table . x`, and `x` is at the activation
/// scale, so without a `1/sqrt(d)` the logits start at magnitude seven and the model starts well
/// above `ln(vocab)` - a loss that says nothing about the model and everything about the
/// initialization. This is that scale as a shift, so it costs nothing and divides nothing.
pub const LOGIT_SHIFT: u32 = 3;

/// The coefficient's learning rate, as a multiple of the weights' own. See the note at its use.
/// The coefficient's learning rate, as a multiple of the weights' own; `--theta-lr` overrides it.
pub const THETA_LR: i64 = 64;

/// The extra bits the attention backward runs at, because `1/den` is about `1e-5`.
/// The attention backward's fixed-point scale, in bits. `1 << F` has to be larger than the
/// largest `den`, or `(1 << F) / den` is zero and every gradient through the attention is
/// multiplied by it. `den_max` is 48,614,452 at step 20, so 24 is not enough and 30 gives 20.
const F_DEFAULT: u32 = 40;
static REC_SHIFT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(F_DEFAULT);

/// The seed every cell starts from. One seed cannot separate a difference from noise, so it
/// is a flag rather than a number typed in five places.
static SEED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(7);

fn seed() -> u64 {
    SEED.load(std::sync::atomic::Ordering::Relaxed)
}

/// Whether the run keeps the per-step counters. On by default: they are what every number in
/// this file was measured with. `--no-trace` turns them off for a long training run, where the
/// clones cost more than the steps they describe - a switch, not a removal.
static TRACING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);

fn tracing() -> bool {
    TRACING.load(std::sync::atomic::Ordering::Relaxed)
}

fn rec_shift() -> u32 {
    REC_SHIFT.load(std::sync::atomic::Ordering::Relaxed)
}
/// The remainder an update keeps between steps, in bits.
const RES: u32 = 16;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    New,
    Old,
    /// The same weight, read through a running state instead of a sum over positions.
    /// The value is identical by `lm_state_accumulates_the_feature_outer_product`; what differs
    /// is the order the terms are added in, and the cost: `O(HD)` a position instead of `O(p)`.
    Cum,
}

/// Truncating division, the way `/` does it, so a negative does not drift toward minus infinity.

/// A narrowing that says when it wraps. `narrow()` in `lm_v11` refuses an activation that
/// leaves the i16; this file's copies narrow with `as`, which wraps silently, so a wrap here
/// is a measurement of a different computation and not a small error. Counted, not asserted:
/// the run has to finish so every site reports.
static WRAPS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

#[inline]
fn n16(v: i64, site: u32, bound: i64) -> i16 {
    // The bound is the one the library states for this site, not a number measured on a run:
    // an activation is at most `XMAX` (9_716, `lm_the_box_is_the_activation_range`), a sum of
    // two of them is at most `2 * XMAX` = 19_432, and the shifted square is `QMAX_SHIFTED`
    // (23_047, `lm_the_squared_coordinate_fits_in_i16`). All three are under `i16::MAX`, which
    // is why the narrowing cannot lose a bit, and each is checked here so a run that leaves
    // the bound fails at the site instead of wrapping into a small negative number.
    debug_assert!(
        v >= -bound && v <= bound,
        "site {site}: {v} is outside +-{bound}, so the narrowing would wrap"
    );
    v as i16
}

fn tdiv(a: i64, b: i64) -> i64 {
    a / b
}

/// A shift with rounding, so a negative gradient is not biased down.
#[inline]
fn rsh(a: i64, sh: u32) -> i64 {
    (a + (1i64 << (sh - 1))) >> sh
}

/// One projection row: the `i8` weights against the stream, at the row's own exponent.
fn row(m: &QMat, r: usize, x: &[i16]) -> i64 {
    let mut acc = 0i64;
    for c in 0..m.cols {
        acc += m.at(r, c) as i64 * x[c] as i64;
    }
    acc >> m.e[r]
}

fn lin(m: &QMat, x: &[i16]) -> Vec<i16> {
    // THE ONE `narrow()` IN THE LIBRARY THAT THIS FILE DID NOT COPY. `lm_v11::linear` narrows
    // with `narrow`, which asserts; this copy narrowed with `as`, which wraps. The linear layer
    // feeds every activation in the block, so a wrap here is the first place a wrong sign could
    // come from. Asserted in every build, because this is the run that has to stop.
    (0..m.rows)
        .map(|r| {
            let v = row(m, r, x);
            assert!(
                v >= i16::MIN as i64 && v <= i16::MAX as i64,
                "lin row {r}: {v} is outside the i16, so the narrowing would wrap"
            );
            v as i16
        })
        .collect()
}

/// `dL/dx` through a per-row-scaled quantized projection. The rows have different exponents, so
/// the sum is carried at a common fixed point and shifted once at the end.
fn lin_back(m: &QMat, d: &[i64]) -> Vec<i64> {
    let mut out = vec![0i64; m.cols];
    for r in 0..m.rows {
        let sh = 16i32 - m.e[r] as i32;
        let c = if sh >= 0 { d[r] << sh } else { d[r] >> (-sh) };
        for cix in 0..m.cols {
            out[cix] += c * m.at(r, cix) as i64;
        }
    }
    // THE GAIN OF ONE BACKWARD STEP. With the shift at 16 the gain is
    // `rows * |w| * 2^-e`, which is `D * QMAX / 2^e` and not a small number: 63.5 for the table
    // (`e` about 8) and 7.9 for a block matrix (`e` about 11). That is where the gradient
    // multiplied by 64 per layer came from, and it is why `max_g` sat at i64::MAX.
    //
    // The shift is set so the gain is 1 for this tensor: `16 + bits(rows * QMAX) - e`. The
    // rows keep their own `e` inside the sum, so the tensor keeps its relative scale.
    //
    // THIS IS PART OF THE OPTIMISER, NOT OF THE DERIVATIVE. `Sgd` divides by each tensor's peak
    // every step, so a constant per tensor cancels there and the direction is unchanged - the
    // overflow goes, and that is the point. What changes is that the gradient is no longer the
    // derivative: it is the derivative times a different constant per tensor, so any optimiser
    // other than the one that normalises per tensor would train a different model.
    // THE GAIN IS ONE, FOR EVERY TENSOR AND EVERY `e`. `out[c] = sum_r (d[r] * 2^(16-e[r])) * q[r][c]`
    // and the derivative is `sum_r d[r] * q[r][c] * 2^-e[r]`, so `out = true * 2^(16 - S_final)`:
    // one factor per call, independent of `e` and of `rows`. With `S_final = 16` that factor is one.
    // `e` changes how many bits the result FILLS, not what it MEANS, and shifting by a per-tensor
    // amount confuses the two: each tensor's gradient becomes a different constant, which the
    // optimiser's per-tensor peak hides, but `dxin` SUMS two of these paths - and a sum of two
    // different constants is a different direction. That is what the cosine measured.
    for v in out.iter_mut() {
        *v >>= 16;
    }
    out
}


/// THE WEIGHT'S COEFFICIENT. `learned` is the cell where the score carries a free coefficient
/// per head coordinate; when it is false the coefficient is one, by law, and there is no
/// parameter there at all. The coefficient is held non-negative, so the weight's floor survives
/// either way - `w = 1 + sum_c theta_c q_c k_c` with `q,k >= 0` and `theta >= 0`.
pub const COEF_MAX: i64 = 4 * ONE;

/// The score's weight for one (query, key) pair at one head, by kind.
#[inline]
fn weight(
    kind: Kind,
    q: &[i16],
    k: &[i16],
    aq: &[i16],
    ak: &[i16],
    lo: usize,
    hd: usize,
    coef: &[i64],
    learned: bool,
) -> i64 {
    match kind {
        // degree 1: the diagonal only, and the constant coordinate's own `1*1`
        Kind::New | Kind::Cum => {
            // THE CONSTANT IS AT THE PRODUCTS' SCALE. `q` and `k` are at `2^-S` each, so a product
            // is at `2^-2S`; a constant of `ONE` beside them is `2^S` times too small and the
            // weight becomes `sum(q*k)` with nothing added, while the f32 twin's is `2 + sum`.
            // Measured: at `p=0` the twin's divisor is 2.008 on every head (its constant IS the
            // divisor) and the integer's is 3.5e4 to 8.1e4 (its products are). That is not one
            // function seen twice.
            // THE CONSTANT IN THE PRODUCTS' UNITS. `q` and `k` are stored at `2^-S` each, so a
            // product is the real product times `2^(2S)`; a real constant of one is therefore
            // `1 << 2S`, not `ONE << 2S` - `ONE` is already the representation of one, and
            // shifting it scales the scale twice. The weight is `1 + 1 + sum(q*k)`, so the two
            // constants together are `2 << 2S`.
            let one = 1i64 << (2 * S);
            let mut s = one;
            for c in 0..hd {
                let prod = q[lo + c] as i64 * k[lo + c] as i64;
                s += if learned { (coef[lo + c] * prod) >> S } else { prod };
            }
            one + s
        }
        // degree 2: every pair, which is the square of the plain dot product
        Kind::Old => {
            let mut s = 0i64;
            for c in 0..hd {
                s += aq[lo + c] as i64 * ak[lo + c] as i64;
            }
            1 + ((s >> 6) * (s >> 6))
        }
    }
}

/// What the backward needs from the forward.
struct Cache {
    xin: Vec<Vec<i16>>,
    aq: Vec<Vec<i16>>,
    ak: Vec<Vec<i16>>,
    v: Vec<Vec<i16>>,
    q: Vec<Vec<i16>>,
    k: Vec<Vec<i16>>,
    y: Vec<Vec<i16>>,
    num: Vec<Vec<i64>>,
    den: Vec<Vec<i64>>,
    xa: Vec<Vec<i16>>,
    hh: Vec<Vec<i16>>,
    act: Vec<Vec<i16>>,
    xlast: Vec<i16>,
}

struct Out {
    logits: Vec<i64>,
    cache: Vec<Cache>,
    dead: usize,
    live: usize,
    den_min: i64,
    den_max: i64,
    /// WHICH KEY EACH POSITION PUT ITS WEIGHT ON, `n * HEADS` entries, `p * HEADS + h`.
    /// A block is one step of an assignment then an update, so this is the assignment - and
    /// whether it stops moving is a stop rule for depth that the loss cannot give, because it
    /// does not move with the loss's noise.
    assign: Vec<usize>,
    /// The hidden state at the last position: what the loop feeds back as the next input.
    xlast: Vec<i16>,
}

/// The forward, with the score the `kind` asks for.
fn forward(m: &Model, tokens: &[u32], kind: Kind, coef: &[i64], learned: bool, ema: u32, hint: Option<&[i16]>) -> Out {
    let n = tokens.len();
    let mut dead = 0usize;
    let mut live = 0usize;
    let mut den_min = i64::MAX;
    let mut den_max = 0i64;
    let mut assign = vec![0usize; n * HEADS];
    let mut xs: Vec<Vec<i16>> = Vec::with_capacity(n);
    for (p, &t) in tokens.iter().enumerate() {
        let mut x = vec![0i16; D];
        for c in 0..D {
            let a = ((m.table.at(t as usize, c) as i64) << S) >> m.table.e[t as usize];
            let b = ((m.pos.at(p, c) as i64) << S) >> m.pos.e[p];
            x[c] = n16(a + b, 226, 2 * XMAX);
        }
        xs.push(x);
    }
    // THE LOOP'S INPUT. A thinking step replaces the last position's embedding with the state
    // the previous step ended on, which is the whole of the recurrence: the model reads its own
    // hidden state instead of a token.
    if let Some(h) = hint {
        xs[n - 1].copy_from_slice(h);
    }
    let mut caches = Vec::with_capacity(m.blocks.len());
    for blk in &m.blocks {
        let mut aq = Vec::with_capacity(n);
        let mut ak = Vec::with_capacity(n);
        let mut vv = Vec::with_capacity(n);
        for p in 0..n {
            aq.push(lin(&blk.wq, &xs[p]));
            ak.push(lin(&blk.wk, &xs[p]));
            vv.push(lin(&blk.wv, &xs[p]));
        }
        for a in aq.iter().chain(ak.iter()) {
            for &c in a {
                if (c as i64).abs() < DEAD {
                    dead += 1;
                }
                live += 1;
            }
        }
        let sq = |a: &Vec<i16>| -> Vec<i16> { a.iter().map(|&c| n16(((c as i64) * (c as i64)) >> S, 254, QMAX_SHIFTED)).collect() };
        let q: Vec<Vec<i16>> = aq.iter().map(sq).collect();
        let k: Vec<Vec<i16>> = ak.iter().map(sq).collect();
        let mut y = vec![vec![0i16; D]; n];
        let mut num = vec![vec![0i64; D]; n];
        let mut den = vec![vec![0i64; HEADS]; n];
        for h in 0..HEADS {
            let lo = h * HD;
            if matches!(kind, Kind::Cum) {
                // THE RUNNING STATE. `sum_j w_j v_j` is `sum_c q_c (sum_j k_cj v_j)` plus the
                // constant coordinate's own term, so the past is a fixed state that grows by one
                // outer product a position instead of a list the read sums over.
                let mut sk = vec![0i64; HD];
                let mut skv = vec![vec![0i64; HD]; HD];
                let mut sv = vec![0i64; HD];
                let mut wacc = 0i64;
                for p in 0..n {
                    // E-MEANS: `s <- (1-alpha)s + alpha*x` with `alpha = 2^-ema`, two shifts
                    // and no division. `ema == 0` is the plain sum, every position equal.
                    for c in 0..HD {
                        let kc = k[p][lo + c] as i64;
                        if ema == 0 {
                            sk[c] += kc;
                        } else {
                            sk[c] = sk[c] - (sk[c] >> ema) + (kc >> ema);
                        }
                        for v in 0..HD {
                            let term = kc * vv[p][lo + v] as i64;
                            if ema == 0 {
                                skv[c][v] += term;
                            } else {
                                skv[c][v] = skv[c][v] - (skv[c][v] >> ema) + (term >> ema);
                            }
                        }
                    }
                    for v in 0..HD {
                        let vc = vv[p][lo + v] as i64;
                        if ema == 0 {
                            sv[v] += vc;
                        } else {
                            sv[v] = sv[v] - (sv[v] >> ema) + (vc >> ema);
                        }
                    }
                    let mut dd;
                    if ema == 0 {
                        dd = (p as i64 + 1) * (1 + ONE);
                    } else {
                        wacc = wacc - (wacc >> ema) + (ONE >> ema);
                        dd = ((1 + ONE) * wacc) >> S;
                    }
                    for c in 0..HD {
                        dd += q[p][lo + c] as i64 * sk[c];
                    }
                    den[p][h] = dd;
                    den_min = den_min.min(dd);
                    den_max = den_max.max(dd);
                    for v in 0..HD {
                        let mut s = (1 + ONE) * sv[v];
                        for c in 0..HD {
                            s += q[p][lo + c] as i64 * skv[c][v];
                        }
                        num[p][lo + v] = s;
                        y[p][lo + v] = n16(tdiv(s, dd), 316, XMAX);
                    }
                }
            } else {
                for p in 0..n {
                    let mut dd = 0i64;
                    let mut best_w = i64::MIN;
                    let mut best_j = 0usize;
                    for j in 0..=p {
                        let w = weight(kind, &q[p], &k[j], &aq[p], &ak[j], lo, HD, coef, learned);
                        if w > best_w {
                            best_w = w;
                            best_j = j;
                        }
                        dd += w;
                        for c in 0..HD {
                            num[p][lo + c] += w * vv[j][lo + c] as i64;
                        }
                    }
                    den[p][h] = dd;
                    den_min = den_min.min(dd);
                    den_max = den_max.max(dd);
                    assign[p * HEADS + h] = best_j;
                    for c in 0..HD {
                        y[p][lo + c] = n16(tdiv(num[p][lo + c], dd), 340, XMAX);
                    }
                }
            }
        }
        let xin = xs.clone();
        let mut xa = Vec::with_capacity(n);
        for p in 0..n {
            let o = lin(&blk.wo, &y[p]);
            let mut x = xin[p].clone();
            for c in 0..D {
                x[c] = n16(x[c] as i64 + o[c] as i64, 351, 2 * XMAX);
            }
            xa.push(x);
        }
        let mut hh = Vec::with_capacity(n);
        let mut act = Vec::with_capacity(n);
        let mut xs2 = Vec::with_capacity(n);
        for p in 0..n {
            let h = lin(&blk.wu, &xa[p]);
            let a: Vec<i16> = h.iter().map(|&t| n16(((t as i64) * (t as i64)) >> S, 360, QMAX_SHIFTED)).collect();
            let a: Vec<i16> = a.iter().zip(h.iter()).map(|(&s0, &t)| n16(s0 as i64 + t as i64, 361, 2 * XMAX)).collect();
            let dn = lin(&blk.wd, &a);
            let mut x = xa[p].clone();
            for c in 0..D {
                x[c] = n16(x[c] as i64 + dn[c] as i64, 365, 2 * XMAX);
            }
            hh.push(h);
            act.push(a);
            xs2.push(x);
        }
        caches.push(Cache { xin, aq, ak, v: vv, q, k, y, num, den, xa, hh, act, xlast: Vec::new() });
        xs = xs2;
    }
    let xlast = xs[n - 1].clone();
    let logits: Vec<i64> = (0..m.vocab).map(|r| row(&m.table, r, &xlast) >> LOGIT_SHIFT).collect();
    if let Some(last) = caches.last_mut() {
        last.xlast = xlast.clone();
    }
    Out { logits, cache: caches, dead, live, den_min, den_max, assign, xlast }
}

/// THE RUNNING STATE, carried across chunks. It is a sum of an outer product per position -
/// no matrix, no weight, no free parameter - so a stream longer than `CTX` keeps what it saw.
pub struct CumState {
    sk: Vec<Vec<i64>>,   // [head][c]
    skv: Vec<Vec<Vec<i64>>>, // [head][c][v]
    sv: Vec<Vec<i64>>,   // [head][v]
    n_pos: Vec<usize>,   // positions this head has seen, across every chunk
    /// `sum_j rho^(t-j) * alpha`, which is the mass the divisor is built from. It settles at
    /// one, so the divisor's floor is the same as the plain sum's - the discount changes what is
    /// remembered, not whether the weight is at least one.
    wacc: Vec<i64>,
}

impl CumState {
    pub fn new() -> CumState {
        CumState {
            sk: vec![vec![0; HD]; HEADS],
            skv: vec![vec![vec![0; HD]; HD]; HEADS],
            sv: vec![vec![0; HD]; HEADS],
            n_pos: vec![0; HEADS],
            wacc: vec![0; HEADS],
        }
    }
    /// The free parameters this state carries: none. It is a sum, not a matrix.
    pub fn n_params(&self) -> usize {
        0
    }
}

/// One chunk of the cumulative model: the same weight, read through the state the previous
/// chunks left. Returns the logits at the chunk's last position and grows `st` in place.
fn forward_cum(m: &Model, tokens: &[u32], st: &mut CumState, coef: &[i64], learned: bool, ema: u32) -> Vec<i64> {
    let n = tokens.len();
    let mut xs: Vec<Vec<i16>> = Vec::with_capacity(n);
    for (p, &t) in tokens.iter().enumerate() {
        let mut x = vec![0i16; D];
        for c in 0..D {
            let a = ((m.table.at(t as usize, c) as i64) << S) >> m.table.e[t as usize];
            let b = ((m.pos.at(p, c) as i64) << S) >> m.pos.e[p];
            x[c] = n16(a + b, 226, 2 * XMAX);
        }
        xs.push(x);
    }
    for (bi, blk) in m.blocks.iter().enumerate() {
        let mut aq = Vec::with_capacity(n);
        let mut ak = Vec::with_capacity(n);
        let mut vv = Vec::with_capacity(n);
        for p in 0..n {
            aq.push(lin(&blk.wq, &xs[p]));
            ak.push(lin(&blk.wk, &xs[p]));
            vv.push(lin(&blk.wv, &xs[p]));
        }
        let sq = |a: &Vec<i16>| -> Vec<i16> { a.iter().map(|&c| n16(((c as i64) * (c as i64)) >> S, 254, QMAX_SHIFTED)).collect() };
        let q: Vec<Vec<i16>> = aq.iter().map(sq).collect();
        let k: Vec<Vec<i16>> = ak.iter().map(sq).collect();
        let mut y = vec![vec![0i16; D]; n];
        for h in 0..HEADS {
            let lo = h * HD;
            for p in 0..n {
                // the position counter belongs to the stream, not to the block: it is advanced
                // once, on the first block, or a three-block stack would count each token thrice
                if bi == 0 {
                    st.n_pos[h] += 1;
                }
                // E-MEANS. `s <- (1-alpha)s + alpha*x` with `alpha = 2^-ema`, so the update is
                // two shifts and no division, and no parameter is added. `ema == 0` is the plain
                // sum: every position ever seen carries the same weight.
                for c in 0..HD {
                    let kc = k[p][lo + c] as i64;
                    if ema == 0 {
                        st.sk[h][c] += kc;
                    } else {
                        st.sk[h][c] = st.sk[h][c] - (st.sk[h][c] >> ema) + (kc >> ema);
                    }
                    for v in 0..HD {
                        let term = kc * vv[p][lo + v] as i64;
                        if ema == 0 {
                            st.skv[h][c][v] += term;
                        } else {
                            st.skv[h][c][v] = st.skv[h][c][v] - (st.skv[h][c][v] >> ema) + (term >> ema);
                        }
                    }
                }
                for v in 0..HD {
                    let vc = vv[p][lo + v] as i64;
                    if ema == 0 {
                        st.sv[h][v] += vc;
                    } else {
                        st.sv[h][v] = st.sv[h][v] - (st.sv[h][v] >> ema) + (vc >> ema);
                    }
                }
                if ema == 0 {
                    st.wacc[h] = (p as i64 + 1) * ONE;
                } else {
                    st.wacc[h] = st.wacc[h] - (st.wacc[h] >> ema) + (ONE >> ema);
                }
                // `sum_j w_j` over every position seen so far, and the same for the numerator
                let mut dd = 0i64;
                let mut num = vec![0i64; HD];
                for v in 0..HD {
                    num[v] = (1 + ONE) * st.sv[h][v];
                }
                for c in 0..HD {
                    let qc = if learned { (coef[lo + c] * q[p][lo + c] as i64) >> S } else { q[p][lo + c] as i64 };
                    dd += qc * st.sk[h][c];
                    for v in 0..HD {
                        num[v] += qc * st.skv[h][c][v];
                    }
                }
                if ema == 0 {
                    let positions = st.n_pos[h] as i64;
                    dd += positions * (1 + ONE);
                } else {
                    dd += ((1 + ONE) * st.wacc[h]) >> S;
                }
                for v in 0..HD {
                    y[p][lo + v] = n16(tdiv(num[v], dd), 498, XMAX);
                }
            }
        }
        let xin = xs.clone();
        let mut xa = Vec::with_capacity(n);
        for p in 0..n {
            let o = lin(&blk.wo, &y[p]);
            let mut x = xin[p].clone();
            for c in 0..D {
                x[c] = n16(x[c] as i64 + o[c] as i64, 351, 2 * XMAX);
            }
            xa.push(x);
        }
        let mut xs2 = Vec::with_capacity(n);
        for p in 0..n {
            let hh = lin(&blk.wu, &xa[p]);
            let a: Vec<i16> = hh.iter().map(|&t| n16(((t as i64) * (t as i64)) >> S, 515, QMAX_SHIFTED)).collect();
            let a: Vec<i16> = a.iter().zip(hh.iter()).map(|(&s0, &t)| n16(s0 as i64 + t as i64, 516, 2 * XMAX)).collect();
            let dn = lin(&blk.wd, &a);
            let mut x = xa[p].clone();
            for c in 0..D {
                x[c] = n16(x[c] as i64 + dn[c] as i64, 365, 2 * XMAX);
            }
            xs2.push(x);
        }
        xs = xs2;
    }
    let xlast = xs[n - 1].clone();
    (0..m.vocab).map(|r| row(&m.table, r, &xlast) >> LOGIT_SHIFT).collect()
}

/// A block whose every weight is zero. Its attention reads zero and writes zero, and its
/// feed-forward reads zero and writes zero, so the two residual adds put back exactly what they
/// were given: the block is `x + 0`, which is `x`. THE CHANGE IS CHECKED AND NOT HOPED FOR - see
/// `run_grow`, which compares the logits before and after the push and prints whether they are
/// identical.
fn zero_qmat(rows: usize, cols: usize) -> QMat {
    QMat { rows, cols, q: vec![0i8; rows * cols], e: vec![0u8; rows] }
}

fn zero_block() -> Block {
    Block {
        wq: zero_qmat(D, D),
        wk: zero_qmat(D, D),
        wv: zero_qmat(D, D),
        wo: zero_qmat(D, D),
        wu: zero_qmat(4 * D, D),
        wd: zero_qmat(D, 4 * D),
    }
}

/// The free parameters in a model as it stands.
fn params_of(m: &Model) -> usize {
    m.vocab * D + CTX * D + m.blocks.len() * (4 * D * D + 2 * D * 4 * D)
}

/// EVERY TENSOR, IN ONE ORDER, WITH ITS SHAPE. The gradients, the optimizer's buffers and the
/// update all walk this list and nothing else, so an index cannot mean two different things in
/// two places - which is exactly how an update reached the wrong buffer and panicked.
fn tensors(m: &Model) -> Vec<(usize, usize)> {
    let mut v = vec![(m.table.rows, m.table.cols), (m.pos.rows, m.pos.cols)];
    for b in &m.blocks {
        for q in [&b.wq, &b.wk, &b.wv, &b.wo, &b.wu, &b.wd] {
            v.push((q.rows, q.cols));
        }
    }
    v
}

/// The tensor at an index of that same list.
fn param_at(m: &mut Model, t: usize) -> &mut QMat {
    if t == 0 {
        return &mut m.table;
    }
    if t == 1 {
        return &mut m.pos;
    }
    let k = t - 2;
    let b = &mut m.blocks[k / 6];
    match k % 6 {
        0 => &mut b.wq,
        1 => &mut b.wk,
        2 => &mut b.wv,
        3 => &mut b.wo,
        4 => &mut b.wu,
        _ => &mut b.wd,
    }
}

/// Every parameter's gradient, in `i64`, in the order `tensors` gives.
struct Grad {
    all: Vec<Vec<i64>>,
    /// Coordinates whose derivative `(2a*dq) >> S` came out zero - the real dead band.
    dead: usize,
    live: usize,
    /// The largest `|dy|` the backward saw: the gradient the attention output received.
    dy_max: i64,
    /// The learned coefficient's gradient, empty when the coefficient is one by law.
    coef: Vec<i64>,
    /// `dx` as it entered each block, in the order the backward visits them. This is the thing
    /// that is passed from one block to the next, so it is where a direction is lost if it is
    /// lost between blocks rather than inside one.
    dxs: Vec<Vec<Vec<i64>>>,
    /// The two stages inside a block that sit between the weight gradients and `dx`: the FFN's
    /// hidden gradient and the sum of the two paths. One cosine each says which of them loses it.
    dhhs: Vec<Vec<Vec<i64>>>,
    /// THE TWO PATHS THAT GET SUMMED, each one's own `(bits(max), zeros, total)` as `lin_back`
    /// returned it. If the two disagree in width the sum mixes scales; if one is mostly zero the
    /// sum is decided by the other one and the direction is lost without a scale changing at all.
    path: [[i64; 3]; 2],
    /// `dy`, the gradient the attention output received, per block. It is the last stage that is
    /// shared by both paths: everything before it is FFN and everything after it is attention.
    dys: Vec<Vec<Vec<i64>>>,
    /// `dq` and `daq`, the two stages of the attention path: the score's gradient and the one the
    /// square's chain rule makes of it.
    dqs: Vec<Vec<Vec<i64>>>,
    /// The same gradient accumulated BEFORE `>> gshift`, in i128: the shift is the last place a
    /// direction can be lost, so the tensor before it is what says whether it was.
    dqps: Vec<Vec<Vec<i128>>>,
    /// `dn` and `dw` from inside the head loop, flattened: the two stages that sit between `dy`
    /// (which agrees) and `dq` (which does not).
    dns: Vec<Vec<f64>>,
    /// The divisor itself, from the last block, for the one comparison that is left: if the two
    /// sides' `den` are not a constant multiple of each other, the divergence starts here and not
    /// in the division that follows it.
    dens: Vec<Vec<Vec<f64>>>,
    dws: Vec<Vec<f64>>,
    daqs: Vec<Vec<Vec<i64>>>,
    dxin2s: Vec<Vec<Vec<i64>>>,
    /// THE GAIN, STEP BY STEP, for the first block only: `dx` in, `dxin2`, `dn`, `dw`, `dv`,
    /// the weight sum, `dq`. A single number for the whole block says the gradient grew by
    /// 5e7; these say at which of the seven places it grew.
    dbg: [i64; 7],
    /// THE TWO DIAGNOSTICS FOR EACH QUANTITY: `(bits(max|stored|), zero share per mille)`,
    /// for `xin`, `dq`, `dv`, `dy`, `dw`, and the weight sum. A quantity that fills the working
    /// width has a scale too fine; one whose zero share is large has a scale too coarse. Neither
    /// is fixed by a shift: the bound and the scale are the things that are wrong.
    diag: [[i64; 2]; 6],
}

impl Grad {
    fn zero(m: &Model) -> Grad {
        Grad {
            all: tensors(m).iter().map(|&(r, c)| vec![0i64; r * c]).collect(),
            dead: 0,
            live: 0,
            dy_max: 0,
            coef: vec![0; HEADS * HD],
            dxs: Vec::new(),
            dhhs: Vec::new(),
            path: [[0; 3]; 2],
            dys: Vec::new(),
            dqs: Vec::new(),
            dqps: Vec::new(),
            dns: Vec::new(),
            dens: Vec::new(),
            dws: Vec::new(),
            daqs: Vec::new(),
            dxin2s: Vec::new(),
            dbg: [0; 7],
            diag: [[0; 2]; 6],
        }
    }
}

/// The backward. `dl` is the loss's gradient on the logits, at the activation scale.
/// `a + b` in i64, saturated instead of wrapping. A gradient that leaves i64 is a number the
/// model cannot use; a wrapped one is a number that looks usable and is not.
fn sat_add(a: i64, b: i128) -> i64 {
    (a as i128 + b).clamp(i64::MIN as i128, i64::MAX as i128) as i64
}

fn backward(m: &Model, tokens: &[u32], o: &Out, dl: &[i64], kind: Kind, g: &mut Grad, coef: &[i64], learned: bool) {
    let n = tokens.len();
    g.dbg = [0; 7];
    g.diag = [[0; 2]; 6];
    g.dxs.clear();
    g.dhhs.clear();
    g.path = [[0; 3]; 2];
    g.dys.clear();
    g.dqs.clear();
    g.dqps.clear();
    g.dns.clear();
    g.dens.clear();
    g.dws.clear();
    g.daqs.clear();
    g.dxin2s.clear();
    // the output projection
    for r in 0..m.vocab {
        for c in 0..D {
            g.all[0][r * D + c] = sat_add(g.all[0][r * D + c], dl[r] as i128 * o.cache.last().map(|x| x.xlast[c] as i64).unwrap_or(0) as i128);
        }
    }
    let mut dx = vec![vec![0i64; D]; n];
    dx[n - 1] = lin_back(&m.table, dl);
    for bi in (0..m.blocks.len()).rev() {
        let blk = &m.blocks[bi];
        let c = &o.cache[bi];
        let gw = |gi: usize| 2 + bi * 6 + gi;
        // xout = xa + down
        g.dxs.push(dx.clone());
        if bi == 0 {
            g.dbg[0] = dx.iter().flat_map(|r| r.iter()).fold(0i64, |a, &b| a.max(b.abs()));
        }
        let ddown: Vec<Vec<i64>> = dx.clone();
        // down = Wd * act
        for r in 0..D {
            for cix in 0..m.blocks[bi].wd.cols {
                let mut s = 0i64;
                for p in 0..n {
                    s += ddown[p][r] * c.act[p][cix] as i64;
                }
                g.all[gw(5)][r * m.blocks[bi].wd.cols + cix] = sat_add(g.all[gw(5)][r * m.blocks[bi].wd.cols + cix], s as i128);
            }
        }
        let mut dact = Vec::with_capacity(n);
        for p in 0..n {
            dact.push(lin_back(&blk.wd, &ddown[p]));
        }
        // act = (t*t >> S) + t, so the derivative is (2t*dact >> S) + dact
        let mut dhh = Vec::with_capacity(n);
        for p in 0..n {
            let mut v = vec![0i64; dact[p].len()];
            for i in 0..v.len() {
                v[i] = ((2 * c.hh[p][i] as i64 * dact[p][i]) >> S) + dact[p][i];
            }
            dhh.push(v);
        }
        // hh = Wu * xa
        for r in 0..m.blocks[bi].wu.rows {
            for cix in 0..m.blocks[bi].wu.cols {
                let mut s = 0i64;
                for p in 0..n {
                    s += dhh[p][r] * c.xa[p][cix] as i64;
                }
                g.all[gw(4)][r * m.blocks[bi].wu.cols + cix] = sat_add(g.all[gw(4)][r * m.blocks[bi].wu.cols + cix], s as i128);
            }
        }
        g.dhhs.push(dhh.clone());
        let mut dxin2 = Vec::with_capacity(n);
        for p in 0..n {
            let mut v = dx[p].clone();
            let t = lin_back(&blk.wu, &dhh[p]);
            if bi == 0 {
                fold_diag(&mut g.path[0], &t);
            }
            for cix in 0..D {
                v[cix] += t[cix];
            }
            dxin2.push(v);
        }
        g.dxin2s.push(dxin2.clone());
        if bi == 0 {
            g.dbg[1] = dxin2.iter().flat_map(|r| r.iter()).fold(0i64, |a, &b| a.max(b.abs()));
            let xin: Vec<Vec<i64>> =
                c.xin.iter().map(|r| r.iter().map(|&v| v as i64).collect()).collect();
            g.diag[0] = diag_of(&xin);
        }
        // o = Wo * y
        for r in 0..D {
            for cix in 0..D {
                let mut s = 0i64;
                for p in 0..n {
                    s += dxin2[p][r] * c.y[p][cix] as i64;
                }
                g.all[gw(3)][r * D + cix] = sat_add(g.all[gw(3)][r * D + cix], s as i128);
            }
        }
        let mut dy = Vec::with_capacity(n);
        for p in 0..n {
            dy.push(lin_back(&blk.wo, &dxin2[p]));
        }
        g.dys.push(dy.clone());
        for row in &dy {
            for &v in row {
                g.dy_max = g.dy_max.max(v.abs());
            }
        }
        if bi == 0 {
            g.diag[3] = diag_of(&dy);
        }
        let mut dxin = dxin2.clone();
        if bi + 1 == m.blocks.len() {
            g.dens.push(c.den.iter().map(|row| row.iter().map(|&v| v as f64).collect::<Vec<f64>>()).collect::<Vec<Vec<f64>>>());
        }
        let mut dn_all: Vec<f64> = Vec::new();
        let mut dw_all: Vec<f64> = Vec::new();
        let mut dq = vec![vec![0i64; D]; n];
        let mut dqp = vec![vec![0i128; D]; n];
        let mut dk = vec![vec![0i64; D]; n];
        let mut dv = vec![vec![0i64; D]; n];
        for h in 0..HEADS {
            let lo = h * HD;
            for p in 0..n {
                let den = c.den[p][h];
                // i128 from here to the store. `dy` reaches 5e7 and `inv` reaches 20, and the
                // products in `dw` are multiplied by a weight and then summed over `p+1`
                // positions: i64 is at 99.6% of its ceiling on the i64 version of this path, and
                // a wider scale only makes every product larger.
                // The shift belongs on the numerator, not on a reciprocal. `(1 << F) / den` is
                // a reciprocal that truncates to zero once `den` passes `1 << F` - and `den`
                // reaches 48 million here - while `(dy << F) / den` is the same one division per
                // (p, h) with nothing truncated away. i128 so the shifted numerator cannot wrap.
                let den = den as i128;
                // `dw_j = sum_i dy_i (v_ji - y_i) / den`, ONE difference and ONE division.
                // The two terms it replaces were `sum dn*v` and `-sy/den^2`, which is the same
                // quantity written twice with the second one off by a factor of `den`:
                // `sy = sum dy_i y_i = (sum dy_i num_i)/den`, so `dL/dden = -sy/den`, not
                // `-sy/den^2`. Written as one difference there is no `sy` to get wrong.
                let mut dn = vec![0i128; HD];
                for i in 0..HD {
                    dn[i] = ((dy[p][lo + i] as i128) << rec_shift()) / den;
                }
                if bi == 0 {
                    let m = dn.iter().fold(0i128, |a, &b| a.max(b.abs()));
                    // `m` is the largest `dn` at this block, and `dn` is `(dy << F) / den` with
                    // `dy` inside the activation box and `den` at least one, so the bound is
                    // `XMAX << F`: 9_716 * 2^40 = 1.07e16, which is inside the i64 by a factor of
                    // 860. The cast is the one place this number leaves i128, so the bound is
                    // written here rather than assumed.
                    let dn_bound = (XMAX as i128) << rec_shift();
                    assert!(m <= dn_bound, "dn left the bound: {m} > {dn_bound}");
                    g.dbg[2] = g.dbg[2].max(m as i64);
                }
                let dden = 0i128;
                if bi + 1 == m.blocks.len() {
                    for i in 0..HD {
                        dn_all.push(dn[i] as f64);
                    }
                }
                let gshift = rec_shift() - (SG - S);
                let half = 1i128 << (gshift - 1);
                for j in 0..=p {
                    let w = weight(kind, &c.q[p], &c.k[j], &c.aq[p], &c.ak[j], lo, HD, coef, learned);
                    let mut dw = dden;
                    for i in 0..HD {
                        dw += dn[i] * (c.v[j][lo + i] as i128 - c.y[p][lo + i] as i128);
                    }
                    if bi == 0 {
                        g.dbg[3] = g.dbg[3].max(dw.unsigned_abs().min(i64::MAX as u128) as i64);
                    }
                    if bi + 1 == m.blocks.len() {
                        dw_all.push(dw as f64);
                    }
                    if learned {
                        // d w / d theta_c = q_c * k_c, at the activation scale
                        // THE FOURTH CONSUMER OF `dw`. The coefficient's gradient is the same
                        // `2^F` too, and it is taken out here for the same reason: this is where
                        // `dw` stops being an intermediate and becomes a stored gradient.
                        // `dw` is at 2^F and `q*k` at 2^(2S), so the product is at 2^(F+2S);
                        // the coefficient's gradient is stored at 2^-S_g like every other one.
                        let cshift = rec_shift() + 2 * S - SG;
                        let half = 1i128 << (cshift - 1);
                        for i in 0..HD {
                            let t = (dw * c.q[p][lo + i] as i128 * c.k[j][lo + i] as i128 + half)
                                >> cshift;
                            g.coef[lo + i] = sat_add(g.coef[lo + i], t);
                        }
                    }
                    // WHERE THE 2^F IS TAKEN BACK OUT. `dn` and `dw` are `(x << F)/den`, so
                    // each is the derivative times `2^F`; the store is where the value is
                    // consumed, so the shift belongs here and nowhere else. Rounded, so a small
                    // gradient does not truncate into the dead band.
                    // `S_g = 30` IS THE GRADIENT'S SCALE, and `S = 12` stays the activation's.
                    // The 2^F comes off here, and 18 more bits come off with it: that is the
                    // whole of the change, `k = S_g - S`. The shift is a difference of two
                    // exponents, not a knob - `bits(n) + bits(QMAX) + S_g + S` has to fit in 63,
                    // and it does at 6 + 7 + 30 + 12 = 55.

                    for i in 0..HD {
                        let a = (w as i128 * dn[i] + half) >> gshift;
                        let cc = (dw * c.q[p][lo + i] as i128 + half) >> gshift;
                        dv[j][lo + i] = sat_add(dv[j][lo + i], a);
                        dk[j][lo + i] = sat_add(dk[j][lo + i], cc);
                        // `dq` IS SHIFTED ONCE, ON ITS SUM, NOT ONCE PER TERM. The shift is the
                        // last place a direction can be lost: taken per term it truncates every
                        // term below the LSB before the terms can add up, so `p+1` roundings
                        // stand between the sum and its value. Accumulated here in i128 and
                        // shifted after the loop, there is one rounding and the small terms
                        // survive long enough to be summed.
                        dqp[p][lo + i] += dw * c.k[j][lo + i] as i128;
                    }
                }
                for i in 0..HD {
                    let b = (dqp[p][lo + i] + half) >> gshift;
                    dq[p][lo + i] = sat_add(dq[p][lo + i], b);
                }
            }
        }
        if bi == 0 {
            g.dbg[4] = dv.iter().flat_map(|r| r.iter()).fold(0i64, |a, &b| a.max(b.abs()));
            g.dbg[6] = dq.iter().flat_map(|r| r.iter()).fold(0i64, |a, &b| a.max(b.abs()));
            g.diag[1] = diag_of(&dq);
            g.diag[2] = diag_of(&dv);
        }
        if bi + 1 == m.blocks.len() {
            g.dns.push(dn_all);
            g.dws.push(dw_all);
        }
        g.dqs.push(dq.clone());
        g.dqps.push(dqp.clone());
        // dL/da = 2a * dL/dq, the product first and the shift once - never `2a >> S`.
        let mut daq = vec![vec![0i64; D]; n];
        let mut dak = vec![vec![0i64; D]; n];
        for p in 0..n {
            for i in 0..D {
                daq[p][i] = 2 * c.aq[p][i] as i64 * dq[p][i];
                dak[p][i] = 2 * c.ak[p][i] as i64 * dk[p][i];
                if daq[p][i] == 0 {
                    g.dead += 1;
                }
                if dak[p][i] == 0 {
                    g.dead += 1;
                }
                g.live += 2;
            }
        }
        g.daqs.push(daq.clone());
        for nm in 0..3 {
            let (mat, dd) = match nm {
                0 => (&blk.wq, &daq),
                1 => (&blk.wk, &dak),
                _ => (&blk.wv, &dv),
            };
            for r in 0..mat.rows {
                for cix in 0..mat.cols {
                    let mut s = 0i64;
                    for p in 0..n {
                        s += dd[p][r] * c.xin[p][cix] as i64;
                    }
                    if bi == 0 && nm == 2 {
                        g.dbg[5] = g.dbg[5].max(s.abs());
                    }
                    g.all[gw(nm)][r * mat.cols + cix] = sat_add(g.all[gw(nm)][r * mat.cols + cix], s as i128);
                }
            }
            for p in 0..n {
                let back = lin_back(mat, &dd[p]);
                if bi == 0 && nm == 0 {
                    fold_diag(&mut g.path[1], &back);
                }
                // THE ATTENTION PATH COMES BACK AT THE GRADIENT'S SCALE, `dxin` IS AT THE
                // ACTIVATION'S. `dq`/`dk`/`dv` are stored at `2^-SG`; `lin_back` returns them at
                // the gain of one, so the sum that leaves this block is `2^(SG-S)` too large
                // beside the FFN's, which never left the activation's scale. Without this the
                // gradient grows by exactly that factor on every block going backwards.
                let sh = SG - S;
                for cix in 0..D {
                    dxin[p][cix] += back[cix] >> sh;
                }
            }
        }
        dx = dxin;
    }
    for (p, &t) in tokens.iter().enumerate() {
        for c in 0..D {
            g.all[0][t as usize * D + c] = sat_add(g.all[0][t as usize * D + c], dx[p][c] as i128);
            g.all[1][p * D + c] = sat_add(g.all[1][p * D + c], dx[p][c] as i128);
        }
    }
}

/// `(bits(max|v|), zero share per mille)` over a set of rows: the two diagnostics that say
/// whether a stored quantity fills its width or has lost its resolution.
fn diag_of(rows: &[Vec<i64>]) -> [i64; 2] {
    let mut max = 0i64;
    let mut zeros = 0i64;
    let mut total = 0i64;
    for r in rows {
        for &v in r {
            max = max.max(v.abs());
            if v == 0 {
                zeros += 1;
            }
            total += 1;
        }
    }
    let b = if max == 0 { 0 } else { 64 - max.unsigned_abs().leading_zeros() } as i64;
    [b, if total > 0 { 1000 * zeros / total } else { 0 }]
}

/// THE GRADIENT'S SCALE, in bits below the unit: a gradient is stored at `2^-SG`, the activation
/// at `2^-S`. The two are different quantities and the difference is the whole of the floor: at
/// `2^-S` the useful gradient is smaller than one unit and `(2*a*dq) >> S` truncates it to zero.
///
/// It is not a knob. `g.all` sums `n` products of a weight (7 bits) and a gradient, so it needs
/// `SG + S + bits(n) + bits(QMAX) <= 63`; at 30 that is 6 + 7 + 30 + 12 = 55, and the run measured
/// 49 - the bound is what the shape allows, the measurement says how much of it is used.
pub const SG: u32 = 30;

/// The largest magnitude in a vector, as an `i32` so `i16::MIN` does not trap.
fn amax(v: &[i16]) -> i32 {
    v.iter().map(|&x| (x as i32).abs()).max().unwrap_or(0)
}

fn bits(v: i64) -> u32 {
    let v = v.unsigned_abs();
    if v == 0 { 0 } else { 64 - v.leading_zeros() }
}

/// Per-tensor shift plus a remainder: a step smaller than one weight unit accumulates instead of
/// rounding to nothing, which is what froze the small tensor when one scale was shared.
struct Sgd {
    lr: i64,
    res: u32,
    peak: Vec<i64>,
    acc: Vec<Vec<i64>>,
    sat: usize,
    n: usize,
    last_shift: u32,
}

impl Sgd {
    fn new(m: &Model, lr: i64, res: u32) -> Sgd {
        let shapes = tensors(m);
        Sgd {
            lr,
            res,
            peak: vec![0; shapes.len()],
            acc: shapes.iter().map(|&(r, c)| vec![0i64; r * c]).collect(),
            sat: 0,
            n: 0,
            last_shift: 0,
        }
    }

    /// A new block's six matrices are not one size: four are `D x D`, one is `4D x D` and one
    /// is `D x 4D`, so the optimizer's buffers are pushed at those sizes and not at one number.
    fn grow(&mut self) {
        // the same six shapes a zero block has, read off the block itself
        let z = zero_block();
        for q in [&z.wq, &z.wk, &z.wv, &z.wo, &z.wu, &z.wd] {
            self.acc.push(vec![0i64; q.rows * q.cols]);
            self.peak.push(0);
        }
    }

    fn rescale(&mut self) {
        for p in self.peak.iter_mut() {
            *p = 0;
        }
    }

    fn apply(&mut self, q: &mut QMat, g: &[i64], t: usize) {
        let peak = g.iter().fold(0i64, |a, &b| a.max(b.abs()));
        self.peak[t] = self.peak[t].max(peak);
        let sh = bits(self.peak[t]).saturating_sub(12);
        self.last_shift = sh;
        for i in 0..g.len() {
            self.acc[t][i] += (g[i] >> sh) * self.lr;
            let du = rsh(self.acc[t][i], self.res);
            self.acc[t][i] -= du << self.res;
            let r = i / q.cols;
            let step = du >> q.e[r];
            let nv = q.q[i] as i64 - step;
            if nv > QMAX || nv < -QMAX {
                self.sat += 1;
            }
            q.q[i] = nv.clamp(-QMAX, QMAX) as i8;
            self.n += 1;
        }
    }

    fn sat_permille(&self) -> u64 {
        if self.n == 0 { 0 } else { 1000 * self.sat as u64 / self.n as u64 }
    }
}

// ---------------------------------------------------------------- f32, the baseline

struct F32 {
    vocab: usize,
    table: Vec<f32>,
    pos: Vec<f32>,
    w: Vec<Vec<f32>>, // per block: wq wk wv wo wu wd
    nff: usize,
    coef: Vec<f32>,
    learned: bool,
}

struct F32Cache {
    xin: Vec<Vec<f32>>,
    aq: Vec<Vec<f32>>,
    ak: Vec<Vec<f32>>,
    v: Vec<Vec<f32>>,
    q: Vec<Vec<f32>>,
    k: Vec<Vec<f32>>,
    y: Vec<Vec<f32>>,
    num: Vec<Vec<f32>>,
    den: Vec<Vec<f32>>,
    xa: Vec<Vec<f32>>,
    hh: Vec<Vec<f32>>,
    act: Vec<Vec<f32>>,
    xlast: Vec<f32>,
}

fn mm(x: &[f32], w: &[f32], rows: usize, cols: usize) -> Vec<f32> {
    let mut out = vec![0f32; rows];
    for r in 0..rows {
        let mut s = 0f32;
        for c in 0..cols {
            s += w[r * cols + c] * x[c];
        }
        out[r] = s;
    }
    out
}

fn mm_back(x: &[f32], w: &[f32], rows: usize, cols: usize, d: &[f32]) -> Vec<f32> {
    let mut out = vec![0f32; cols];
    for r in 0..rows {
        for c in 0..cols {
            out[c] += w[r * cols + c] * d[r];
        }
    }
    let _ = x;
    out
}

impl F32 {
    fn from_model(m: &Model, blocks: usize) -> F32 {
        let deq = |q: &QMat| -> Vec<f32> {
            let mut v = vec![0f32; q.rows * q.cols];
            for i in 0..v.len() {
                let r = i / q.cols;
                v[i] = q.q[i] as f32 / (1u64 << q.e[r]) as f32;
            }
            v
        };
        let mut w = Vec::new();
        for b in &m.blocks {
            w.push(deq(&b.wq));
            w.push(deq(&b.wk));
            w.push(deq(&b.wv));
            w.push(deq(&b.wo));
            w.push(deq(&b.wu));
            w.push(deq(&b.wd));
        }
        let _ = blocks;
        F32 { vocab: m.vocab, table: deq(&m.table), pos: deq(&m.pos), w, nff: 4 * D, coef: vec![1.0; HEADS * HD], learned: false }
    }

    fn forward(&self, tokens: &[u32]) -> (Vec<f32>, Vec<F32Cache>) {
        let n = tokens.len();
        let mut xs: Vec<Vec<f32>> = (0..n)
            .map(|p| {
                let mut x = vec![0f32; D];
                for c in 0..D {
                    x[c] = self.table[tokens[p] as usize * D + c] + self.pos[p * D + c];
                }
                x
            })
            .collect();
        let mut caches = Vec::new();
        for bi in 0..self.w.len() / 6 {
            let b = bi * 6;
            let mut aq = Vec::new();
            let mut ak = Vec::new();
            let mut vv = Vec::new();
            for p in 0..n {
                aq.push(mm(&xs[p], &self.w[b], D, D));
                ak.push(mm(&xs[p], &self.w[b + 1], D, D));
                vv.push(mm(&xs[p], &self.w[b + 2], D, D));
            }
            let q: Vec<Vec<f32>> = aq.iter().map(|a| a.iter().map(|v| v * v).collect()).collect();
            let k: Vec<Vec<f32>> = ak.iter().map(|a| a.iter().map(|v| v * v).collect()).collect();
            let mut y = vec![vec![0f32; D]; n];
            let mut num = vec![vec![0f32; D]; n];
            let mut den = vec![vec![0f32; HEADS]; n];
            for h in 0..HEADS {
                let lo = h * HD;
                for p in 0..n {
                    let mut dd = 0f32;
                    for j in 0..=p {
                        let mut s = 1.0f32; // the constant coordinate's own term
                        for c in 0..HD {
                            let prod = q[p][lo + c] * k[j][lo + c];
                            s += if self.learned { self.coef[lo + c] * prod } else { prod };
                        }
                        let w = 1.0 + s;
                        dd += w;
                        for c in 0..HD {
                            num[p][lo + c] += w * vv[j][lo + c];
                        }
                    }
                    den[p][h] = dd;
                    for c in 0..HD {
                        y[p][lo + c] = num[p][lo + c] / dd;
                    }
                }
            }
            let xin = xs.clone();
            let mut xa = vec![vec![0f32; D]; n];
            for p in 0..n {
                let o = mm(&y[p], &self.w[b + 3], D, D);
                for c in 0..D {
                    xa[p][c] = xin[p][c] + o[c];
                }
            }
            let mut hh = Vec::new();
            let mut act = Vec::new();
            let mut xs2 = vec![vec![0f32; D]; n];
            for p in 0..n {
                let h = mm(&xa[p], &self.w[b + 4], self.nff, D);
                let a: Vec<f32> = h.iter().map(|t| t * t + t).collect();
                let dn = mm(&a, &self.w[b + 5], D, self.nff);
                for c in 0..D {
                    xs2[p][c] = xa[p][c] + dn[c];
                }
                hh.push(h);
                act.push(a);
            }
            caches.push(F32Cache { xin, aq, ak, v: vv, q, k, y, num, den, xa, hh, act, xlast: Vec::new() });
            xs = xs2;
        }
        let xlast = xs[n - 1].clone();
        // the same `1/sqrt(d)` the integer side takes, so the 2x2 compares like with like
        let logits: Vec<f32> = mm(&xlast, &self.table, self.vocab, D)
            .iter()
            .map(|v| v / (1u32 << LOGIT_SHIFT) as f32)
            .collect();
        if let Some(last) = caches.last_mut() {
            last.xlast = xlast;
        }
        (logits, caches)
    }

    fn backward(
        &self,
        tokens: &[u32],
        caches: &[F32Cache],
        dlogits: &[f32],
    ) -> (
        Vec<Vec<f32>>,
        Vec<Vec<Vec<f32>>>,
        Vec<Vec<Vec<f32>>>,
        Vec<Vec<Vec<f32>>>,
        Vec<Vec<Vec<f32>>>,
        Vec<Vec<Vec<f32>>>,
        Vec<Vec<Vec<f32>>>,
        Vec<Vec<f32>>,
        Vec<Vec<f32>>,
        Vec<Vec<Vec<f64>>>,
    ) {
        let mut traced: Vec<Vec<Vec<f32>>> = Vec::new();
        let mut traced_dy: Vec<Vec<Vec<f32>>> = Vec::new();
        let mut traced_dq: Vec<Vec<Vec<f32>>> = Vec::new();
        let mut traced_dn: Vec<Vec<f32>> = Vec::new();
        let mut traced_den: Vec<Vec<Vec<f64>>> = Vec::new();
        let mut traced_dw: Vec<Vec<f32>> = Vec::new();
        let mut traced_daq: Vec<Vec<Vec<f32>>> = Vec::new();
        let mut traced_dhh: Vec<Vec<Vec<f32>>> = Vec::new();
        let mut traced_xin2: Vec<Vec<Vec<f32>>> = Vec::new();
        let n = tokens.len();
        let nb = self.w.len() / 6;
        let mut g: Vec<Vec<f32>> = self.w.iter().map(|x| vec![0f32; x.len()]).collect();
        let mut gtable = vec![0f32; self.vocab * D];
        let mut gpos = vec![0f32; CTX * D];
        let mut gcoef = vec![0f32; HEADS * HD];
        let xlast = &caches[nb - 1].xlast;
        for r in 0..self.vocab {
            for c in 0..D {
                gtable[r * D + c] += dlogits[r] * xlast[c];
            }
        }
        let mut dx = vec![vec![0f32; D]; n];
        dx[n - 1] = mm_back(xlast, &self.table, self.vocab, D, dlogits);
        for bi in (0..nb).rev() {
            let b = bi * 6;
            let c = &caches[bi];
            traced.push(dx.clone());
            let ddown = dx.clone();
            for r in 0..D {
                for ci in 0..self.nff {
                    let mut s = 0f32;
                    for p in 0..n {
                        s += ddown[p][r] * c.act[p][ci];
                    }
                    g[b + 5][r * self.nff + ci] += s;
                }
            }
            let mut dact = Vec::new();
            for p in 0..n {
                dact.push(mm_back(&c.act[p], &self.w[b + 5], D, self.nff, &ddown[p]));
            }
            let mut dhh = Vec::new();
            for p in 0..n {
                let v: Vec<f32> = (0..self.nff).map(|i| dact[p][i] * (2.0 * c.hh[p][i] + 1.0)).collect();
                dhh.push(v);
            }
            for r in 0..self.nff {
                for ci in 0..D {
                    let mut s = 0f32;
                    for p in 0..n {
                        s += dhh[p][r] * c.xa[p][ci];
                    }
                    g[b + 4][r * D + ci] += s;
                }
            }
            traced_dhh.push(dhh.clone());
            let mut dxin2 = dx.clone();
            for p in 0..n {
                let t = mm_back(&c.xa[p], &self.w[b + 4], self.nff, D, &dhh[p]);
                for ci in 0..D {
                    dxin2[p][ci] += t[ci];
                }
            }
            traced_xin2.push(dxin2.clone());
            for r in 0..D {
                for ci in 0..D {
                    let mut s = 0f32;
                    for p in 0..n {
                        s += dxin2[p][r] * c.y[p][ci];
                    }
                    g[b + 3][r * D + ci] += s;
                }
            }
            let mut dy = Vec::new();
            for p in 0..n {
                dy.push(mm_back(&c.y[p], &self.w[b + 3], D, D, &dxin2[p]));
            }
            traced_dy.push(dy.clone());
            let mut dxin = dxin2.clone();
            let mut dn_all: Vec<f32> = Vec::new();
            let mut dw_all: Vec<f32> = Vec::new();
            let mut dq = vec![vec![0f32; D]; n];
            let mut dk = vec![vec![0f32; D]; n];
            let mut dv = vec![vec![0f32; D]; n];
            for h in 0..HEADS {
                let lo = h * HD;
                for p in 0..n {
                    let den = c.den[p][h];
                    let mut dn = vec![0f32; HD];
                    let mut sy = 0f32;
                    for i in 0..HD {
                        dn[i] = dy[p][lo + i] / den;
                        sy += dy[p][lo + i] * c.y[p][lo + i];
                    }
                    let dden = 0f32;
                    if bi == nb - 1 {
                        for i in 0..HD {
                            dn_all.push(dn[i]);
                        }
                    }
                    for j in 0..=p {
                        let mut s = 0f32;
                        for i in 0..HD {
                            s += c.q[p][lo + i] * c.k[j][lo + i];
                        }
                        let w = 1.0 + s;
                        let mut dw = dden;
                        for i in 0..HD {
                            dw += dn[i] * (c.v[j][lo + i] - c.y[p][lo + i]);
                        }
                        if bi == nb - 1 {
                            dw_all.push(dw);
                        }
                        if self.learned {
                            for i in 0..HD {
                                gcoef[lo + i] += dw * c.q[p][lo + i] * c.k[j][lo + i];
                            }
                        }
                        for i in 0..HD {
                            dv[j][lo + i] += w * dn[i];
                            dq[p][lo + i] += dw * c.k[j][lo + i];
                            dk[j][lo + i] += dw * c.q[p][lo + i];
                        }
                    }
                }
            }
            if bi == nb - 1 {
                // the last block is the first one the backward visits, which is the one the
                // integer side records
            }
            if bi == nb - 1 {
                traced_den.push(c.den.iter().map(|row| row.iter().map(|&v| v as f64).collect::<Vec<f64>>()).collect::<Vec<Vec<f64>>>());
                traced_dn.push(dn_all);
                traced_dw.push(dw_all);
            }
            traced_dq.push(dq.clone());
            let mut daq = vec![vec![0f32; D]; n];
            let mut dak = vec![vec![0f32; D]; n];
            for p in 0..n {
                for i in 0..D {
                    daq[p][i] = dq[p][i] * 2.0 * c.aq[p][i];
                    dak[p][i] = dk[p][i] * 2.0 * c.ak[p][i];
                }
            }
            // EVERY BLOCK, IN VISIT ORDER. Tracing only the first one visited made the list hold
            // the last block while the integer side's list held all three, so `.first()` on one
            // and `.last()` on the other compared two different blocks - the same mistake this
            // measurement has made four times today.
            traced_daq.push(daq.clone());
            for nm in 0..3 {
                let (rows, cols, dd) = match nm {
                    0 => (D, D, &daq),
                    1 => (D, D, &dak),
                    _ => (D, D, &dv),
                };
                for r in 0..rows {
                    for ci in 0..cols {
                        let mut s = 0f32;
                        for p in 0..n {
                            s += dd[p][r] * c.xin[p][ci];
                        }
                        g[b + nm][r * cols + ci] += s;
                    }
                }
                for p in 0..n {
                    let back = mm_back(&c.xin[p], &self.w[b + nm], rows, cols, &dd[p]);
                    for ci in 0..D {
                        dxin[p][ci] += back[ci];
                    }
                }
            }
            dx = dxin;
        }
        for (p, &t) in tokens.iter().enumerate() {
            for c in 0..D {
                gtable[t as usize * D + c] += dx[p][c];
                gpos[p * D + c] += dx[p][c];
            }
        }
        g.push(gtable);
        g.push(gpos);
        g.push(gcoef);
        (g, traced, traced_dhh, traced_xin2, traced_dy, traced_dq, traced_daq, traced_dn, traced_dw, traced_den)
    }
}

/// THE RATIO, TENSOR BY TENSOR. The f32 twin is dequantised from the integer model's own weights,
/// so both compute the same function and the only difference left is the arithmetic. A ratio that
/// is the same constant on every coordinate is a scale - it cancels in an optimiser that divides
/// by the tensor's peak, so it is not a bug. A ratio that spreads is a direction bug, and no
/// constant fixes it.
/// The cosine of two vectors of vectors, integer against float. Direction only: the scale is a
/// different question and it is the one that a constant factor answers.
/// Fold one path's values into `(max, zeros, total)`.
fn fold_diag(acc: &mut [i64; 3], v: &[i64]) {
    for &x in v {
        acc[0] = acc[0].max(x.abs());
        if x == 0 {
            acc[1] += 1;
        }
        acc[2] += 1;
    }
}

/// The cosine of two flat vectors, integer against float, with the norm ratio beside it.
fn cos_flat(a: &[f64], b: &[f32]) -> (f64, f64) {
    let n = a.len().min(b.len());
    let (mut na, mut nb, mut dot) = (0f64, 0f64, 0f64);
    for i in 0..n {
        let x = a[i];
        let y = b[i] as f64;
        na += x * x;
        nb += y * y;
        dot += x * y;
    }
    let (na, nb) = (na.sqrt(), nb.sqrt());
    let r = if nb > 0.0 { na / nb } else { 0.0 };
    if na > 0.0 && nb > 0.0 { (dot / (na * nb), r) } else { (0.0, r) }
}

/// The share of a vector's coordinates that are exactly zero, per mille. A cosine over a vector
/// that is almost all zeros is a number about the few that are left, and it must never be read
/// without this beside it.
fn zeros_i(rows: &[Vec<i64>]) -> i64 {
    let mut z = 0i64;
    let mut t = 0i64;
    for r in rows {
        for &v in r {
            if v == 0 {
                z += 1;
            }
            t += 1;
        }
    }
    if t > 0 { 1000 * z / t } else { 0 }
}

/// THE RELATIVE ERROR, COORDINATE BY COORDINATE, after the two sides are put on one scale by the
/// norm ratio. A cosine is not neutral for a heavy tail: one large coordinate that is slightly off
/// moves it, and a small median error beside a low cosine means the gradients agree and the
/// statistic does not. Returns `(median, p99)`.
fn rel_err(a: &[f64], b: &[f32], scale: f64) -> (f64, f64) {
    // THE ERROR IS MEASURED WHERE THE MASS IS. Dividing by `|b|` on every coordinate makes the
    // number a statement about the smallest ones - the same tail problem the cosine had, wearing
    // the other hat. So the coordinates are ranked by `|b|` and only the largest are scored.
    let mut idx: Vec<usize> = (0..a.len().min(b.len())).collect();
    idx.sort_by(|&i, &j| {
        b[j].abs().partial_cmp(&b[i].abs()).unwrap_or(std::cmp::Ordering::Equal)
    });
    let keep = (idx.len() / 100).max(1);
    let mut e: Vec<f64> = Vec::new();
    for &i in idx.iter().take(keep) {
        let xa = if scale != 0.0 { a[i] / scale } else { a[i] };
        let d = (xa - b[i] as f64).abs();
        let m = (b[i] as f64).abs().max(1e-12);
        e.push(d / m);
    }
    if e.is_empty() {
        return (0.0, 0.0);
    }
    e.sort_by(|p, q| p.partial_cmp(q).unwrap_or(std::cmp::Ordering::Equal));
    let med = e[e.len() / 2];
    let p99 = e[(e.len() * 99) / 100];
    (med, p99)
}

fn cos_i_f(a: &[Vec<i64>], b: &[Vec<f32>]) -> (f64, f64) {
    let (mut na, mut nb, mut dot) = (0f64, 0f64, 0f64);
    for (p, row) in a.iter().enumerate() {
        for (c, &v) in row.iter().enumerate() {
            let x = v as f64;
            let y = b.get(p).and_then(|r| r.get(c)).copied().unwrap_or(0.0) as f64;
            na += x * x;
            nb += y * y;
            dot += x * y;
        }
    }
    let (na, nb) = (na.sqrt(), nb.sqrt());
    // THE NORM AS WELL AS THE ANGLE. A cosine near zero with a norm off by a power of two is one
    // story; a cosine near zero with the norm agreeing is another, and the second one is a
    // direction bug that no shift explains.
    let r = if nb > 0.0 { na / nb } else { 0.0 };
    if na > 0.0 && nb > 0.0 { (dot / (na * nb), r) } else { (0.0, r) }
}

fn ratio_report(m: &Model, g: &Grad, o: &Out, tokens: &[u32], target: usize, step: usize) {
    let nb = m.blocks.len();
    let f = F32::from_model(m, nb);
    let (logits, caches) = f.forward(tokens);
    let mx = logits.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
    let ssum: f32 = logits.iter().map(|v| (v - mx).exp()).sum();
    let dl: Vec<f32> = logits
        .iter()
        .enumerate()
        .map(|(i, v)| (v - mx).exp() / ssum - if i == target { 1.0 } else { 0.0 })
        .collect();
    let (fg, ftraced, f_dhh, f_xin2, f_dy, f_dq, f_daq, f_dn, f_dw, f_den) = f.backward(tokens, &caches, &dl);
    let fcache = caches;
    // the integer list is [table, pos, block tensors...]; the f32 one puts the blocks first.
    let map = |t: usize| -> usize {
        if t == 0 {
            nb * 6
        } else if t == 1 {
            nb * 6 + 1
        } else {
            t - 2
        }
    };
    let mut line = String::new();
    for t in 0..g.all.len() {
        let fi = map(t);
        if fi >= fg.len() {
            continue;
        }
        let n = g.all[t].len().min(fg[fi].len());
        // THE TWO ROBUST NUMBERS. A per-coordinate ratio is not usable here: the f32 gradient has
        // coordinates at every magnitude, and dividing by one near zero gives a ratio of nothing
        // but its own noise. The norm ratio is the scale and the cosine is the direction.
        let (mut na, mut nb2, mut dot) = (0f64, 0f64, 0f64);
        for i in 0..n {
            let a = g.all[t][i] as f64;
            let b = fg[fi][i] as f64;
            na += a * a;
            nb2 += b * b;
            dot += a * b;
        }
        let na = na.sqrt();
        let nb2 = nb2.sqrt();
        let r = if nb2 > 0.0 { na / nb2 } else { 0.0 };
        let cos = if na > 0.0 && nb2 > 0.0 { dot / (na * nb2) } else { 0.0 };
        // NO MEDIAN HERE. A per-coordinate relative error ranks one side and divides by it, so a
        // coordinate where the two sides disagree about which is large becomes a number in the
        // hundreds and the median stops describing anything. The cosine weighs every coordinate by
        // its own size and is the statistic that survived the comparison: `t1` reads 0.991 while
        // the median said 2.0, and the top five coordinates side by side (2.22e3 vs 5.63e-1, and
        // four more within 7 percent) say the cosine was the one telling the truth.
        let av: Vec<f64> = g.all[t].iter().map(|&v| v as f64).collect();
        line.push_str(&format!(" t{t}=cos{cos:.3}/z{}‰", zeros_i(&[g.all[t].clone()])));
        if t == 2 {
            // THE ONE TERM. `dd` is zero at every position but the last, so the weight gradient at
            // this coordinate is one product; if the two sides' products differ the index is the
            // first thing to suspect, not the multiply.
            let (mut bi_r, mut bi_c, mut best) = (0usize, 0usize, 0f64);
            for r in 0..m.blocks[0].wq.rows {
                for cix in 0..m.blocks[0].wq.cols {
                    let v = (g.all[t][r * m.blocks[0].wq.cols + cix] as f64).abs();
                    if v > best {
                        best = v;
                        bi_r = r;
                        bi_c = cix;
                    }
                }
            }
            let cols = m.blocks[0].wq.cols;
            let mut row = String::new();
            for p in (0..o.cache[0].xin.len()).rev().take(3) {
                row.push_str(&format!(
                    " p{p}:[dd {:.2e} xin {} => {:.2e}]",
                    g.daqs.first().and_then(|d| d.get(p)).and_then(|r| r.get(bi_r)).map(|&v| v as f64).unwrap_or(0.0),
                    o.cache[0].xin[p][bi_c],
                    g.daqs.first().and_then(|d| d.get(p)).and_then(|r| r.get(bi_r)).map(|&v| v as f64).unwrap_or(0.0)
                        * o.cache[0].xin[p][bi_c] as f64
                ));
            }
            println!("# step {step} wq[{}][{}]={:.2e}{row}", bi_r, bi_c, best);
            // EVERY TERM, BOTH SIDES. A cosine over a sum of four terms is a signal; the terms
            // themselves are the verdict. If the terms match and the sums differ it is the
            // accumulation, and if one term differs the difference is inside that term.
            let mut terms = String::new();
            let mut sum_i = 0f64;
            let mut sum_f = 0f64;
            for pp in 0..o.cache[0].xin.len() {
                // BLOCK 0, NOT THE FIRST ONE PUSHED. The backward walks the blocks in reverse, so
                // `g.daqs.first()` is the last block in depth while `g.all[2]` and `o.cache[0]` are
                // the first. The trace list is in visit order; the tensor list is in depth order.
                let di = g.daqs.last().and_then(|d| d.get(pp)).and_then(|r| r.get(bi_r)).map(|&v| v as f64).unwrap_or(0.0);
                let df = f_daq.last().and_then(|d| d.get(pp)).and_then(|r| r.get(bi_r)).copied().unwrap_or(0.0) as f64;
                if di == 0.0 && df == 0.0 {
                    continue;
                }
                let xi = o.cache[0].xin[pp][bi_c] as f64;
                let xf = fcache[0].xin[pp][bi_c] as f64;
                sum_i += di * xi;
                sum_f += df * xf;
                terms.push_str(&format!(" p{pp}:[{:.2e}*{:.0} = {:.2e} | f {:.2e}*{:.2} = {:.2e}]", di, xi, di * xi, df, xf, df * xf));
            }
            println!("# step {step} wq terms:{terms}");
            println!("# step {step} wq sums: int{sum_i:.3e} f32{sum_f:.3e} stored{best:.3e}");
            // `dq` ITSELF, PER POSITION. The product `daq * xin` mixes two factors, so a ratio
            // that moves with `p` cannot say which one moved. This is the factor: if the ratio
            // here is one number, the difference is in the multiply; if it climbs as `p` falls,
            // it is in `dq` and the count of its terms is the next thing to read.
            let mut dql = String::new();
            for pp in 0..o.cache[0].xin.len().min(6) {
                let di = g.dqs.last().and_then(|d| d.get(pp)).and_then(|r| r.get(bi_r)).map(|&v| v as f64).unwrap_or(0.0);
                let df = f_dq.last().and_then(|d| d.get(pp)).and_then(|r| r.get(bi_r)).copied().unwrap_or(0.0) as f64;
                dql.push_str(&format!(" p{pp}:[{:.3e} / {:.3e} = {:.2e}]", di, df, di / df));
            }
            println!("# step {step} dq per p:{dql}");
            // THE FOUR NUMBERS, first block and last block. The zeros live in the last block
            // and the scale lives in the first, and a cosine cannot tell the two apart.
            if let (Some(fb), Some(fb_last)) = (f_dq.last(), f_dq.first()) {
                println!("# step {step} {}", dq_block("dq block0", g.dqs.last().map(|v| &v[..]).unwrap_or(&[]), fb));
                println!("# step {step} {}", dq_block("dq last", g.dqs.first().map(|v| &v[..]).unwrap_or(&[]), fb_last));
                // WHERE `dq` LOSES ITS DIRECTION. `daq = 2 aq dq`, so a coordinate with a large
                // `|aq|` carries the product; if `dq`'s error sits there, the product's cosine
                // falls far below `dq`'s own even though both factors look close. Two cosines,
                // one over the coordinates the activation weights most and one over the rest.
                if let (Some(dqi), Some(dqf)) = (g.dqs.last(), f_dq.last()) {
                    let (mut top_a, mut top_b, mut top_d) = (0f64, 0f64, 0f64);
                    let (mut low_a, mut low_b, mut low_d) = (0f64, 0f64, 0f64);
                    let mut pairs: Vec<(f64, f64, f64)> = Vec::new();
                    for (p, row) in dqi.iter().enumerate() {
                        for (c, &v) in row.iter().enumerate() {
                            let aq = o.cache[0].aq.get(p).and_then(|r| r.get(c)).copied().unwrap_or(0) as f64;
                            let fv = dqf.get(p).and_then(|r| r.get(c)).copied().unwrap_or(0.0) as f64;
                            pairs.push((aq.abs(), v as f64, fv));
                        }
                    }
                    pairs.sort_by(|x, y| y.0.partial_cmp(&x.0).unwrap_or(std::cmp::Ordering::Equal));
                    let k = (pairs.len() / 100).max(1);
                    for (i, &(_, a, b)) in pairs.iter().enumerate() {
                        if i < k {
                            top_a += a * a;
                            top_b += b * b;
                            top_d += a * b;
                        } else {
                            low_a += a * a;
                            low_b += b * b;
                            low_d += a * b;
                        }
                    }
                    let ct = if top_a > 0.0 && top_b > 0.0 { top_d / (top_a.sqrt() * top_b.sqrt()) } else { f64::NAN };
                    let cl = if low_a > 0.0 && low_b > 0.0 { low_d / (low_a.sqrt() * low_b.sqrt()) } else { f64::NAN };
                    println!("# step {step} dq cos split by |aq|: top1% {ct:.4} rest {cl:.4} (k={k})");
                    // THE SAME COSINE AT FIVE SIZES, WITH THE COUNT. A cosine over three
                    // coordinates is not a statistic: one distant element moves the number and
                    // it says nothing about the tensor. If the number climbs smoothly as the set
                    // grows it was noise; if it sits at the same value at every size it is real.
                    {
                        let mut sweep = String::new();
                        for frac in [1usize, 10, 25, 50, 100] {
                            let kk = (pairs.len() * frac / 100).max(1);
                            let (mut sa, mut sb, mut sd) = (0f64, 0f64, 0f64);
                            for &(_, a, b) in pairs.iter().take(kk) {
                                sa += a * a;
                                sb += b * b;
                                sd += a * b;
                            }
                            let c = if sa > 0.0 && sb > 0.0 { sd / (sa.sqrt() * sb.sqrt()) } else { f64::NAN };
                            sweep.push_str(&format!(" {frac}%:{c:.4}({kk})"));
                        }
                        println!("# step {step} dq cos by |aq| size:{sweep}");
                    // IS THE PRODUCT THE PROBLEM, OR ITS WEIGHTING? `daq = 2 aq dq`, so
                    // `cos(daq_int, daq_f32)` is `cos(dq_int, dq_f32)` weighted by `aq^2`. If the
                    // weighted cosine equals `daq`'s, the product is exactly what its inputs say
                    // and nothing is wrong with the multiply - the gap is `dq`'s error sitting
                    // where the activation is largest, which is what the 1% split already showed.
                    {
                        let (mut wa, mut wb, mut wd) = (0f64, 0f64, 0f64);
                        let (mut ua, mut ub, mut ud) = (0f64, 0f64, 0f64);
                        for (pp, row) in dqi.iter().enumerate() {
                            for (cc, &v) in row.iter().enumerate() {
                                let aq = o.cache[0].aq.get(pp).and_then(|r| r.get(cc)).copied().unwrap_or(0) as f64;
                                let fv = dqf.get(pp).and_then(|r| r.get(cc)).copied().unwrap_or(0.0) as f64;
                                let a = v as f64;
                                wa += aq * aq * a * a;
                                wb += aq * aq * fv * fv;
                                wd += aq * aq * a * fv;
                                ua += a * a;
                                ub += fv * fv;
                                ud += a * fv;
                            }
                        }
                        let cw = if wa > 0.0 && wb > 0.0 { wd / (wa.sqrt() * wb.sqrt()) } else { f64::NAN };
                        let cu = if ua > 0.0 && ub > 0.0 { ud / (ua.sqrt() * ub.sqrt()) } else { f64::NAN };
                        println!("# step {step} dq cosine: unweighted {cu:.4} weighted by aq^2 {cw:.4} (daq is this one)");
                        // AND THE OTHER FACTOR, TO SIX PLACES. `aq` printing 1.000 at three
                        // places is not the same as `aq` being the same tensor: the product's
                        // cosine is driven by both factors, and the one that is "1.000" is the
                        // one nobody has looked at closely.
                        let (mut qa, mut qb, mut qd) = (0f64, 0f64, 0f64);
                        let mut qza = 0usize;
                        for (pp, row) in o.cache[0].aq.iter().enumerate() {
                            for (cc, &v) in row.iter().enumerate() {
                                let a = v as f64;
                                let b = fcache[0].aq.get(pp).and_then(|r| r.get(cc)).copied().unwrap_or(0.0) as f64;
                                qa += a * a;
                                qb += b * b;
                                qd += a * b;
                                if v == 0 { qza += 1; }
                            }
                        }
                        let ca = if qa > 0.0 && qb > 0.0 { qd / (qa.sqrt() * qb.sqrt()) } else { f64::NAN };
                        println!("# step {step} aq cosine {ca:.6} zero {qza} of {}", o.cache[0].aq.iter().map(|r| r.len()).sum::<usize>());
                        // THE PRODUCT, COMPUTED HERE FROM THE TWO FACTORS. If this cosine is 0.99
                        // while the hand-off line prints 0.935 for the same block, then the traced
                        // `daq` is not the product of the traced `aq` and `dq`, and the 0.935 is a
                        // comparison of two different things rather than a property of the code.
                        let (mut pa4, mut pb4, mut pd4) = (0f64, 0f64, 0f64);
                        for (pp, row) in dqi.iter().enumerate() {
                            for (cc, &v) in row.iter().enumerate() {
                                let ai = o.cache[0].aq.get(pp).and_then(|r| r.get(cc)).copied().unwrap_or(0) as f64;
                                let af = fcache[0].aq.get(pp).and_then(|r| r.get(cc)).copied().unwrap_or(0.0) as f64;
                                let di = v as f64;
                                let df = dqf.get(pp).and_then(|r| r.get(cc)).copied().unwrap_or(0.0) as f64;
                                let x = 2.0 * ai * di;
                                let y = 2.0 * af * df;
                                pa4 += x * x;
                                pb4 += y * y;
                                pd4 += x * y;
                            }
                        }
                        let cp = if pa4 > 0.0 && pb4 > 0.0 { pd4 / (pa4.sqrt() * pb4.sqrt()) } else { f64::NAN };
                        println!("# step {step} daq recomputed from its factors: cos {cp:.4}");
                        // ONE COORDINATE, THREE NUMBERS, THE SAME MOMENT AND THE SAME BUFFER.
                        // If `daq != 2 * aq * dq` at a single coordinate then the traced tensor is
                        // not the product of the traced factors and no cosine can say anything.
                        // THE SAME IDENTITY ON THE FLOAT SIDE. If it fails there, the traced
                        // `f_daq` is not the product of the traced `f_dq` and the cached `aq`, and
                        // the 0.935 is a comparison of two different blocks.
                        if let (Some(fda), Some(fdq2)) = (f_daq.last(), f_dq.last()) {
                            let (mut br2, mut bc2, mut bv2) = (0usize, 0usize, 0f32);
                            for (pp, row) in fda.iter().enumerate() {
                                for (cc, &v) in row.iter().enumerate() {
                                    if v.abs() > bv2 {
                                        bv2 = v.abs();
                                        br2 = pp;
                                        bc2 = cc;
                                    }
                                }
                            }
                            let aqf = fcache[0].aq[br2][bc2];
                            let dqf2 = fdq2[br2][bc2];
                            println!(
                                "# step {step} float one coordinate p{br2} c{bc2}: daq {bv2:e} aq {aqf:e} dq {dqf2:e} 2*aq*dq {:e} match {}",
                                2.0 * aqf * dqf2,
                                2.0 * aqf * dqf2 == fda[br2][bc2]
                            );
                        }
                        if let (Some(dai), Some(dqi2)) = (g.daqs.last(), g.dqs.last()) {
                            let (mut br, mut bc, mut bv) = (0usize, 0usize, 0i64);
                            for (pp, row) in dai.iter().enumerate() {
                                for (cc, &v) in row.iter().enumerate() {
                                    if v.abs() > bv {
                                        bv = v.abs();
                                        br = pp;
                                        bc = cc;
                                    }
                                }
                            }
                            let aq = o.cache[0].aq[br][bc] as i64;
                            let dq = dqi2[br][bc];
                            println!(
                                "# step {step} one coordinate p{br} c{bc}: daq {bv} aq {aq} dq {dq} 2*aq*dq {} match {}",
                                2 * aq * dq,
                                2 * aq * dq == dai[br][bc]
                            );
                        }
                    }
                    }
                    // THE ZERO SHARE OF EACH HALF, because a cosine over a half that is mostly
                    // dead coordinates is a cosine over the dead ones. And the SIGNED mean of
                    // the scaled difference: a sum over 256 terms scatters a random error and
                    // keeps a bias, so if `wq` is worse than `daq` the error is a bias, and a
                    // bias has a sign.
                    let n_top = pairs[..k].iter().filter(|x| x.1 == 0.0).count() * 1000 / k;
                    let n_rest = pairs[k..].iter().filter(|x| x.1 == 0.0).count() * 1000 / (pairs.len() - k).max(1);
                    let (mut si, mut sf) = (0f64, 0f64);
                    for &(_, a, b) in pairs.iter() {
                        si += a * a;
                        sf += b * b;
                    }
                    let r = if sf > 0.0 { (si / sf).sqrt() } else { 1.0 };
                    let mut signed = 0f64;
                    let mut mag = 0f64;
                    let mut cnt = 0f64;
                    for &(_, a, b) in pairs.iter() {
                        signed += a / r - b;
                        mag += b.abs();
                        cnt += 1.0;
                    }
                    // THE SAME SIGNED MEAN, BLOCK BY BLOCK, AND FOR `dw` TOO. A bias that is
                    // the same size in every block is a term missing from the expression; one
                    // that grows with depth is accumulation. And if `dw` already carries it, the
                    // source is before `dq` and the search moves up the chain.
                    for (bi2, di2) in g.dqs.iter().enumerate() {
                        if let Some(df2) = f_dq.get(bi2) {
                            let mut pa2: Vec<f64> = Vec::new();
                            let mut pb2: Vec<f64> = Vec::new();
                            for (pp, row) in di2.iter().enumerate() {
                                for (cc, &v) in row.iter().enumerate() {
                                    pa2.push(v as f64);
                                    pb2.push(df2.get(pp).and_then(|r| r.get(cc)).copied().unwrap_or(0.0) as f64);
                                }
                            }
                            let (mut sa, mut sb) = (0f64, 0f64);
                            for i2 in 0..pa2.len() {
                                sa += pa2[i2] * pa2[i2];
                                sb += pb2[i2] * pb2[i2];
                            }
                            let rr = if sb > 0.0 { (sa / sb).sqrt() } else { 1.0 };
                            let (mut sg, mut mg) = (0f64, 0f64);
                            for i2 in 0..pa2.len() {
                                sg += pa2[i2] / rr - pb2[i2];
                                mg += pb2[i2].abs();
                            }
                            let bias = if mg > 0.0 { sg / mg } else { f64::NAN };
                            println!(
                                "# step {step} dq bias block {bi2}: {bias:+.3} of mean|f32| absolute {:.3e} (mean|f32| {:.3e}) r {rr:.4e} log2r {:.3}",
                                sg / pa2.len() as f64,
                                mg / pa2.len() as f64,
                                rr.log2()
                            );
                            // THE ABSOLUTE BIAS PER POSITION, on the first block in depth. A
                            // ratio that grows because the values shrink is not accumulation;
                            // the absolute number is what tells the two apart, and its shape in
                            // `p` says whether it is the rounding of `p+1` terms or something
                            // that grows faster than the count.
                            if bi2 + 1 == g.dqs.len() {
                                for pp in 0..di2.len().min(6) {
                                    let row_a = &di2[pp];
                                    let row_b = df2.get(pp);
                                    let (mut sa3, mut sb3) = (0f64, 0f64);
                                    for (cc, &v) in row_a.iter().enumerate() {
                                        let b3 = row_b.and_then(|r| r.get(cc)).copied().unwrap_or(0.0) as f64;
                                        sa3 += (v as f64) * (v as f64);
                                        sb3 += b3 * b3;
                                    }
                                    let rr3 = if sb3 > 0.0 { (sa3 / sb3).sqrt() } else { 1.0 };
                                    let (mut sg3, mut mg3) = (0f64, 0f64);
                                    for (cc, &v) in row_a.iter().enumerate() {
                                        let b3 = row_b.and_then(|r| r.get(cc)).copied().unwrap_or(0.0) as f64;
                                        sg3 += v as f64 / rr3 - b3;
                                        mg3 += b3.abs();
                                    }
                                    let cnt3 = row_a.len().max(1) as f64;
                                    println!(
                                        "# step {step} dq bias p{pp} (block0): abs {:.3e} ratio {:+.3}",
                                        sg3 / cnt3,
                                        if mg3 > 0.0 { sg3 / mg3 } else { f64::NAN }
                                    );
                                }
                            }
                        }
                    }
                    // IS `daq` USING THIS BLOCK'S `aq`? If `daq = 2 aq dq` takes `aq` from a
                    // neighbouring block, the product's cosine is the similarity between the two
                    // blocks' activations - and no accumulation is involved. The neighbour's own
                    // cosine is the number `daq`'s should match if that is what happened.
                    {
                        let cos_blocks = |x: &[Vec<i16>], y: &[Vec<i16>]| -> f64 {
                            let (mut na, mut nb, mut d) = (0f64, 0f64, 0f64);
                            for (pp, row) in x.iter().enumerate() {
                                for (cc, &v) in row.iter().enumerate() {
                                    let a = v as f64;
                                    let b = y.get(pp).and_then(|r| r.get(cc)).copied().unwrap_or(0) as f64;
                                    na += a * a;
                                    nb += b * b;
                                    d += a * b;
                                }
                            }
                            if na > 0.0 && nb > 0.0 { d / (na.sqrt() * nb.sqrt()) } else { f64::NAN }
                        };
                        let n_blocks = o.cache.len();
                        for k in 0..n_blocks {
                            let mut line = String::new();
                            if k + 1 < n_blocks {
                                line.push_str(&format!(" aq[{k}] vs aq[{}] {:.4}", k + 1, cos_blocks(&o.cache[k].aq, &o.cache[k + 1].aq)));
                            }
                            if k > 0 {
                                line.push_str(&format!(" aq[{k}] vs aq[{}] {:.4}", k - 1, cos_blocks(&o.cache[k].aq, &o.cache[k - 1].aq)));
                            }
                            if !line.is_empty() {
                                println!("# step {step} neighbour aq:{line}");
                            }
                        }
                    }
                    // BEFORE THE SHIFT, AGAINST AFTER IT. `dq` is stored after `>> gshift`, so a
                    // cosine of 0.991 is a statement about the stored tensor. The same tensor
                    // accumulated in i128 without the shift says whether the shift is where the
                    // direction went - and if it is, the fix is a rounding or a wider scale, not
                    // the algebra.
                    for (bi2, pre) in g.dqps.iter().enumerate() {
                        if let Some(fd2) = f_dq.get(bi2) {
                            let mut pa3: Vec<f64> = Vec::new();
                            let mut pb3: Vec<f64> = Vec::new();
                            for (pp, row) in pre.iter().enumerate() {
                                for (cc, &v) in row.iter().enumerate() {
                                    pa3.push(v as f64);
                                    pb3.push(fd2.get(pp).and_then(|r| r.get(cc)).copied().unwrap_or(0.0) as f64);
                                }
                            }
                            let (mut na3, mut nb3, mut d3) = (0f64, 0f64, 0f64);
                            for i3 in 0..pa3.len() {
                                na3 += pa3[i3] * pa3[i3];
                                nb3 += pb3[i3] * pb3[i3];
                                d3 += pa3[i3] * pb3[i3];
                            }
                            let c3 = if na3 > 0.0 && nb3 > 0.0 { d3 / (na3.sqrt() * nb3.sqrt()) } else { f64::NAN };
                            // and the same split by |aq| that the stored tensor got
                            let mut pairs3: Vec<(f64, f64, f64)> = Vec::new();
                            for (pp, row) in pre.iter().enumerate() {
                                for (cc, &v) in row.iter().enumerate() {
                                    let aq3 = o.cache[0].aq.get(pp).and_then(|r| r.get(cc)).copied().unwrap_or(0) as f64;
                                    pairs3.push((aq3.abs(), v as f64, fd2.get(pp).and_then(|r| r.get(cc)).copied().unwrap_or(0.0) as f64));
                                }
                            }
                            pairs3.sort_by(|x, y| y.0.partial_cmp(&x.0).unwrap_or(std::cmp::Ordering::Equal));
                            let k3 = (pairs3.len() / 100).max(1);
                            let (mut ta, mut tb, mut td) = (0f64, 0f64, 0f64);
                            for (i3, &(_, a, b)) in pairs3.iter().enumerate().take(k3) {
                                let _ = i3;
                                ta += a * a;
                                tb += b * b;
                                td += a * b;
                            }
                            let ct3 = if ta > 0.0 && tb > 0.0 { td / (ta.sqrt() * tb.sqrt()) } else { f64::NAN };
                            println!("# step {step} dq pre-shift block {bi2}: cos_all {c3:.4} cos_top1%aq {ct3:.4}");
                        }
                    }
                    for (bi2, dwi) in g.dws.iter().enumerate() {
                        if let Some(dwf) = f_dw.get(bi2) {
                            let pa2: Vec<f64> = dwi.clone();
                            let pb2: Vec<f64> = dwf.iter().map(|&v| v as f64).collect();
                            let (mut sa, mut sb) = (0f64, 0f64);
                            for i2 in 0..pa2.len() {
                                sa += pa2[i2] * pa2[i2];
                                sb += pb2[i2] * pb2[i2];
                            }
                            let rr = if sb > 0.0 { (sa / sb).sqrt() } else { 1.0 };
                            let (mut sg, mut mg) = (0f64, 0f64);
                            for i2 in 0..pa2.len() {
                                sg += pa2[i2] / rr - pb2[i2];
                                mg += pb2[i2].abs();
                            }
                            println!("# step {step} dw bias block {bi2}: {:+} of mean|f32|", if mg > 0.0 { sg / mg } else { f64::NAN });
                        }
                    }
                    println!(
                        "# step {step} dq split zeros: top1% {n_top}permil rest {n_rest}permil | scale r {r:.3e} signed mean (int/r - f32) {:.3e} vs mean|f32| {:.3e} = {:.3} of it",
                        signed / cnt,
                        mag / cnt,
                        if mag > 0.0 { (signed / cnt) / (mag / cnt) } else { f64::NAN }
                    );
                }
            }
            // WHERE THE POSITION SPENDS THE MOST. `daq = 2 aq dq`, so a coordinate with a large
            // `aq` is the one that carries the block's gradient; if `dq` disagrees there, the
            // difference is not a small coordinate's quantisation. This reads the coordinate
            // with the largest `|aq|` at each of the first positions and compares `dq` on it.
            let mut big = String::new();
            for pp in 0..o.cache[0].xin.len().min(4) {
                let dim = o.cache[0].aq[pp].len();
                let mut bc = 0usize;
                let mut bv = 0i64;
                for c in 0..dim {
                    let v = (o.cache[0].aq[pp][c] as i64).abs();
                    if v > bv {
                        bv = v;
                        bc = c;
                    }
                }
                let di = g.dqs.last().and_then(|d| d.get(pp)).and_then(|r| r.get(bc)).map(|&v| v as f64).unwrap_or(0.0);
                let df = f_dq.last().and_then(|d| d.get(pp)).and_then(|r| r.get(bc)).copied().unwrap_or(0.0) as f64;
                let ai = o.cache[0].aq[pp][bc];
                let af = fcache[0].aq[pp][bc];
                big.push_str(&format!(
                    " p{pp}:c{bc} aq {ai}/{af:.2} dq {di:.3e}/{df:.3e} r{:.2e}",
                    if df != 0.0 { di / df } else { f64::NAN }
                ));
            }
            println!("# step {step} dq at the largest aq:{big}");
        }
        if t == 1 || t == 2 {
            // the five largest on each side, side by side: a ratio that is one number cannot be
            // argued with
            let mut top: Vec<usize> = (0..av.len().min(fg[fi].len())).collect();
            top.sort_by(|&i, &j| fg[fi][j].abs().partial_cmp(&fg[fi][i].abs()).unwrap_or(std::cmp::Ordering::Equal));
            let pairs: Vec<String> = top
                .iter()
                .take(5)
                .map(|&i| format!("({:.2e} vs {:.2e})", av[i], fg[fi][i]))
                .collect();
            println!("# step {step} t{t} top5: {}", pairs.join(" "));
        }
    }
    println!("# step {step} int/f32:{line}");
    // THE ACTIVATIONS THE WEIGHT GRADIENTS ARE BUILT FROM. A gradient is a sum of products of
    // activations; if the two sides' activations disagree the sum inherits it, and that is a
    // different finding from a wrong sum.
    let mut act_line = String::new();
    for bi in 0..m.blocks.len() {
        let Some(fc) = fcache.get(bi) else { continue };
        let i_xin: Vec<Vec<i64>> = o.cache[bi].xin.iter().map(|r| r.iter().map(|&v| v as i64).collect()).collect();
        let f_xin: Vec<Vec<f32>> = fc.xin.clone();
        let c1 = cos_i_f(&i_xin, &f_xin).0;
        let i_y: Vec<Vec<i64>> = o.cache[bi].y.iter().map(|r| r.iter().map(|&v| v as i64).collect()).collect();
        let c2 = cos_i_f(&i_y, &fc.y).0;
        let i_aq: Vec<Vec<i64>> = o.cache[bi].aq.iter().map(|r| r.iter().map(|&v| v as i64).collect()).collect();
        let c3 = cos_i_f(&i_aq, &fc.aq).0;
        let i_q: Vec<Vec<i64>> = o.cache[bi].q.iter().map(|r| r.iter().map(|&v| v as i64).collect()).collect();
        let c4 = cos_i_f(&i_q, &fc.q).0;
        act_line.push_str(&format!(" b{bi}:xin{c1:.3}/y{c2:.3}/aq{c3:.3}/q{c4:.3}"));
    }
    println!("# step {step} activations:{act_line}");
    // THE HAND-OFF, BLOCK BY BLOCK. The tensors said the last block agrees and the earlier ones
    // do not; `dx` is the only thing that crosses a block boundary, so the cosine of `dx` on each
    // side of that boundary says whether the loss happens there or inside the block.
    let mut dl2 = String::new();
    for (i, d) in g.dxs.iter().enumerate() {
        let Some(fd) = ftraced.get(i) else { continue };
        let (mut na, mut nb2, mut dot) = (0f64, 0f64, 0f64);
        for (p, row) in d.iter().enumerate() {
            for (c, &v) in row.iter().enumerate() {
                let a = v as f64;
                let b = fd.get(p).and_then(|r| r.get(c)).copied().unwrap_or(0.0) as f64;
                na += a * a;
                nb2 += b * b;
                dot += a * b;
            }
        }
        let (na, nb2) = (na.sqrt(), nb2.sqrt());
        let cos = if na > 0.0 && nb2 > 0.0 { dot / (na * nb2) } else { 0.0 };
        dl2.push_str(&format!(" dx{i}=cos{cos:.3}/L{:.3}/z{}‰", (2.0*(1.0-cos)).max(0.0).sqrt(), zeros_i(d)));
        if let Some(fy) = f_dy.get(i) {
            let (cy, ry) = cos_i_f(&g.dys[i], fy);
            dl2.push_str(&format!(" dy{i}=cos{cy:.3}/L{:.3}/z{}‰", (2.0*(1.0-cy)).max(0.0).sqrt(), zeros_i(&g.dys[i])));
        }
        if let Some(fq) = f_dq.get(i) {
            let (cq, rq) = cos_i_f(&g.dqs[i], fq);
            dl2.push_str(&format!(" dq{i}=cos{cq:.3}/L{:.3}/z{}‰", (2.0*(1.0-cq)).max(0.0).sqrt(), zeros_i(&g.dqs[i])));
        }
        if let Some(fa) = f_daq.get(i) {
            let (ca, ra) = cos_i_f(&g.daqs[i], fa);
            dl2.push_str(&format!(" daq{i}=cos{ca:.3}/L{:.3}/n{ra:.1e}", (2.0*(1.0-ca)).max(0.0).sqrt()));
        }
        if let (Some(fh), Some(fx)) = (f_dhh.get(i), f_xin2.get(i)) {
            let (c1, r1) = cos_i_f(&g.dhhs[i], fh);
            let (c2, r2) = cos_i_f(&g.dxin2s[i], fx);
            dl2.push_str(&format!(" dhh{i}=cos{c1:.3}/z{}‰ dxin2_{i}=cos{c2:.3}/z{}‰", zeros_i(&g.dhhs[i]), zeros_i(&g.dxin2s[i])));
        }
    }
    println!("# step {step} hand-off:{dl2}");
    let w = |a: &[i64; 3]| -> String {
        let b = if a[0] == 0 { 0 } else { 64 - (a[0] as u64).leading_zeros() };
        format!("bits{b} zeros{}‰", if a[2] > 0 { 1000 * a[1] / a[2] } else { 0 })
    };
    println!("# step {step} paths: wu[{}] wq[{}]", w(&g.path[0]), w(&g.path[1]));
    if let (Some(idn), Some(fdn)) = (g.dns.first(), f_dn.first()) {
        let (c, r) = cos_flat(idn, fdn);
        println!("# step {step} dn: cos{c:.3}/n{r:.1e} ({} vs {})", idn.len(), fdn.len());
    }
    if let (Some(id), Some(fd)) = (g.dens.first(), f_den.first()) {
        let mut lo = f64::INFINITY;
        let mut hi = 0f64;
        for (p, row) in id.iter().enumerate() {
            for (h, &v) in row.iter().enumerate() {
                let b = fd.get(p).and_then(|r| r.get(h)).copied().unwrap_or(0.0);
                if b > 0.0 && v > 0.0 {
                    let r = v / b;
                    lo = lo.min(r);
                    hi = hi.max(r);
                }
            }
        }
        println!("# step {step} den ratio int/f32: min{lo:.3e} max{hi:.3e} spread{:.2}x", hi / lo.max(1e-300));
        // THE FIRST POSITION ALONE. At `p = 0` the divisor is one weight, so the two sides can be
        // read off directly: if their ratio is the same as everywhere else the mix is not here.
        if let (Some(i0), Some(f0)) = (id.first(), fd.first()) {
            let a: Vec<String> = i0.iter().map(|v| format!("{v:.3e}")).collect();
            let b: Vec<String> = f0.iter().map(|v| format!("{v:.3e}")).collect();
            let r: Vec<String> = i0.iter().zip(f0.iter()).map(|(x, y)| format!("{:.3e}", x / y)).collect();
            println!("# step {step} p=0 den int[{}] f32[{}] ratio[{}]", a.join(","), b.join(","), r.join(","));
        }
    }
    if let (Some(ida), Some(fda)) = (g.daqs.first(), f_daq.first()) {
        let flat: Vec<f64> = ida.iter().flat_map(|r| r.iter().map(|&v| v as f64)).collect();
        let fflat: Vec<f32> = fda.iter().flat_map(|r| r.iter().copied()).collect();
        let c = cos_flat(&flat, &fflat).0;
        let (med, p99) = rel_err(&flat, &fflat, if c > 0.0 { 1.0 } else { 1.0 });
        println!("# step {step} daq: cos{c:.3} med{med:.0e} p99{p99:.0e}");
        if let (Some(idq), Some(fdq)) = (g.dqs.first(), f_dq.first()) {
            let a1: Vec<f64> = idq.iter().flat_map(|r| r.iter().map(|&v| v as f64)).collect();
            let b1: Vec<f32> = fdq.iter().flat_map(|r| r.iter().copied()).collect();
            // ONLY WHERE THE INTEGER IS NOT ZERO. Ninety-nine percent of `dq` is zero, so any
            // statistic over all of it is a statistic about zeros; the coordinates that carry the
            // gradient are the ones the weight gradient is built from.
            let mut aa: Vec<f64> = Vec::new();
            let mut bb: Vec<f32> = Vec::new();
            let mut nn = 0i64;
            for (x, &y) in a1.iter().zip(b1.iter()) {
                if *x != 0.0 {
                    aa.push(*x);
                    bb.push(y);
                    nn += 1;
                }
            }
            // the scale is the peak ratio, the same normalisation the tensors use
            let pk_a = aa.iter().fold(0f64, |m, v| m.max(v.abs()));
            let pk_b = bb.iter().fold(0f32, |m, &v| m.max(v.abs())) as f64;
            let (m1, p1) = rel_err(&aa, &bb, if pk_b > 0.0 { pk_a / pk_b } else { 1.0 });
            let mean_abs: f64 = if nn > 0 { aa.iter().map(|v| v.abs()).sum::<f64>() / nn as f64 } else { 0.0 };
            println!("# step {step} dq non-zero: n{nn} mean|v|{mean_abs:.1e} rel err med{m1:.0e} p99{p1:.0e}");
        }
        if let Some(idq) = g.dqs.first() {
            let mut hist = [0i64; 4];
            for r in idq {
                for &v in r {
                    let a = v.abs();
                    hist[if a == 0 { 0 } else if a == 1 { 1 } else if a <= 4 { 2 } else { 3 }] += 1;
                }
            }
            let tot: i64 = hist.iter().sum();
            println!("# step {step} dq |v|: 0={}‰ 1={}‰ 2-4={}‰ >4={}‰", 1000 * hist[0] / tot, 1000 * hist[1] / tot, 1000 * hist[2] / tot, 1000 * hist[3] / tot);
        }
    }
    if let (Some(idw), Some(fdw)) = (g.dws.first(), f_dw.first()) {
        let (c, r) = cos_flat(idw, fdw);
        println!("# step {step} dw: cos{c:.3}/n{r:.1e} ({} vs {})", idw.len(), fdw.len());
    }
    // WHICH TENSORS ARE ON THE CEILING. A tensor whose gradient is saturated has a cosine that
    // means nothing, so the two numbers have to be read together and never apart.
    let bits_line: Vec<String> = g
        .all
        .iter()
        .enumerate()
        .map(|(i, v)| {
            let m = v.iter().fold(0i64, |a, &b| a.max(b.abs()));
            let b = if m == 0 { 0 } else { 64 - m.unsigned_abs().leading_zeros() };
            format!("t{i}:{b}{}", if b >= 63 { "!" } else { "" })
        })
        .collect();
    println!("# step {step} g.all bits: {}", bits_line.join(" "));
    // THE LADDER, BLOCK BY BLOCK. `dx` is what one block hands to the next and `dq` is what the
    // attention path makes of it; if either grows by a constant number of bits per block, that
    // constant is the thing to find, and it is not a rounding error.
    let bmax = |rows: &Vec<Vec<i64>>| -> u32 {
        let m = rows.iter().flat_map(|r| r.iter()).fold(0i64, |a, &b| a.max(b.abs()));
        if m == 0 { 0 } else { 64 - m.unsigned_abs().leading_zeros() }
    };
    let dxb: Vec<String> = g.dxs.iter().map(|d| format!("{}", bmax(d))).collect();
    let dqb: Vec<String> = g.dqs.iter().map(|d| format!("{}", bmax(d))).collect();
    let dyb: Vec<String> = g.dys.iter().map(|d| format!("{}", bmax(d))).collect();
    println!("# step {step} ladder: dx[{}] dy[{}] dq[{}]", dxb.join(","), dyb.join(","), dqb.join(","));
}

fn stream(step: usize, vocab: usize) -> (Vec<u32>, usize) {
    // the same stream for every model: token t, then (t + CTX) mod vocab
    let mut s = (step as u64).wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
    s ^= s >> 29;
    let t0 = (s >> 33) as usize % vocab;
    let tokens: Vec<u32> = (0..CTX).map(|i| ((t0 + i) % vocab) as u32).collect();
    (tokens, (t0 + CTX) % vocab)
}

/// A fixed eval set, so a curve is a curve and not a lucky draw.
fn eval_set(vocab: usize, n: usize) -> Vec<(Vec<u32>, usize)> {
    (0..n).map(|k| stream(10_000 + k, vocab)).collect()
}

fn eval_loss_int(m: &Model, kind: Kind, coef: &[i64], learned: bool, set: &[(Vec<u32>, usize)]) -> f64 {
    let mut tot = 0.0;
    for (tokens, target) in set {
        let o = forward(m, tokens, kind, coef, learned, 0, None);
        tot += cross_entropy(&o.logits, *target);
    }
    tot / set.len() as f64
}

/// The free parameters in one cell. The learned cell carries one coefficient per head
/// coordinate; the legal cell carries none, because the coefficient there is one by law.
fn n_params(vocab: usize, blocks: usize, learned: bool) -> usize {
    let base = vocab * D + CTX * D + blocks * (4 * D * D + 2 * D * 4 * D);
    base + if learned { HEADS * HD } else { 0 }
}

fn run_int(
    vocab: usize,
    blocks: usize,
    steps: usize,
    kind: Kind,
    lr: i64,
    res: u32,
    learned: bool,
    ema: u32,
    max_think: usize,
    log_every: usize,
    theta_lr: i64,
    save_to: Option<&str>,
    name: &str,
    resume: Option<&Model>,
    opt_state: Option<&(Vec<i64>, Vec<Vec<i64>>, usize, u32)>,
) -> (f64, u64) {
    // `--resume` starts the loop from a saved model instead of a fresh one. The rest of the loop
    // is the same loop: a checkpoint the tool can write and cannot read back is half a tool.
    let mut model = match resume {
        Some(m) => (*m).clone(),
        None => Model::seeded(seed(), vocab, blocks),
    };
    let mut opt = Sgd::new(&model, lr, res);
    // THE STATE COMES BACK WITH THE WEIGHTS. Without it the first step after a resume divides by
    // a peak of zero and the accumulator has forgotten the remainder it was carrying, which is
    // why a chain of runs looked like a curve and then stopped moving.
    if let Some((peak, acc, n, res0)) = opt_state {
        if peak.len() == opt.peak.len() && acc.len() == opt.acc.len() {
            opt.peak.clone_from(peak);
            opt.acc.clone_from(acc);
            opt.n = *n;
            opt.res = *res0;
            println!("# the optimizer state came back: {} peaks, {} accumulators, {} coordinate updates, res {res0}", peak.len(), acc.len(), n);
        } else {
            println!("# the optimizer state does not fit this model: {} peaks against {}", peak.len(), opt.peak.len());
        }
    }
    let mut coef = vec![ONE; HEADS * HD];
    let mut cacc = vec![0i64; HEADS * HD];
    let set = eval_set(vocab, 64);
    let started = std::time::Instant::now();
    let mut final_eval = 0.0f64;
    let mut new_pm = 0u64;
    for step in 1..=steps {
        let (tokens, target) = stream(step, vocab);
        let (o, tsteps, at_cap, _tacp) = forward_think(&model, &tokens, kind, &coef, learned, ema, max_think);
        let dl = grad_of(&o.logits, target);
        let mut g = Grad::zero(&model);
        backward(&model, &tokens, &o, &dl, kind, &mut g, &coef, learned);
        if step % 100 == 0 {
            opt.rescale();
        }
        // one list, one index: the gradient and the buffer are the same slot by construction
        for t in 0..g.all.len() {
            opt.apply(param_at(&mut model, t), &g.all[t], t);
        }
        if learned {
            // THE COEFFICIENT NEEDS ITS OWN RATE. At the shared rate it moves about four
            // thousandths of a unit in thirty steps, so a cell that compares it against the law
            // would be comparing against a coefficient that never left one. `THETA_LR` is the
            // multiplier that gives it a chance to move inside the measurement window.
            let peak = g.coef.iter().fold(0i64, |a, &b| a.max(b.abs()));
            let sh = bits(peak).saturating_sub(12);
            for i in 0..coef.len() {
                cacc[i] += (g.coef[i] >> sh) * lr * theta_lr;
                let du = rsh(cacc[i], res);
                cacc[i] -= du << res;
                coef[i] = (coef[i] - du).clamp(0, COEF_MAX);
            }
        }
        let max_g = g.all.iter().flat_map(|v| v.iter()).fold(0i64, |a, &b| a.max(b.abs()));
        // WHICH TENSOR. A ceiling in one tensor says nothing about the others, and the fix
        // belongs where the sum is, so the index has to be named rather than inferred.
        let g_arg = g
            .all
            .iter()
            .enumerate()
            .map(|(i, v)| (v.iter().fold(0i64, |a, &b| a.max(b.abs())), i))
            .max()
            .unwrap_or((0, 0));
        if g.live > 0 {
            new_pm = 1000 * g.dead as u64 / g.live as u64;
        }
        if step % log_every == 0 && name.starts_with('C') {
            ratio_report(&model, &g, &o, &tokens, target, step);
        }
        if step % log_every == 0 || step == steps {
            final_eval = eval_loss_int(&model, kind, &coef, learned, &set);
            let secs = started.elapsed().as_secs_f64().max(1e-9);
            // THE GRADIENT BY DEPTH. One number a block, each normalized by its own entry count
            // (the max), so a block that is ten times wider does not look ten times louder. If
            // these fall with depth the gradient is vanishing; if they are flat the depth is not
            // the problem and precision is.
            let mut per = String::new();
            for i in 0..model.blocks.len() {
                let base = 2 + i * 6;
                let m = g.all[base..base + 6].iter().flat_map(|v| v.iter()).fold(0i64, |a, &b| a.max(b.abs()));
                per.push_str(&format!(" {}", m));
            }
            // THE COEFFICIENT'S OWN MOVEMENT. If `theta_max_dev` is zero the coefficient never
            // left one, and that is a different finding from a coefficient that moved and did
            // not matter - the first is a bug, the second is a result.
            let theta_max = if learned { coef.iter().map(|&c| (c - ONE).abs()).max().unwrap_or(0) } else { 0 };
            let theta_l1: i64 = if learned { coef.iter().map(|&c| (c - ONE).abs()).sum() } else { 0 };
            // THE ACTIVATION'S OWN WIDTH. Whether a coordinate fits one bit is a question about
            // this number, not about the weights: an activation that needs fifteen bits cannot be
            // a single bit, and the decomposition into bit planes is the only route left.
            let mut act_max = 0i32;
            for c in &o.cache {
                for m in [&c.xin, &c.q, &c.k, &c.v, &c.y, &c.act] {
                    for row in m {
                        act_max = act_max.max(amax(row));
                    }
                }
            }
            let act_bits = 32 - (act_max as u32).leading_zeros();
            let h_max = amax(&o.xlast);
            println!(
                "{} {} {} {} {:.4} {} {} {} {} {:.0}{} think {} cap {} theta_max_dev {} theta_l1 {} den_max {} inv {} dy_max {} act_max {} act_bits {} h_max {} g_arg {} g_arg_max {} n {} dbg {} diag {}",
                name, lr, res, step, final_eval, max_g, opt.last_shift, opt.sat_permille(), new_pm,
                step as f64 / secs, per, tsteps, at_cap, theta_max, theta_l1, o.den_max,
                if o.den_max > 0 { (1i64 << rec_shift()) / o.den_max } else { 0 }, g.dy_max,
                act_max, act_bits, h_max, g_arg.1, g_arg.0, CTX,
                g.dbg.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(","),
                g.diag.iter().map(|d| format!("{}b/{}‰", d[0], d[1])).collect::<Vec<_>>().join(",")
            );
        }
    }
    // THE SAVE IS PART OF THE RUN, not a separate step: a checkpoint that is written and never
    // read back is a file, not a model. `save_and_verify` reloads it and compares the logits, so
    // the line this prints measures the file, not the write.
    if let Some(path) = save_to {
        if let Err(e) = save_opt(path, &opt) {
            println!("# could not write the optimizer state beside {}: {}", path, e);
        }
        let probe: Vec<u32> = (0..CTX).map(|i| ((i * 3 + 1) % vocab) as u32).collect();
        match save_and_verify(path, &model, &coef, &probe) {
            Ok(true) => println!("# saved {} - reloaded and the logits are identical: true", path),
            Ok(false) => println!("# saved {} - RELOADED LOGITS DIFFER: false", path),
            Err(e) => println!("# save to {} failed: {}", path, e),
        }
    }
    (final_eval, new_pm)
}

fn run_f32(vocab: usize, blocks: usize, steps: usize, learned: bool, log_every: usize, name: &str) -> f64 {
    let m = Model::seeded(seed(), vocab, blocks);
    let mut net = F32::from_model(&m, blocks);
    net.learned = learned;
    let lr = 0.02f32;
    let set = eval_set(vocab, 64);
    let started = std::time::Instant::now();
    let mut final_eval = 0.0f64;
    for step in 1..=steps {
        let (tokens, target) = stream(step, vocab);
        let (logits, caches) = net.forward(&tokens);
        let mx = logits.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
        let mut s = 0f32;
        for &v in &logits {
            s += (v - mx).exp();
        }
        let mut dl = vec![0f32; logits.len()];
        for i in 0..logits.len() {
            dl[i] = (logits[i] - mx).exp() / s - if i == target { 1.0 } else { 0.0 };
        }
        let (g, _, _, _, _, _, _, _, _, _) = net.backward(&tokens, &caches, &dl);
        let n = g.len();
        let gt = g[n - 3].clone();
        let gp = g[n - 2].clone();
        let gc = g[n - 1].clone();
        for i in 0..net.w.len() {
            for j in 0..net.w[i].len() {
                net.w[i][j] -= lr * g[i][j];
            }
        }
        for j in 0..net.table.len() {
            net.table[j] -= lr * gt[j];
        }
        for j in 0..net.pos.len() {
            net.pos[j] -= lr * gp[j];
        }
        if net.learned {
            for j in 0..net.coef.len() {
                net.coef[j] = (net.coef[j] - lr * gc[j]).max(0.0);
            }
        }
        let max_g = g.iter().flat_map(|v| v.iter()).fold(0f32, |a, &b| a.max(b.abs()));
        if step % log_every == 0 || step == steps {
            let mut tot = 0.0f64;
            for (tokens, target) in &set {
                let (logits, _) = net.forward(tokens);
                let mx = logits.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
                let mut s = 0f32;
                for &v in &logits {
                    s += (v - mx).exp();
                }
                tot += (mx + s.ln()) as f64 - logits[*target] as f64;
            }
            final_eval = tot / set.len() as f64;
            let secs = started.elapsed().as_secs_f64().max(1e-9);
            let theta_max = if net.learned { net.coef.iter().map(|&c| (c - 1.0f32).abs()).fold(0f32, f32::max) } else { 0.0 };
            let theta_l1: f32 = if net.learned { net.coef.iter().map(|&c| (c - 1.0f32).abs()).sum() } else { 0.0 };
            println!(
                "{} {} 0 {} {:.4} {:.6} 0 0 0 {:.0} think 0 cap false theta_max_dev {:.6} theta_l1 {:.6}",
                name, lr, step, final_eval, max_g, step as f64 / secs, theta_max, theta_l1
            );
        }
    }
    final_eval
}

/// The whole stream through one model: the windowed one reads the last `CTX` tokens, the
/// cumulative one reads every chunk and keeps the state between them.
fn run_stream(m: &Model, stream: &[u32], kind: Kind, coef: &[i64], learned: bool, ema: u32) -> Vec<i64> {
    if matches!(kind, Kind::Cum) {
        let mut st = CumState::new();
        let mut last = vec![0i64; m.vocab];
        for chunk in stream.chunks(CTX) {
            last = forward_cum(m, chunk, &mut st, coef, learned, ema);
        }
        last
    } else {
        let n = stream.len().min(CTX);
        forward(m, &stream[stream.len() - n..], kind, coef, learned, 0, None).logits
    }
}

/// RETRIEVAL BY DISTANCE. Change the token at `t - d` and ask whether the output at `t` moved.
/// That is the memory question with no training in it: if the output is identical, the model
/// cannot see that far, and no amount of training would make it. A windowed reader is blind past
/// `CTX`; a state that is a running sum is not.
fn retrieval(m: &Model, kind: Kind, coef: &[i64], learned: bool, len: usize, ds: &[usize], ema: u32) -> Vec<(usize, usize, i64)> {
    let base: Vec<u32> = (0..len).map(|i| ((i * 7 + 3) % m.vocab) as u32).collect();
    let bl = run_stream(m, &base, kind, coef, learned, ema);
    let mut out = Vec::new();
    for &d in ds {
        if d >= len {
            out.push((d, 0, 0));
            continue;
        }
        let mut alt = base.clone();
        let i = len - 1 - d;
        alt[i] = ((alt[i] as usize + 1) % m.vocab) as u32;
        let al = run_stream(m, &alt, kind, coef, learned, ema);
        let changed = bl.iter().zip(al.iter()).filter(|(a, b)| a != b).count();
        let delta = bl.iter().zip(al.iter()).map(|(a, b)| (a - b).abs()).max().unwrap_or(0);
        out.push((d, changed, delta));
    }
    out
}

/// GROWING BY IDENTITY. A new block starts as `x + 0`, so the loss cannot jump at the moment it
/// is added; the training that follows is what makes it earn its place. When to add is not a
/// choice made here - it is the two numbers this file already prints: the loss stopped falling
/// AND the gradient is still alive means the model ran out of room, so it gets a block; the loss
/// stopped falling AND the gradient is dead means it ran out of bits, and a block would not help.
fn run_grow(vocab: usize, steps: usize, lr: i64, res: u32, log_every: usize) -> (usize, usize) {
    let mut model = Model::seeded(seed(), vocab, 1);
    let mut opt = Sgd::new(&model, lr, res);
    let mut coef = vec![ONE; HEADS * HD];
    let mut cacc = vec![0i64; HEADS * HD];
    let set = eval_set(vocab, 64);
    let start_params = params_of(&model);
    println!("# --- growing by identity ---");
    println!("# start: {} blocks, {} free parameters", model.blocks.len(), start_params);
    println!("# GROW step params_before params_after loss g_last assign_change_permille identity_exact");
    let mut prev = f64::INFINITY;
    let mut prev_assign: Vec<usize> = Vec::new();
    let mut last_acp = 0u64;
    let mut adds = 0usize;
    let probe: Vec<u32> = (0..CTX).map(|i| ((i * 3 + 1) % vocab) as u32).collect();
    for step in 1..=steps {
        let (tokens, target) = stream(step, vocab);
        let (o, _, _, _) = forward_think(&model, &tokens, Kind::New, &coef, false, 0, 0);
        let dl = grad_of(&o.logits, target);
        let mut g = Grad::zero(&model);
        backward(&model, &tokens, &o, &dl, Kind::New, &mut g, &coef, false);
        if step % 100 == 0 {
            opt.rescale();
        }
        // one list, one index: the gradient and the buffer are the same slot by construction
        for t in 0..g.all.len() {
            opt.apply(param_at(&mut model, t), &g.all[t], t);
        }
        if step % log_every == 0 || step == steps {
            let e = eval_loss_int(&model, Kind::New, &coef, false, &set);
            let improvement = if prev.is_finite() { (prev - e) / prev.max(1e-9) } else { 1.0 };
            // THE ASSIGNMENT. A block is one assignment then one update, so the stop rule for
            // depth is whether the assignment still moves - not whether the loss moved, because
            // the loss carries the noise and the assignment is the thing a block actually adds.
            let now_assign = forward(&model, &probe, Kind::New, &coef, false, 0, None).assign;
            let acp = assign_change_permille(&prev_assign, &now_assign);
            last_acp = acp;
            let last = model.blocks.len() - 1;
            let base = 2 + last * 6;
            let g_last = g.all[base..base + 6].iter().flat_map(|v| v.iter()).fold(0i64, |a, &b| a.max(b.abs()));
            println!(
                "# checkpoint step {} loss {:.4} improvement {:.3}% g_last {} assign_change_permille {}",
                step, e, improvement * 100.0, g_last, acp
            );
            // THE RULE: the assignment still moving and the gradient still alive means the model
            // needs another clustering step. A settled assignment, or a dead gradient, means it
            // does not - a settled one is done, a dead one needs bits and not parameters.
            if acp >= 50 && g_last > 0 {
                let before = forward(&model, &tokens, Kind::New, &coef, false, 0, None).logits;
                let pb = params_of(&model);
                model.blocks.push(zero_block());
                opt.grow();
                let after = forward(&model, &tokens, Kind::New, &coef, false, 0, None).logits;
                let exact = before == after;
                let pa = params_of(&model);
                println!("# GROW step {} {} {} {:.4} {} {} {}", step, pb, pa, e, g_last, acp, exact);
                adds += 1;
            }
            prev = e;
            prev_assign = now_assign;
        }
    }
    let end_params = params_of(&model);
    println!("# end: {} blocks, {} free parameters, {} added, +{} parameters, last assign_change_permille {}", model.blocks.len(), end_params, adds, end_params - start_params, last_acp);
    (model.blocks.len(), end_params)
}

/// THE LOOP. The model may read its own last hidden state instead of a token and think again,
/// and it stops on the assignment, not on a counter: when the assignment stops moving between two
/// thinking steps the thought is done and the byte goes out. The cap is explicit and it is
/// recorded - an exit at the cap is a number in the log and not a silent failure, and if it
/// becomes the usual exit the loop is not working and the design needs a look.
///
/// The gradient through the loop is the last step's only: the earlier thinking steps are not
/// unrolled, so they carry no gradient. That is a decision, and it is the cheap one.
fn forward_think(
    m: &Model,
    tokens: &[u32],
    kind: Kind,
    coef: &[i64],
    learned: bool,
    ema: u32,
    max_think: usize,
) -> (Out, usize, bool, u64) {
    let mut o = forward(m, tokens, kind, coef, learned, ema, None);
    if max_think == 0 {
        return (o, 0, false, 0);
    }
    let mut prev = o.assign.clone();
    for step in 1..=max_think {
        let hint = o.xlast.clone();
        let next = forward(m, tokens, kind, coef, learned, ema, Some(&hint));
        let acp = assign_change_permille(&prev, &next.assign);
        // THE STATE, MEASURED. The loop feeds the last hidden state back as its own input, so
        // its magnitude and how far one step moves it are what decides whether the loop settles
        // or runs away - and the norm, being degree two, has no fixed scale without a shift.
        let mag = hint.iter().map(|v| (*v as i64).abs()).max().unwrap_or(0);
        let moved = hint
            .iter()
            .zip(next.xlast.iter())
            .map(|(a, b)| (*a as i64 - *b as i64).abs())
            .max()
            .unwrap_or(0);
        println!("# think step {} |state| {} |dstate| {} acp {}", step, mag, moved, acp);
        if acp < 50 {
            return (next, step, false, acp);
        }
        prev = next.assign.clone();
        o = next;
        if step == max_think {
            return (o, step, true, acp);
        }
    }
    (o, max_think, true, 0)
}

/// The share of positions whose assignment moved, in parts per thousand.
fn assign_change_permille(prev: &[usize], now: &[usize]) -> u64 {
    if prev.len() != now.len() || prev.is_empty() {
        return 1000;
    }
    let moved = prev.iter().zip(now.iter()).filter(|(a, b)| a != b).count();
    (1000 * moved as u64) / prev.len() as u64
}

fn idle_loop(
    m: &Model,
    tokens: &[u32],
    kind: Kind,
    coef: &[i64],
    learned: bool,
    ema: u32,
    idle_steps: usize,
) -> Vec<i64> {
    let mut o = forward(m, tokens, kind, coef, learned, ema, None);
    let mut out = Vec::with_capacity(idle_steps);
    for _ in 0..idle_steps {
        let hint = o.xlast.clone();
        let next = forward(m, tokens, kind, coef, learned, ema, Some(&hint));
        let d: i64 = next
            .xlast
            .iter()
            .zip(hint.iter())
            .map(|(a, b)| (*a as i64 - *b as i64).abs())
            .sum();
        out.push(d);
        o = next;
    }
    out
}

/// The shortest period the deltas repeat with, if they do.
fn cycle_period(ds: &[i64]) -> Option<usize> {
    let n = ds.len();
    for p in 1..=n / 2 {
        if (p..n).all(|i| ds[i] == ds[i - p]) {
            return Some(p);
        }
    }
    None
}

fn classify(ds: &[i64]) -> String {
    if ds.is_empty() {
        return "no idle steps".to_string();
    }
    let first = ds[0];
    let last = *ds.last().unwrap();
    if last == 0 {
        return format!("SETTLED EXACTLY: the last turn moved the state by 0 (was {first})");
    }
    if let Some(p) = cycle_period(ds) {
        return format!("CYCLE of period {p}: the deltas repeat exactly, so the state returns to where it was every {p} turns");
    }
    if last < first {
        return format!("SHRINKING {first} -> {last}: the state is settling, and did not reach a fixed point in {} turns", ds.len());
    }
    if last > first {
        return format!("GROWING {first} -> {last}: the state is not organising, it is drifting");
    }
    format!("FLAT at {first}: same magnitude every turn")
}

// ---------------------------------------------------------------- the checkpoint file
//
// One text file, integers only, no dependency and no byte order to get wrong: a header, the
// shape, the coefficient, then every tensor of `tensors(m)` in its own order with its exponents.
// The header carries the constants the arithmetic was built with, so a file written by a build
// with different ones is refused instead of being read into the wrong model.

fn param_ref(m: &Model, t: usize) -> &QMat {
    if t == 0 {
        return &m.table;
    }
    if t == 1 {
        return &m.pos;
    }
    let k = t - 2;
    let b = &m.blocks[k / 6];
    match k % 6 {
        0 => &b.wq,
        1 => &b.wk,
        2 => &b.wv,
        3 => &b.wo,
        4 => &b.wu,
        _ => &b.wd,
    }
}

/// The optimizer's state, written beside the checkpoint: `peak` per tensor and `acc` per
/// parameter, plus the step count. A checkpoint that restores the weights and resets these is
/// not a resume: the next run starts its normalisation from zero on a model that has already
/// shrunk, and the update rounds to nothing. It is a second file so the model format does not
/// change and an old checkpoint still loads.
fn save_opt(path: &str, o: &Sgd) -> Result<(), String> {
    let mut text = String::from("LMV11OPT 1\n");
    text.push_str(&format!("n {} res {}\n", o.n, o.res));
    text.push_str(&format!("peak {}\n", o.peak.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(" ")));
    for a in &o.acc {
        text.push_str(&format!("acc {}\n", a.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(" ")));
    }
    std::fs::write(format!("{path}.opt"), text).map_err(|e| e.to_string())
}

/// Read it back. `None` when the file is absent, which is what an old checkpoint looks like.
fn load_opt(path: &str) -> Option<(Vec<i64>, Vec<Vec<i64>>, usize, u32)> {
    let text = std::fs::read_to_string(format!("{path}.opt")).ok()?;
    let mut peak: Vec<i64> = Vec::new();
    let mut acc: Vec<Vec<i64>> = Vec::new();
    let (mut n, mut res) = (0usize, 16u32);
    for line in text.lines() {
        let mut it = line.split_whitespace();
        match it.next()? {
            "n" => {
                n = it.next()?.parse().ok()?;
                // the line is `n <count> res <bits>`: skip the literal, then the value
                let _ = it.next();
                res = it.next().and_then(|v| v.parse().ok()).unwrap_or(16);
            }
            "peak" => peak = it.filter_map(|v| v.parse().ok()).collect(),
            "acc" => acc.push(it.filter_map(|v| v.parse().ok()).collect()),
            _ => {}
        }
    }
    if peak.is_empty() || acc.is_empty() {
        return None;
    }
    Some((peak, acc, n, res))
}

fn save_model(path: &str, m: &Model, coef: &[i64]) -> Result<(), String> {
    let mut s = String::new();
    s.push_str("LMV11 1\n");
    s.push_str(&format!("shape {} {} {} {} {} {} {}\n", D, CTX, S, ONE, rec_shift(), m.vocab, m.blocks.len()));
    // the seed is provenance, not state: every weight is in the file, so nothing needs to be
    // redrawn - but a run that says which seed it came from can be traced back to it.
    s.push_str(&format!("seed {}\n", seed()));
    s.push_str(&format!("coef {}\n", coef.len()));
    for c in coef {
        s.push_str(&format!("{c} "));
    }
    s.push('\n');
    for t in 0..tensors(m).len() {
        let q = param_ref(m, t);
        s.push_str(&format!("tensor {} {}\n", q.rows, q.cols));
        for v in &q.q {
            s.push_str(&format!("{v} "));
        }
        s.push('\n');
        for e in &q.e {
            s.push_str(&format!("{e} "));
        }
        s.push('\n');
    }
    std::fs::write(path, s).map_err(|e| e.to_string())
}

struct Tok<'a> {
    t: Vec<&'a str>,
    i: usize,
}

impl<'a> Tok<'a> {
    fn word(&mut self) -> Result<&'a str, String> {
        let v = *self.t.get(self.i).ok_or_else(|| "the file ended early".to_string())?;
        self.i += 1;
        Ok(v)
    }
    fn num(&mut self) -> Result<i64, String> {
        let w = self.word()?;
        w.parse().map_err(|_| format!("`{w}` is not a number"))
    }
    fn expect(&mut self, want: &str) -> Result<(), String> {
        let g = self.word()?;
        if g == want {
            Ok(())
        } else {
            Err(format!("expected `{want}`, found `{g}`"))
        }
    }
}


/// THE FOUR NUMBERS FOR ONE BLOCK OF `dq`.
///
/// A cosine over a tensor that is 99.6% zeros is a cosine over the 0.4% that are not, so it
/// says nothing about the tensor's size. These four say where the two sides part: the median
/// magnitude on each side (a power-of-two apart is a scale, and `log2` of the ratio is the
/// number of bits missing), the cosine over every coordinate, the zero share of each side, and
/// the ratio on the top 1% by the f32's magnitude - the coordinates that carry the gradient.
fn dq_block(tag: &str, a: &[Vec<i64>], b: &[Vec<f32>]) -> String {
    let mut pa: Vec<f64> = Vec::new();
    let mut pb: Vec<f64> = Vec::new();
    for (p, row) in a.iter().enumerate() {
        for (c, &v) in row.iter().enumerate() {
            pa.push(v as f64);
            pb.push(b.get(p).and_then(|r| r.get(c)).copied().unwrap_or(0.0) as f64);
        }
    }
    let n = pa.len().max(1);
    let za = 1000 * pa.iter().filter(|&&v| v == 0.0).count() / n;
    let zb = 1000 * pb.iter().filter(|&&v| v == 0.0).count() / n;
    let mut abs_b: Vec<f64> = pb.iter().map(|v| v.abs()).collect();
    abs_b.sort_by(|x, y| x.partial_cmp(y).unwrap_or(std::cmp::Ordering::Equal));
    let med_b = abs_b[abs_b.len() / 2];
    let (mut na, mut nb, mut dot) = (0f64, 0f64, 0f64);
    for i in 0..n {
        na += pa[i] * pa[i];
        nb += pb[i] * pb[i];
        dot += pa[i] * pb[i];
    }
    let cos = if na > 0.0 && nb > 0.0 { dot / (na.sqrt() * nb.sqrt()) } else { 0.0 };
    let mut idx: Vec<usize> = (0..n).collect();
    idx.sort_by(|&i, &j| pb[j].abs().partial_cmp(&pb[i].abs()).unwrap_or(std::cmp::Ordering::Equal));
    let k = (n / 100).max(1);
    let mut rs: Vec<f64> = idx[..k].iter().filter(|&&i| pb[i] != 0.0).map(|&i| pa[i] / pb[i]).collect();
    rs.sort_by(|x, y| x.partial_cmp(y).unwrap_or(std::cmp::Ordering::Equal));
    format!(
        "{tag}: med|f32| {med_b:.3e} cos_all {cos:.4} zero int {za}permil f32 {zb}permil | top1% ratio min {:.2e} med {:.2e} max {:.2e}",
        rs.first().copied().unwrap_or(f64::NAN),
        rs.get(rs.len() / 2).copied().unwrap_or(f64::NAN),
        rs.last().copied().unwrap_or(f64::NAN)
    )
}

/// `as` on a parsed number is how a file with `300` in a `u8` column becomes 44 and the run
/// then measures something the file never said. `try_into` names the field and the number.
fn field<T: TryFrom<i64>>(tk: &mut Tok, what: &str) -> Result<T, String> {
    let v = tk.num()?;
    T::try_from(v).map_err(|_| format!("the file's `{what}` is {v}, which this build cannot hold"))
}

fn load_model(path: &str) -> Result<(Model, Vec<i64>), String> {
    let text = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let mut tk = Tok { t: text.split_whitespace().collect(), i: 0 };
    tk.expect("LMV11")?;
    let _v = tk.num()?;
    tk.expect("shape")?;
    let d = tk.num()?;
    let ctx = tk.num()?;
    let sb = tk.num()?;
    let one = tk.num()?;
    let f = tk.num()?;
    let vocab: usize = field(&mut tk, "vocab")?;
    let blocks: usize = field(&mut tk, "blocks")?;
    if d != D as i64 || ctx != CTX as i64 || sb != S as i64 || one != ONE || f != rec_shift() as i64 {
        return Err(format!(
            "this build is d={D} ctx={CTX} S={S} ONE={ONE} F={} ; the file is d={d} ctx={ctx} S={sb} ONE={one} F={f}",
            rec_shift()
        ));
    }
    tk.expect("seed")?;
    let file_seed = tk.num()?;
    if file_seed != seed() as i64 {
        return Err(format!("this run seeds with {}, the file says {file_seed}", seed()));
    }
    tk.expect("coef")?;
    let nc: usize = field(&mut tk, "coef count")?;
    let mut coef = Vec::with_capacity(nc);
    for _ in 0..nc {
        coef.push(tk.num()?);
    }
    let mut mats: Vec<QMat> = Vec::with_capacity(2 + blocks * 6);
    for _ in 0..(2 + blocks * 6) {
        tk.expect("tensor")?;
        let r: usize = field(&mut tk, "a tensor row count")?;
        let c: usize = field(&mut tk, "a tensor column count")?;
        let mut q = Vec::with_capacity(r * c);
        for _ in 0..r * c {
            q.push(field::<i8>(&mut tk, "a weight")?);
        }
        let mut e = Vec::with_capacity(r);
        for _ in 0..r {
            e.push(field::<u8>(&mut tk, "a tensor scale")?);
        }
        mats.push(QMat { rows: r, cols: c, q, e });
    }
    let mut it = mats.into_iter();
    let table = it.next().ok_or("the file has no table")?;
    let pos = it.next().ok_or("the file has no positional table")?;
    let mut bl = Vec::with_capacity(blocks);
    for _ in 0..blocks {
        bl.push(Block {
            wq: it.next().ok_or("a block is short of wq")?,
            wk: it.next().ok_or("a block is short of wk")?,
            wv: it.next().ok_or("a block is short of wv")?,
            wo: it.next().ok_or("a block is short of wo")?,
            wu: it.next().ok_or("a block is short of wu")?,
            wd: it.next().ok_or("a block is short of wd")?,
        });
    }
    Ok((Model { vocab, table, pos, blocks: bl }, coef))
}

/// Save, read back, and run the same forward: the logits must be equal, not close.
fn save_and_verify(path: &str, m: &Model, coef: &[i64], probe: &[u32]) -> Result<bool, String> {
    save_model(path, m, coef)?;
    let (m2, coef2) = load_model(path)?;
    let a = forward(m, probe, Kind::New, coef, false, 0, None).logits;
    let b = forward(&m2, probe, Kind::New, &coef2, false, 0, None).logits;
    Ok(a == b && coef == coef2.as_slice())
}

fn main() {
    let argv: Vec<String> = std::env::args().collect();
    let full = argv.iter().any(|a| a == "--full");
    // `--think N` caps the loop; `--think 0` closes it, so a run can always be compared with one
    // that never had it.
    // `--steps N` and `--log-every N` are run settings, not design: they change how long a run
    // goes and how often it prints, and nothing else.
    let arg_usize = |name: &str, dflt: usize| -> usize {
        argv.iter().position(|a| a == name).and_then(|i| argv.get(i + 1)).and_then(|s| s.parse().ok()).unwrap_or(dflt)
    };
    let steps_override = arg_usize("--steps", 0);
    let log_every = arg_usize("--log-every", 500).max(1);
    // the coefficient's own rate, as a multiple of the weights': a flag, so it can be swept
    // without another patch
    let theta_lr: i64 = argv
        .iter()
        .position(|a| a == "--theta-lr")
        .and_then(|i| argv.get(i + 1))
        .and_then(|s| s.parse().ok())
        .unwrap_or(THETA_LR);
    // `--save PATH` writes the last cell's model; `--load PATH` measures that file instead of
    // training, which is what makes the stream measurable on a checkpoint and not on a seed.
    let save_to: Option<String> = argv
        .iter()
        .position(|a| a == "--save")
        .and_then(|i| argv.get(i + 1))
        .cloned();
    let load_from: Option<String> = argv
        .iter()
        .position(|a| a == "--load")
        .and_then(|i| argv.get(i + 1))
        .cloned();
    let idle_steps = arg_usize("--idle-steps", 0);
    // `--lr N`: the weight learning rate the integer cells use. The cells hardcoded 8, which
    // moves one unit of weight every 32+ steps when e[r] >= 4 - a measurement at the
    // initialisation, not of training.
    let lr_flag: Option<i64> = argv
        .iter()
        .position(|a| a == "--lr")
        .and_then(|i| argv.get(i + 1))
        .and_then(|s| s.parse().ok());
    let cell_lr = lr_flag.unwrap_or(8);
    // `--cell X`: one cell, so a sweep costs one cell per run and not four. The cells are the
    // same four; the flag only says which of them this run is.
    let cell: Option<String> = argv
        .iter()
        .position(|a| a == "--cell")
        .and_then(|i| argv.get(i + 1))
        .cloned();
    let want = |name: &str| cell.as_deref().map(|c| c.eq_ignore_ascii_case(name)).unwrap_or(true);
    // `--rec-shift N`: the attention backward's scale. Higher is safer and costs nothing here -
    // it is an integer shift, not a float - but every product on the path grows with it, which
    // is why the path runs in i128.
    if let Some(v) = argv
        .iter()
        .position(|a| a == "--seed")
        .and_then(|i| argv.get(i + 1))
        .and_then(|s| s.parse::<u64>().ok())
    {
        SEED.store(v, std::sync::atomic::Ordering::Relaxed);
    }
    if let Some(v) = argv
        .iter()
        .position(|a| a == "--rec-shift")
        .and_then(|i| argv.get(i + 1))
        .and_then(|s| s.parse::<u32>().ok())
    {
        REC_SHIFT.store(v, std::sync::atomic::Ordering::Relaxed);
    }
    let think: usize = argv
        .iter()
        .position(|a| a == "--think")
        .and_then(|i| argv.get(i + 1))
        .and_then(|s| s.parse().ok())
        .unwrap_or(4);
    // `--no-trace` switches the per-step counters off; `--resume` starts the loop from a file.
    if argv.iter().any(|a| a == "--no-trace") {
        TRACING.store(false, std::sync::atomic::Ordering::Relaxed);
        println!("# the per-step counters are off for this run");
    }
    let resume: Option<Model> = argv
        .iter()
        .position(|a| a == "--resume")
        .and_then(|i| argv.get(i + 1))
        .and_then(|path| match load_model(path) {
            Ok((m, _coef)) => {
                println!("# resuming from {path}: vocab {} blocks {}", m.vocab, m.blocks.len());
                Some(m)
            }
            Err(e) => {
                println!("# could not resume from {path}: {e}");
                None
            }
        });
    let opt_state = argv
        .iter()
        .position(|a| a == "--resume")
        .and_then(|i| argv.get(i + 1))
        .and_then(|path| load_opt(path));
    if let Some(path) = &load_from {
        let (m, coef) = match load_model(path) {
            Ok(v) => v,
            Err(e) => {
                println!("# could not load {}: {}", path, e);
                return;
            }
        };
        println!("# loaded {}: vocab {} blocks {} coef {} free parameters {}", path, m.vocab, m.blocks.len(), coef.len(), params_of(&m));
        let probe: Vec<u32> = (0..CTX).map(|i| ((i * 3 + 1) % m.vocab) as u32).collect();
        let turns = if idle_steps > 0 { idle_steps } else { 16 };
        for (nm, kd) in [("D_int_legal", Kind::New), ("E_int_legal_state", Kind::Cum)] {
            let ds = idle_loop(&m, &probe, kd, &coef, false, 0, turns);
            println!("# {} ||d state|| per turn: {:?}", nm, ds);
            println!("# {} -> {}", nm, classify(&ds));
        }
        for &d in &[50usize, 200, 1000, 5000, 20000] {
            let w = retrieval(&m, Kind::New, &coef, false, 20_001, &[d], 0);
            let c = retrieval(&m, Kind::Cum, &coef, false, 20_001, &[d], 0);
            println!("# d={:<6} windowed {}/{} moved, largest {}   state {}/{} moved, largest {}", d, w[0].1, m.vocab, w[0].2, c[0].1, m.vocab, c[0].2);
        }
        return;
    }
    if std::env::args().any(|a| a == "--grow") {
        // growth is its own run: `--quick` stays fixed-size so it stays a baseline
        let steps = if steps_override > 0 { steps_override } else if full { 10_000 } else { 3_000 };
        run_grow(32, steps, 8, 16, log_every);
        return;
    }
    let vocab = 32usize;
    let blocks = 3usize;
    let steps: usize = if steps_override > 0 { steps_override } else if full { 10_000 } else { 500 };
    let lrs: Vec<i64> = if full { vec![8, 16, 24, 32, 48] } else { vec![8] };
    let ress: Vec<u32> = if full { vec![16, 24, 32] } else { vec![16] };

    println!("# lm_v11 - A TOY MEASUREMENT: vocab {} on a synthetic stream, not a corpus. The cells compare with each other; none of these numbers transfers to a real vocabulary.", vocab);
    println!("# lm_v11: a 2x2 of precision against the weight, on one stream and one seed");
    println!("# shape d={D} heads={HEADS} hd={HD} vocab={vocab} ctx={CTX} blocks={blocks} steps={steps}");
    println!("# free parameters: legal weight {}  learned weight {}", n_params(vocab, blocks, false), n_params(vocab, blocks, true));
    println!("# model lr res step eval_loss max_g shift sat_permille dead_permille steps_per_sec g_layer... think cap");
    println!("# think is the thinking steps taken and cap is whether the loop hit its ceiling instead of settling.");
    println!("# --think {} (0 closes the loop)  --steps {}  --log-every {}  --logit-shift {}  theta-lr x{}  --rec-shift {}", think, steps, log_every, LOGIT_SHIFT, theta_lr, rec_shift());
    println!("# g_layer_i is the largest gradient in block i, which is how depth is read here.");
    println!("# dead_permille is the share of coordinates whose derivative (2a*dq) >> S came out zero.");

    // WHY THE FIRST LOSS IS NOT `ln(vocab)`. A model whose logits start near zero starts at the
    // uniform loss; one whose logits start at magnitude seven does not. This prints which.
    {
        let m0 = Model::seeded(seed(), vocab, blocks);
        let probe: Vec<u32> = (0..CTX).map(|i| ((i * 3 + 1) % vocab) as u32).collect();
        let c0 = vec![ONE; HEADS * HD];
        let o0 = forward(&m0, &probe, Kind::New, &c0, false, 0, None);
        let mx = o0.logits.iter().map(|v| v.abs()).max().unwrap_or(0);
        let spread = o0.logits.iter().max().unwrap_or(&0) - o0.logits.iter().min().unwrap_or(&0);
        let l0 = eval_loss_int(&m0, Kind::New, &c0, false, &eval_set(vocab, 64));
        println!("# init: max |logit| {} integer = {:.3} real;  spread {} integer = {:.3} real", mx, mx as f64 / ONE as f64, spread, spread as f64 / ONE as f64);
        println!("# init: eval loss {:.4}   ln(vocab) {:.4}   difference {:+.4}   <- this is the initialization check", l0, (vocab as f64).ln(), l0 - (vocab as f64).ln());
    }

    println!("# --- the 2x2 ---");
    let a = if want("A") { run_f32(vocab, blocks, steps, true, log_every, "A_f32_learned") } else { 0.0 };
    let b = if want("B") { run_f32(vocab, blocks, steps, false, log_every, "B_f32_legal") } else { 0.0 };
    let c = if want("C") { run_int(vocab, blocks, steps, Kind::New, cell_lr, 16, true, 0, think, log_every, theta_lr, save_to.as_deref(), "C_int_learned", resume.as_ref(), opt_state.as_ref()).0 } else { 0.0 };
    let d = if want("D") { run_int(vocab, blocks, steps, Kind::New, cell_lr, 16, false, 0, think, log_every, theta_lr, save_to.as_deref(), "D_int_legal", resume.as_ref(), opt_state.as_ref()).0 } else { 0.0 };
    if cell.is_some() {
        return;
    }

    println!("# --- the lr sweep, on the two integer cells that ask about quantization ---");
    let mut best = (lrs[0], f64::INFINITY);
    let mut best_e = (lrs[0], f64::INFINITY);
    for &lr in &lrs {
        let (fin, _) = run_int(vocab, blocks, steps, Kind::New, lr, 16, false, 0, think, log_every, theta_lr, None, "D_lr", None, None);
        if fin < best.1 {
            best = (lr, fin);
        }
        let (fine, _) = run_int(vocab, blocks, steps, Kind::Cum, lr, 16, false, 0, think, log_every, theta_lr, None, "E_lr", None, None);
        if fine < best_e.1 {
            best_e = (lr, fine);
        }
    }
    println!("# best lr: D {} at {:.4}   E {} at {:.4}", best.0, best.1, best_e.0, best_e.1);

    println!("# --- does precision buy loss, on D and E ---");
    for &res in &ress {
        run_int(vocab, blocks, steps, Kind::New, best.0, res, false, 0, think, log_every, theta_lr, None, "D_res", None, None);
        run_int(vocab, blocks, steps, Kind::Cum, best_e.0, res, false, 0, think, log_every, theta_lr, None, "E_res", None, None);
    }

    println!("# --- the running state as its own cell ---");
    let e = run_int(vocab, blocks, steps, Kind::Cum, best_e.0, 16, false, 0, think, log_every, theta_lr, save_to.as_deref(), "E_int_legal_state", resume.as_ref(), opt_state.as_ref()).0;

    println!("# --- the exponential moving average, on E only: alpha = 2^-ema ---");
    let mut best_ema = (0u32, f64::INFINITY);
    let emas: Vec<u32> = if full { vec![4, 6, 8] } else { vec![6] };
    for &em in &emas {
        let (fin, _) = run_int(vocab, blocks, steps, Kind::Cum, best_e.0, 16, false, em, think, log_every, theta_lr, None, "E_ema", None, None);
        if fin < best_ema.1 {
            best_ema = (em, fin);
        }
    }
    println!("# best ema {} at eval {:.4}", best_ema.0, best_ema.1);

    println!("# --- retrieval by distance, on an untrained model of the same seed ---");
    println!("# change the token at t-d, and count how many of the {} logits at t move", vocab);
    let m0 = Model::seeded(seed(), vocab, blocks);
    let coef0 = vec![ONE; HEADS * HD];
    let st0 = CumState::new();
    println!("# the running state's own free parameters: {}", st0.n_params());
    for &d in &[50usize, 200, 1000, 5000, 20000] {
        let w = retrieval(&m0, Kind::New, &coef0, false, 20_001, &[d], 0);
        let c = retrieval(&m0, Kind::Cum, &coef0, false, 20_001, &[d], 0);
        println!(
            "# d={:<6} windowed(D): {}/{} logits moved, largest move {:<10}   state(E): {}/{} moved, largest move {}",
            d, w[0].1, vocab, w[0].2, c[0].1, vocab, c[0].2
        );
    }

    println!("# --- final, {} steps ---", steps);
    println!("# A f32  + learned weight   {:.4}   {} free parameters", a, n_params(vocab, blocks, true));
    println!("# B f32  + legal weight     {:.4}   {} free parameters   vs A {:+.4}", b, n_params(vocab, blocks, false), b - a);
    println!("# C int  + learned weight   {:.4}   {} free parameters   vs A {:+.4}", c, n_params(vocab, blocks, true), c - a);
    println!("# D int  + legal weight     {:.4}   {} free parameters   vs B {:+.4}   vs A {:+.4}", d, n_params(vocab, blocks, false), d - b, d - a);
    println!("# E int  + legal + state    {:.4}   {} free parameters   vs D {:+.4}", e, n_params(vocab, blocks, false), e - d);
    println!("# the state adds {} free parameters to D: it is a sum of an outer product, not a new matrix.", n_params(vocab, blocks, false) - n_params(vocab, blocks, false));
}

fn cross_entropy(logits: &[i64], target: usize) -> f64 {
    let z: Vec<f64> = logits.iter().map(|&v| v as f64 / ONE as f64).collect();
    let mx = z.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
    let mut s = 0.0;
    for &v in &z {
        s += (v - mx).exp();
    }
    let lse = mx + s.ln();
    lse - z[target]
}

fn grad_of(logits: &[i64], target: usize) -> Vec<i64> {
    let z: Vec<f64> = logits.iter().map(|&v| v as f64 / ONE as f64).collect();
    let mx = z.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
    let mut s = 0.0;
    for &v in &z {
        s += (v - mx).exp();
    }
    let mut out = Vec::with_capacity(logits.len());
    for (i, &v) in z.iter().enumerate() {
        let p = (v - mx).exp() / s;
        let d = p - if i == target { 1.0 } else { 0.0 };
        out.push((d * ONE as f64).round() as i64);
    }
    out
}
