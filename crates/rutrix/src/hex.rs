//! The hex stack: four floors of seven hexagonal cells, one column straight through them.
//!
//! The shape is the user's, not the arithmetic's: four floors, each a hex flower of seven cells -
//! one in the centre and six around it - and cell `i` in floor `k` sits directly above cell `i` in
//! floor `k-1`. No offset, no rotation, no coarsening. Inside a floor a cell is next to its six
//! neighbours, which in a flower of seven means every cell is next to every other cell, so the
//! softmax a cell takes over the floor beneath it is over all seven of them.
//!
//! It is here, beside `model.rs` and not inside it: this is a different topology and it has to be
//! measured against the same corpus, the same window and the same step budget before anything is
//! decided about it.

use sigha_base::cell::{plan, CellRow, Segment};

/// The hex stack's kind in the cell table: one kind, so the plan is one segment and the hot loop
/// branches once for the whole stack, exactly as the readout does.
pub const HEX_CELL: u16 = 0x4845;

/// An edge packs the cell it points at and how far it is: the low sixteen bits are the cell, the
/// high sixteen the hexagonal distance from the cell that owns it. The distance is in the edge and
/// not in the loop, so a cell's neighbourhood is data the row owns rather than arithmetic in the
/// forward pass.
pub fn edge_of(cell: usize, apart: usize) -> u32 {
    ((apart as u32) << 16) | cell as u32
}

/// The half-range the query and key projections are drawn at, and the one number the score's initial
/// scale is set by. The rest of the stack is drawn at ±0.04, which leaves a raw score of order 1e-4:
/// a softmax handed inputs that flat has no gradient that would sharpen it, and every floor above
/// inherits the same near-mean output. Drawing these two tables wider is what puts the spread at
/// order one, and it is an initialisation and not a parameter: nothing is added and nothing is
/// learned. The value is measured, not guessed - see the QK line in the arm.
pub const SCORE_INIT: f32 = 3.0;

/// The most floors one stack may have: the arm that varies depth needs a bound, and a bound that
/// is a constant keeps the arrays off the heap.
pub const MAX_FLOORS: usize = 64;
/// Seven cells a floor: one centre and six around it.
pub const CELLS: usize = 7;
/// How many symbols one cell holds, one a lane. A cell is a place in the flower and a lane is an
/// offset inside it, and each offset has its own projection: the same symbol at the first position
/// of a cell and at the last is not the same evidence.
pub const LANES: usize = 9;

/// The symbols one window holds: a cell's lanes, over the flower.
pub const WINDOW: usize = CELLS * LANES;
/// How many floors a stack has by default: forty nine, the shape the user asked for - seven cells a
/// floor, forty nine floors - with the block count on top of that a separate number. Every floor
/// carries its own three projection matrices; they are not shared, so depth costs the square of the
/// width per floor and not only the cell parameters.
pub const FLOORS: usize = 7;

/// The hexagonal distance between two cells of one flower: 0 to itself, 1 to a neighbour, 2 across
/// the centre. A flower of seven has no distance above two.
pub fn distance(a: usize, b: usize) -> usize {
    if a == b {
        0
    } else if a == 0 || b == 0 {
        1
    } else {
        let apart = a.abs_diff(b);
        if apart == 3 { 2 } else { 1 }
    }
}

/// Where each table starts in the flat parameter vector, so the count of each one is a number a
/// reader can check rather than a claim.
#[derive(Clone, Copy)]
pub struct Layout {
    pub embed: usize,
    pub head: usize,
    pub cell: usize,
    pub wq: usize,
    pub wk: usize,
    pub wv: usize,
    pub bias: usize,
    /// The bucketed readout's two stages: a logit a bucket, then a logit a symbol inside the bucket.
    /// Thirty two buckets cut by training frequency, and eight slots a bucket, which covers the one
    /// hundred and fifty three symbols a text uses with room to spare. The loss counts both stages.
    /// One projection a lane: k matrices of D by D, shared across the cells and not one a cell.
    pub lane_w: usize,
    pub bucket_head: usize,
    pub within_head: usize,
    /// The pair's three tables, appended after everything else so the draws of the tables above
    /// them do not move and a run stays comparable to one without the pair.
    pub pair_a: usize,
    pub pair_b: usize,
    pub pair_u: usize,
    /// The linear state: a decay a dimension, and one gain. Two hundred and sixty five parameters,
    /// appended after the pair for the same reason the pair was appended - the draws above it stay
    /// where they were.
    pub state_decay: usize,
    pub state_gain: usize,
    pub total: usize,
}

/// How many buckets the readout cuts the alphabet into.
/// The alphabet: a byte is a symbol, and every byte value has a row whether the text uses it or
/// not. It lived in the old model; that file is gone and the hex owns it now.
pub const V: usize = 256;

pub const BUCKETS: usize = 32;
/// How many symbols a bucket may hold.
pub const PER_BUCKET: usize = 8;
/// The width of the factored pair in the readout: the two previous symbols, one row each,
/// multiplied lane by lane and read out through the target's row. It is the conjunction a single
/// symbol cannot make, and on the old model it was the component that carried the weight - half
/// the parameters and 0.181 bits, the gap widening as it trained.
pub const RANK: usize = 512;

impl Layout {
    pub fn new(d: usize, v: usize, floors: usize) -> Layout {
        let learned = floors.saturating_sub(1);
        let embed = 0;
        let head = embed + v * d;
        let cell = head + d * v;
        let wq = cell + learned * CELLS * d;
        let wk = wq + learned * d * d;
        let wv = wk + learned * d * d;
        let bias = wv + learned * d * d;
        let lane_w = bias + learned * 3;
        let bucket_head = lane_w + LANES * d * d;
        let within_head = bucket_head + d * BUCKETS;
        let pair_a = within_head + BUCKETS * PER_BUCKET * d;
        let pair_b = pair_a + v * RANK;
        let pair_u = pair_b + v * RANK;
        let state_decay = pair_u + v * RANK;
        let state_gain = state_decay + d;
        let total = state_gain + 1;
        Layout {
            embed,
            head,
            cell,
            wq,
            wk,
            wv,
            bias,
            lane_w,
            bucket_head,
            within_head,
            pair_a,
            pair_b,
            pair_u,
            state_decay,
            state_gain,
            total,
        }
    }
}

/// What the scores into a floor's softmax look like before the softmax: the smallest, the largest,
/// the mean and the spread across the seven cells, summed over the positions of a pass. A near
/// uniform entropy has two possible causes - scores that sit within a hair of each other, or scores
/// that spread and are divided flat - and these four numbers say which.
#[derive(Clone, Copy, Default)]
pub struct ScoreStat {
    pub min: f64,
    pub max: f64,
    pub mean: f64,
    pub spread: f64,
    pub count: f64,
    /// The mean size of the floor beneath (the state a floor is handed) and of the attention
    /// output it produces. Their ratio is the floor's gain: a floor whose output is a thousandth
    /// of what it was given passes the state through and adds nothing, whatever its softmax does.
    pub state: f64,
    pub attention: f64,
    /// The mean and the largest norm of a query and of a key, and the mean and the largest raw score
    /// `dot(q,k)/sqrt(D)` before the temperature and the bias: what the softmax is actually handed.
    pub query: f64,
    pub query_max: f64,
    pub key: f64,
    pub key_max: f64,
    pub raw: f64,
    pub raw_max: f64,
}

#[derive(Clone)]
pub struct Hex {
    pub d: usize,
    /// How many floors this stack has: the one variable an arm on depth changes.
    pub floors: usize,
    pub v: usize,
    pub layout: Layout,
    pub p: Vec<f32>,
    pub g: Vec<f32>,
    pub m: Vec<f32>,
    pub s: Vec<f32>,
    pub steps: usize,
    /// A multiplier on the score before the softmax. One is the shape as asked for; a larger one is
    /// the arm that asks whether the flatness is scale or pressure.
    /// The cells as rows in the one cell table, and the plan over them.
    pub rows: Vec<CellRow>,
    /// Every cell's stencil, packed as [`edge_of`] writes it.
    pub edges: Vec<u32>,
    pub segments: Vec<Segment>,
    /// Which bucket a symbol is in, and what each bucket holds. Cut by training frequency, so the
    /// first bucket holds the most common symbols and the last the rarest.
    pub bucket_of: Vec<u8>,
    pub members: Vec<Vec<u8>>,
    /// Whether the forward pass also records what its scores looked like before the softmax.
    pub collect: bool,
    /// The top floor's state after the last forward, before the readout. A counter that keys on the
    /// cell's state reads it here instead of running the stack a second time; it is state and not a
    /// gradient, so nothing in the training path changes.
    pub last_top: Vec<f32>,
    pub stats: Vec<ScoreStat>,
    /// Whether a cell adds the cell beneath it. Off, the softmax is the only route to the loss.
    pub residual: bool,
    /// Whether the readout carries the pair. An arm switch, on by default: a run with it off is
    /// the same weights and the same draws with the term left out, so the two differ in one thing.
    pub pair_on: bool,
    /// Whether the linear state is on. An arm switch, on by default, same reason as the pair's.
    pub state_on: bool,
}

/// A window's worth of activations and the softmax that made them, kept for the backward pass.
struct Trace {
    a: Vec<Vec<f32>>,
    weights: Vec<Vec<f32>>,
    queries: Vec<Vec<f32>>,
    keys: Vec<Vec<f32>>,
    values: Vec<Vec<f32>>,
}

impl Hex {
    pub fn new(seed: u64, d: usize, v: usize, floors: usize, order: &[u8]) -> Hex {
        let floors = floors.clamp(2, MAX_FLOORS);

        let layout = Layout::new(d, v, floors);
        let mut state = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let mut next = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((state >> 33) as f32 / (1u64 << 31) as f32 - 0.5) * 0.08
        };
        let mut p = vec![0f32; layout.total];
        for value in p.iter_mut() {
            *value = next();
        }
        // the per-cell parameters start at zero: a cell is a floor's own offset and not a random
        // vector on top of the floor it sits above
        for value in p[layout.cell..layout.wq].iter_mut() {
            *value = 0.0;
        }
        // the two tables the score is made of - and only those two: wv sits between wk and the bias
        // and scaling it too would multiply every floor's output by seventy, which over forty nine
        // floors is an overflow and not a wider score
        for value in p[layout.wq..layout.wv].iter_mut() {
            let draw = next();
            *value = draw / 0.04 * SCORE_INIT;
        }
        // the pair starts as small as every other table: three factors of a hair is a hair cubed,
        // so the term begins at nothing and has to grow. Drawn at the old model's scale instead it
        // began at order one, and the run diverged - train 8.8374 bits against uniform's 7.2566 at
        // two thousand steps, the model confidently wrong.
        for value in p[layout.pair_a..layout.state_decay].iter_mut() {
            *value = next();
        }
        // the state's decay sits at a half - a memory a few symbols long - and its gain at zero, so
        // a run begins at exactly the model without a state and the state has to earn its place
        for value in p[layout.state_decay..layout.state_gain].iter_mut() {
            *value = 0.5;
        }
        p[layout.state_gain] = 0.0;
        let total = layout.total;
        // the cells as rows: one row a cell, `rule` the floor it belongs to, and its edges the seven
        // cells of the floor beneath it - the flower, with the distance in the edge
        let mut rows = Vec::with_capacity(floors * CELLS);
        let mut edges = Vec::with_capacity(floors * CELLS * CELLS);
        for floor in 0..floors {
            for cell in 0..CELLS {
                let first_edge = edges.len() as u32;
                // every row carries the flower beneath it with the real hexagonal distance, the
                // bottom floor included: floor zero's row is the stencil the first attention reads,
                // and giving it a distance of zero for every slot flattened that floor's bias to a
                // single value - which moved the run by 0.008 bits and was found by rebuilding the
                // same run twice, not by reasoning about it
                for other in 0..CELLS {
                    edges.push(edge_of(other, distance(cell, other)));
                }
                rows.push(CellRow {
                    kind: HEX_CELL,
                    table: 1,
                    rule: floor as u8,
                    first_edge,
                    edge_count: CELLS as u32,
                });
            }
        }
        let segments = plan(&rows);
        // the buckets: the symbols in training frequency order, cut into BUCKETS runs of at most
        // PER_BUCKET. A symbol the order does not name has no bucket and is never a target.
        let mut bucket_of = vec![u8::MAX; v];
        let mut members: Vec<Vec<u8>> = Vec::with_capacity(BUCKETS);
        let per = order.len().div_ceil(BUCKETS).clamp(1, PER_BUCKET);
        for (index, run) in order.chunks(per).enumerate() {
            if index >= BUCKETS {
                break;
            }
            for symbol in run {
                bucket_of[usize::from(*symbol)] = index as u8;
            }
            members.push(run.to_vec());
        }
        let learned = floors - 1;
        Hex { d, floors, v, layout, rows, edges, segments, bucket_of, members, g: vec![0f32; total], m: vec![0f32; total], s: vec![0f32; total], p, steps: 0, collect: false, last_top: Vec::new(), stats: vec![ScoreStat::default(); learned], residual: true, pair_on: std::env::var("PAIR").map(|v| v != "0").unwrap_or(true), state_on: std::env::var("STATE").map(|v| v != "0").unwrap_or(true) }
    }

    /// The symbols as the bottom floor: the newest in the centre, the six before it around it.
    fn floor_zero(&self, symbols: &[u8]) -> Vec<f32> {
        let d = self.d;
        let mut a = vec![0f32; CELLS * d];
        for cell in 0..CELLS {
            for lane in 0..LANES {
                let symbol = usize::from(symbols[cell * LANES + lane]);
                let offset = self.layout.lane_w + lane * d * d;
                for out in 0..d {
                    let mut sum = 0f32;
                    for inp in 0..d {
                        sum += self.p[offset + out * d + inp] * self.p[self.layout.embed + symbol * d + inp];
                    }
                    a[cell * d + out] += sum;
                }
            }
        }
        a
    }

    /// One window through the stack: the loss of the symbol after it, in bits, and the mean entropy
    /// of the softmax each cell takes over the floor beneath it, in bits.
    pub fn loss_and_grad(&mut self, symbols: &[u8], target: u8) -> (f64, Vec<f64>) {
        let d = self.d;
        let root = (d as f32).sqrt();
        self.g.iter_mut().for_each(|value| *value = 0.0);
        let mut trace = Trace { a: Vec::new(), weights: Vec::new(), queries: Vec::new(), keys: Vec::new(), values: Vec::new() };
        trace.a.push(self.floor_zero(symbols));
        let learned = self.floors - 1;
        let mut entropy = vec![0f64; learned];
        for k in 0..learned {
            let below = &trace.a[k];
            let wq = self.layout.wq + k * d * d;
            let wk = self.layout.wk + k * d * d;
            let wv = self.layout.wv + k * d * d;
            let bias = self.layout.bias + k * 3;
            let mut keys = vec![0f32; CELLS * d];
            let mut values = vec![0f32; CELLS * d];
            for j in 0..CELLS {
                for out in 0..d {
                    let mut sum = 0f32;
                    for (inp, value) in below[j * d..j * d + d].iter().enumerate() {
                        sum += self.p[wk + out * d + inp] * value;
                    }
                    keys[j * d + out] = sum;
                    let mut sum = 0f32;
                    for (inp, value) in below[j * d..j * d + d].iter().enumerate() {
                        sum += self.p[wv + out * d + inp] * value;
                    }
                    values[j * d + out] = sum;
                }
            }
            let mut queries = vec![0f32; CELLS * d];
            for i in 0..CELLS {
                for out in 0..d {
                    let mut sum = 0f32;
                    for (inp, value) in below[i * d..i * d + d].iter().enumerate() {
                        sum += self.p[wq + out * d + inp] * value;
                    }
                    queries[i * d + out] = sum;
                }
            }
            if self.collect {
                for cell in 0..CELLS {
                    let mut qn = 0f32;
                    let mut kn = 0f32;
                    for lane in 0..d {
                        qn += queries[cell * d + lane] * queries[cell * d + lane];
                        kn += keys[cell * d + lane] * keys[cell * d + lane];
                    }
                    let stat = &mut self.stats[k];
                    stat.query += f64::from(qn.sqrt());
                    stat.query_max = stat.query_max.max(f64::from(qn.sqrt()));
                    stat.key += f64::from(kn.sqrt());
                    stat.key_max = stat.key_max.max(f64::from(kn.sqrt()));
                }
            }
            let mut weights = vec![0f32; CELLS * CELLS];
            let mut above = vec![0f32; CELLS * d];
            for i in 0..CELLS {
                let row = &self.rows[k * CELLS + i];
                let stencil = &self.edges[row.first_edge as usize..][..row.edge_count as usize];
                let mut scores = [0f32; CELLS];
                for (slot, edge) in stencil.iter().enumerate() {
                    let j = (*edge & 0xFFFF) as usize;
                    let apart = (*edge >> 16) as usize;
                    let mut dot = 0f32;
                    for lane in 0..d {
                        dot += queries[i * d + lane] * keys[j * d + lane];
                    }
                    if self.collect {
                        let stat = &mut self.stats[k];
                        stat.raw += f64::from((dot / root).abs());
                        stat.raw_max = stat.raw_max.max(f64::from((dot / root).abs()));
                    }
                    scores[slot] = dot / root + self.p[bias + apart];
                }
                if self.collect {
                    let mut lo = f32::INFINITY;
                    let mut hi = f32::NEG_INFINITY;
                    let mut sum = 0f32;
                    for value in scores.iter().take(stencil.len()) {
                        lo = lo.min(*value);
                        hi = hi.max(*value);
                        sum += *value;
                    }
                    let stat = &mut self.stats[k];
                    stat.min += f64::from(lo);
                    stat.max += f64::from(hi);
                    stat.mean += f64::from(sum / stencil.len() as f32);
                    stat.spread += f64::from(hi - lo);
                    stat.count += 1.0;
                }
                let top = scores.iter().fold(f32::NEG_INFINITY, |a, b| a.max(*b));
                let mut total = 0f32;
                for score in scores.iter_mut() {
                    *score = (*score - top).exp();
                    total += *score;
                }
                let mut bits = 0f64;
                for j in 0..CELLS {
                    let weight = scores[j] / total;
                    weights[i * CELLS + j] = weight;
                    if weight > 0.0 {
                        bits -= f64::from(weight) * f64::from(weight).log2();
                    }
                }
                entropy[k] += bits;
                for lane in 0..d {
                    let mut sum = 0f32;
                    for (slot, edge) in stencil.iter().enumerate() {
                        let j = (*edge & 0xFFFF) as usize;
                        sum += weights[i * CELLS + slot] * values[j * d + lane];
                    }
                    if self.collect {
                        let stat = &mut self.stats[k];
                        stat.attention += f64::from(sum.abs());
                        stat.state += f64::from(below[i * d + lane].abs());
                    }
                    let carried = if self.residual { below[i * d + lane] } else { 0.0 };
                    above[i * d + lane] = sum + carried + self.p[self.layout.cell + k * CELLS * d + i * d + lane];
                }
            }
            trace.weights.push(weights);
            trace.queries.push(queries);
            trace.keys.push(keys);
            trace.values.push(values);
            trace.a.push(above);
        }
        // the readout, in two stages: a softmax over the buckets, then a softmax over the symbols
        // inside the bucket the target is in. The loss counts both, so a symbol is as unlikely as
        // its bucket and its place in it together. Thirty two buckets instead of two hundred and
        // fifty six rows: measured at 4.7646 bits against 5.0633 for the flat table.
        let mut top = trace.a[self.floors - 1].clone();
        self.last_top = trace.a[self.floors - 1].clone();
        // the state: a running sum of the window's embeddings in order, decayed a dimension at a
        // time, added to the top before the readout. The window is the lanes in order, so the state
        // sees the same sequence the cells do and nothing is reordered to make it fit.
        let mut run = vec![0f32; d];
        let mut runs: Vec<Vec<f32>> = Vec::with_capacity(WINDOW);
        if self.state_on {
            for symbol in symbols.iter() {
                let base = self.layout.embed + usize::from(*symbol) * d;
                for col in 0..d {
                    run[col] = self.p[self.layout.state_decay + col] * run[col] + self.p[base + col];
                }
                runs.push(run.clone());
            }
            let gain = self.p[self.layout.state_gain];
            for col in 0..d {
                top[col] += gain * run[col];
            }
        }
        let bucket = usize::from(self.bucket_of[usize::from(target)]);
        let members = &self.members[bucket];
        let mut bucket_logits = vec![0f32; self.members.len()];
        for (index, logit) in bucket_logits.iter_mut().enumerate() {
            let mut sum = 0f32;
            for lane in 0..d {
                sum += self.p[self.layout.bucket_head + lane * BUCKETS + index] * top[lane];
            }
            *logit = sum;
        }
        softmax(&mut bucket_logits);
        // the pair: the last two symbols of the window, each read through its own row, multiplied
        // lane by lane, and read out through the candidate's row. Every member of the bucket gets
        // its own term - a term only the target carried would be a boost the loss did not earn.
        let newer = usize::from(symbols[WINDOW - 1]);
        let older = usize::from(symbols[WINDOW - 2]);
        let mut within_logits = vec![0f32; members.len()];
        for (slot, symbol) in members.iter().enumerate() {
            let base = self.layout.within_head + (bucket * PER_BUCKET + slot) * d;
            let mut sum = 0f32;
            for lane in 0..d {
                sum += self.p[base + lane] * top[lane];
            }
            let row_u = self.layout.pair_u + usize::from(*symbol) * RANK;
            for lane in 0..if self.pair_on { RANK } else { 0 } {
                sum += self.p[row_u + lane]
                    * self.p[self.layout.pair_a + newer * RANK + lane]
                    * self.p[self.layout.pair_b + older * RANK + lane];
            }
            within_logits[slot] = sum;
        }
        softmax(&mut within_logits);
        let slot = members.iter().position(|symbol| *symbol == target).unwrap_or(0);
        let loss = -f64::from(bucket_logits[bucket].max(1e-12)).log2()
            - f64::from(within_logits[slot].max(1e-12)).log2();
        // the backward pass, in the same order the forward went
        let scale = 1.0 / std::f64::consts::LN_2;
        let mut d_bucket = bucket_logits.clone();
        d_bucket[bucket] -= 1.0;
        for value in d_bucket.iter_mut() {
            *value = (f64::from(*value) * scale) as f32;
        }
        let mut d_within = within_logits.clone();
        d_within[slot] -= 1.0;
        for value in d_within.iter_mut() {
            *value = (f64::from(*value) * scale) as f32;
        }
        let mut d_top = vec![0f32; d];
        for (index, grad) in d_bucket.iter().enumerate() {
            for lane in 0..d {
                self.g[self.layout.bucket_head + lane * BUCKETS + index] += grad * top[lane];
                d_top[lane] += self.p[self.layout.bucket_head + lane * BUCKETS + index] * grad;
            }
        }
        for (at, grad) in d_within.iter().enumerate() {
            let base = self.layout.within_head + (bucket * PER_BUCKET + at) * d;
            for lane in 0..d {
                self.g[base + lane] += grad * top[lane];
                d_top[lane] += self.p[base + lane] * grad;
            }
            let symbol = usize::from(members[at]);
            let row_u = self.layout.pair_u + symbol * RANK;
            for lane in 0..if self.pair_on { RANK } else { 0 } {
                let u = self.p[row_u + lane];
                let a = self.p[self.layout.pair_a + newer * RANK + lane];
                let b = self.p[self.layout.pair_b + older * RANK + lane];
                self.g[row_u + lane] += grad * a * b;
                self.g[self.layout.pair_a + newer * RANK + lane] += grad * u * b;
                self.g[self.layout.pair_b + older * RANK + lane] += grad * u * a;
            }
        }
        if self.state_on {
            let gain = self.p[self.layout.state_gain];
            let mut d_run = vec![0f32; d];
            for col in 0..d {
                self.g[self.layout.state_gain] += d_top[col] * runs[WINDOW - 1][col];
                d_run[col] = d_top[col] * gain;
            }
            for at in (0..WINDOW).rev() {
                let base = self.layout.embed + usize::from(symbols[at]) * d;
                for col in 0..d {
                    self.g[base + col] += d_run[col];
                    if at > 0 {
                        self.g[self.layout.state_decay + col] += d_run[col] * runs[at - 1][col];
                        d_run[col] *= self.p[self.layout.state_decay + col];
                    }
                }
            }
        }
        let mut d_a = vec![vec![0f32; CELLS * d]; self.floors];
        d_a[self.floors - 1][..d].copy_from_slice(&d_top);
        for k in (0..learned).rev() {
            let wq = self.layout.wq + k * d * d;
            let wk = self.layout.wk + k * d * d;
            let wv = self.layout.wv + k * d * d;
            let bias = self.layout.bias + k * 3;
            let weights = &trace.weights[k];
            let queries = &trace.queries[k];
            let keys = &trace.keys[k];
            let values = &trace.values[k];
            let below = &trace.a[k];
            let mut d_below = vec![0f32; CELLS * d];
            let mut d_queries = vec![0f32; CELLS * d];
            let mut d_keys = vec![0f32; CELLS * d];
            let mut d_values = vec![0f32; CELLS * d];
            for i in 0..CELLS {
                // the residual and the cell's own parameter take the gradient straight
                for lane in 0..d {
                    let grad = d_a[k + 1][i * d + lane];
                    if self.residual {
                        d_below[i * d + lane] += grad;
                    }
                    self.g[self.layout.cell + k * CELLS * d + i * d + lane] += grad;
                }
                let row = &self.rows[k * CELLS + i];
                let stencil = &self.edges[row.first_edge as usize..][..row.edge_count as usize];
                let mut d_weights = [0f32; CELLS];
                for (slot, edge) in stencil.iter().enumerate() {
                    let j = (*edge & 0xFFFF) as usize;
                    let mut dot = 0f32;
                    for lane in 0..d {
                        dot += d_a[k + 1][i * d + lane] * values[j * d + lane];
                    }
                    d_weights[slot] = dot;
                    let weight = weights[i * CELLS + slot];
                    for lane in 0..d {
                        d_values[j * d + lane] += weight * d_a[k + 1][i * d + lane];
                    }
                }
                let mut expected = 0f32;
                for slot in 0..stencil.len() {
                    expected += weights[i * CELLS + slot] * d_weights[slot];
                }
                for (slot, edge) in stencil.iter().enumerate() {
                    let j = (*edge & 0xFFFF) as usize;
                    let apart = (*edge >> 16) as usize;
                    let d_score = weights[i * CELLS + slot] * (d_weights[slot] - expected);
                    self.g[bias + apart] += d_score;
                    for lane in 0..d {
                        d_queries[i * d + lane] += d_score * keys[j * d + lane] / root;
                        d_keys[j * d + lane] += d_score * queries[i * d + lane] / root;
                    }
                }
            }
            for i in 0..CELLS {
                for out in 0..d {
                    let grad = d_queries[i * d + out];
                    for (inp, value) in below[i * d..i * d + d].iter().enumerate() {
                        self.g[wq + out * d + inp] += grad * value;
                    }
                }
            }
            for j in 0..CELLS {
                for out in 0..d {
                    let grad_k = d_keys[j * d + out];
                    let grad_v = d_values[j * d + out];
                    for (inp, value) in below[j * d..j * d + d].iter().enumerate() {
                        self.g[wk + out * d + inp] += grad_k * value;
                        self.g[wv + out * d + inp] += grad_v * value;
                    }
                }
            }
            // the floor beneath takes the key, the value and the query paths: a cell there is a key
            // and a value to every cell above it, and a query for its own row
            for j in 0..CELLS {
                for lane in 0..d {
                    let mut sum = 0f32;
                    for inp in 0..d {
                        sum += self.p[wq + inp * d + lane] * d_queries[j * d + inp];
                        sum += self.p[wk + inp * d + lane] * d_keys[j * d + inp];
                        sum += self.p[wv + inp * d + lane] * d_values[j * d + inp];
                    }
                    d_below[j * d + lane] += sum;
                }
            }
            d_a[k] = d_below;
        }
        // the bottom floor's gradient goes through the lane's projection and lands on the embedding
        // of the symbol that lane holds
        for cell in 0..CELLS {
            for lane in 0..LANES {
                let symbol = usize::from(symbols[cell * LANES + lane]);
                let offset = self.layout.lane_w + lane * d * d;
                for out in 0..d {
                    let grad = d_a[0][cell * d + out];
                    for inp in 0..d {
                        self.g[offset + out * d + inp] += grad * self.p[self.layout.embed + symbol * d + inp];
                        self.g[self.layout.embed + symbol * d + inp] += self.p[offset + out * d + inp] * grad;
                    }
                }
            }
        }
        for value in entropy.iter_mut() {
            *value /= CELLS as f64;
        }
        (loss, entropy)
    }

    /// Adam over the whole parameter vector, at the same schedule the trainer uses.
    pub fn apply(&mut self, lr: f32) {
        self.steps += 1;
        let t = self.steps as f32;
        let rate = lr * (1.0 - t / 2000.0 * 0.9).max(0.1);
        let b1 = 0.9f32;
        let b2 = 0.999f32;
        let fix1 = 1.0 - b1.powf(t);
        let fix2 = 1.0 - b2.powf(t);
        for i in 0..self.p.len() {
            let grad = self.g[i];
            self.m[i] = b1 * self.m[i] + (1.0 - b1) * grad;
            self.s[i] = b2 * self.s[i] + (1.0 - b2) * grad * grad;
            let m = self.m[i] / fix1;
            let s = self.s[i] / fix2;
            self.p[i] -= rate * m / (s.sqrt() + 1e-8);
        }
    }

    /// The loss on a set of positions of a stream, with no gradient and no update: the seven
    /// symbols before a position are its window and the position itself is the target. One clone of
    /// the model for the whole pass, so a thousand positions do not copy a thousand models.
    pub fn eval(&self, stream: &[u8], positions: &[usize]) -> (f64, Vec<f64>) {
        let mut probe = self.clone();
        let mut nll = 0f64;
        let mut entropy = vec![0f64; self.floors - 1];
        for position in positions {
            let (loss, bits) = probe.loss_and_grad(&stream[position - WINDOW..*position], stream[*position]);
            nll += loss;
            for k in 0..self.floors - 1 {
                entropy[k] += bits[k];
            }
        }
        let count = positions.len().max(1) as f64;
        for value in entropy.iter_mut() {
            *value /= count;
        }
        (nll / count, entropy)
    }

    /// The parameters, table by table, in the same words the current model's are counted in.
    pub fn breakdown(&self) -> String {
        let d = self.d;
        let v = self.v;
        let learned = self.floors - 1;
        format!(
            "floors {}|embed {}|head {}|cell {}|lane_w {}|pair {}|wq {}|wk {}|wv {}|bias {}|total {}",
            self.floors,
            v * d,
            d * v,
            learned * CELLS * d,
            LANES * d * d,
            3 * self.v * RANK,
            learned * d * d,
            learned * d * d,
            learned * d * d,
            learned * 3,
            self.p.len()
        )
    }
}

/// A softmax over a row of logits, in place.
fn softmax(row: &mut [f32]) {
    let peak = row.iter().fold(f32::NEG_INFINITY, |top, value| top.max(*value));
    let mut total = 0f32;
    for value in row.iter_mut() {
        *value = (*value - peak).exp();
        total += *value;
    }
    for value in row.iter_mut() {
        *value /= total;
    }
}
