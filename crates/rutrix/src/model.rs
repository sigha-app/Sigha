//! The model itself: the binary transformer, its forward, its readout, its checkpoint, and the
//! loop that generates from it.
//!
//! The trainer in `examples/train_binary_attn.rs` and the reader in `examples/chat.rs` are two
//! callers of this file and not two models: a second copy of the forward is a second number
//! nobody can compare, which is the reason the tree has one `Model`.

use std::sync::OnceLock;

use sigha_base::cell::{plan, CellRow, Segment};

pub const V: usize = 256;
// The model's width and the lookup table's rows. Written by `build.rs` from `RUTRIX_D` and
// `RUTRIX_SLOTS`, 256 and 512 when they are not set, so a wider model or a bigger table is a
// rebuild rather than an edit.
include!(concat!(env!("OUT_DIR"), "/dim.rs"));
pub const T: usize = 64;
pub const BATCH: usize = 8;
/// The width of the factored pair in the head. The trigram table on this alphabet is three and
/// a half million rows, so the conjunction is factored: two rows multiplied lane by lane and
/// read out. Five hundred and twelve lanes reach the table's own figure on the ground this was
/// measured on, and a thousand and twenty four goes back up because it starts to hold the text
/// instead of the function.
pub const RANK: usize = 512;

/// The readout's kind in the cell table: one kind, so the plan is one segment.
pub const READOUT: u16 = 0x5254;

/// The readout's cells, one row a symbol, and the plan over them.
///
/// The model has one kind of cell, so the plan is one segment and the hot loop branches once
/// for the whole readout and not once a symbol. The row's `first_edge` and `edge_count` are
/// the weights the symbol owns in the two flat arrays the readout reads: `D` in `head` and
/// `RANK` in `pair_u`, both contiguous per row, so a dense segment needs no index array.
pub fn readout_plan() -> &'static [Segment] {
    static PLAN: OnceLock<Vec<Segment>> = OnceLock::new();
    PLAN.get_or_init(|| {
        let rows: Vec<CellRow> = (0..V)
            .map(|symbol| CellRow {
                kind: READOUT,
                table: 1,
                rule: 0,
                first_edge: (symbol * (D + RANK)) as u32,
                edge_count: (D + RANK) as u32,
            })
            .collect();
        plan(&rows)
    })
}
pub const WORDS: usize = D / 64;
/// The mark at the head of every dump, and the order it was written in. A count would collide
/// with a dump that has no mark at all - the first word of the old layout was the moment, and a
/// run saved at step two would pass a check for order two - so the mark is eight bytes that no
/// moment can be: the letters, then the order.
///
/// The order is five now. Three was the dump the kv cache wrote, and a dump from before the
/// window's state carries no decay and no gain: read as if it did, every table after the head
/// shifts and the model answers plausibly with the wrong weights. Four carried the state and
/// not whether the run averaged it - a dump written that way is the same shape read back a
/// different way, and it answers differently with nothing to say so. A dump from another order
/// is refused rather than read.
pub const DUMP_MARK: u64 = 0x5255_5452_4958_0009;

/// How many bits one symbol is. Eight now: a symbol is a byte, so an Arabic letter costs two
/// positions of a window. Sixteen is the arm the user asked for - one letter, one position - and a
/// dump written with one width read as the other is a table read at the wrong stride, which is a
/// plausible wrong number rather than an error, so the width is written into the dump and a reader
/// whose width is not the dump's refuses it.
pub const SYMBOL_BITS: u8 = 8;

pub fn rand(state: &mut u64) -> f32 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*state >> 33) as f32 / (1u64 << 31) as f32) - 0.5
}

/// One attention block: two binary projections the gradient moves through a straight through sign,
/// the packed form they are read as, the scale on the popcount score, and a real gain on the mix.
pub struct Block {
    pub latent_q: Vec<f32>,
    pub latent_k: Vec<f32>,
    pub packed_q: Vec<u64>,
    pub packed_k: Vec<u64>,
    pub scale: f32,
    pub gain: f32,
    /// One real number a distance: what the score adds for a key that far behind the query. The
    /// popcount score is a function of the two tokens alone, so without this the window is a bag
    /// and the model can only be a bigram with a long window; with it the score can prefer a
    /// neighbour to a distant twin, which is the one thing a trigram has and a bigram has not.
    pub bias: [f32; T],
}

impl Block {
    pub fn new(seed: u64, gain: f32) -> Self {
        let mut state = seed;
        let mut fill = |n: usize| -> Vec<f32> { (0..n).map(|_| rand(&mut state)).collect() };
        let latent_q = fill(D * D);
        let latent_k = fill(D * D);
        let mut block = Block {
            latent_q,
            latent_k,
            packed_q: vec![0u64; D * WORDS],
            packed_k: vec![0u64; D * WORDS],
            // the scale on the popcount score. A match count is binomial, so its spread grows
            // with the square root of the width: the deviation of `2 * matches - D` is `sqrt(D)`,
            // and dividing by `D` leaves a spread of `1 / sqrt(D)` - a sixteenth of a softmax's
            // unit at this width, which is a uniform distribution to six percent either way. The
            // measured attention entropy was 4.697 bits against the uniform 4.70, and a model
            // that averages its window is a bigram with a long window.
            scale: 1.0 / (D as f32).sqrt(),
            bias: [0f32; T],
            gain,
        };
        block.repack();
        block
    }

    pub fn repack(&mut self) {
        for row in 0..D {
            for word in 0..WORDS {
                let mut q = 0u64;
                let mut k = 0u64;
                for bit in 0..64 {
                    if self.latent_q[row * D + word * 64 + bit] >= 0.0 {
                        q |= 1u64 << bit;
                    }
                    if self.latent_k[row * D + word * 64 + bit] >= 0.0 {
                        k |= 1u64 << bit;
                    }
                }
                self.packed_q[row * WORDS + word] = q;
                self.packed_k[row * WORDS + word] = k;
            }
        }
    }
}

/// The lookup's gradient at one position: one row, `p - target`, added once.
///
/// The table's entry is a row - the distribution over symbols at one context - so its gradient
/// is a row and not a row a column. The caller used to add it inside its column loop, where the
/// difference does not depend on the column, and the table took D times its gradient: a rate of
/// two hundred and fifty six wearing a gradient's name. The signature is the guard, because there
/// is no column here to loop over.
pub fn lookup_row(
    gradient: &mut [f32],
    context: usize,
    probs: &[f32],
    target: usize,
    teacher: Option<&[f32]>,
) {
    let base = context * V;
    for symbol in 0..V {
        let difference = match teacher {
            Some(row) => probs[symbol] - row[symbol],
            None => probs[symbol] - if symbol == target { 1.0 } else { 0.0 },
        };
        gradient[base + symbol] += difference;
    }
}

pub fn bit_sign(packed: &[u64], at: usize, row: usize) -> f32 {
    let word = row / 64;
    let bit = (packed[at * WORDS + word] >> (row % 64)) & 1;
    if bit == 1 { 1.0 } else { -1.0 }
}

pub fn pack_sign(values: &[f32], out: &mut [u64]) {
    for word in 0..WORDS {
        let mut bits = 0u64;
        for bit in 0..64 {
            if values[word * 64 + bit] >= 0.0 {
                bits |= 1u64 << bit;
            }
        }
        out[word] = bits;
    }
}

/// Which optional parts of the model are on.
///
/// The shape is written into the checkpoint, and [`Model::restore`] refuses a dump whose shape is
/// not the one it was asked to read. It used to come from the environment alone, so a dump written
/// with the pair on and read back with it off was the same weights read as a different model, with
/// nothing to say so - and the reader panicked somewhere later, in the middle of the tail, which is
/// the worst place to learn it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Shape {
    /// The triple lookup, a learned table on the last three symbols.
    pub lookup: bool,
    /// The factored pair in the head, read from the symbols.
    pub pair: bool,
    /// Which window the lookup reads.
    pub shift: bool,
    /// The linear state carried across the positions of one window.
    pub state: bool,
    /// The learned bias a distance, inside the attention score. On unless `NOBIAS` is set. It is
    /// the one term of a score that prices a distance rather than a content, so a run with it off
    /// asks what the scores are worth with no position in them at all.
    pub bias: bool,
}

impl Default for Shape {
    /// The shape a dump with no bits set names: nothing optional on, and the bias on, because the
    /// bias is the one term that was here before there was a switch for it.
    fn default() -> Shape {
        Shape { lookup: false, pair: false, shift: false, state: false, bias: true }
    }
}

impl Shape {
    /// The shape the environment asks for: `LOOKUP`, `PAIR` and `SHIFT`, each on when it is set.
    /// The lookup is on unless `NOLOOKUP` is set: it reads every symbol now, and on two seeds at
    /// seven hundred steps it was 0.065 and 0.070 lower on the held-out row than the table on the
    /// first eight, with a wider gap - a stronger model that memorises more, which is recorded
    /// rather than hidden. The switch stays so the eight-symbol table can still be measured.
    /// The shape as bits, for a dump's header.
    pub fn bits(self) -> u64 {
        // the bias's bit is written as the one that means off, not on. Every dump that predates
        // this switch has it clear, and every one of those dumps was written with the bias on, so
        // an old dump reads back as the model it is instead of being refused for a term it has
        u64::from(self.lookup)
            | u64::from(self.pair) << 1
            | u64::from(self.shift) << 2
            | u64::from(self.state) << 3
            | u64::from(!self.bias) << 4
    }

    /// The shape those bits name.
    pub fn from_bits(bits: u64) -> Shape {
        Shape {
            lookup: bits & 1 != 0,
            pair: bits & 2 != 0,
            shift: bits & 4 != 0,
            state: bits & 8 != 0,
            bias: bits & 16 == 0,
        }
    }

    /// The shape in words, for a refusal that names both sides.
    pub fn describe_bits(bits: u64) -> String {
        let on = |bit: u64, name: &str| if bits & bit != 0 { format!("{name} on") } else { format!("{name} off") };
        format!(
            "{}, {}, {}, {}, bias {}",
            on(1, "lookup"),
            on(2, "pair"),
            on(4, "shift"),
            on(8, "state"),
            if bits & 16 == 0 { "on" } else { "off" }
        )
    }

    pub fn from_env() -> Shape {
        Shape {
            lookup: std::env::var("NOLOOKUP").is_err(),
            pair: std::env::var("PAIR").is_ok(),
            shift: std::env::var("SHIFT").is_ok(),
            state: std::env::var("STATE").is_ok(),
            bias: std::env::var("NOBIAS").is_err(),
        }
    }
}

pub struct Model {
    pub embed: Vec<f32>,
    pub blocks: Vec<Block>,
    pub head: Vec<f32>,
    /// The triple lookup: a learned table on the last three symbols, five hundred and twelve
    /// contexts by every symbol, added to the readout. It is the control a
    /// conjunction is measured against - a table on three symbols cannot be a sum of separate
    /// reads, and if it learns the ground and a factored product does not, the product is what
    /// is wrong.
    pub lookup: Vec<f32>,
    pub lookup_on: bool,
    /// The factored pair, read from the symbols and not from the state: the state is one symbol,
    /// and anything read off it fails. `U * (A[s_p] * B[s_{p-1}])`, a product of two rows, which
    /// is a conjunction where a sum of them is a sum. Added to the readout, never in place of
    /// it, so a gain is the pair's and not the loss of the path that already worked.
    pub pair_a: Vec<f32>,
    pub pair_b: Vec<f32>,
    pub pair_u: Vec<f32>,
    pub pair_on: bool,
    /// The linear state: a per-lane decay on a running sum of the embeddings, carried across the
    /// positions of one window and added to the hidden state before the readout. Two hundred and
    /// fifty seven parameters against a block's hundred and thirty one thousand, and it is the
    /// only path in the model that carries a position the attention suppresses.
    pub state_decay: Vec<f32>,
    /// The state's gain. It starts at zero, so a run begins exactly at the model without a state
    /// and the state has to earn its place; without that the sum doubles the hidden state, the
    /// gradient back through it doubles with it, and the run diverges.
    pub state_gain: f32,
    pub state_on: bool,
    /// The learned bias a distance, inside the attention score. A dump has to carry this or a
    /// resumed `NOBIAS` run comes back with the term it was asked to drop.
    pub bias_on: bool,
    /// The state carried across windows: the run's last row. It rides in the dump so that a
    /// process that reopens it continues the state it had instead of starting at zero - without
    /// it "accumulating" is a word, because every process begins with no context and the model is
    /// a CLI that restarts.
    pub carry: Vec<f32>,
    /// The state as a running mean rather than a sum: the embedding enters with `1 - decay`, so
    /// the state's magnitude does not grow with the horizon and a long decay stays stable.
    pub state_ema: bool,
    /// Which window the lookup reads: the last three symbols, or the three the shifted corpus
    /// puts its function in.
    pub shift: bool,
}

pub type Forward = (Vec<f32>, Vec<Vec<f32>>, Vec<Vec<u64>>, Vec<Vec<u64>>, Vec<Vec<f32>>);

impl Model {
    pub fn new(seed: u64, shape: Shape) -> Self {
        let mut state = seed;
        let embed: Vec<f32> = (0..V * D).map(|_| rand(&mut state) * 1.0).collect();
        // the draw that used to land at col * V + symbol lands at symbol * D + col: the same
        // logical table, laid out so the readout walks a row instead of a column
        let head: Vec<f32> = {
            let mut table = vec![0f32; D * V];
            for index in 0..D * V {
                let col = index / V;
                let symbol = index % V;
                table[symbol * D + col] = rand(&mut state) * 1.0;
            }
            table
        };
        Model {
            embed,
            blocks: Vec::new(),
            head,
            lookup: vec![0f32; LOOKUP_SLOTS * V],
            lookup_on: shape.lookup,
            pair_a: (0..V * RANK).map(|_| rand(&mut state) * 1.0).collect(),
            pair_b: (0..V * RANK).map(|_| rand(&mut state) * 1.0).collect(),
            // the draw that used to land at lane * V + symbol now lands at symbol * RANK + lane,
            // so the logical table is the one the old order built and the numbers do not move
            pair_u: {
                let mut table = vec![0f32; RANK * V];
                for index in 0..RANK * V {
                    let lane = index / V;
                    let symbol = index % V;
                    table[symbol * RANK + lane] = rand(&mut state) * 1.0;
                }
                table
            },
            pair_on: shape.pair,
            shift: shape.shift,
            state_decay: vec![
                std::env::var("DECAY_INIT").ok().and_then(|v| v.parse().ok()).unwrap_or(0.5f32);
                D
            ],
            state_gain: 0.0,
            carry: vec![0f32; D],
            state_on: shape.state,
            bias_on: shape.bias,
            state_ema: std::env::var("EMA").is_ok(),
        }
    }

    pub fn add_block(&mut self, seed: u64) {
        // a later block starts small but not at nothing: at nothing its queries and keys get no
        // gradient at all, so it never learns, and the figure that moves is the head's alone
        let gain = if self.blocks.is_empty() { 1.0 } else { 0.1 };
        self.blocks.push(Block::new(seed, gain));
    }

    /// The forward: binary queries and keys, popcount scores, a real softmax, and the hidden state
    /// itself as the values. Every block is one attention pass over the window.
    pub fn forward(&self, tokens: &[u8], record: bool) -> Forward {
        let n = tokens.len();
        let mut h = vec![0f32; n * D];
        for (at, token) in tokens.iter().enumerate() {
            let base = usize::from(*token) * D;
            h[at * D..at * D + D].copy_from_slice(&self.embed[base..base + D]);
        }
        let mut inputs: Vec<Vec<f32>> = Vec::new();
        let mut queries: Vec<Vec<u64>> = Vec::new();
        let mut keys: Vec<Vec<u64>> = Vec::new();
        let mut weights: Vec<Vec<f32>> = Vec::new();
        for block in &self.blocks {
            let snapshot = h.clone();
            let mut q = vec![0u64; n * WORDS];
            let mut k = vec![0u64; n * WORDS];
            let mut projection = vec![0f32; D];
            for at in 0..n {
                for row in 0..D {
                    let mut sum = 0f32;
                    for col in 0..D {
                        sum += block.latent_q[row * D + col] * snapshot[at * D + col];
                    }
                    projection[row] = sum;
                }
                pack_sign(&projection, &mut q[at * WORDS..at * WORDS + WORDS]);
                for row in 0..D {
                    let mut sum = 0f32;
                    for col in 0..D {
                        sum += block.latent_k[row * D + col] * snapshot[at * D + col];
                    }
                    projection[row] = sum;
                }
                pack_sign(&projection, &mut k[at * WORDS..at * WORDS + WORDS]);
            }
            let mut att = vec![0f32; n * n];
            for at in 0..n {
                let mut total = 0f32;
                // `0..at`, not `0..=at`: a position that attends to itself spends its weight on
                // the symbol its own residual already carries, so the mix repeats the input
                // instead of adding context. The learned bias said so - it priced the distance
                // of zero at 0.748, the highest of the sixty four.
                for from in 0..at {
                    let mut matches = 0u32;
                    for word in 0..WORDS {
                        matches += (q[at * WORDS + word] ^ k[from * WORDS + word]).count_zeros();
                    }
                    let score = (2.0 * f32::from(matches as u16) - D as f32) * block.scale
                        + block.bias[at - from] * if self.bias_on { 1.0 } else { 0.0 };
                    att[at * n + from] = score;
                    total += score.exp();
                }
                for from in 0..at {
                    att[at * n + from] = att[at * n + from].exp() / total;
                }
            }
            let mut mixed = vec![0f32; n * D];
            for at in 0..n {
                for col in 0..D {
                    let mut sum = 0f32;
                    for from in 0..at {
                        sum += att[at * n + from] * snapshot[from * D + col];
                    }
                    mixed[at * D + col] = sum;
                }
            }
            for at in 0..n * D {
                h[at] += block.gain * mixed[at];
            }
            if record {
                inputs.push(snapshot);
                queries.push(q);
                keys.push(k);
                weights.push(att);
            }
        }
        if self.state_on {
            let mut run = vec![0f32; D];
            for at in 0..n {
                let token = usize::from(tokens[at]);
                for col in 0..D {
                    let weight = if self.state_ema {
                        1.0 - self.state_decay[col]
                    } else {
                        1.0
                    };
                    run[col] = self.state_decay[col] * run[col] + weight * self.embed[token * D + col];
                    h[at * D + col] += self.state_gain * run[col];
                }
            }
        }
        (h, inputs, queries, keys, weights)
    }

    /// The linear state at every position of a window, recomputed rather than carried: it is a
    /// function of the symbols and the embedding alone, so a backward pass that needs it can ask
    /// for it again and get the same numbers.
    pub fn state_run(&self, tokens: &[u8]) -> Vec<f32> {
        let n = tokens.len();
        let mut runs = vec![0f32; n * D];
        let mut run = vec![0f32; D];
        for at in 0..n {
            let token = usize::from(tokens[at]);
            for col in 0..D {
                let weight = if self.state_ema {
                    1.0 - self.state_decay[col]
                } else {
                    1.0
                };
                run[col] = self.state_decay[col] * run[col] + weight * self.embed[token * D + col];
                runs[at * D + col] = run[col];
            }
        }
        runs
    }

    /// The state a window starts from when the one before it is carried in.
    ///
    /// The window's own state starts at zero, so a symbol at the first position of a window has
    /// nothing behind it however long the text is. This starts it from `carry` instead: the same
    /// fold as [`Model::state_run`], with the run seeded rather than zeroed, so the last position
    /// of the window has the windows before it in its state and not only its own symbols.
    pub fn state_run_carry(&self, tokens: &[u8], carry: &[f32]) -> Vec<f32> {
        let n = tokens.len();
        let mut runs = vec![0f32; n * D];
        let mut run = vec![0f32; D];
        // an empty carry is the model's own: the state it stopped at, read back out of the dump,
        // so a window after a restart continues instead of starting from nothing
        let seed: &[f32] = if carry.is_empty() { &self.carry } else { carry };
        for (col, value) in run.iter_mut().enumerate() {
            *value = seed.get(col).copied().unwrap_or(0.0);
        }
        for at in 0..n {
            let token = usize::from(tokens[at]);
            for col in 0..D {
                let weight = if self.state_ema {
                    1.0 - self.state_decay[col]
                } else {
                    1.0
                };
                run[col] = self.state_decay[col] * run[col] + weight * self.embed[token * D + col];
                runs[at * D + col] = run[col];
            }
        }
        runs
    }

    
/// The readout at the last position only. The generation loop asks for one row and the
    /// whole window's rows cost sixty four times as much: the pair and the head are read per
    /// position, and no earlier row can answer for the last one.
    pub fn logits_last(&self, h: &[f32], tokens: &[u8]) -> Vec<f32> {
        let n = tokens.len();
        let at = n - 1;
        self.logits_position(&h[at * D..(at + 1) * D], tokens)
    }

    /// The same row, with the hidden state of the last position passed on its own and the window
    /// passed for the pair and the lookup, which read the last symbols and not the state.
    pub fn logits_position(&self, h: &[f32], tokens: &[u8]) -> Vec<f32> {
        const LANES: usize = 4;
        let at = tokens.len() - 1;
        let mut out = vec![0f32; V];
        let mut z = vec![0f32; RANK];
        if self.pair_on && at >= 1 {
            let one = usize::from(tokens[at]) * RANK;
            let two = usize::from(tokens[at - 1]) * RANK;
            for lane in 0..RANK {
                z[lane] = self.pair_a[one + lane] * self.pair_b[two + lane];
            }
        }
        let mut best = f32::NEG_INFINITY;
        // the three terms the symbol loop used to recompute: the scale, the shift, and the
        // context the lookup reads. None of them depends on the symbol.
        let scale = (D as f32).sqrt();
        let (back, middle, front) = if self.shift { (2, 3, 4) } else { (2, 1, 0) };
        let context = if self.lookup_on && at >= back.max(middle).max(front) {
            Some(
                lookup_key(tokens[at - back], tokens[at - middle], tokens[at - front]),
            )
        } else {
            None
        };
        // Four symbols at a time. Each symbol keeps its own accumulator and its own column
        // order, so every dot is summed in exactly the sequence it was summed in before; the
        // four chains just fill the pipeline that one chain leaves idle. The window is a
        // multiple of the lane count, so the tail below runs for nobody today and stays for
        // the shape the model may take.
        for segment in readout_plan() {
            if segment.kind != READOUT {
                continue;
            }
            let mut symbol = segment.start as usize;
            let end = segment.end as usize;
            while symbol + LANES <= end {
                let mut dots = [0f32; LANES];
                let rows: [&[f32]; LANES] = std::array::from_fn(|lane| {
                    let at = (symbol + lane) * D;
                    &self.head[at..at + D]
                });
                for col in 0..D {
                    let x = h[col];
                    for (dot, row) in dots.iter_mut().zip(rows.iter()) {
                        *dot += x * row[col];
                    }
                }
                for (lane, dot) in dots.iter().enumerate() {
                    let slot = symbol + lane;
                    let mut dot = dot / scale;
                    if let Some(context) = context {
                        dot += self.lookup[context * V + slot];
                    }
                    if self.pair_on && at >= 1 {
                        for rank in 0..RANK {
                            dot += self.pair_u[slot * RANK + rank] * z[rank];
                        }
                    }
                    out[slot] = dot;
                    if dot > best {
                        best = dot;
                    }
                }
                symbol += LANES;
            }
            for slot in symbol..end {
                let mut dot = 0f32;
                for col in 0..D {
                    dot += h[col] * self.head[slot * D + col];
                }
                dot /= scale;
                if let Some(context) = context {
                    dot += self.lookup[context * V + slot];
                }
                if self.pair_on && at >= 1 {
                    for rank in 0..RANK {
                        dot += self.pair_u[slot * RANK + rank] * z[rank];
                    }
                }
                out[slot] = dot;
                if dot > best {
                    best = dot;
                }
            }
        }
        let mut total = 0f32;
        for slot in out.iter_mut() {
            let value = (*slot - best).exp();
            *slot = value;
            total += value;
        }
        for slot in out.iter_mut() {
            *slot /= total;
        }
        out
    }

    pub fn logits(&self, h: &[f32], tokens: &[u8]) -> Vec<f32> {
        let n = tokens.len();
        let mut out = vec![0f32; n * V];
        // the pair's product does not depend on the symbol: `pair_a[one + lane] * pair_b[two + lane]`
        // is the same 512 numbers for every one of the 256 symbols, so it is computed once a
        // position and the symbol loop reads it. Two hundred and sixty two thousand multiplies a
        // position become a hundred and thirty one thousand, and the figure is the same.
        let mut z = vec![0f32; RANK];
        for at in 0..n {
            let mut best = f32::NEG_INFINITY;
            if self.pair_on && at >= 1 {
                let one = usize::from(tokens[at]) * RANK;
                let two = usize::from(tokens[at - 1]) * RANK;
                for lane in 0..RANK {
                    z[lane] = self.pair_a[one + lane] * self.pair_b[two + lane];
                }
            }
            for symbol in 0..V {
                let mut dot = 0f32;
                for col in 0..D {
                    dot += h[at * D + col] * self.head[symbol * D + col];
                }
                dot /= (D as f32).sqrt();
                if self.lookup_on {
                    let (back, middle, front) = if self.shift { (2, 3, 4) } else { (2, 1, 0) };
                    if at >= back.max(middle).max(front) {
                        let context = ((usize::from(tokens[at - back]) << 6)
                            | (usize::from(tokens[at - middle]) << 3)
                            | usize::from(tokens[at - front]))
                            & 511;
                        dot += self.lookup[context * V + symbol];
                    }
                }
                if self.pair_on && at >= 1 {
                    for lane in 0..RANK {
                        dot += self.pair_u[symbol * RANK + lane] * z[lane];
                    }
                }
                out[at * V + symbol] = dot;
                if dot > best {
                    best = dot;
                }
            }
            let mut total = 0f32;
            for symbol in 0..V {
                let value = (out[at * V + symbol] - best).exp();
                out[at * V + symbol] = value;
                total += value;
            }
            for symbol in 0..V {
                out[at * V + symbol] /= total;
            }
        }
        out
    }
}


/// The checkpoint: a flat little-endian dump of everything a resumed run needs, so a run split
/// across two calls is the same run as one that was never interrupted.
pub struct Moments<'a> {
    /// The gain's own two moments. They are not vectors, so they were left out of the dump and
    /// a resumed run restarted the gain's Adam at its first step.
    pub gain_m: f32,
    pub gain_v: f32,
    pub head_m: &'a [f32],
    pub head_v: &'a [f32],
    pub embed_m: &'a [f32],
    pub embed_v: &'a [f32],
    /// The pair's two moments, three tables each. They are not parameters, but a run that loses
    /// them restarts Adam on the widest tables in the model, and a run split across calls is then
    /// a different run from one that was never interrupted.
    pub pair_m: &'a [f32],
    pub pair_v: &'a [f32],
}

/// Write the model and its moments to `path`, and say whether the write happened.
///
/// The result is the write's own: a checkpoint that is not on disk is a run that
/// resumes from a model it does not have, and a caller that ignores the answer is a
/// caller that finds out three hours later. The signature carries the failure so the
/// compiler asks for a decision at every call site.
/// The counters a resumed run reads its first step from: which moment, the draw it continues, the
/// round, and the step. Four numbers that always travel together, so `save` takes them as one.
pub struct Progress {
    pub moment: usize,
    pub state: u64,
    pub round: usize,
    pub step: usize,
}

pub fn save(
    path: &str,
    model: &Model,
    alphabet: &[u32],
    moments: Moments<'_>,
    progress: Progress,
) -> std::io::Result<()> {
    let mut bytes: Vec<u8> = Vec::new();
    let put = |value: f32, bytes: &mut Vec<u8>| bytes.extend_from_slice(&value.to_le_bytes());
    let put_int = |value: u64, bytes: &mut Vec<u8>| bytes.extend_from_slice(&value.to_le_bytes());
    // the layout marker: a dump written before the pair table changed order reads back
    // transposed, and a transposed table is a different model with no warning at all
    put_int(DUMP_MARK, &mut bytes);
    put_int(progress.moment as u64, &mut bytes);
    put_int(progress.state, &mut bytes);
    put_int(progress.round as u64, &mut bytes);
    put_int(progress.step as u64, &mut bytes);
    put_int(u64::from(model.state_ema), &mut bytes);
    put_int(model.blocks.len() as u64, &mut bytes);
    put_int(alphabet.len() as u64, &mut bytes);
    // the shape, beside the mark: a reader with the wrong flags refuses this dump instead of
    // reading a different model out of the same weights
    put_int(
        Shape {
            lookup: model.lookup_on,
            pair: model.pair_on,
            shift: model.shift,
            state: model.state_on,
            bias: model.bias_on,
        }
        .bits(),
        &mut bytes,
    );
    // the width of one symbol, beside the shape: the same argument as the shape and the letters
    put_int(u64::from(SYMBOL_BITS), &mut bytes);
    put(moments.gain_m, &mut bytes);
    put(moments.gain_v, &mut bytes);
    for value in model.embed.iter() {
        put(*value, &mut bytes);
    }
    for value in model.head.iter() {
        put(*value, &mut bytes);
    }
    // the state's two hundred and fifty seven parameters, after the head and before the blocks
    for value in model.state_decay.iter() {
        put(*value, &mut bytes);
    }
    put(model.state_gain, &mut bytes);
    // the carried state, so reopening the dump continues where the last window stopped
    for value in model.carry.iter() {
        put(*value, &mut bytes);
    }
    // then the letters, as the code points themselves: a f32 holds a code point exactly, and the
    // count is in the header so a dump from before them is refused by the mark rather than read
    for token in alphabet.iter() {
        put(*token as f32, &mut bytes);
    }
    for block in &model.blocks {
        put(block.scale, &mut bytes);
        for value in block.bias {
            put(value, &mut bytes);
        }
        put(block.gain, &mut bytes);
        for value in block.latent_q.iter() {
            put(*value, &mut bytes);
        }
        for value in block.latent_k.iter() {
            put(*value, &mut bytes);
        }
    }
    // the lookup table rides in the dump too: without it a resumed control run restarts the
    // table at zero and measures a different model, which is the very trap this dump is for
    for value in model.lookup.iter() {
        put(*value, &mut bytes);
    }
    // the pair's three tables, in the same dump and the same order as everything else a model
    // carries: a parameter that is not here is a parameter that comes back at its seed, and a
    // resumed run is then a different model from the one that was saved
    for value in model.pair_a.iter() {
        put(*value, &mut bytes);
    }
    for value in model.pair_b.iter() {
        put(*value, &mut bytes);
    }
    for value in model.pair_u.iter() {
        put(*value, &mut bytes);
    }
    for value in moments.head_m.iter() {
        put(*value, &mut bytes);
    }
    for value in moments.head_v.iter() {
        put(*value, &mut bytes);
    }
    for value in moments.embed_m.iter() {
        put(*value, &mut bytes);
    }
    for value in moments.embed_v.iter() {
        put(*value, &mut bytes);
    }
    for value in moments.pair_m.iter() {
        put(*value, &mut bytes);
    }
    for value in moments.pair_v.iter() {
        put(*value, &mut bytes);
    }
    std::fs::write(path, bytes)
}

pub struct Saved {
    pub gain_m: f32,
    pub gain_v: f32,
    pub moment: usize,
    pub state: u64,
    pub round: usize,
    pub step: usize,
    pub blocks: usize,
    /// Whether the run averaged its state. Read from the dump, never from the environment:
    /// a checkpoint trained with the average on and read back with it off is the same weights
    /// read a different way, and it answers differently with nothing to say so.
    pub ema: bool,
    /// The shape the run was trained in, as bits: what the dump says it is.
    pub shape: u64,
    /// How many bits one symbol is in the run that wrote it.
    pub symbol_bits: u8,
    /// The letters the run was trained on, most common first. Without them a binary that talks
    /// has to read the corpus before it can turn text into symbols, which is the CLI problem in
    /// another coat: it restarts from the file every time.
    pub alphabet: Vec<u32>,
    pub values: Vec<f32>,
}

pub fn load(path: &str) -> Option<Saved> {
    let bytes = std::fs::read(path).ok()?;
    let mut at = 0usize;
    let take_float = |at: &mut usize| -> f32 {
        let mut window = [0u8; 4];
        window.copy_from_slice(&bytes[*at..*at + 4]);
        *at += 4;
        f32::from_le_bytes(window)
    };
    let take_int = |at: &mut usize| -> u64 {
        let mut window = [0u8; 8];
        window.copy_from_slice(&bytes[*at..*at + 8]);
        *at += 8;
        u64::from_le_bytes(window)
    };
    if take_int(&mut at) != DUMP_MARK {
        return None;
    }
    let moment = take_int(&mut at) as usize;
    let state = take_int(&mut at);
    let round = take_int(&mut at) as usize;
    let step = take_int(&mut at) as usize;
    let ema = take_int(&mut at) != 0;
    let blocks = take_int(&mut at) as usize;
    let letters = take_int(&mut at) as usize;
    let shape = take_int(&mut at);
    let symbol_bits = take_int(&mut at) as u8;
    let gain_m = take_float(&mut at);
    let gain_v = take_float(&mut at);
    let mut values = Vec::new();
    while at + 4 <= bytes.len() {
        values.push(f32::from_le_bytes(bytes[at..at + 4].try_into().ok()?));
        at += 4;
    }
    let alphabet = values
        .get(V * D + D * V + D + 1 + D..V * D + D * V + D + 1 + D + letters)
        .map(|slice| slice.iter().map(|value| *value as u32).collect())
        .unwrap_or_default();
    Some(Saved { gain_m, gain_v, moment, state, round, step, blocks, ema, shape, symbol_bits, alphabet, values })
}



impl Model {
    /// A model read back out of a checkpoint, in the order [`save`] wrote it.
    ///
    /// The shape is in the dump, and the one passed has to be the same: a checkpoint read back
    /// with the pair off is the same weights and a different model, so it is refused here rather
    /// than misread into a tail that does not line up.
    pub fn restore(saved: &Saved, shape: Shape) -> Model {
        assert!(
            saved.symbol_bits == SYMBOL_BITS,
            "the dump was written with {} bit symbols and this build reads {}: the tables would be read at the wrong stride, so it is refused",
            saved.symbol_bits,
            SYMBOL_BITS
        );
        assert!(
            saved.shape == shape.bits(),
            "the dump was written with {} and is being read with {}: the weights are the same and the model is not, so it is refused",
            Shape::describe_bits(saved.shape),
            Shape::describe_bits(shape.bits())
        );
        let mut at = 0usize;
        let embed = saved.values[at..at + V * D].to_vec();
        at += V * D;
        let head = saved.values[at..at + D * V].to_vec();
        at += D * V;
        let state_decay = saved.values[at..at + D].to_vec();
        at += D;
        let state_gain = saved.values[at];
        at += 1;
        let carry = saved.values[at..at + D].to_vec();
        at += D;
        at += saved.alphabet.len();
        let mut model = Model {
            embed,
            blocks: Vec::new(),
            head,
            lookup: vec![0f32; LOOKUP_SLOTS * V],
            lookup_on: shape.lookup,
            pair_a: Vec::new(),
            pair_b: Vec::new(),
            pair_u: Vec::new(),
            pair_on: shape.pair,
            shift: shape.shift,
            state_decay,
            state_gain,
            carry,
            state_on: shape.state,
            bias_on: shape.bias,
            state_ema: saved.ema,
        };
        for _ in 0..saved.blocks {
            model.add_block(1000 + model.blocks.len() as u64 + 1);
            let block = model.blocks.last_mut().expect("a block");
            // the order the dump writes: scale, one bias a distance, then the gain
            block.scale = saved.values[at];
            at += 1;
            for slot in block.bias.iter_mut() {
                *slot = saved.values[at];
                at += 1;
            }
            block.gain = saved.values[at];
            at += 1;
            for value in block.latent_q.iter_mut() {
                *value = saved.values[at];
                at += 1;
            }
            for value in block.latent_k.iter_mut() {
                *value = saved.values[at];
                at += 1;
            }
            block.repack();
        }
        model.lookup = saved.values[at..at + LOOKUP_SLOTS * V].to_vec();
        at += LOOKUP_SLOTS * V;
        model.pair_a = saved.values[at..at + V * RANK].to_vec();
        at += V * RANK;
        model.pair_b = saved.values[at..at + V * RANK].to_vec();
        at += V * RANK;
        model.pair_u = saved.values[at..at + RANK * V].to_vec();
        model
    }
}

/// Where the model's own weights end in a dump and the training moments begin.
fn weights_end(saved: &Saved) -> usize {
    V * D + D * V + D + 1 + D + saved.alphabet.len() + saved.blocks * (1 + 64 + 1 + 2 * D * D) + LOOKUP_SLOTS * V + 3 * V * RANK
}

/// The training moments a dump carries after the weights: the gain's two, then the head's and the
/// embedding's. A reader that only generates ignores them; a resumed run needs them or its Adam
/// starts again from zero.
/// The pair's two moments: the three tables of the first moment, then the three of the second, the
/// last thing a dump carries.
///
/// They were read off the end of the file by whoever needed them, which is a reader that cannot
/// say what it read: it takes the last six spans whatever they are. This one counts from where the
/// weights end, the way [`Model::restore`] counts, so a dump that grows something after the moments
/// is read wrong here loudly rather than quietly.
pub fn pair_moments(saved: &Saved) -> (Vec<f32>, Vec<f32>) {
    let span = 3 * V * RANK;
    let start = weights_end(saved) + 4 * D * V;
    (
        saved.values[start..start + span].to_vec(),
        saved.values[start + span..start + 2 * span].to_vec(),
    )
}

pub fn moments(saved: &Saved) -> (f32, f32, Vec<f32>, Vec<f32>, Vec<f32>, Vec<f32>) {
    let start = weights_end(saved);
    let mut at = start;
    let mut take = |count: usize| -> Vec<f32> {
        let slice = saved.values[at..at + count].to_vec();
        at += count;
        slice
    };
    let head_m = take(D * V);
    let head_v = take(D * V);
    let embed_m = take(V * D);
    let embed_v = take(V * D);
    (saved.gain_m, saved.gain_v, head_m, head_v, embed_m, embed_v)
}

/// The symbol a row of probabilities prefers.
pub fn argmax(row: &[f32]) -> u8 {
    let mut best = 0usize;
    let mut value = f32::NEG_INFINITY;
    for (symbol, probability) in row.iter().enumerate() {
        if *probability > value {
            value = *probability;
            best = symbol;
        }
    }
    best as u8
}

/// One draw from a row sharpened by a temperature: `p^(1/t)`, normalised, one number off the
/// same generator the weights were seeded with. At zero the row is not a distribution to draw
/// from, and the answer is the argmax.
pub fn sample(row: &[f32], temperature: f32, state: &mut u64) -> u8 {
    if temperature <= 0.0 {
        return argmax(row);
    }
    let mut weights = Vec::with_capacity(row.len());
    let mut total = 0f32;
    for probability in row {
        let weight = if *probability > 0.0 {
            f64::from(*probability).powf(1.0 / f64::from(temperature)) as f32
        } else {
            0.0
        };
        weights.push(weight);
        total += weight;
    }
    if !total.is_finite() || total <= 0.0 {
        return argmax(row);
    }
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    let draw = ((*state >> 33) as f32 / (1u64 << 31) as f32) * total;
    let mut sum = 0f32;
    for (symbol, weight) in weights.iter().enumerate() {
        sum += *weight;
        if draw <= sum {
            return symbol as u8;
        }
    }
    (weights.len() - 1) as u8
}

/// The text the model writes after a prompt: `length` symbols, each read off the last position of
/// a window of [`T`], with the window sliding as they come.
///
/// The same prompt, temperature and seed give the same bytes: the draw is one generator with one
/// state, and nothing here reads a clock.
pub fn generate(model: &Model, prompt: &[u8], length: usize, temperature: f32, seed: u64) -> Vec<u8> {
    let mut out = prompt.to_vec();
    let mut state = seed | 1;
    for _ in 0..length {
        let start = out.len().saturating_sub(T);
        let window = &out[start..];
        let (hidden, _, _, _, _) = model.forward(window, false);
        let probabilities = model.logits_last(&hidden, window);
        let row = &probabilities[..V];
        let symbol = sample(row, temperature, &mut state);
        out.push(symbol);
    }
    out
}

/// What the block has already seen: the packed key and the value row of every position in the
/// window, and how many positions have gone by. The window is the last `T`, so the cache drops
/// the oldest row rather than growing without bound.
pub struct Cache {
    keys: Vec<Vec<u64>>,
    values: Vec<Vec<f32>>,
    position: usize,
}

impl Cache {
    pub fn new(model: &Model) -> Self {
        Cache {
            keys: vec![Vec::new(); model.blocks.len()],
            values: vec![Vec::new(); model.blocks.len()],
            position: 0,
        }
    }

}

impl Model {
    /// One token through the block with the window it has already seen, instead of the whole
    /// window again. The arithmetic is the one `forward` does at the last position: the same
    /// packed comparison, the same bias by distance, the same mix of the values.
    pub fn forward_step(&self, cache: &mut Cache, token: u8) -> Vec<f32> {
        let mut h = vec![0f32; D];
        let base = usize::from(token) * D;
        h.copy_from_slice(&self.embed[base..base + D]);
        let mut projection = vec![0f32; D];
        for (index, block) in self.blocks.iter().enumerate() {
            let value = h.clone();
            let mut q = vec![0u64; WORDS];
            let mut k = vec![0u64; WORDS];
            for row in 0..D {
                let mut sum = 0f32;
                for col in 0..D {
                    sum += block.latent_q[row * D + col] * value[col];
                }
                projection[row] = sum;
            }
            pack_sign(&projection, &mut q);
            for row in 0..D {
                let mut sum = 0f32;
                for col in 0..D {
                    sum += block.latent_k[row * D + col] * value[col];
                }
                projection[row] = sum;
            }
            pack_sign(&projection, &mut k);
            cache.keys[index].extend_from_slice(&k);
            cache.values[index].extend_from_slice(&value);
            let len = cache.keys[index].len() / WORDS;
            let mut scores = vec![0f32; len];
            let mut total = 0f32;
            for slot in 0..len {
                let distance = len - 1 - slot;
                if distance == 0 {
                    continue;
                }
                let mut matches = 0u32;
                for word in 0..WORDS {
                    matches += (q[word] ^ cache.keys[index][slot * WORDS + word]).count_zeros();
                }
                let score = (2.0 * f32::from(matches as u16) - D as f32) * block.scale
                    + block.bias[distance] * if self.bias_on { 1.0 } else { 0.0 };
                scores[slot] = score;
                total += score.exp();
            }
            let mut mixed = vec![0f32; D];
            for slot in 0..len {
                if scores[slot] == 0.0 && total == 0.0 {
                    continue;
                }
                let weight = scores[slot].exp() / total;
                for col in 0..D {
                    mixed[col] += weight * cache.values[index][slot * D + col];
                }
            }
            for col in 0..D {
                h[col] += block.gain * mixed[col];
            }
            // T - 1, not T: the full forward's window holds T positions and the bias is indexed
            // by a distance of at most T - 1, so a cache that keeps T past rows reaches T
            if cache.keys[index].len() / WORDS > T - 1 {
                let drop = cache.keys[index].len() / WORDS - (T - 1);
                cache.keys[index].drain(..drop * WORDS);
                cache.values[index].drain(..drop * D);
            }
        }
        cache.position += 1;
        h
    }

    /// Generation through the cache: each token costs one position, not one window.
    pub fn generate_cached(&self, prompt: &[u8], length: usize, temperature: f32, seed: u64) -> Vec<u8> {
        let mut out = prompt.to_vec();
        let mut state = seed | 1;
        let mut cache = Cache::new(self);
        for token in prompt {
            self.forward_step(&mut cache, *token);
        }
        for _ in 0..length {
            let hidden = self.forward_step(&mut cache, *out.last().expect("a prompt"));
            let window = &out[out.len().saturating_sub(T)..];
            let row = self.logits_position(&hidden, window);
            let symbol = sample(&row, temperature, &mut state);
            out.push(symbol);
        }
        out
    }
}


    /// The lookup takes one row a position. The row is the distribution minus the target, so its
    /// sum is zero; added twice it is two rows and not one row two hundred and fifty six times,
    /// which is what the column loop did to it.
    #[test]
    fn the_lookup_row_is_added_once() {
        let mut gradient = vec![0f32; 512 * V];
        let mut probs = vec![0.5 / (V - 1) as f32; V];
        probs[7] = 0.5;
        lookup_row(&mut gradient, 39, &probs, 7, None);
        assert!((gradient[39 * V + 7] + 0.5).abs() < 1e-6, "the target's entry is {}", gradient[39 * V + 7]);
        let sum: f32 = gradient[39 * V..39 * V + V].iter().sum();
        assert!(sum.abs() < 1e-5, "the row sums to {sum}, which is not a distribution minus a point");
        // a second position at the same context is a second row, and no entry of the row is
        // touched more than once a position
        lookup_row(&mut gradient, 39, &probs, 7, None);
        assert!((gradient[39 * V + 7] + 1.0).abs() < 1e-6);
        let untouched: f32 = gradient[0..39 * V].iter().sum::<f32>()
            + gradient[40 * V..].iter().sum::<f32>();
        assert_eq!(untouched, 0.0, "another context's rows moved");
    }

/// A state folded into fewer columns, so that carrying it costs less than the window it came from.
///
/// The state is `D` columns and the window is `T` symbols, so a state carried as it is costs more
/// than the window when `D` is greater than `T` — which it is here. Folding groups of columns into
/// one keeps the direction each group points and drops the resolution inside it; `width` columns
/// out of `D` is a carry that costs `width` floats.
///
/// What it keeps is the group means, which is to say the average of each block of columns over the
/// window. What it loses is which column inside the block moved: two symbols that push different
/// columns of one block in opposite directions fold to the same value.
/// The slot the lookup table reads for three symbols.
///
/// The table is `LOOKUP_SLOTS` rows and the text uses far more distinct triples than that, so the
/// key has to mix all twenty four bits of the three symbols into the slot count. Packing them as
/// `(a << 6) | (b << 3) | c` does not: the shifts overlap, and masking to nine bits throws the
/// first symbol's upper five bits away, so on the training text 13,649 distinct triples landed in
/// 325 slots and the fullest slot held 483 of them. Multiplying each symbol by a different odd
/// constant and folding the top bits back down spreads the same triples over all 512 slots, with
/// the fullest holding 46.
/// Whether a figure can be reported at all. A run that prints the loss floor instead of failing
/// is a measurement that cannot fail: the NaN arrived a step earlier and nothing said so, and
/// every number after it inherits the silence. The check is a predicate so it can be tested
/// without ending the test runner.
pub fn reportable(value: f64) -> bool {
    value.is_finite() && (0.0..=64.0).contains(&value)
}

pub fn lookup_key(back: u8, middle: u8, front: u8) -> usize {
    let mut hash = (u32::from(back).wrapping_mul(0x9E37_79B1))
        ^ (u32::from(middle).wrapping_mul(0x85EB_CA77))
        ^ (u32::from(front).wrapping_mul(0xC2B2_AE3D));
    hash ^= hash >> 15;
    hash as usize % LOOKUP_SLOTS
}

pub fn summarize(state: &[f32], width: usize) -> Vec<f32> {
    if width == 0 || state.is_empty() {
        return Vec::new();
    }
    let width = width.min(state.len());
    let mut out = vec![0f32; width];
    for (index, value) in state.iter().enumerate() {
        let slot = index * width / state.len();
        out[slot] += value;
    }
    for (slot, value) in out.iter_mut().enumerate() {
        let first = slot * state.len() / width;
        let last = (slot + 1) * state.len() / width;
        let count = (last - first).max(1) as f32;
        *value /= count;
    }
    out
}


    /// A poisoned figure is refused, and the refusal is a value a test can read.
    #[test]
    fn a_poisoned_figure_is_not_reportable() {
        assert!(!reportable(f64::NAN), "a NaN is not a figure");
        assert!(!reportable(f64::INFINITY), "an infinity is not a figure");
        assert!(!reportable(f64::NEG_INFINITY));
        assert!(!reportable(-0.5), "bits cannot be negative");
        assert!(!reportable(64.1), "sixty four bits over a byte alphabet is not a measurement");
        assert!(reportable(3.3004));
        assert!(reportable(0.0));
    }

#[cfg(test)]
mod tests {
    use super::*;

    /// A model with no blocks: the embedding, the head, and the readout. It is the cheapest shape
    /// that still answers, and every figure below is about the loop and not about learning.
    fn flat() -> Model {
        Model::new(7, Shape::default())
    }

    /// The lookup read the first eight symbols and the backward filled only those, so a run with
    /// the table open to every symbol trained eight rows and measured a shape it never trained.
    /// This is the forward half: a row past the eighth has to move the logit of its own symbol.
    #[test]
    fn the_lookup_reads_a_row_past_the_eighth() {
        let mut model = Model::new(7, Shape { lookup: true, pair: false, shift: false, state: false, bias: true });
        let tokens = [1u8, 2, 3, 4];
        let (h, _, _, _, _) = model.forward(&tokens, false);
        let before = model.logits(&h, &tokens);
        let context = ((2usize << 6) | (3usize << 3) | 4usize) & 511;
        model.lookup[context * V + 24] = 6.0;
        let after = model.logits(&h, &tokens);
        let at = 3;
        assert!(
            after[at * V + 24] > before[at * V + 24] + 1e-3,
            "row 24 of the lookup did not reach its own symbol: {} against {}",
            after[at * V + 24],
            before[at * V + 24]
        );
    }

    /// The other half of the same bug: the dump and the restore have to carry the table at the
    /// width the model has, or a resumed run starts every row past the eighth at its seed.
    #[test]
    fn the_checkpoint_carries_a_row_past_the_eighth() {
        let mut model = Model::new(7, Shape { lookup: true, pair: false, shift: false, state: false, bias: true });
        let last = model.lookup.len() - 1;
        model.lookup[last] = 3.5;
        let path = std::env::temp_dir().join("rutrix-lookup-width.ckpt");
        let path = path.to_string_lossy().to_string();
        let head_m = vec![0f32; D * V];
        let head_v = vec![0f32; D * V];
        let embed_m = vec![0f32; V * D];
        let embed_v = vec![0f32; V * D];
        let moments = Moments { gain_m: 0.0, gain_v: 0.0, head_m: &head_m, head_v: &head_v, embed_m: &embed_m, embed_v: &embed_v, pair_m: &[], pair_v: &[] };
        save(&path, &model, &[], moments, Progress { moment: 1, state: 7, round: 1, step: 1 })
            .expect("the dump is written");
        let saved = load(&path).expect("the dump it just wrote");
        let back = Model::restore(&saved, Shape { lookup: true, pair: false, shift: false, state: false, bias: true });
        assert_eq!(back.lookup.len(), model.lookup.len());
        assert!((back.lookup[last] - 3.5).abs() < 1e-6, "the last row came back as {}", back.lookup[last]);
    }

    /// Adam's moments on the pair's tables are not parameters, but a run that loses them restarts
    /// the step on the three widest tables in the model. The dump carries them after the weights,
    /// and this holds the two ends of that: the values come back, and the model that reads the
    /// dump answers the way the model that wrote it did.
    #[test]
    fn the_pair_moments_come_back_from_the_dump() {
        let shape = Shape { lookup: true, pair: true, shift: false, state: false, bias: true };
        let model = Model::new(7, shape);
        let head_m = vec![0f32; D * V];
        let head_v = vec![0f32; D * V];
        let embed_m = vec![0f32; V * D];
        let embed_v = vec![0f32; V * D];
        let span = 3 * V * RANK;
        let pair_m: Vec<f32> = (0..span).map(|i| i as f32 * 0.5).collect();
        let pair_v: Vec<f32> = (0..span).map(|i| 1.0 + i as f32 * 0.25).collect();
        let path = std::env::temp_dir().join("rutrix-pair-moments.ckpt");
        let path = path.to_string_lossy().to_string();
        let moments = Moments {
            gain_m: 0.0,
            gain_v: 0.0,
            head_m: &head_m,
            head_v: &head_v,
            embed_m: &embed_m,
            embed_v: &embed_v,
            pair_m: &pair_m,
            pair_v: &pair_v,
        };
        save(&path, &model, &[], moments, Progress { moment: 1, state: 7, round: 1, step: 1 })
            .expect("the dump is written");
        let saved = load(&path).expect("the dump it just wrote");
        let tail = saved.values.len();
        assert!(tail >= 2 * span, "the dump is {} floats, the moments alone are {}", tail, 2 * span);
        assert_eq!(&saved.values[tail - 2 * span..tail - span], &pair_m[..]);
        assert_eq!(&saved.values[tail - span..], &pair_v[..]);
        let back = Model::restore(&saved, shape);
        let tokens = [1u8, 2, 3, 4];
        let (h, _, _, _, _) = model.forward(&tokens, false);
        let (h2, _, _, _, _) = back.forward(&tokens, false);
        assert_eq!(model.logits(&h, &tokens), back.logits(&h2, &tokens));
    }

    /// The generation loop reads one row, so it reads it with `logits_last`. That row has to be
    /// the row the whole-window readout would have produced, to the bit.
    #[test]
    fn the_last_row_is_the_row_the_whole_window_gives() {
        let shape = Shape { lookup: true, pair: true, shift: false, state: false, bias: true };
        let mut model = Model::new(7, shape);
        model.add_block(11);
        let tokens: Vec<u8> = (0..T as u8).map(|i| i % 40).collect();
        let (h, _, _, _, _) = model.forward(&tokens, false);
        let whole = model.logits(&h, &tokens);
        let last = model.logits_last(&h, &tokens);
        assert_eq!(&whole[(T - 1) * V..T * V], &last[..], "the last row moved");
    }

    /// A dump written before the pair table changed order has no marker, and reading it as if it
    /// did gives a transposed table: a different model that answers plausibly and never says so.
    /// It is refused instead.
    #[test]
    fn a_dump_without_the_order_marker_is_refused() {
        let path = std::env::temp_dir().join("rutrix-old-order.ckpt");
        let path = path.to_string_lossy().to_string();
        let mut bytes: Vec<u8> = Vec::new();
        for value in [1u64, 7, 1, 1, 0] {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
        bytes.extend_from_slice(&0f32.to_le_bytes());
        bytes.extend_from_slice(&0f32.to_le_bytes());
        std::fs::write(&path, &bytes).expect("write");
        assert!(load(&path).is_none(), "a dump from the old order was read");
    }

    /// And the dump written now carries the order and comes back answering the same.
    #[test]
    fn a_dump_written_now_answers_the_same() {
        let shape = Shape { lookup: true, pair: true, shift: false, state: false, bias: true };
        let mut model = Model::new(7, shape);
        model.add_block(11);
        let path = std::env::temp_dir().join("rutrix-order-now.ckpt");
        let path = path.to_string_lossy().to_string();
        let head_m = vec![0f32; D * V];
        let head_v = vec![0f32; D * V];
        let embed_m = vec![0f32; V * D];
        let embed_v = vec![0f32; V * D];
        let moments = Moments {
            gain_m: 0.0,
            gain_v: 0.0,
            head_m: &head_m,
            head_v: &head_v,
            embed_m: &embed_m,
            embed_v: &embed_v,
            pair_m: &[],
            pair_v: &[],
        };
        save(&path, &model, &[], moments, Progress { moment: 1, state: 7, round: 1, step: 1 })
            .expect("the dump is written");
        let saved = load(&path).expect("the dump it just wrote");
        let back = Model::restore(&saved, shape);
        let tokens: Vec<u8> = (0..T as u8).map(|i| i % 40).collect();
        let (h, _, _, _, _) = model.forward(&tokens, false);
        let (h2, _, _, _, _) = back.forward(&tokens, false);
        assert_eq!(model.logits(&h, &tokens), back.logits(&h2, &tokens));
    }

    /// The cache is only worth having if it answers what the full forward answers. Same model,
    /// same prompt, same seed: the bytes have to be the same bytes, not close ones.
    #[test]
    fn the_cache_generates_what_the_window_generates() {
        let shape = Shape { lookup: true, pair: true, shift: false, state: false, bias: true };
        let mut model = Model::new(7, shape);
        model.add_block(11);
        let prompt: Vec<u8> = (0..20u8).map(|i| i % 30).collect();
        let plain = generate(&model, &prompt, 24, 0.8, 99);
        let cached = model.generate_cached(&prompt, 24, 0.8, 99);
        assert_eq!(plain, cached, "the cache and the window disagree");
    }

    /// The mark is eight bytes no moment can be. A count would have collided: the first word of
    /// the old layout was the moment, and a run saved at step two would have passed a check for
    /// order two and been read transposed.
    #[test]
    fn a_dump_saved_at_step_two_is_still_refused() {
        let path = std::env::temp_dir().join("rutrix-old-order-two.ckpt");
        let path = path.to_string_lossy().to_string();
        let mut bytes: Vec<u8> = Vec::new();
        for value in [2u64, 2, 1, 2, 0] {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
        bytes.extend_from_slice(&0f32.to_le_bytes());
        std::fs::write(&path, &bytes).expect("write");
        assert!(load(&path).is_none(), "a dump at step two passed the order check");
    }
    #[test]
    fn the_same_prompt_and_seed_give_the_same_bytes() {
        let model = flat();
        let first = generate(&model, b"abc", 8, 0.8, 42);
        let second = generate(&model, b"abc", 8, 0.8, 42);
        assert_eq!(first, second, "the draw is not repeatable");
        assert_eq!(first.len(), 11, "the prompt and the length, and nothing else");
    }

    #[test]
    fn zero_temperature_is_the_argmax_and_still_repeats() {
        let model = flat();
        let first = generate(&model, b"abc", 6, 0.0, 1);
        let second = generate(&model, b"abc", 6, 0.0, 1);
        assert_eq!(first, second);
        // at zero the seed cannot matter: there is no draw to make
        let other = generate(&model, b"abc", 6, 0.0, 999);
        assert_eq!(first, other, "a zero temperature read a number it does not use");
    }

    #[test]
    fn a_row_of_one_hot_is_its_own_argmax() {
        let mut row = [0f32; V];
        row[42] = 1.0;
        assert_eq!(argmax(&row), 42);
        let mut state = 5u64;
        assert_eq!(sample(&row, 0.7, &mut state), 42, "a certain row has one outcome");
    }

    #[test]
    fn the_dump_round_trips_through_restore() {
        // the temporary directory the platform names: "/tmp" is a directory on one family of
        // systems, and a test that writes there fails on windows before it tests anything
        let path = std::env::temp_dir()
            .join(format!("rutrix-model-roundtrip-{}.ckpt", std::process::id()));
        let path = path.to_str().expect("the temporary directory is utf-8");
        let mut model = flat();
        model.add_block(11);
        let carried = Moments {
            gain_m: 0.5,
            gain_v: 0.25,
            head_m: &vec![0.1f32; D * V],
            head_v: &vec![0.2f32; D * V],
            embed_m: &vec![0.3f32; V * D],
            embed_v: &vec![0.4f32; V * D],
            pair_m: &[],
            pair_v: &[],
        };
        save(path, &model, &[], carried, Progress { moment: 3, state: 77, round: 2, step: 9 })
            .expect("the dump is written");
        let saved = load(path).expect("the dump it just wrote");
        let back = Model::restore(&saved, Shape::default());
        assert_eq!(back.blocks.len(), 1);
        assert_eq!(back.embed, model.embed);
        assert_eq!(back.head, model.head);
        assert_eq!(back.blocks[0].latent_q, model.blocks[0].latent_q);
        assert_eq!(back.blocks[0].bias, model.blocks[0].bias);
        assert_eq!(saved.round, 2);
        assert_eq!(saved.step, 9);
        assert_eq!(saved.moment, 3);
        assert_eq!(saved.state, 77);
        let (gain_m, _, head_m, _, embed_m, _) = moments(&saved);
        assert_eq!(gain_m, 0.5);
        assert_eq!(head_m[0], 0.1);
        assert_eq!(embed_m[0], 0.3);
        // a runner that keeps every temporary file the suite ever wrote grows a directory nobody
        // reads; the file this test made is its own to remove
        let _ = std::fs::remove_file(path);
    }

    /// A run that is saved and picked up again is the same run.
    ///
    /// Everything the dump carries comes back bit for bit - the weights, the gain's two moments,
    /// the head's, the embedding's and the pair's three tables - and a dump written again from
    /// what came back is the same bytes as the dump that was read. A resumed run that loses any
    /// of the four restarts Adam on that group and is a different run from the one that was
    /// interrupted, with nothing in the numbers to say so; this is the test that would have
    /// caught the gain's moments being left out, and the pair's.
    #[test]
    fn a_resumed_run_is_the_run_that_was_saved() {
        let first = std::env::temp_dir()
            .join(format!("rutrix-resume-{}.ckpt", std::process::id()));
        let again = std::env::temp_dir()
            .join(format!("rutrix-resume-{}-again.ckpt", std::process::id()));
        let first = first.to_str().expect("the temporary directory is utf-8");
        let again = again.to_str().expect("the temporary directory is utf-8");
        let mut model = flat();
        model.add_block(11);
        // one constant per group, and no two groups share one: a dump that writes the head's
        // moments where the embedding's belong reads back a different number, not the same one
        let head_m = vec![0.125f32; D * V];
        let head_v = vec![0.25f32; D * V];
        let embed_m = vec![0.375f32; V * D];
        let embed_v = vec![0.5f32; V * D];
        let pair_m = vec![0.625f32; 3 * V * RANK];
        let pair_v = vec![0.75f32; 3 * V * RANK];
        save(
            first,
            &model,
            &[],
            Moments {
                gain_m: 0.5,
                gain_v: 0.25,
                head_m: &head_m,
                head_v: &head_v,
                embed_m: &embed_m,
                embed_v: &embed_v,
                pair_m: &pair_m,
                pair_v: &pair_v,
            },
            Progress { moment: 3, state: 77, round: 2, step: 9 },
        )
        .expect("the dump is written");
        let saved = load(first).expect("the dump it just wrote");
        let back = Model::restore(&saved, Shape::default());
        // the weights, bit for bit
        assert_eq!(back.embed, model.embed);
        assert_eq!(back.head, model.head);
        assert_eq!(back.pair_a, model.pair_a);
        assert_eq!(back.pair_b, model.pair_b);
        assert_eq!(back.pair_u, model.pair_u);
        assert_eq!(back.lookup, model.lookup);
        assert_eq!(back.state_decay, model.state_decay);
        assert_eq!(back.state_gain, model.state_gain);
        assert_eq!(back.blocks.len(), 1);
        assert_eq!(back.blocks[0].latent_q, model.blocks[0].latent_q);
        assert_eq!(back.blocks[0].latent_k, model.blocks[0].latent_k);
        assert_eq!(back.blocks[0].bias, model.blocks[0].bias);
        assert_eq!(back.blocks[0].gain, model.blocks[0].gain);
        assert_eq!(back.blocks[0].scale, model.blocks[0].scale);
        // the counters the resumed run reads its first step from
        assert_eq!(
            (saved.moment, saved.state, saved.round, saved.step),
            (3, 77, 2, 9)
        );
        // the gain's, the head's and the embedding's, the way `moments` hands them back
        let (gain_m, gain_v, head_m_back, head_v_back, embed_m_back, embed_v_back) = moments(&saved);
        assert_eq!((gain_m, gain_v), (0.5, 0.25));
        assert_eq!(head_m_back, head_m);
        assert_eq!(head_v_back, head_v);
        assert_eq!(embed_m_back, embed_m);
        assert_eq!(embed_v_back, embed_v);
        // the pair's, read the way a resumed runner reads them: the six spans at the end of the
        // dump, the three of the first moment then the three of the second
        let span = V * RANK;
        let tail = saved.values.len();
        assert!(tail >= 6 * span, "the dump carries the pair's six spans");
        let pair_m_back = saved.values[tail - 6 * span..tail - 3 * span].to_vec();
        let pair_v_back = saved.values[tail - 3 * span..tail].to_vec();
        assert_eq!(pair_m_back, pair_m);
        assert_eq!(pair_v_back, pair_v);
        // and the whole run written again out of what came back: the same bytes, or something a
        // resumed run needs did not survive the round trip
        save(
            again,
            &back,
            &[],
            Moments {
                gain_m,
                gain_v,
                head_m: &head_m_back,
                head_v: &head_v_back,
                embed_m: &embed_m_back,
                embed_v: &embed_v_back,
                pair_m: &pair_m_back,
                pair_v: &pair_v_back,
            },
            Progress { moment: saved.moment, state: saved.state, round: saved.round, step: saved.step },
        )
        .expect("the dump is written");
        assert_eq!(
            std::fs::read(first).expect("the dump that was read"),
            std::fs::read(again).expect("the dump written again"),
            "a resumed run writes the dump it read"
        );
        let _ = std::fs::remove_file(first);
        let _ = std::fs::remove_file(again);
    }
}

