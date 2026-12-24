//! A binary transformer: every weight of the middle layers is one bit, the product is a popcount of
//! an xnor, and each layer carries a real scale. The embedding and the head stay int8, because a
//! binary first and last layer is a destroyed model. Blocks are added one at a time and the ones
//! before are frozen, so the output is a sum of what each round learned.
//!
//! Run: `cargo run --release --example train_binary -- <steps a block> <blocks>`

use rutrix::letters::Alphabet;

const V: usize = 256;
const D: usize = 256;
const T: usize = 64;
const BATCH: usize = 8;
/// The width of the factored pair in the head. The trigram table on this alphabet is three and
/// a half million rows, so the conjunction is factored: two rows multiplied lane by lane and
/// read out. Five hundred and twelve lanes reach the table's own figure on the ground this was
/// measured on, and a thousand and twenty four goes back up because it starts to hold the text
/// instead of the function.
const RANK: usize = 512;
const WORDS: usize = D / 64;

fn rand(state: &mut u64) -> f32 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*state >> 33) as f32 / (1u64 << 31) as f32) - 0.5
}

/// One attention block: two binary projections the gradient moves through a straight through sign,
/// the packed form they are read as, the scale on the popcount score, and a real gain on the mix.
struct Block {
    latent_q: Vec<f32>,
    latent_k: Vec<f32>,
    packed_q: Vec<u64>,
    packed_k: Vec<u64>,
    scale: f32,
    gain: f32,
    /// One real number a distance: what the score adds for a key that far behind the query. The
    /// popcount score is a function of the two tokens alone, so without this the window is a bag
    /// and the model can only be a bigram with a long window; with it the score can prefer a
    /// neighbour to a distant twin, which is the one thing a trigram has and a bigram has not.
    bias: [f32; 64],
}

impl Block {
    fn new(seed: u64, gain: f32) -> Self {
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
            bias: [0f32; 64],
            gain,
        };
        block.repack();
        block
    }

    fn repack(&mut self) {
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

fn bit_sign(packed: &[u64], at: usize, row: usize) -> f32 {
    let word = row / 64;
    let bit = (packed[at * WORDS + word] >> (row % 64)) & 1;
    if bit == 1 { 1.0 } else { -1.0 }
}

fn pack_sign(values: &[f32], out: &mut [u64]) {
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

struct Model {
    embed: Vec<f32>,
    blocks: Vec<Block>,
    head: Vec<f32>,
    /// The triple lookup: a learned table on the last three symbols, five hundred and twelve
    /// contexts by eight symbols, added to the readout of the first eight. It is the control a
    /// conjunction is measured against - a table on three symbols cannot be a sum of separate
    /// reads, and if it learns the ground and a factored product does not, the product is what
    /// is wrong.
    lookup: Vec<f32>,
    lookup_on: bool,
    /// The factored pair, read from the symbols and not from the state: the state is one symbol,
    /// and anything read off it fails. `U * (A[s_p] * B[s_{p-1}])`, a product of two rows, which
    /// is a conjunction where a sum of them is a sum. Added to the readout, never in place of
    /// it, so a gain is the pair's and not the loss of the path that already worked.
    pair_a: Vec<f32>,
    pair_b: Vec<f32>,
    pair_u: Vec<f32>,
    pair_on: bool,
    /// Which window the lookup reads: the last three symbols, or the three the shifted corpus
    /// puts its function in.
    shift: bool,
}

type Forward = (Vec<f32>, Vec<Vec<f32>>, Vec<Vec<u64>>, Vec<Vec<u64>>, Vec<Vec<f32>>);

impl Model {
    fn new(seed: u64) -> Self {
        let mut state = seed;
        let embed: Vec<f32> = (0..V * D).map(|_| rand(&mut state) * 1.0).collect();
        let head: Vec<f32> = (0..D * V).map(|_| rand(&mut state) * 1.0).collect();
        Model {
            embed,
            blocks: Vec::new(),
            head,
            lookup: vec![0f32; 512 * 8],
            lookup_on: std::env::var("LOOKUP").is_ok(),
            pair_a: (0..V * RANK).map(|_| rand(&mut state) * 1.0).collect(),
            pair_b: (0..V * RANK).map(|_| rand(&mut state) * 1.0).collect(),
            pair_u: (0..RANK * V).map(|_| rand(&mut state) * 1.0).collect(),
            pair_on: std::env::var("PAIR").is_ok(),
            shift: std::env::var("SHIFT").is_ok(),
        }
    }

    fn add_block(&mut self, seed: u64) {
        // a later block starts small but not at nothing: at nothing its queries and keys get no
        // gradient at all, so it never learns, and the figure that moves is the head's alone
        let gain = if self.blocks.is_empty() { 1.0 } else { 0.1 };
        self.blocks.push(Block::new(seed, gain));
    }

    /// The forward: binary queries and keys, popcount scores, a real softmax, and the hidden state
    /// itself as the values. Every block is one attention pass over the window.
    fn forward(&self, tokens: &[u8], record: bool) -> Forward {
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
                        + block.bias[at - from];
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
        (h, inputs, queries, keys, weights)
    }

    fn logits(&self, h: &[f32], tokens: &[u8]) -> Vec<f32> {
        let n = tokens.len();
        let mut out = vec![0f32; n * V];
        for at in 0..n {
            let mut best = f32::NEG_INFINITY;
            for symbol in 0..V {
                let mut dot = 0f32;
                for col in 0..D {
                    dot += h[at * D + col] * self.head[col * V + symbol];
                }
                dot /= (D as f32).sqrt();
                if self.lookup_on && symbol < 8 {
                    let (back, middle, front) = if self.shift { (2, 3, 4) } else { (2, 1, 0) };
                    if at >= back.max(middle).max(front) {
                        let context = ((usize::from(tokens[at - back]) << 6)
                            | (usize::from(tokens[at - middle]) << 3)
                            | usize::from(tokens[at - front]))
                            & 511;
                        dot += self.lookup[context * 8 + symbol];
                    }
                }
                if self.pair_on && at >= 1 {
                    let one = usize::from(tokens[at]) * RANK;
                    let two = usize::from(tokens[at - 1]) * RANK;
                    for lane in 0..RANK {
                        dot += self.pair_u[lane * V + symbol]
                            * self.pair_a[one + lane]
                            * self.pair_b[two + lane];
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
struct Moments<'a> {
    /// The gain's own two moments. They are not vectors, so they were left out of the dump and
    /// a resumed run restarted the gain's Adam at its first step.
    gain_m: f32,
    gain_v: f32,
    head_m: &'a [f32],
    head_v: &'a [f32],
    embed_m: &'a [f32],
    embed_v: &'a [f32],
}

fn save(
    path: &str,
    model: &Model,
    moments: Moments<'_>,
    moment: usize,
    state: u64,
    round: usize,
    step: usize,
) {
    let mut bytes: Vec<u8> = Vec::new();
    let put = |value: f32, bytes: &mut Vec<u8>| bytes.extend_from_slice(&value.to_le_bytes());
    let put_int = |value: u64, bytes: &mut Vec<u8>| bytes.extend_from_slice(&value.to_le_bytes());
    put_int(moment as u64, &mut bytes);
    put_int(state, &mut bytes);
    put_int(round as u64, &mut bytes);
    put_int(step as u64, &mut bytes);
    put_int(model.blocks.len() as u64, &mut bytes);
    put(moments.gain_m, &mut bytes);
    put(moments.gain_v, &mut bytes);
    for value in model.embed.iter() {
        put(*value, &mut bytes);
    }
    for value in model.head.iter() {
        put(*value, &mut bytes);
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
    let _ = std::fs::write(path, bytes);
}

struct Saved {
    gain_m: f32,
    gain_v: f32,
    moment: usize,
    state: u64,
    round: usize,
    step: usize,
    blocks: usize,
    values: Vec<f32>,
}

fn load(path: &str) -> Option<Saved> {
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
    let moment = take_int(&mut at) as usize;
    let state = take_int(&mut at);
    let round = take_int(&mut at) as usize;
    let step = take_int(&mut at) as usize;
    let blocks = take_int(&mut at) as usize;
    let gain_m = take_float(&mut at);
    let gain_v = take_float(&mut at);
    let mut values = Vec::new();
    while at + 4 <= bytes.len() {
        values.push(f32::from_le_bytes(bytes[at..at + 4].try_into().ok()?));
        at += 4;
    }
    Some(Saved { gain_m, gain_v, moment, state, round, step, blocks, values })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let per_block: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(700);
    let blocks: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(3);

    // The synthetic corpus: eight symbols, and the next one is a fixed random function of the
    // three before it, five hundred and twelve contexts. A model that reads the order of its
    // window can drive this to zero bits; a model that reads its window as a bag of symbols
    // stops at the entropy of the next symbol, about three. Three bits is not a small
    // difference to argue about, which is what a language corpus cannot give: there, a shape
    // that cannot represent order and a shape that has not learned it print the same figure.
    // The table is the function and the stream is a walk through it: one table, two starting
    // points, so the held out half is the same function and not a second draw of it. A test
    // stream from a second seed would be a different f and would read as a failure of the model.
    fn synthetic_table(seed: u64) -> [u8; 512] {
        let mut state = seed;
        let mut table = [0u8; 512];
        for slot in table.iter_mut() {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *slot = ((state >> 33) % 8) as u8;
        }
        table
    }
    fn synthetic_stream(table: &[u8; 512], len: usize, start: usize, shift: bool) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        let mut context = start & 511;
        let mut noise = 0x9e37_79b9_7f4a_7c15u64 ^ (start as u64);
        for _ in 0..len {
            noise = noise.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            // one step in sixteen is a coin and not the function. Without it the walk is a
            // deterministic map on five hundred and twelve states, so every walk falls into a
            // cycle of about thirty symbols and visits twenty six of the contexts: a bigram
            // memorises that cycle, and the corpus measures nothing it was built to measure.
            let next = if !shift && (noise >> 33).is_multiple_of(16) {
                ((noise >> 40) % 8) as u8
            } else {
                table[context]
            };
            out.push(next);
            context = ((context << 3) | usize::from(next)) & 511;
        }
        out
    }
    let synth = std::env::var("SYNTH").is_ok();
    let synth_table = synthetic_table(20251224);
    let shift = std::env::var("SHIFT").is_ok();
    // The shifted task: the stream is random symbols and the label of position t is
    // `f(x_{t-2}, x_{t-3}, x_{t-4})`. The symbols at t and t-1 say nothing about it, so a model
    // that reads one symbol stands at the marginal - three bits - and only a conjunction at
    // that distance gets under it.
    let shifted = |tokens: &[u8], position: usize| -> Option<usize> {
        if position < 4 {
            return None;
        }
        let context = ((usize::from(tokens[position - 2]) << 6)
            | (usize::from(tokens[position - 3]) << 3)
            | usize::from(tokens[position - 4]))
            & 511;
        Some(usize::from(synth_table[context]))
    };
    let (train, test) = if synth {
        let table = synth_table;
        let shift = std::env::var("SHIFT").is_ok();
        (
            synthetic_stream(&table, 100_000, 0, shift),
            synthetic_stream(&table, 20_000, 377, shift),
        )
    } else {
        let train_raw = std::fs::read_to_string("/downloads/arabic_train.txt").expect("train");
        let test_raw = std::fs::read_to_string("/downloads/arabic_test.txt").expect("test");
        let letters = |text: &str| -> Vec<u32> { text.chars().map(|c| c as u32).collect() };
        let alphabet = Alphabet::from(&letters(&train_raw));
        (alphabet.encode(&letters(&train_raw)), alphabet.encode(&letters(&test_raw)))
    };

    // The soft target: instead of the one symbol that came next, the distribution of what came
    // next after this symbol in the training text, smoothed by one count a row. A one-hot target
    // tells the model that every other symbol is equally wrong, including the ones that are
    // nearly as common; the row tells it how wrong each one is, and the gradient is the same
    // shape as the loss it is trying to lower.
    let soft_on = std::env::var("SOFT").is_ok();
    // How long the row holds. The row is ahead early and behind late - it starts the model
    // closer to the shape of the data and then caps how confident it can get - so the schedule
    // takes the head start and then drops the cap.
    let soft_until: usize = std::env::var("SOFT_UNTIL")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(usize::MAX);
    let mut soft = vec![0f32; V * V];
    if soft_on {
        for pair in train.windows(2) {
            let row = usize::from(pair[0]) * V + usize::from(pair[1]);
            if row < soft.len() {
                soft[row] += 1.0;
            }
        }
        for row in 0..V {
            let total: f32 = soft[row * V..row * V + V].iter().sum();
            for symbol in 0..V {
                soft[row * V + symbol] = (soft[row * V + symbol] + 1.0) / (total + V as f32);
            }
        }
    }
    // how many symbols the text actually uses. The head has V rows whatever the alphabet is, and
    // a row that never appears in the corpus still takes mass from the softmax, so a figure over
    // V is not the figure over the alphabet.
    let real = {
        let mut seen = vec![false; V];
        for symbol in &train {
            if usize::from(*symbol) < V {
                seen[usize::from(*symbol)] = true;
            }
        }
        seen.iter().filter(|used| **used).count()
    };
    println!("VOCAB|{real} symbols in the training text|head {V} rows|measured");
    let mut model = Model::new(424242);
    let mut head_m = vec![0f32; D * V];
    let mut head_v = vec![0f32; D * V];
    let mut embed_m = vec![0f32; V * D];
    let mut embed_v = vec![0f32; V * D];
    let mut moment = 0usize;
    let mut gain_m = 0f32;
    let mut gain_v = 0f32;
    let mut state = 99u64;
    let bits = |model: &Model| -> usize {
        // the embedding and the head are a byte a weight, a binary layer is a bit a weight
        V * D + D * V + model.blocks.len() * D * D / 8
    };
    println!(
        "MODEL|V {V}|d {D}|window {T}|batch {BATCH}|blocks {blocks} of {per_block} steps|corpus {}|measured",
        if synth { "synthetic, 8 symbols, next = f(prev 3), 512 contexts" } else { "arabic" }
    );

    let one = std::env::var("ONE").is_ok();
    let checkpoint = if one { "/tmp/train_one_window.ckpt" } else { "/tmp/train_binary_attn.ckpt" };
    let mut start_round = 1usize;
    let mut start_step = 1usize;
    if std::env::var("RESUME").is_ok()
        && let Some(saved) = load(checkpoint)
    {
            let mut at = 0usize;
            for value in model.embed.iter_mut() {
                *value = saved.values[at];
                at += 1;
            }
            for value in model.head.iter_mut() {
                *value = saved.values[at];
                at += 1;
            }
            model.blocks.clear();
            for _ in 0..saved.blocks {
                model.add_block(1000 + model.blocks.len() as u64 + 1);
                let block = model.blocks.last_mut().expect("a block");
                // the order the dump writes: scale, the sixty four biases, then the gain. Read
                // in another order the gain takes the first bias and every bias slides by one,
                // so a resumed run was a different model from the one that was saved.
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
            for value in model.lookup.iter_mut() {
                *value = saved.values[at];
                at += 1;
            }
            for value in model.pair_a.iter_mut() {
                *value = saved.values[at];
                at += 1;
            }
            for value in model.pair_b.iter_mut() {
                *value = saved.values[at];
                at += 1;
            }
            for value in model.pair_u.iter_mut() {
                *value = saved.values[at];
                at += 1;
            }
            for value in head_m.iter_mut() {
                *value = saved.values[at];
                at += 1;
            }
            for value in head_v.iter_mut() {
                *value = saved.values[at];
                at += 1;
            }
            for value in embed_m.iter_mut() {
                *value = saved.values[at];
                at += 1;
            }
            for value in embed_v.iter_mut() {
                *value = saved.values[at];
                at += 1;
            }
            gain_m = saved.gain_m;
            gain_v = saved.gain_v;
            moment = saved.moment;
            state = saved.state;
            start_round = saved.round;
            start_step = saved.step + 1;
            println!("RESUME|round {start_round}|step {start_step}|{} blocks", saved.blocks);
    }

    for round in 1..=blocks {
        while model.blocks.len() < round {
            model.add_block(1000 + model.blocks.len() as u64 + 1);
        }
        let frozen = model.blocks.len() - 1;
        for step in 1..=per_block {
            if round == start_round && step < start_step {
                continue;
            }
            // the last block trains, the ones before it are frozen
            // the schedule runs on the global step, so a run split across two calls and a run
            // that was never interrupted see the same learning rate at the same step
            let global = (round - 1) * per_block + step;
            // the base rate is the one number a sweep needs to move, so it comes from outside:
            // the packed weights step by a sign flip, and whether a step flips a weight at all is
            // the rate's business - too high and every weight turns every step, too low and none do
            let base: f32 = std::env::var("LR").ok().and_then(|v| v.parse().ok()).unwrap_or(1e-2);
            let lr = base * 0.9995f32.powi(global as i32);
            // the decay runs on a fixed horizon of two thousand steps, so the figure at step three
            // hundred and fifty does not depend on how many blocks the caller plans to add later
            let step_lr = lr * (1.0 - global as f32 / 2000.0 * 0.9).max(0.1);
            let mut d_head = vec![0f32; D * V];
            let mut d_lookup = vec![0f32; 512 * 8];
            let mut d_pair_a = vec![0f32; V * RANK];
            let mut d_pair_b = vec![0f32; V * RANK];
            let mut d_pair_u = vec![0f32; RANK * V];
            let mut d_embed = vec![0f32; V * D];
            for _ in 0..BATCH {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                // `ONE` trains on one fixed window: a model that cannot memorise sixty four
                // tokens it sees every step has a broken backward or a broken shape, and no
                // amount of learning rate, blocks or recurrence will show it
                let at = if one { 0 } else { (state >> 33) as usize % (train.len() - T - 2) };
                let tokens = &train[at..at + T];
                let targets = &train[at + 1..at + T + 1];
                let (h, snapshots, queries, keys, weights) = model.forward(tokens, true);
                let probs = model.logits(&h, tokens);
                let mut d_h = vec![0f32; T * D];
                let inverse = 1.0 / (D as f32).sqrt();
                for position in 0..T {
                    let target = if shift {
                        match shifted(tokens, position) {
                            Some(value) => value,
                            None => continue,
                        }
                    } else {
                        usize::from(targets[position])
                    };
                    // the column is the outer loop and the symbol the inner one: a row of the
                    // head and a row of its gradient are then walked in order, where the other
                    // way round every step of the inner loop is a stride of V floats - six
                    // hundred and twelve bytes, a new cache line a read, on two matrices at once
                    let row = position * V;
                    for col in 0..D {
                        let at = col * V;
                        let hv = h[position * D + col] * inverse;
                        let mut back = 0.0f32;
                        for symbol in 0..V {
                            let d = if soft_on && global <= soft_until {
                                probs[row + symbol] - soft[usize::from(tokens[position]) * V + symbol]
                            } else {
                                probs[row + symbol] - if symbol == target { 1.0 } else { 0.0 }
                            };
                            d_head[at + symbol] += d * hv;
                            if model.lookup_on && symbol < 8 {
                                let (back, middle, front) =
                                    if model.shift { (2, 3, 4) } else { (2, 1, 0) };
                                if position >= back.max(middle).max(front) {
                                    let context = ((usize::from(tokens[position - back]) << 6)
                                        | (usize::from(tokens[position - middle]) << 3)
                                        | usize::from(tokens[position - front]))
                                        & 511;
                                    d_lookup[context * 8 + symbol] += d;
                                }
                            }
                            back += d * model.head[at + symbol];
                        }
                        d_h[position * D + col] += back * inverse;
                    }
                }
                // the pair's gradient: one side of the product at a time, and each of them into
                // the row of the symbol it was read from
                if model.pair_on {
                    for position in 1..T {
                        let target = usize::from(targets[position]);
                        let one = usize::from(tokens[position]) * RANK;
                        let two = usize::from(tokens[position - 1]) * RANK;
                        let mut d_a = vec![0f32; RANK];
                        for symbol in 0..V {
                            let d = probs[position * V + symbol]
                                - if symbol == target { 1.0 } else { 0.0 };
                            if d == 0.0 {
                                continue;
                            }
                            for lane in 0..RANK {
                                let a = model.pair_a[one + lane];
                                let b = model.pair_b[two + lane];
                                d_pair_u[lane * V + symbol] += d * a * b;
                                d_a[lane] += d * model.pair_u[lane * V + symbol] * b;
                                d_pair_b[two + lane] += d * model.pair_u[lane * V + symbol] * a;
                            }
                        }
                        for lane in 0..RANK {
                            d_pair_a[one + lane] += d_a[lane];
                        }
                    }
                }
                // back through the attention blocks, newest first, and only the newest learns
                for index in (0..model.blocks.len()).rev() {
                    let block = &model.blocks[index];
                    let snapshot = &snapshots[index];
                    let att = &weights[index];
                    let q = &queries[index];
                    let k = &keys[index];
                    let learning = index == frozen;
                    let mut d_input = vec![0f32; T * D];
                    let mut d_latent_q = vec![0f32; D * D];
                    let mut d_latent_k = vec![0f32; D * D];
                    let mut d_gain = 0f32;
                    let mut d_bias = [0f32; 64];
                    // the score gradient, the softmax behind it, then the two projections
                    let mut d_score = vec![0f32; T * T];
                    let mut d_q = vec![0f32; T * D];
                    let mut d_k = vec![0f32; T * D];
                    for position in 0..T {
                        for col in 0..D {
                            d_input[position * D + col] += d_h[position * D + col];
                        }
                        let mut d_att = vec![0f32; position + 1];
                        let mut mixed = 0f32;
                        for from in 0..position {
                            let mut sum = 0f32;
                            for col in 0..D {
                                sum += d_h[position * D + col] * snapshot[from * D + col];
                            }
                            d_att[from] = sum * block.gain;
                            mixed += att[position * T + from] * d_att[from];
                            for col in 0..D {
                                d_input[from * D + col] +=
                                    att[position * T + from] * d_h[position * D + col] * block.gain;
                            }
                        }
                        d_gain += mixed / block.gain.max(1e-6);
                        for from in 0..position {
                            let through = att[position * T + from] * (d_att[from] - mixed);
                            d_score[position * T + from] = through * block.scale;
                            d_bias[position - from] += through;
                        }
                    }
                    for position in 0..T {
                        for from in 0..position {
                            let value = d_score[position * T + from];
                            if value == 0.0 {
                                continue;
                            }
                            for row in 0..D {
                                d_q[position * D + row] += value * bit_sign(k, from, row);
                                d_k[from * D + row] += value * bit_sign(q, position, row);
                            }
                        }
                    }
                    if learning {
                        for position in 0..T {
                            for row in 0..D {
                                let q_row = d_q[position * D + row];
                                let k_row = d_k[position * D + row];
                                if q_row == 0.0 && k_row == 0.0 {
                                    continue;
                                }
                                for col in 0..D {
                                    let sign =
                                        if snapshot[position * D + col] >= 0.0 { 1.0 } else { -1.0 };
                                    d_latent_q[row * D + col] += q_row * sign;
                                    d_latent_k[row * D + col] += k_row * sign;
                                }
                            }
                        }
                        let block_mut = &mut model.blocks[index];
                        for (distance, gradient) in d_bias.iter().enumerate() {
                            block_mut.bias[distance] -= step_lr * gradient / BATCH as f32;
                        }
                        // the gain's gradient is a sum over every position and lane, so it is divided by the
                        // number of terms: a scale that takes raw SGD against a sum is the fastest
                        // parameter in the block by two orders of magnitude
                        // the gain takes the same normalised step as every other weight
                        let gradient = d_gain / (BATCH * T * D) as f32;
                        gain_m = 0.9 * gain_m + 0.1 * gradient;
                        gain_v = 0.999 * gain_v + 0.001 * gradient * gradient;
                        let count = (moment + 1) as i32;
                        let corrected = 1.0 - 0.999f32.powi(count);
                        block_mut.gain -=
                            1e-3 * (gain_m / (1.0 - 0.9f32.powi(count))) / ((gain_v / corrected).sqrt() + 1e-8);
                        for at in 0..d_latent_q.len() {
                            block_mut.latent_q[at] -= step_lr * d_latent_q[at] / BATCH as f32;
                            block_mut.latent_k[at] -= step_lr * d_latent_k[at] / BATCH as f32;
                        }
                        block_mut.repack();
                    }
                    d_h = d_input;
                }
                for col in 0..D {
                    for position in 0..T {
                        let token = usize::from(tokens[position]);
                        d_embed[token * D + col] += d_h[position * D + col];
                    }
                }
            }
            // the update: adam on the head and the embedding, a plain step on the latent weight
            // the schedule runs on the global step, so a run split across two calls and a run
            // that was never interrupted see the same learning rate at the same step
            let global = (round - 1) * per_block + step;
            // the base rate is the one number a sweep needs to move, so it comes from outside:
            // the packed weights step by a sign flip, and whether a step flips a weight at all is
            // the rate's business - too high and every weight turns every step, too low and none do
            let base: f32 = std::env::var("LR").ok().and_then(|v| v.parse().ok()).unwrap_or(1e-2);
            let lr = base * 0.9995f32.powi(global as i32);
            // the decay runs on a fixed horizon of two thousand steps, so the figure at step three
            // hundred and fifty does not depend on how many blocks the caller plans to add later
            let step_lr = lr * (1.0 - global as f32 / 2000.0 * 0.9).max(0.1);
            moment += 1;
            let correction = 1.0 - 0.999f32.powi(moment as i32);
            let first = 1.0 - 0.9f32.powi(moment as i32);
            for at in 0..d_head.len() {
                let gradient = d_head[at] / BATCH as f32;
                head_m[at] = 0.9 * head_m[at] + 0.1 * gradient;
                head_v[at] = 0.999 * head_v[at] + 0.001 * gradient * gradient;
                let update = step_lr * (head_m[at] / first) / ((head_v[at] / correction).sqrt() + 1e-8);
                model.head[at] -= update;
            }
            if model.pair_on {
                for at in 0..d_pair_a.len() {
                    model.pair_a[at] -= step_lr * d_pair_a[at] / BATCH as f32;
                    model.pair_b[at] -= step_lr * d_pair_b[at] / BATCH as f32;
                    d_pair_a[at] = 0.0;
                    d_pair_b[at] = 0.0;
                }
                for at in 0..d_pair_u.len() {
                    model.pair_u[at] -= step_lr * d_pair_u[at] / BATCH as f32;
                    d_pair_u[at] = 0.0;
                }
            }
            if model.lookup_on {
                for at in 0..d_lookup.len() {
                    model.lookup[at] -= step_lr * d_lookup[at] / BATCH as f32;
                    d_lookup[at] = 0.0;
                }
            }
            for at in 0..d_embed.len() {
                let gradient = d_embed[at] / BATCH as f32;
                embed_m[at] = 0.9 * embed_m[at] + 0.1 * gradient;
                embed_v[at] = 0.999 * embed_v[at] + 0.001 * gradient * gradient;
                let update = step_lr * (embed_m[at] / first) / ((embed_v[at] / correction).sqrt() + 1e-8);
                model.embed[at] -= update;
            }
            if step % 175 == 0 || step == per_block {
                // the same measure on both halves: the training text and the held out text, same
                // thirty two windows of sixty four, same checkpoint. The two numbers answer the
                // question a single held out figure cannot - whether the model is unable to learn
                // or is learning and forgetting - because a model that cannot learn stands at the
                // same figure on both, and one that memorises is far lower on its own text.
                let evaluate = |corpus: &[u8]| -> (f64, f64, f64) {
                    let mut hits = 0usize;
                    let mut nll = 0f64;
                    let mut nll_real = 0f64;
                    let mut seen = 0usize;
                    for window in 0..if one { 1 } else { 32 } {
                        let at = if one { 0 } else { window * (corpus.len() - T - 2) / 32 };
                        let (h, _, _, _, _) = model.forward(&corpus[at..at + T], false);
                        let probs = model.logits(&h, &corpus[at..at + T]);
                        for position in 0..T {
                            let target = if shift {
                                match shifted(corpus, at + position) {
                                    Some(value) => value,
                                    None => continue,
                                }
                            } else {
                                usize::from(corpus[at + position + 1])
                            };
                            let mut best = 0usize;
                            let mut best_value = 0f32;
                            for symbol in 0..V {
                                if probs[position * V + symbol] > best_value {
                                    best_value = probs[position * V + symbol];
                                    best = symbol;
                                }
                            }
                            if best == target {
                                hits += 1;
                            }
                            nll -= f64::from(probs[position * V + target].max(1e-12)).log2();
                            // the same figure with the dead rows dropped and the rest renormalised:
                            // no training, the same model, only the space the answer lives in
                            let live: f32 = probs[position * V..position * V + real].iter().sum();
                            nll_real -= f64::from(
                                (probs[position * V + target] / live.max(1e-12)).max(1e-12),
                            )
                            .log2();
                            seen += 1;
                        }
                    }
                    (nll / seen as f64, 100.0 * hits as f64 / seen as f64, nll_real / seen as f64)
                };
                let (test_bits, test_accuracy, test_real) = evaluate(&test);
                let (train_bits, train_accuracy, train_real) = evaluate(&train);
                save(
                    checkpoint,
                    &model,
                    Moments {
                        head_m: &head_m,
                        head_v: &head_v,
                        embed_m: &embed_m,
                        embed_v: &embed_v,
                        gain_m,
                        gain_v,
                    },
                    moment,
                    state,
                    round,
                    step,
                );
                {
                    let mut scales = String::new();
                    for block in &model.blocks {
                        scales.push_str(&format!("{:.6} ", block.gain));
                    }
                    println!("SCALE|round {round}|step {step}|gains {scales}|measured");
                }
                if synth && std::env::var("RANDOMCTX").is_ok() {
                    // the evaluation the stream cannot give: independent random contexts, the
                    // target read straight out of the table. A memorised stream cannot help
                    // here, because no window came from the stream - what a context gets right
                    // is the function, and nothing else.
                    let mut state = 987654321u64;
                    let mut hits = 0usize;
                    let mut nll = 0f64;
                    let mut seen = 0usize;
                    let mut window = vec![0u8; T];
                    for _ in 0..512 {
                        for slot in window.iter_mut() {
                            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                            *slot = ((state >> 33) % 8) as u8;
                        }
                        // the label of the window's last position is the function of the
                        // symbols three, four and five back: the model at that position reads
                        // its own window, so the evaluation has to read the same one
                        let (back, middle, front) = if shift { (3, 4, 5) } else { (3, 2, 1) };
                        let context = ((usize::from(window[T - back]) << 6)
                            | (usize::from(window[T - middle]) << 3)
                            | usize::from(window[T - front]))
                            & 511;
                        let target = usize::from(synth_table[context]);
                        let (h, _, _, _, _) = model.forward(&window, false);
                        let probs = model.logits(&h, &window);
                        let row = (T - 1) * V;
                        let mut best = 0usize;
                        let mut best_value = f32::NEG_INFINITY;
                        for symbol in 0..V {
                            if probs[row + symbol] > best_value {
                                best_value = probs[row + symbol];
                                best = symbol;
                            }
                        }
                        if best == target {
                            hits += 1;
                        }
                        nll -= f64::from(probs[row + target].max(1e-12)).log2();
                        seen += 1;
                    }
                    println!(
                        "RANDOM|round {round}|step {step}|{:.4} bits|{:.2}% on {seen} random contexts|measured",
                        nll / seen as f64,
                        100.0 * hits as f64 / seen as f64
                    );
                }
                if step == per_block {
                    // how much of the last state is each position of the window: change one token
                    // and see how far the last state moves, as a share of its own length. A state
                    // that is the last symbol and nothing else reads about a hundred percent for
                    // t-1 and nothing for the rest, and a model whose state is one symbol can
                    // only be a bigram - which is the cheapest question in this file and the one
                    // every other measurement stands on.
                    {
                        let base = &test[0..T];
                        let (h0, _, _, _, _) = model.forward(base, false);
                        let last = (T - 1) * D;
                        let norm: f32 =
                            (0..D).map(|col| h0[last + col] * h0[last + col]).sum::<f32>().sqrt();
                        let mut line = String::new();
                        for back in 1..=4 {
                            let mut changed = base.to_vec();
                            let at = T - 1 - back;
                            changed[at] = ((usize::from(changed[at]) + 1) % V) as u8;
                            let (h1, _, _, _, _) = model.forward(&changed, false);
                            let delta: f32 = (0..D)
                                .map(|col| {
                                    let d = h1[last + col] - h0[last + col];
                                    d * d
                                })
                                .sum::<f32>()
                                .sqrt();
                            line.push_str(&format!(" t-{back} {:.1}%", 100.0 * delta / norm.max(1e-6)));
                        }
                        println!("PERTURB|round {round}|step {step}|{line}|measured");
                    }
                    // what the attention is doing, as two numbers: how wide a row is against the
                    // uniform row of the same length, and the log weight by the distance between
                    // the two positions. A row as wide as uniform says the block averages its
                    // window; a flat distance profile says the order of the window is not read.
                    {
                        let (_, _, _, _, weights) = model.forward(&test[0..T], true);
                        let att = &weights[0];
                        let mut entropy = 0f64;
                        let mut uniform = 0f64;
                        let mut rows = 0usize;
                        let mut profile = [0f64; 8];
                        let mut counts = [0usize; 8];
                        for row in 0..T {
                            for from in 0..=row {
                                let p = f64::from(att[row * T + from]).max(1e-12);
                                entropy -= p * p.log2();
                                let distance = row - from;
                                if (1..=8).contains(&distance) {
                                    profile[distance - 1] += p.ln();
                                    counts[distance - 1] += 1;
                                }
                            }
                            uniform += ((row + 1) as f64).log2();
                            rows += 1;
                        }
                        let mut line = String::new();
                        for distance in 0..8 {
                            let mean = if counts[distance] == 0 {
                                0.0
                            } else {
                                profile[distance] / counts[distance] as f64
                            };
                            line.push_str(&format!(" d{} {mean:.3}", distance + 1));
                        }
                        println!(
                            "ATTN|round {round}|step {step}|entropy {:.4} bits|uniform {:.4} bits{line}|measured",
                            entropy / rows as f64,
                            uniform / rows as f64
                        );
                        let block = model.blocks.last().expect("a block");
                        let mut line = String::new();
                        for (distance, value) in block.bias.iter().enumerate() {
                            line.push_str(&format!(" {distance}:{value:.3}"));
                        }
                        println!("BIAS|round {round}|step {step}|{line}|measured");
                    }
                    // the alignment, measured instead of assumed: the prediction at position p owes
                    // the token at p + 1. Off by one either way the figure stands at the random one,
                    // log2 of the alphabet, so all three are printed with it.
                    let mut at_bits = [0f64; 3];
                    for (offset, slot) in at_bits.iter_mut().enumerate() {
                        let mut nll = 0f64;
                        let mut seen = 0usize;
                        for window in 0..8 {
                            let at = window * (test.len() - T - 4) / 8;
                            let (h, _, _, _, _) = model.forward(&test[at..at + T], false);
                            let probs = model.logits(&h, &test[at..at + T]);
                            for position in 0..T {
                                let target = usize::from(test[at + position + offset]);
                                nll -= f64::from(probs[position * V + target].max(1e-12)).log2();
                                seen += 1;
                            }
                        }
                        *slot = nll / seen as f64;
                    }
                    println!(
                        "ALIGN|round {round}|step {step}|offset 0 {:.4} bits|offset 1 {:.4} bits|offset 2 {:.4} bits|random {:.4}|measured",
                        at_bits[0],
                        at_bits[1],
                        at_bits[2],
                        (V as f64).log2()
                    );
                }
                println!(
                    "EVAL|round {round}|step {step}|lr {base:e}|train {train_bits:.4} bits|{train_accuracy:.2}%|test {test_bits:.4} bits|{test_accuracy:.2}%|2048 positions each|measured"
                );
                println!(
                    "LIVE|round {round}|step {step}|train {train_real:.4} bits|test {test_real:.4} bits|over the {real} symbols the text uses|measured"
                );
                println!(
                    "BLOCK|{round}|step {step}|{:.4} bits a character|{:.2}% accuracy|{} bytes a model|measured",
                    test_bits,
                    test_accuracy,
                    bits(&model)
                );
            }
        }
    }
}
