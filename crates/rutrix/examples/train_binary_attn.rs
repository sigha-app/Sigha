//! A binary transformer: every weight of the middle layers is one bit, the product is a popcount of
//! an xnor, and each layer carries a real scale. The embedding and the head stay int8, because a
//! binary first and last layer is a destroyed model. Blocks are added one at a time and the ones
//! before are frozen, so the output is a sum of what each round learned.
//!
//! Run: `cargo run --release --example train_binary_attn -- <steps a block> <blocks>`
//!
//! A short run reads the lookup table as flat, and that is the table and not the run: at twenty
//! steps, five hundred and twelve rows and two thousand and forty eight rows both come out at
//! 3.8614 bits on the held out text, and so does the same run with `NOLOOKUP` set and the table
//! switched off entirely. The table starts at zero and its rows are read one per position, so at
//! twenty steps it has moved nothing worth a bit. A curve over the table's rows is a curve at
//! seven hundred steps or more; anything shorter measures the rest of the model and reports the
//! table as an axis that does nothing.
//!
//! The constants that size a run are build time: `RUTRIX_D` sets the width (256 by default) and
//! `RUTRIX_SLOTS` the table's rows (512 by default). Every run prints `COST` with the peak memory
//! of the process, the bytes of the model, and the seconds a step took, so a point on a curve
//! carries its cost and not only its bits.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-26.

use rutrix::letters::Alphabet;
use rutrix::model::{
    BATCH, D, LOOKUP_SLOTS, Moments, Model, RANK, Shape, T, V, bit_sign, load, lookup_key,
    reportable,
    lookup_row, moments, pair_moments, save,
};

/// The held-out figure for a model, on the windows the evaluation always uses.
fn evaluate_with(
    model: &Model,
    corpus: &[u8],
    shift: bool,
    shifted: &dyn Fn(&[u8], usize) -> Option<usize>,
    one: bool,
    real: usize,
) -> (f64, f64, f64) {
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
            let live: f32 = probs[position * V..position * V + real].iter().sum();
            nll_real -= f64::from((probs[position * V + target] / live.max(1e-12)).max(1e-12)).log2();
            seen += 1;
        }
    }
    (nll / seen as f64, 100.0 * hits as f64 / seen as f64, nll_real / seen as f64)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    // the step count and the round count come from the command line, and from the environment
    // when there is no command line to speak of - which is the case inside a test
    let per_block: usize = args
        .get(1)
        .and_then(|a| a.parse().ok())
        .or_else(|| std::env::var("STEPS").ok().and_then(|v| v.parse().ok()))
        .unwrap_or(700);
    let blocks: usize = args
        .get(2)
        .and_then(|a| a.parse().ok())
        .or_else(|| std::env::var("BLOCKS").ok().and_then(|v| v.parse().ok()))
        .unwrap_or(3);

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
        // A second corpus is a second measurement, and the file a run read has to be the file
        // the report names. Generated unless `TRAIN` names a file: one binary that runs anywhere, and the same
        // bytes on every machine. A run that reads a corpus from outside says so with `TRAIN`.
        let (train_raw, test_raw) = match std::env::var("TRAIN") {
            Ok(train_path) => {
                let test_path = std::env::var("TEST")
                    .unwrap_or_else(|_| "/downloads/arabic_test.txt".to_string());
                (
                    std::fs::read_to_string(&train_path).expect("train"),
                    std::fs::read_to_string(&test_path).expect("test"),
                )
            }
            Err(_) => (
                String::from_utf8(rutrix::train::generated(20261225, 200_000)).expect("ascii"),
                String::from_utf8(rutrix::train::generated(20261226, 10_000)).expect("ascii"),
            ),
        };
        let letters = |text: &str| -> Vec<u32> { text.chars().map(|c| c as u32).collect() };
        let alphabet = Alphabet::from(&letters(&train_raw));
        (alphabet.encode(&letters(&train_raw)), alphabet.encode(&letters(&test_raw)))
    };

    // The lag task: the target at a position is the symbol `LAG` positions back in the same
    // random stream, and nothing else in the stream carries it. The three-symbol ladder is then
    // at its floor by construction - log2 of the alphabet - and the model's bits against that
    // floor is the only question the run answers. `LAG` unset leaves every number exactly as it
    // was: the target is the next symbol, read from the corpus itself, one code path.
    let lag: usize = std::env::var("LAG")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(0);
    let target_at = |stream: &[u8], index: usize| -> u8 {
        // the first `lag` positions have no symbol behind them; they fall back to the next symbol
        // so that the soft-target table and the alignment probe still build, and no window starts
        // there because the draw is offset by `lag`
        if lag == 0 || index + 1 < lag {
            stream[index + 1]
        } else {
            stream[index + 1 - lag]
        }
    };
    // The stream the lag task reads is uniform over 147 symbols, so the floor is log2(147) and
    // not the entropy of a text: a target drawn from a text would sit near 4.6 bits even for a
    // model that knows nothing, and the floor would then be a property of the corpus.
    let (train, test) = if lag > 0 {
        const LAG_SYMBOLS: usize = 147;
        let mut state = std::env::var("SEED")
            .ok()
            .and_then(|value| value.parse::<u64>().ok())
            .unwrap_or(424242)
            | 1;
        let mut draw = |n: usize| -> Vec<u8> {
            (0..n)
                .map(|_| {
                    state = state
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    ((state >> 33) % LAG_SYMBOLS as u64) as u8
                })
                .collect()
        };
        let length = train.len();
        let test_length = test.len();
        (draw(length), draw(test_length))
    } else {
        (train, test)
    };
    if lag > 0 {
        let mut seen = [false; 256];
        let mut live = 0usize;
        for symbol in train.iter() {
            if !seen[usize::from(*symbol)] {
                seen[usize::from(*symbol)] = true;
                live += 1;
            }
        }
        println!(
            "LAG|{lag} symbols back|{live} live symbols|floor {:.4} bits a target|the target is a copy of a symbol {lag} back, so no context shorter than {lag} carries it|measured",
            (live as f64).log2()
        );
    }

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
    let shape = Shape::from_env();
    // the seed rides in the environment: a shape that has to hold needs a second draw, and a
    // number from one draw is a number from one draw
    // The lookup table's step, as the divisor of the shared one. The table is V rows per context
    // and its gradient is summed over 256 symbols, so it moves faster than every other weight; the
    // rate is a divisor rather than a multiplier so that 1 is the plain run and a bigger number
    // slows the table down. A run that does not set it is the run that was there before.
    let lookup_rate: f32 = std::env::var("LOOKUP_RATE")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(1.0);
    let seed: u64 = std::env::var("SEED")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(424242);
    let mut model = Model::new(seed, shape);
    let mut head_m = vec![0f32; D * V];
    let mut head_v = vec![0f32; D * V];
    let mut embed_m = vec![0f32; V * D];
    let mut embed_v = vec![0f32; V * D];
    let mut moment = 0usize;
    let mut gain_m = 0f32;
    let mut gain_v = 0f32;
    let mut state = 99u64;
    // the step a resumed run starts counting from: the schedule and the batch draws are both
    // functions of the global step, so a run split across two processes lands where the
    // uninterrupted run would have landed, instead of starting over at step one
    let step0: usize = std::env::var("STEP0")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(0);
    let bits = |model: &Model| -> usize {
        // the embedding and the head are a byte a weight, a binary layer is a bit a weight
        // the lookup table is floats and the biggest table in the model, so a size that left it
        // out was the size of everything except the part that grows
        V * D + D * V + model.blocks.len() * D * D / 8 + LOOKUP_SLOTS * V * 4
    };
    println!(
        "MODEL|V {V}|d {D}|window {T}|batch {BATCH}|blocks {blocks} of {per_block} steps|corpus {}|measured",
        if lag > 0 {
            // the stream a lag run reads is generated, and the line has to say so or the number
            // is read as a number about the corpus
            "uniform 147 symbols, target is the symbol LAG back"
        } else if synth {
            "synthetic, 8 symbols, next = f(prev 3), 512 contexts"
        } else if std::env::var("TRAIN").is_ok() {
            // the file a run read has to be the file the report names
            "the file TRAIN names"
        } else {
            "generated, 26 letters, seed 20261225"
        }
    );

    let one = std::env::var("ONE").is_ok();
    let checkpoint = match std::env::var("CKPT_PATH") {
        Ok(path) => path,
        Err(_) if one => "/tmp/train_one_window.ckpt".to_string(),
        Err(_) => "/tmp/train_binary_attn.ckpt".to_string(),
    };
    let checkpoint = checkpoint.as_str();
    let pair_adam = std::env::var("PAIRADAM").is_ok();
    // one flat vector each over the three tables, in the order the dump writes them
    let mut pair_m = vec![0f32; 3 * V * RANK];
    let mut pair_v = vec![0f32; 3 * V * RANK];
    let mut pair_ma = vec![0f32; V * RANK];
    let mut pair_va = vec![0f32; V * RANK];
    let mut pair_mb = vec![0f32; V * RANK];
    let mut pair_vb = vec![0f32; V * RANK];
    let mut pair_mu = vec![0f32; RANK * V];
    let mut pair_vu = vec![0f32; RANK * V];
    let mut start_round = 1usize;
    let mut start_step = 1usize;
    if std::env::var("RESUME").is_ok()
        && let Some(saved) = load(checkpoint)
    {
        // the weights, then the moments the same dump carries after them
        model = Model::restore(&saved, shape);
        // the pair's moments come back with the weights, or a resumed run restarts Adam on the
        // three widest tables in the model
        {
            let span = V * RANK;
            let (saved_pair_m, saved_pair_v) = pair_moments(&saved);
            {
                pair_m.copy_from_slice(&saved_pair_m);
                pair_v.copy_from_slice(&saved_pair_v);
                pair_ma.copy_from_slice(&pair_m[0..span]);
                pair_mb.copy_from_slice(&pair_m[span..2 * span]);
                pair_mu.copy_from_slice(&pair_m[2 * span..3 * span]);
                pair_va.copy_from_slice(&pair_v[0..span]);
                pair_vb.copy_from_slice(&pair_v[span..2 * span]);
                pair_vu.copy_from_slice(&pair_v[2 * span..3 * span]);
            }
        }
        let (saved_gain_m, saved_gain_v, saved_head_m, saved_head_v, saved_embed_m, saved_embed_v) =
            moments(&saved);
        head_m = saved_head_m;
        head_v = saved_head_v;
        embed_m = saved_embed_m;
        embed_v = saved_embed_v;
        gain_m = saved_gain_m;
        gain_v = saved_gain_v;
        moment = saved.moment;
        state = saved.state;
        start_round = saved.round;
        start_step = saved.step + 1;
        println!("RESUME|round {start_round}|step {start_step}|{} blocks", saved.blocks);
    }

    if step0 > 0 {
        // a chunked run says where it is on the command line, so the checkpoint's own step is not
        // used to skip: the chunk trains its own steps from the weights it was handed
        start_step = 1;
    }

    // a chunk names the round it is training. Without it a chunked multi-block run trains every
    // round in every process, which is the same fault as retraining the earlier rounds: the run
    // looks like it resumed and did something else.
    let only_round: Option<usize> = std::env::var("ROUND").ok().and_then(|v| v.parse().ok());
    for round in 1..=blocks {
        while model.blocks.len() < round {
            model.add_block(1000 + model.blocks.len() as u64 + 1);
        }
        if let Some(only) = only_round
            && round != only
        {
            continue;
        }
        let frozen = model.blocks.len() - 1;
        let started = std::time::Instant::now();
        for step in 1..=per_block {
            // a round before the one the checkpoint was saved in has already been trained: the
            // condition used to skip only inside `start_round`, so a resumed multi-block run
            // retrained every earlier block on a model that had already learned them
            if round < start_round || (round == start_round && step < start_step) {
                continue;
            }
            // the last block trains, the ones before it are frozen
            // the schedule runs on the global step, so a run split across two calls and a run
            // that was never interrupted see the same learning rate at the same step
            let global = step0 + (round - 1) * per_block + step;
            // the base rate is the one number a sweep needs to move, so it comes from outside:
            // the packed weights step by a sign flip, and whether a step flips a weight at all is
            // the rate's business - too high and every weight turns every step, too low and none do
            let base: f32 = std::env::var("LR").ok().and_then(|v| v.parse().ok()).unwrap_or(1e-2);
            let lr = base * 0.9995f32.powi(global as i32);
            // the decay runs on a fixed horizon of two thousand steps, so the figure at step three
            // hundred and fifty does not depend on how many blocks the caller plans to add later
            let step_lr = lr * (1.0 - global as f32 / 2000.0 * 0.9).max(0.1);
            let mut d_head = vec![0f32; D * V];
            let mut d_lookup = vec![0f32; LOOKUP_SLOTS * V];
            let mut d_pair_a = vec![0f32; V * RANK];
            let mut d_pair_b = vec![0f32; V * RANK];
            let mut d_pair_u = vec![0f32; RANK * V];
            let mut d_embed = vec![0f32; V * D];
            let mut d_state_decay = vec![0f32; D];
            let mut d_state_gain = 0f32;
            for sample in 0..BATCH {
                // the window a step reads is a function of the seed and the step, not of how many
                // windows were read before it: a run cut into two processes reads the same
                // windows as a run that was never interrupted, and a number from a resume is the
                // number the single process would have printed
                let mut draw = seed
                    .wrapping_add((global as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
                    .wrapping_add((sample as u64).wrapping_mul(0xD1B5_4A32_D192_ED03));
                draw = draw.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                // `ONE` trains on one fixed window: a model that cannot memorise sixty four
                // tokens it sees every step has a broken backward or a broken shape, and no
                // amount of learning rate, blocks or recurrence will show it
                let at = if one { 0 } else { lag + (draw >> 33) as usize % (train.len() - T - 2 - lag) };
                let tokens = &train[at..at + T];
                let targets: Vec<u8> = (0..T).map(|position| target_at(&train, at + position)).collect();
                let targets = &targets[..];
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
                    // the lookup's row for this position, added once and outside the column loop:
                    // it is a row of the table and not a column of one, and inside that loop it
                    // was added D times over
                    if model.lookup_on {
                        let (back, middle, front) =
                            if model.shift { (2, 3, 4) } else { (2, 1, 0) };
                        if position >= back.max(middle).max(front) {
                            let context = lookup_key(
                                tokens[position - back],
                                tokens[position - middle],
                                tokens[position - front],
                            );
                            let teacher = if soft_on && global <= soft_until {
                                Some(&soft[usize::from(tokens[position]) * V..][..V])
                            } else {
                                None
                            };
                            lookup_row(&mut d_lookup, context, &probs[row..row + V], target, teacher);
                        }
                    }
                    for col in 0..D {
                        let hv = h[position * D + col] * inverse;
                        let mut back = 0.0f32;
                        for symbol in 0..V {
                            let d = if soft_on && global <= soft_until {
                                probs[row + symbol] - soft[usize::from(tokens[position]) * V + symbol]
                            } else {
                                probs[row + symbol] - if symbol == target { 1.0 } else { 0.0 }
                            };
                            d_head[symbol * D + col] += d * hv;
                            back += d * model.head[symbol * D + col];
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
                                d_pair_u[symbol * RANK + lane] += d * a * b;
                                d_a[lane] += d * model.pair_u[symbol * RANK + lane] * b;
                                d_pair_b[two + lane] += d * model.pair_u[symbol * RANK + lane] * a;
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
                    let mut d_bias = [0f32; T];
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
                if model.state_on {
                    let runs = model.state_run(tokens);
                    let mut d_run = vec![0f32; D];
                    for position in (0..T).rev() {
                        let token = usize::from(tokens[position]);
                        for col in 0..D {
                            d_state_gain += d_h[position * D + col] * runs[position * D + col];
                            d_run[col] += model.state_gain * d_h[position * D + col];
                            if model.state_ema {
                                let weight = 1.0 - model.state_decay[col];
                                d_embed[token * D + col] += d_run[col] * weight;
                                let previous = if position > 0 { runs[(position - 1) * D + col] } else { 0.0 };
                                d_state_decay[col] +=
                                    d_run[col] * (previous - model.embed[token * D + col]);
                            } else {
                                d_embed[token * D + col] += d_run[col];
                                if position > 0 {
                                    d_state_decay[col] += d_run[col] * runs[(position - 1) * D + col];
                                }
                            }
                            d_run[col] *= model.state_decay[col];
                        }
                    }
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
            // that was never interrupted see the same learning rate at the same step. The offset
            // was missing here and only here: the draws above counted from `step0` and the rate
            // below restarted from zero, so a resumed run replayed the first steps of the schedule
            // with the weights of the last. It is invisible over thirty steps and 0.023 bits over
            // five hundred, and it made every figure taken across two processes a figure about a
            // run that nobody had specified.
            let global = step0 + (round - 1) * per_block + step;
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
                // the pair's rows carry between one and twenty five thousand counts, and a plain
                // step moves every one of them by the same rate: the row that appears once is
                // dragged as hard as the row that appears twenty five thousand times. Adam scales
                // the step by the row's own history, which is what the head and the embedding
                // already do. PAIRADAM turns it on for the measurement.
                if pair_adam {
                    for at in 0..d_pair_a.len() {
                        let ga = d_pair_a[at] / BATCH as f32;
                        let gb = d_pair_b[at] / BATCH as f32;
                        pair_ma[at] = 0.9 * pair_ma[at] + 0.1 * ga;
                        pair_va[at] = 0.999 * pair_va[at] + 0.001 * ga * ga;
                        pair_mb[at] = 0.9 * pair_mb[at] + 0.1 * gb;
                        pair_vb[at] = 0.999 * pair_vb[at] + 0.001 * gb * gb;
                        model.pair_a[at] -= step_lr * (pair_ma[at] / first)
                            / ((pair_va[at] / correction).sqrt() + 1e-8);
                        model.pair_b[at] -= step_lr * (pair_mb[at] / first)
                            / ((pair_vb[at] / correction).sqrt() + 1e-8);
                        d_pair_a[at] = 0.0;
                        d_pair_b[at] = 0.0;
                    }
                    for at in 0..d_pair_u.len() {
                        let gu = d_pair_u[at] / BATCH as f32;
                        pair_mu[at] = 0.9 * pair_mu[at] + 0.1 * gu;
                        pair_vu[at] = 0.999 * pair_vu[at] + 0.001 * gu * gu;
                        model.pair_u[at] -= step_lr * (pair_mu[at] / first)
                            / ((pair_vu[at] / correction).sqrt() + 1e-8);
                        d_pair_u[at] = 0.0;
                    }
                } else {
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
            }
            if model.lookup_on {
                for at in 0..d_lookup.len() {
                    model.lookup[at] -= step_lr / lookup_rate * d_lookup[at] / BATCH as f32;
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
            if model.state_on {
                for col in 0..D {
                    model.state_decay[col] -= step_lr * d_state_decay[col] / BATCH as f32;
                    // The decay is a weight on a running sum, so a value at or above one is not a
                    // slow memory but a product of sixty four factors above one. On the eight
                    // symbol corpus it reached 4.17 at step seven, the state was 1.3e38 on the same
                    // step and the whole pass was NaN at eight. A decay is a decay.
                    model.state_decay[col] = model.state_decay[col].clamp(0.0, 0.9999);
                }
                // The gain's own step, thirty times the rest of the run. The state starts at
                // zero and has to earn its place, and at the shared rate it barely moves: the
                // sweep at seven hundred steps on 2,048 held out positions reads 3.2409 at one,
                // 3.2269 at ten, 3.2240 at thirty and 3.2360 at a hundred. Ten and thirty are
                // inside the noise of each other on the second seed, so thirty is the safe end.
                let state_rate: f32 = std::env::var("STATE_RATE")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(30.0);
                model.state_gain -= state_rate * step_lr * d_state_gain / BATCH as f32;
            }
            if step % 175 == 0 || step == per_block {
                // the same measure on both halves: the training text and the held out text, same
                // thirty two windows of sixty four, same checkpoint. The two numbers answer the
                // question a single held out figure cannot - whether the model is unable to learn
                // or is learning and forgetting - because a model that cannot learn stands at the
                // same figure on both, and one that memorises is far lower on its own text.
                let evaluate = |corpus: &[u8]| -> (f64, f64, f64, usize, f64, f64) {
                    let mut hits = 0usize;
                    let mut nll = 0f64;
                    // the second moment of the same losses, so the figure comes with its own
                    // sampling error: a difference between two runs smaller than twice this is a
                    // difference between two draws, not between two models
                    let mut nll2 = 0f64;
                    let mut nll_real = 0f64;
                    // a probability that had to be clamped is a model that has stopped being a
                    // distribution: the figure that follows it is the floor and not a measurement
                    let mut poisoned = 0usize;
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
                                usize::from(target_at(corpus, at + position))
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
                            if !probs[position * V + target].is_finite()
                                || probs[position * V + target] <= 1e-12
                            {
                                poisoned += 1;
                            }
                            let loss = -f64::from(probs[position * V + target].max(1e-12)).log2();
                            nll += loss;
                            nll2 += loss * loss;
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
                    let mean = nll / seen as f64;
                    let variance = (nll2 / seen as f64 - mean * mean).max(0.0);
                    (
                        mean,
                        100.0 * hits as f64 / seen as f64,
                        nll_real / seen as f64,
                        poisoned,
                        (variance / seen as f64).sqrt(),
                        variance.sqrt(),
                    )
                };
                let (test_bits, test_accuracy, test_real, test_poisoned, test_se, test_sd) =
                    evaluate(&test);
                let (train_bits, train_accuracy, train_real, train_poisoned, train_se, train_sd) =
                    evaluate(&train);
                // a figure that is not a number is not a figure: a run that prints the loss floor
                // instead of stopping is a measurement that cannot fail
                for (name, value, poisoned) in [
                    ("train bits", train_bits, train_poisoned),
                    ("test bits", test_bits, test_poisoned),
                ] {
                    if poisoned > 0 {
                        eprintln!(
                            "REFUSED|{name}|{poisoned} of the positions were clamped or not a number|a figure built on a broken distribution is not a figure"
                        );
                        std::process::exit(3);
                    }
                    if !reportable(value) {
                        eprintln!(
                            "REFUSED|{name}|{value}|the run stopped instead of printing a figure it cannot stand behind"
                        );
                        std::process::exit(3);
                    }
                }
                {
                    let span = V * RANK;
                    pair_m[0..span].copy_from_slice(&pair_ma);
                    pair_m[span..2 * span].copy_from_slice(&pair_mb);
                    pair_m[2 * span..3 * span].copy_from_slice(&pair_mu);
                    pair_v[0..span].copy_from_slice(&pair_va);
                    pair_v[span..2 * span].copy_from_slice(&pair_vb);
                    pair_v[2 * span..3 * span].copy_from_slice(&pair_vu);
                }
                save(
                    checkpoint,
                    &model,
                    Moments {
                        head_m: &head_m,
                        head_v: &head_v,
                        embed_m: &embed_m,
                        embed_v: &embed_v,
                        pair_m: &pair_m,
                        pair_v: &pair_v,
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
                        for back in [1usize, 2, 3, 4, 8, 16, 32] {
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
                    "EVAL|round {round}|step {global}|lr {base:e}|train {train_bits:.4} bits|{train_accuracy:.2}%|test {test_bits:.4} bits|{test_accuracy:.2}%|2048 positions each|test sd {test_sd:.4} se {test_se:.4}|train sd {train_sd:.4} se {train_se:.4}|measured"
                );
                // the state's own size, beside the figure it produces. The state is the one path
                // that carries a position, so a norm that grows is a path that will run away, and
                // the decay is what decides whether it does. Printed, not tested: a reader who sees
                // the number can see the collapse coming.
                //
                // The mean decay is a bad summary of this vector - it sat at 0.50 for two thousand
                // steps while the columns spread from 0.16 to 0.89 - so the range and the gain go
                // beside it, and the gain is the weight the readout puts on the state at all.
                if model.state_on {
                    let runs = model.state_run_carry(&test[0..T], &[]);
                    let last = &runs[(T - 1) * D..T * D];
                    let norm = last
                        .iter()
                        .map(|value| f64::from(*value) * f64::from(*value))
                        .sum::<f64>()
                        .sqrt();
                    let peak = last.iter().fold(0f32, |top, value| top.max(value.abs()));
                    let decay = model
                        .state_decay
                        .iter()
                        .map(|value| f64::from(*value))
                        .sum::<f64>()
                        / D as f64;
                    let low = model
                        .state_decay
                        .iter()
                        .fold(f32::INFINITY, |top, value| top.min(*value));
                    let high = model
                        .state_decay
                        .iter()
                        .fold(f32::NEG_INFINITY, |top, value| top.max(*value));
                    println!(
                        "STATE|round {round}|step {global}|norm {norm:.3}|max {peak:.3}|decay mean {decay:.4}|decay range {low:.4}..{high:.4}|state gain {:.4}|measured",
                        model.state_gain
                    );
                }
                if let Ok(path) = std::env::var("EVAL_OUT") {
                    // the step rides in the file, so a figure read from it cannot be a figure from
                    // another step: two readers of one number that can be one step apart is how a
                    // print and a file came to look like they disagreed
                    let _ = std::fs::write(
                        &path,
                        format!("{train_bits:.4} {test_bits:.4} {global}"),
                    );
                }
                println!(
                    "LIVE|round {round}|step {step}|train {train_real:.4} bits|test {test_real:.4} bits|over the {real} symbols the text uses|measured"
                );
                println!(
                    "BLOCK|{round}|step {step}|{:.4} bits a character|{:.2}% accuracy|{} bytes a model|measured",
                    test_bits,
                    test_accuracy,
                    bits(&model)
                );
                // what the run cost: the peak the process reached, and the seconds a step took.
                // The peak is the process and not the model - the training holds a gradient and
                // two moment vectors the size of every table - so the two are printed apart.
                let peak = std::fs::read_to_string("/proc/self/status")
                    .ok()
                    .and_then(|status| {
                        status
                            .lines()
                            .find(|line| line.starts_with("VmHWM:"))
                            .and_then(|line| line.split_whitespace().nth(1)?.parse::<usize>().ok())
                    })
                    .unwrap_or(0);
                if std::env::var("VERIFY_RESTORE").is_ok() {
                    // the model that was just saved, read back: a checkpoint that trains but does
                    // not evaluate is a checkpoint nobody can use, and the two figures have to be
                    // the same or the saving is what is broken
                    if let Some(saved) = load(checkpoint) {
                        let back = Model::restore(&saved, shape);
                        let (bits_back, _, _) = evaluate_with(&back, &test, shift, &shifted, one, real);
                        println!(
                            "RESTORE|round {round}|step {step}|in memory {test_bits:.4} bits|read back {bits_back:.4} bits|measured"
                        );
                    }
                }
                println!(
                    "COST|round {round}|step {global}|peak {peak} kB|{} bytes a model|{:.3} s a step|measured",
                    bits(&model),
                    started.elapsed().as_secs_f64() / step as f64
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    /// The training path, run the way the shell runs it, because the backward lives in this file
    /// and a test that recomputed the gradient would test the test.
    ///
    /// The mark, measured on both trees at three hundred steps on the corpus this test writes:
    /// the head's backward indexing the cells the forward read gives **0.4990** held out; the
    /// backward indexing by column, which is the fault this was written for, gives **0.5614**.
    /// The line is 0.53, between them. It was 3.5 while the test read the Arabic text, and on
    /// this corpus 3.5 passed on the broken tree as well - a line that every tree clears is not
    /// a guard, which is why the fault was run again before the number was written down.
    #[test]
    fn a_hundred_steps_take_the_held_out_figure_down() {
        let out = std::env::temp_dir().join("rutrix-train-test.txt");
        unsafe {
            std::env::set_var("STEPS", "300");
            std::env::set_var("BLOCKS", "1");
            // the corpus is written by the test: a held-out figure measured on a file that is
            // not in this repository is a figure no runner can reproduce
            std::env::set_var("SYNTH", "1");
            std::env::set_var("SEED", "424242");
            std::env::set_var("PAIR", "1");
            std::env::set_var("PAIRADAM", "1");
            std::env::set_var("EVAL_OUT", &out);
            std::env::set_var("CKPT_PATH", "/tmp/rutrix-train-test.ckpt");
        }
        crate::main();
        let text = std::fs::read_to_string(&out).expect("the eval wrote nothing");
        let mut tokens = text.split_whitespace();
        let _train: f64 = tokens.next().expect("a train figure").parse().expect("a number");
        let test_bits: f64 = tokens.next().expect("a test figure").parse().expect("a number");
        let step: usize = tokens.next().expect("a step").parse().expect("a number");
        assert_eq!(step, 300, "the file holds step {step}, and the run reported another");
        // The line, re-measured on the (seed, step) engine. It was 0.53 because the figure was
        // 0.4990, and 0.4990 was reached through a fault: the lookup's gradient was added once a
        // column, so the table's term was multiplied by the width and the table carried the
        // corpus on its own. #1224 reads that row once, the table is back at its honest size, and
        // the same run reads 1.2156 at 72.12% against 12.5% chance. The table does not recover
        // 0.4990 at any step size: Adam at 0.1x of the head's rate reads 1.2158 and at 1.0x reads
        // 1.2741. The line is 1.30, which is between the honest figure and the floor.
        assert!(test_bits < 1.30, "the held out figure is {test_bits}, which is not learning");
        // The same run with the state on. The guard as it was written never touched the state
        // path, and the state path was the one that died: an unclamped decay crossed one on the
        // eighth symbol, the pass was NaN at step eight, and the guard could not see it.
        let state_out = std::env::temp_dir().join("rutrix-train-test-state.txt");
        unsafe {
            std::env::set_var("STATE", "1");
            std::env::set_var("EVAL_OUT", &state_out);
            std::env::set_var("CKPT_PATH", "/tmp/rutrix-train-test-state.ckpt");
        }
        crate::main();
        let text = std::fs::read_to_string(&state_out).expect("the state eval wrote nothing");
        let mut tokens = text.split_whitespace();
        let _train: f64 = tokens.next().expect("a train figure").parse().expect("a number");
        let state_bits: f64 = tokens.next().expect("a test figure").parse().expect("a number");
        assert!(
            state_bits.is_finite() && state_bits < 1.2,
            "the state run reads {state_bits}, which is the loss floor or worse"
        );
    }
}
