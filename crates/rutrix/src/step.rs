//! One step of learning, in the library.
//!
//! The trainer and the binary that talks have to take the same step, or the loss one reports and
//! the loss the other prints are two numbers nobody can compare - the same argument as the single
//! forward, one level up. So the step lives here, once, and every caller says at its call site
//! what it learns with.

use crate::model::{BATCH, D, LOOKUP_SLOTS, Model, RANK, T, V, bit_sign, lookup_key, lookup_row};

/// The shifted task's label. Named, because a bare `&dyn Fn(&[u8], usize) -> Option<usize>` inside
/// an `Option` is a type clippy reads as too complex, and because the lifetime has to be on the
/// alias: without it the closure is forced to `'static` and a table built in the caller stops
/// living long enough.
pub type Shifted<'a> = dyn Fn(&[u8], usize) -> Option<usize> + 'a;

/// What a step learns with, as arguments and not as a mode: a reader can see at the call site
/// whether this run learns from a soft target, and there is no second step for it to hide in.
pub struct Learning<'a> {
    pub seed: u64,
    pub one: bool,
    pub shift: bool,
    /// The shifted task's label, when the run is the synthetic one.
    pub shifted: Option<&'a Shifted<'a>>,
    /// The ctx.lag task's distance: the label of a position is the symbol this many back, and zero is
    /// the ordinary next-symbol task.
    pub lag: usize,
    /// The soft target: the row of what came next, and the step after which it is dropped.
    pub soft: Option<(&'a [f32], usize)>,
    /// Whether the pair's three tables take an Adam step or a plain one.
    pub pair_adam: bool,
    /// The lookup table's step, as a divisor of the shared one.
    pub lookup_rate: f32,
}

/// Everything a step carries between calls: the optimizer's moments and the counters.
pub struct TrainState {
    pub gain_m: f32,
    pub gain_v: f32,
    pub head_m: Vec<f32>,
    pub head_v: Vec<f32>,
    pub embed_m: Vec<f32>,
    pub embed_v: Vec<f32>,
    pub pair_ma: Vec<f32>,
    pub pair_mb: Vec<f32>,
    pub pair_mu: Vec<f32>,
    pub pair_va: Vec<f32>,
    pub pair_vb: Vec<f32>,
    pub pair_vu: Vec<f32>,
    pub moment: usize,
    pub draw: u64,
}

/// One step on one window drawn from `corpus`, and the loss it took.
pub fn step(
    model: &mut Model,
    train: &mut TrainState,
    corpus: &[u8],
    ctx: &Learning<'_>,
    lr: f32,
    global: usize,
) -> f64 {
    let step_lr = lr * (1.0 - global as f32 / 2000.0 * 0.9).max(0.1);
    let (soft_on, soft_until, soft_table) = match ctx.soft {
        Some((table, until)) => (true, until, table),
        None => (false, 0usize, &[][..]),
    };
    let mut nll = 0f64;
    let mut seen = 0usize;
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
                let mut draw = ctx.seed
                    .wrapping_add((global as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
                    .wrapping_add((sample as u64).wrapping_mul(0xD1B5_4A32_D192_ED03));
                draw = draw.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                // `ONE` trains on one fixed window: a model that cannot memorise sixty four
                // tokens it sees every step has a broken backward or a broken shape, and no
                // amount of learning rate, blocks or recurrence will show it
                let at = if ctx.one { 0 } else { ctx.lag + (draw >> 33) as usize % (corpus.len() - T - 2 - ctx.lag) };
                let tokens = &corpus[at..at + T];
                let targets: Vec<u8> = (0..T)
                    .map(|position| {
                        let index = at + position;
                        if ctx.lag == 0 || index + 1 < ctx.lag {
                            corpus[index + 1]
                        } else {
                            corpus[index + 1 - ctx.lag]
                        }
                    })
                    .collect();
                let targets = &targets[..];
                let (h, snapshots, queries, keys, weights) = model.forward(tokens, true);
                let probs = model.logits(&h, tokens);
                let mut d_h = vec![0f32; T * D];
                let inverse = 1.0 / (D as f32).sqrt();
                for position in 0..T {
                    let target = if ctx.shift {
                        match ctx.shifted.and_then(|label| label(tokens, position)) {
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
                    nll -= f64::from(probs[row + target].max(1e-12)).log2();
                    seen += 1;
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
                                Some(&soft_table[usize::from(tokens[position]) * V..][..V])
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
                                probs[row + symbol] - soft_table[usize::from(tokens[position]) * V + symbol]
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
                    let learning = index == model.blocks.len() - 1;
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
                        train.gain_m = 0.9 * train.gain_m + 0.1 * gradient;
                        train.gain_v = 0.999 * train.gain_v + 0.001 * gradient * gradient;
                        let count = (train.moment + 1) as i32;
                        let corrected = 1.0 - 0.999f32.powi(count);
                        block_mut.gain -=
                            1e-3 * (train.gain_m / (1.0 - 0.9f32.powi(count))) / ((train.gain_v / corrected).sqrt() + 1e-8);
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
            let step_lr = lr * (1.0 - global as f32 / 2000.0 * 0.9).max(0.1);
            train.moment += 1;
            let correction = 1.0 - 0.999f32.powi(train.moment as i32);
            let first = 1.0 - 0.9f32.powi(train.moment as i32);
            for at in 0..d_head.len() {
                let gradient = d_head[at] / BATCH as f32;
                train.head_m[at] = 0.9 * train.head_m[at] + 0.1 * gradient;
                train.head_v[at] = 0.999 * train.head_v[at] + 0.001 * gradient * gradient;
                let update = step_lr * (train.head_m[at] / first) / ((train.head_v[at] / correction).sqrt() + 1e-8);
                model.head[at] -= update;
            }
            if model.pair_on {
                // the pair's rows carry between one and twenty five thousand counts, and a plain
                // step moves every one of them by the same rate: the row that appears once is
                // dragged as hard as the row that appears twenty five thousand times. Adam scales
                // the step by the row's own history, which is what the head and the embedding
                // already do. PAIRADAM turns it on for the measurement.
                if ctx.pair_adam {
                    for at in 0..d_pair_a.len() {
                        let ga = d_pair_a[at] / BATCH as f32;
                        let gb = d_pair_b[at] / BATCH as f32;
                        train.pair_ma[at] = 0.9 * train.pair_ma[at] + 0.1 * ga;
                        train.pair_va[at] = 0.999 * train.pair_va[at] + 0.001 * ga * ga;
                        train.pair_mb[at] = 0.9 * train.pair_mb[at] + 0.1 * gb;
                        train.pair_vb[at] = 0.999 * train.pair_vb[at] + 0.001 * gb * gb;
                        model.pair_a[at] -= step_lr * (train.pair_ma[at] / first)
                            / ((train.pair_va[at] / correction).sqrt() + 1e-8);
                        model.pair_b[at] -= step_lr * (train.pair_mb[at] / first)
                            / ((train.pair_vb[at] / correction).sqrt() + 1e-8);
                        d_pair_a[at] = 0.0;
                        d_pair_b[at] = 0.0;
                    }
                    for at in 0..d_pair_u.len() {
                        let gu = d_pair_u[at] / BATCH as f32;
                        train.pair_mu[at] = 0.9 * train.pair_mu[at] + 0.1 * gu;
                        train.pair_vu[at] = 0.999 * train.pair_vu[at] + 0.001 * gu * gu;
                        model.pair_u[at] -= step_lr * (train.pair_mu[at] / first)
                            / ((train.pair_vu[at] / correction).sqrt() + 1e-8);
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
                    model.lookup[at] -= step_lr / ctx.lookup_rate * d_lookup[at] / BATCH as f32;
                    d_lookup[at] = 0.0;
                }
            }
            for at in 0..d_embed.len() {
                let gradient = d_embed[at] / BATCH as f32;
                train.embed_m[at] = 0.9 * train.embed_m[at] + 0.1 * gradient;
                train.embed_v[at] = 0.999 * train.embed_v[at] + 0.001 * gradient * gradient;
                let update = step_lr * (train.embed_m[at] / first) / ((train.embed_v[at] / correction).sqrt() + 1e-8);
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
    if seen == 0 {
        return f64::INFINITY;
    }
    nll / seen as f64
}
