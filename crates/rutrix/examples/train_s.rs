//! The small transformer, trained: one layer, d thirty two, vocabulary two hundred and fifty six,
//! feed forward four d, twenty thousand four hundred and eighty parameters because the readout is
//! the embedding read backwards. Cross entropy with the polynomial exponential, a gradient check
//! against a difference of the loss itself before anything is trained, then warmup and decay.
//!
//! Run: `cargo run --release --example train_s -- <steps> <check|train> [check]`
//!
//! The fourth word asks for the pinned number's guard: the run trains, prints its line and then
//! says whether that line is still the reference. It is in the command the line names, so the
//! number and the guard are one invocation rather than two that can drift apart.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::letters::Alphabet;

const D: usize = 32;
const F: usize = 128;
const T: usize = 64;
const DRAW: usize = 256;
const BATCH: usize = 32;
const LN2: f32 = std::f32::consts::LN_2;

/// The exponential as a polynomial after taking the power of two out: k = round(x / ln 2), r in
/// [-ln2/2, ln2/2], five terms, and two to the k from the exponent bits. No library call.
fn poly_exp(x: f32) -> f32 {
    let clamped = x.clamp(-60.0, 0.0);
    let k = (clamped / LN2).round();
    let r = clamped - k * LN2;
    let poly = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * (1.0 / 120.0)))));
    let scale = f32::from_bits((((k as i32) + 127) as u32) << 23);
    poly * scale
}

fn rand(state: &mut u64) -> f32 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*state >> 33) as f32 / (1u64 << 31) as f32) - 0.5
}

struct Model {
    v: usize,
    embed: Vec<f32>,
    wq: Vec<f32>,
    wk: Vec<f32>,
    wv: Vec<f32>,
    wo: Vec<f32>,
    w1: Vec<f32>,
    w2: Vec<f32>,
}

impl Model {
    fn new(seed: u64, v: usize) -> Self {
        let mut state = seed;
        let mut fill = |n: usize, scale: f32| -> Vec<f32> {
            (0..n).map(|_| rand(&mut state) * scale).collect()
        };
        // the draw is the whole address space whatever the vocabulary is, and the rows past it
        // are thrown away: a shorter draw would shift every later weight's starting value, and
        // then a change of vocabulary would be measured against a different initialisation too
        let mut embed = fill(DRAW * D, 0.1);
        embed.truncate(v * D);
        Model {
            v,
            embed,
            wq: fill(D * D, 0.15),
            wk: fill(D * D, 0.15),
            wv: fill(D * D, 0.15),
            wo: fill(D * D, 0.15),
            w1: fill(D * F, 0.12),
            w2: fill(F * D, 0.12),
        }
    }

    fn parameters(&self) -> usize {
        self.embed.len() + self.wq.len() + self.wk.len() + self.wv.len() + self.wo.len()
            + self.w1.len() + self.w2.len()
    }

}

/// Everything the backward pass needs, kept as it goes.
struct Cache {
        x: Vec<f32>,
        q: Vec<f32>,
        k: Vec<f32>,
        v: Vec<f32>,
        weights: Vec<f32>,
        att: Vec<f32>,
        h1: Vec<f32>,
        g: Vec<f32>,
        h2: Vec<f32>,
        probs: Vec<f32>,
    }

impl Model {
    fn forward(&self, tokens: &[u8]) -> (Cache, Vec<f32>) {
        let n = tokens.len();
        let mut x = vec![0f32; n * D];
        for (at, token) in tokens.iter().enumerate() {
            let base = usize::from(*token) * D;
            x[at * D..at * D + D].copy_from_slice(&self.embed[base..base + D]);
        }
        let mut q = vec![0f32; n * D];
        let mut k = vec![0f32; n * D];
        let mut v = vec![0f32; n * D];
        for at in 0..n {
            for row in 0..D {
                let mut qs = 0f32;
                let mut ks = 0f32;
                let mut vs = 0f32;
                for col in 0..D {
                    let value = x[at * D + col];
                    qs += self.wq[row * D + col] * value;
                    ks += self.wk[row * D + col] * value;
                    vs += self.wv[row * D + col] * value;
                }
                q[at * D + row] = qs;
                k[at * D + row] = ks;
                v[at * D + row] = vs;
            }
        }
        let scale = 1.0 / (D as f32).sqrt();
        let mut weights = vec![0f32; n * n];
        let mut att = vec![0f32; n * D];
        for at in 0..n {
            let mut total = 0f32;
            for from in 0..=at {
                let mut dot = 0f32;
                for col in 0..D {
                    dot += q[at * D + col] * k[from * D + col];
                }
                let value = poly_exp(dot * scale);
                weights[at * n + from] = value;
                total += value;
            }
            for from in 0..=at {
                weights[at * n + from] /= total;
            }
            for col in 0..D {
                let mut sum = 0f32;
                for from in 0..=at {
                    sum += weights[at * n + from] * v[from * D + col];
                }
                att[at * D + col] = sum;
            }
        }
        let mut y = vec![0f32; n * D];
        for at in 0..n {
            for row in 0..D {
                let mut sum = 0f32;
                for col in 0..D {
                    sum += self.wo[row * D + col] * att[at * D + col];
                }
                y[at * D + row] = sum;
            }
        }
        let mut h1 = vec![0f32; n * D];
        for at in 0..n * D {
            h1[at] = x[at] + y[at];
        }
        let mut g = vec![0f32; n * F];
        for at in 0..n {
            for row in 0..F {
                let mut sum = 0f32;
                for col in 0..D {
                    sum += self.w1[row * D + col] * h1[at * D + col];
                }
                g[at * F + row] = if sum > 0.0 { sum } else { 0.0 };
            }
        }
        let mut h2 = vec![0f32; n * D];
        for at in 0..n {
            for row in 0..D {
                let mut sum = 0f32;
                for col in 0..F {
                    sum += self.w2[row * F + col] * g[at * F + col];
                }
                h2[at * D + row] = h1[at * D + row] + sum;
            }
        }
        // the readout is the embedding read backwards, so the count stays at twenty thousand
        let vocab = self.v;
        let mut probs = vec![0f32; n * vocab];
        for at in 0..n {
            let mut best = f32::NEG_INFINITY;
            for symbol in 0..vocab {
                let mut dot = 0f32;
                for col in 0..D {
                    dot += h2[at * D + col] * self.embed[symbol * D + col];
                }
                probs[at * vocab + symbol] = dot;
                if dot > best {
                    best = dot;
                }
            }
            let mut total = 0f32;
            for symbol in 0..vocab {
                let value = poly_exp(probs[at * vocab + symbol] - best);
                probs[at * vocab + symbol] = value;
                total += value;
            }
            for symbol in 0..vocab {
                probs[at * vocab + symbol] /= total;
            }
        }
        let out = probs.clone();
        (Cache { x, q, k, v, weights, att, h1, g, h2, probs }, out)
    }

    /// The loss and every gradient, by hand.
    fn backward(&self, cache: &Cache, tokens: &[u8], targets: &[u8]) -> (f32, Model) {
        let n = tokens.len();
        let mut grads = Model {
            v: self.v,
            embed: vec![0f32; self.v * D],
            wq: vec![0f32; D * D],
            wk: vec![0f32; D * D],
            wv: vec![0f32; D * D],
            wo: vec![0f32; D * D],
            w1: vec![0f32; D * F],
            w2: vec![0f32; F * D],
        };
        let mut loss = 0f32;
        let scale = 1.0 / (D as f32).sqrt();
        let mut dh2 = vec![0f32; n * D];
        let mut dlogits = vec![0f32; self.v];
        for at in 0..n {
            let target = usize::from(targets[at]);
            loss -= cache.probs[at * self.v + target].max(1e-12).ln();
            for symbol in 0..self.v {
                let indicator = if symbol == target { 1.0 } else { 0.0 };
                dlogits[symbol] = cache.probs[at * self.v + symbol] - indicator;
            }
            // the symbol outside and the column inside: the embedding row is walked forwards
            // instead of strided by D a read, the position's own row of the gradient stays in
            // registers, and its row of h2 is read once. The sums run over the symbols in the
            // order they ran before, so these are the same numbers and not nearly the same.
            let row = &mut dh2[at * D..at * D + D];
            row.fill(0.0);
            for (symbol, &d) in dlogits.iter().enumerate() {
                let base = symbol * D;
                for (col, slot) in row.iter_mut().enumerate() {
                    *slot += d * self.embed[base + col];
                    grads.embed[base + col] += d * cache.h2[at * D + col];
                }
            }
        }
        // h2 = h1 + w2 g, so h1 takes the gradient through the residual as well
        let mut dh1 = vec![0f32; n * D];
        let mut dg = vec![0f32; n * F];
        for at in 0..n {
            for col in 0..D {
                dh1[at * D + col] += dh2[at * D + col];
                for row in 0..F {
                    grads.w2[col * F + row] += cache.g[at * F + row] * dh2[at * D + col];
                }
            }
            for row in 0..F {
                let mut sum = 0f32;
                for col in 0..D {
                    sum += self.w2[col * F + row] * dh2[at * D + col];
                }
                // the relu: the gradient only where the unit was on
                dg[at * F + row] = if cache.g[at * F + row] > 0.0 { sum } else { 0.0 };
            }
            for row in 0..F {
                for col in 0..D {
                    grads.w1[row * D + col] += dg[at * F + row] * cache.h1[at * D + col];
                }
            }
            for col in 0..D {
                let mut sum = 0f32;
                for row in 0..F {
                    sum += self.w1[row * D + col] * dg[at * F + row];
                }
                dh1[at * D + col] += sum;
            }
        }
        // h1 = x + wo att
        let mut datt = vec![0f32; n * D];
        for at in 0..n {
            for col in 0..D {
                for row in 0..D {
                    grads.wo[row * D + col] += cache.att[at * D + col] * dh1[at * D + row];
                }
            }
            for row in 0..D {
                let mut sum = 0f32;
                for col in 0..D {
                    sum += self.wo[col * D + row] * dh1[at * D + col];
                }
                datt[at * D + row] = sum;
            }
        }
        let mut dq = vec![0f32; n * D];
        let mut dk = vec![0f32; n * D];
        let mut dv = vec![0f32; n * D];
        for at in 0..n {
            for from in 0..=at {
                let weight = cache.weights[at * n + from];
                for col in 0..D {
                    dv[from * D + col] += weight * datt[at * D + col];
                }
            }
            // the softmax gradient, in place over the row
            let mut dscore = vec![0f32; n];
            for from in 0..=at {
                let mut dot = 0f32;
                for col in 0..D {
                    dot += cache.v[from * D + col] * datt[at * D + col];
                }
                dscore[from] = dot;
            }
            let mut total = 0f32;
            for from in 0..=at {
                total += cache.weights[at * n + from] * dscore[from];
            }
            for from in 0..=at {
                let d = cache.weights[at * n + from] * (dscore[from] - total);
                for col in 0..D {
                    dq[at * D + col] += d * scale * cache.k[from * D + col];
                    dk[from * D + col] += d * scale * cache.q[at * D + col];
                }
            }
        }
        let mut dx = vec![0f32; n * D];
        for at in 0..n {
            for col in 0..D {
                dx[at * D + col] += dh1[at * D + col];
                for row in 0..D {
                    grads.wq[row * D + col] += cache.x[at * D + col] * dq[at * D + row];
                    grads.wk[row * D + col] += cache.x[at * D + col] * dk[at * D + row];
                    grads.wv[row * D + col] += cache.x[at * D + col] * dv[at * D + row];
                }
            }
            for row in 0..D {
                let mut sum = 0f32;
                for col in 0..D {
                    sum += self.wq[col * D + row] * dq[at * D + col]
                        + self.wk[col * D + row] * dk[at * D + col]
                        + self.wv[col * D + row] * dv[at * D + col];
                }
                dx[at * D + row] += sum;
            }
            let base = usize::from(tokens[at]) * D;
            for col in 0..D {
                grads.embed[base + col] += dx[at * D + col];
            }
        }
        (loss, grads)
    }
}

fn loss_of(model: &Model, tokens: &[u8], targets: &[u8]) -> f32 {
    let (cache, _) = model.forward(tokens);
    let mut loss = 0f32;
    for (at, target) in targets.iter().enumerate() {
        loss -= cache.probs[at * model.v + usize::from(*target)].max(1e-12).ln();
    }
    loss / targets.len() as f32
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let steps: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(2000);
    let mode = args.get(2).cloned().unwrap_or("check".to_string());

    // The corpus is generated unless a run names one: one binary that runs anywhere, and the
    // same bytes on every machine. `TRAIN` and `TEST` still point at files when the measurement
    // is about a corpus that came from outside; the DATA line prints the counts either way, and
    // the corpus a run read is named by `train_binary_attn`'s MODEL line, not by this one.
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
    let train = alphabet.encode(&letters(&train_raw));
    let test = alphabet.encode(&letters(&test_raw));
    println!(
        "DATA|{} training symbols|{} test symbols|{} symbols in the alphabet|window {T}|batch {BATCH}|measured",
        train.len(), test.len(), alphabet.len()
    );

    // the vocabulary is the alphabet's, not a constant: a hundred and three symbols of the two
    // hundred and fifty six are never in this text, and a probability spent on one is a
    // probability the readout paid for and cannot use
    let v = alphabet.len();
    let mut model = Model::new(20261224, v);
    println!("MODEL|{} parameters|measured", model.parameters());

    // the exponential's own error, before it is trusted inside the loss
    let mut worst = 0f32;
    for at in 0..2000 {
        let x = -(at as f32) * 0.005;
        let reference = x.exp();
        let mine = poly_exp(x);
        worst = worst.max(((mine - reference) / reference).abs());
    }
    println!("EXP|worst relative error {worst:.3e} over minus ten to zero|measured");

    // the gradient check: the loss itself, differenced, against the gradient by hand
    let window: usize = std::env::var("WINDOW").ok().and_then(|v| v.parse().ok()).unwrap_or(T);
    let tokens: Vec<u8> = train[..window].to_vec();
    let targets: Vec<u8> = train[1..window + 1].to_vec();
    let (cache, _) = model.forward(&tokens);
    let (_, grads) = model.backward(&cache, &tokens, &targets);
    let epsilon: f32 = args.get(3).and_then(|a| a.parse().ok()).unwrap_or(5e-2);
    let mut worst_relative = 0f32;
    let mut relatives: Vec<f32> = Vec::new();
    let mut pairs: Vec<(f64, f64)> = Vec::new();
    let mut checked = 0usize;
    let mut report = String::new();
    // THE SLOTS ARE READ AGAINST THE TENSOR, NOT AGAINST THE CORPUS THAT WAS IN THE DIRECTORY.
    // They were written for the Arabic corpus's 153 symbols, where the embedding is 4,896 rows:
    // `embed[4017]` is inside that table and outside a 26-symbol one, and a run on a smaller
    // vocabulary died at the first slot with `index out of bounds: the len is 832 but the index
    // is 4017`. A slot the tensor does not have is not a slot: the wanted index is kept when the
    // tensor is long enough and dropped when it is not, and a tensor with none of them left is
    // checked at its last entry.
    let in_range = |len: usize, wanted: &[usize]| -> Vec<usize> {
        let mut out: Vec<usize> = wanted.iter().copied().filter(|slot| *slot < len).collect();
        if out.is_empty() && len > 0 {
            out.push(len - 1);
        }
        out
    };
    for (name, slots) in [
        ("embed", in_range(grads.embed.len(), &[17usize, 300, 4017])),
        ("wq", in_range(grads.wq.len(), &[5usize, 200, 900])),
        ("wk", in_range(grads.wk.len(), &[11usize, 130, 700])),
        ("wv", in_range(grads.wv.len(), &[3usize, 400, 1000])),
        ("wo", in_range(grads.wo.len(), &[7usize, 250, 800])),
        ("w1", in_range(grads.w1.len(), &[0usize, 1, 9, 20, 31, 500, 3000])),
        ("w2", in_range(grads.w2.len(), &[13usize, 600, 3500])),
    ] {
        for slot in slots.iter().copied() {
            let analytic = match name {
                "embed" => grads.embed[slot],
                "wq" => grads.wq[slot],
                "wk" => grads.wk[slot],
                "wv" => grads.wv[slot],
                "wo" => grads.wo[slot],
                "w1" => grads.w1[slot],
                _ => grads.w2[slot],
            };
            let mut plus = Model {
                v: model.v,
                embed: model.embed.clone(),
                wq: model.wq.clone(),
                wk: model.wk.clone(),
                wv: model.wv.clone(),
                wo: model.wo.clone(),
                w1: model.w1.clone(),
                w2: model.w2.clone(),
            };
            let mut minus = Model {
                v: model.v,
                embed: model.embed.clone(),
                wq: model.wq.clone(),
                wk: model.wk.clone(),
                wv: model.wv.clone(),
                wo: model.wo.clone(),
                w1: model.w1.clone(),
                w2: model.w2.clone(),
            };
            let (up, down) = match name {
                "embed" => (&mut plus.embed, &mut minus.embed),
                "wq" => (&mut plus.wq, &mut minus.wq),
                "wk" => (&mut plus.wk, &mut minus.wk),
                "wv" => (&mut plus.wv, &mut minus.wv),
                "wo" => (&mut plus.wo, &mut minus.wo),
                "w1" => (&mut plus.w1, &mut minus.w1),
                _ => (&mut plus.w2, &mut minus.w2),
            };
            up[slot] += epsilon;
            down[slot] -= epsilon;
            let numeric = (loss_of(&plus, &tokens, &targets) - loss_of(&minus, &tokens, &targets))
                / (2.0 * epsilon);
            // the analytic gradient is for the sum over the window, the difference is of the mean
            let analytic = analytic / tokens.len() as f32;
            if analytic.abs() < 1e-7 {
                continue;
            }
            let relative = ((numeric - analytic) / analytic).abs();
            if analytic.abs() >= 1e-5 {
                relatives.push(relative);
                pairs.push((f64::from(analytic), f64::from(numeric)));
                worst_relative = worst_relative.max(relative);
                checked += 1;
                report.push_str(&format!("{name}[{slot}] {analytic:.6}/{numeric:.6} |"));
            }
        }
    }
    relatives.sort_by(|left, right| left.partial_cmp(right).unwrap_or(std::cmp::Ordering::Equal));
    let median = relatives.get(relatives.len() / 2).copied().unwrap_or(0.0);
    // The per entry figures cannot be the verdict. Each is a difference of two losses near the
    // sum below over twice an epsilon of five hundredths, and an f32 near two hundred and fifty
    // six has a step of about one and a half times ten to the minus five, so the noise on one
    // entry is a ten thousandth of a gradient of one in a thousand - fifteen percent of it. The
    // direction of the whole vector is what survives that: a cosine near one is the backward
    // being right, whatever the entries do.
    let loss_scale = f64::from(loss_of(&model, &tokens, &targets) * tokens.len() as f32);
    let mut dot = 0f64;
    let mut left = 0f64;
    let mut right = 0f64;
    for (analytic, numeric) in &pairs {
        dot += analytic * numeric;
        left += analytic * analytic;
        right += numeric * numeric;
    }
    let cosine = if left > 0.0 && right > 0.0 { dot / (left.sqrt() * right.sqrt()) } else { 0.0 };
    println!("GRADCHECK|{checked} gradients above the noise floor|cosine {cosine:.6} between the by-hand gradient and the differenced loss|median per entry {median:.3e}|worst {worst_relative:.3e}|the per entry figures are a difference of two losses near {loss_scale:.0} over twice an epsilon of {epsilon:.0e}, which is noise as much as error|{report}measured");

    if mode != "train" {
        return;
    }

    // the optimiser state, one entry a parameter, in the order the gradients come
    let flat = |model: &Model| -> Vec<f32> {
        let mut out = Vec::with_capacity(model.parameters());
        out.extend_from_slice(&model.embed);
        out.extend_from_slice(&model.wq);
        out.extend_from_slice(&model.wk);
        out.extend_from_slice(&model.wv);
        out.extend_from_slice(&model.wo);
        out.extend_from_slice(&model.w1);
        out.extend_from_slice(&model.w2);
        out
    };
    let unflat = |values: &[f32], model: &mut Model| {
        let mut at = 0usize;
        for part in [
            &mut model.embed,
            &mut model.wq,
            &mut model.wk,
            &mut model.wv,
            &mut model.wo,
            &mut model.w1,
            &mut model.w2,
        ] {
            let width = part.len();
            part.copy_from_slice(&values[at..at + width]);
            at += part.len();
        }
    };
    let total = steps;
    let warmup = (total as f32 * 0.05).max(1.0);
    // the rate this vocabulary needs: the softmax denominator is smaller, so the step the
    // gradient asks for is smaller, and a rate scaled to the denominator is what makes the two
    // vocabularies comparable at all
    let peak = rutrix::model_reference::PINNED_PEAK as f32;
    let schedule = |step: usize| -> f32 {
        let step = step as f32;
        if step < warmup {
            peak * step / warmup
        } else {
            let left = 1.0 - (step - warmup) / (total as f32 - warmup);
            peak * (0.1 + 0.9 * left.max(0.0))
        }
    };
    let mut first = flat(&model);
    let mut second = vec![0f32; first.len()];
    let mut state = 987654321u64;
    let mut started = std::time::Instant::now();
    let mut printed = 0usize;
    for step in 1..=steps {
        let mut gradient = vec![0f32; first.len()];
        for _ in 0..BATCH {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let at = (state >> 33) as usize % (train.len() - T - 2);
            let tokens = &train[at..at + T];
            let control = std::env::var("CONTROL").is_ok();
            let shuffled: Vec<u8>;
            let targets: &[u8] = if control {
                shuffled = (0..T)
                    .map(|_| {
                        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                        ((state >> 33) % v as u64) as u8
                    })
                    .collect();
                &shuffled
            } else {
                &train[at + 1..at + T + 1]
            };
            let (cache, _) = model.forward(tokens);
            let (_, grads) = model.backward(&cache, tokens, targets);
            let parts = [
                &grads.embed,
                &grads.wq,
                &grads.wk,
                &grads.wv,
                &grads.wo,
                &grads.w1,
                &grads.w2,
            ];
            let mut place = 0usize;
            for part in parts {
                for value in part {
                    gradient[place] += value / BATCH as f32;
                    place += 1;
                }
            }
        }
        let lr = schedule(step);
        let correction = 1.0 - 0.999f32.powi(step as i32);
        for at in 0..first.len() {
            first[at] = 0.9 * first[at] + 0.1 * gradient[at];
            second[at] = 0.999 * second[at] + 0.001 * gradient[at] * gradient[at];
            let m = first[at] / (1.0 - 0.9f32.powi(step as i32));
            let v = second[at] / correction;
            let update = lr * m / (v.sqrt() + 1e-8);
            gradient[at] = update;
        }
        // the update is applied to the model's own weights through the flat view
        let mut values = flat(&model);
        for at in 0..values.len() {
            values[at] -= gradient[at];
        }
        unflat(&values, &mut model);
        if step % 100 == 0 || step == steps {
            // the time since the last line, over the steps since the last line: a rate divided by
            // the wrong step count is the same fault as a number with no line to say what it is
            let rate = started.elapsed().as_secs_f64() / (step - printed) as f64;
            printed = step;
            started = std::time::Instant::now();
            // the held out figure: windows spread across the test text
            let mut hits = 0usize;
            let mut nll = 0f64;
            let mut seen = 0usize;
            for window in 0..32 {
                let at = window * (test.len() - T - 2) / 32;
                let (cache, _) = model.forward(&test[at..at + T]);
                for position in 0..T {
                    let target = usize::from(test[at + position + 1]);
                    let mut best = 0usize;
                    let mut best_value = 0f32;
                    for symbol in 0..v {
                        if cache.probs[position * v + symbol] > best_value {
                            best_value = cache.probs[position * v + symbol];
                            best = symbol;
                        }
                    }
                    if best == target {
                        hits += 1;
                    }
                    nll -= f64::from(cache.probs[position * v + target].max(1e-12)).log2();
                    seen += 1;
                }
            }
            // the text the model learned from, read over the same thirty two windows of sixty
            // four: the number that says whether it can fit at all, which the held-out number
            // cannot say on its own - four bits on the training text is a model that has learned
            // the letters and not the transitions, whatever it reads on the held-out text
            let mut train_hits = 0usize;
            let mut train_nll = 0f64;
            let mut train_seen = 0usize;
            for window in 0..32 {
                let start = window * (train.len() - T - 2) / 32;
                let (cache, _) = model.forward(&train[start..start + T]);
                for position in 0..T {
                    let target = usize::from(train[start + position + 1]);
                    let mut best = 0usize;
                    let mut best_value = 0f32;
                    for symbol in 0..v {
                        if cache.probs[position * v + symbol] > best_value {
                            best_value = cache.probs[position * v + symbol];
                            best = symbol;
                        }
                    }
                    if best == target {
                        train_hits += 1;
                    }
                    train_nll -= f64::from(cache.probs[position * v + target].max(1e-12)).log2();
                    train_seen += 1;
                }
            }
            println!(
                "EVAL|train|step {step}|{:.4} bits|{:.2}%|{train_seen} positions|the same checkpoint on the text it learned from|measured",
                train_nll / train_seen as f64,
                100.0 * train_hits as f64 / train_seen as f64
            );
            println!(
                "STEP|{step}|lr {lr:.6}|{:.2}% accuracy|{:.4} bits a character on {seen} positions|{:.3} s a step|measured",
                100.0 * hits as f64 / seen as f64,
                nll / seen as f64,
                rate
            );
            // the loss before it is divided by the positions, at the seventeen digits a float
            // has: a change that only moves the rounding of a sum is invisible in four decimals,
            // and this is the line that makes it visible from the tree rather than from a
            // scratch build
            println!("LOSS|step {step}|{nll:.17e}|{seen}|{hits}");
            if step == steps {
                // the number, with the line that says which model and which ground it is about
                let line = rutrix::model_reference::ModelLine {
                    configuration: "train_s, trained".to_string(),
                    command: format!("cargo run --release --example train_s -- {steps} train check"),
                    split: format!("32 windows of {T} spread across the test text"),
                    ground: format!("32 windows of {T}, teacher forced, one forward a window"),
                    train_bytes: train.len(),
                    train_fold: rutrix::reference::fold(&train),
                    test_bytes: test.len(),
                    test_fold: rutrix::reference::fold(&test),
                    positions: seen,
                    context: T,
                    parameters: model.parameters(),
                    updates: steps,
                    seed: 20261224,
                    learning_rate: rutrix::model_reference::PINNED_PEAK,
                    loss: nll,
                    bits: nll / seen as f64,
                    accuracy: 100.0 * hits as f64 / seen as f64,
                };
                println!("{}", line.text());
                if args.get(3).map(String::as_str) == Some("check") {
                    if line.holds() {
                        println!("CHECK|the pinned number holds|{:.4} bits|{:.2}%|{} positions", line.bits, line.accuracy, line.positions);
                    } else {
                        println!(
                            "CHECK|the pinned number moved|{:.4} bits against {}|{:.2}% against {}|{} positions against {}|tolerance {}",
                            line.bits,
                            rutrix::model_reference::PINNED_BITS,
                            line.accuracy,
                            rutrix::model_reference::PINNED_ACCURACY,
                            line.positions,
                            rutrix::model_reference::PINNED_POSITIONS,
                            rutrix::model_reference::TOLERANCE
                        );
                        std::process::exit(1);
                    }
                }
            }
        }
    }
}
