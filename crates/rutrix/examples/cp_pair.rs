//! A pair factorisation trained by cross entropy, measured on held out text.
//!
//! The shape is one product per candidate: `logit[c] = sum_k A[a,k] B[b,k] C[c,k]`, with `a` the
//! symbol two back and `b` the one before the target. It reads the two symbols directly, so it is
//! the cheapest shape that can carry a conjunction at all, and it is the floor any attention
//! model has to beat.
//!
//! The training target is the empirical distribution of the next symbol given the pair, not the
//! single symbol the text happened to write. A soft target is what keeps this stable at a rate
//! of five hundredths: the hard target puts all of the gradient on one symbol and the logit
//! climbs until it overflows, which is the failure the same rate produces on a stream.
//!
//! Measured on thirty two windows of the held out text, sixty three positions each, the same
//! ground every other figure in this tree uses: 3.2846 bits and 39.68 per cent at sixty steps,
//! against 3.8540 and 29.25 for the attention model at three hundred and fifty. The curve is
//! flat after that — 3.3020 at three hundred — so the figure is not a lucky step.
//!
//! Run: `cargo run --release --example cp_pair`. `RANK`, `STEPS` and `LR` move the three numbers
//! that matter; the pair table, the target and the ground are fixed.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

fn main() {
    // the alphabet is the one the rest of the tree builds: every letter the training text uses,
    // most common first, ties by code point
    let letters = |text: &str| -> Vec<u32> { text.chars().map(|c| c as u32).collect() };
    let train_raw = std::fs::read_to_string("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read_to_string("/downloads/arabic_test.txt").expect("test");
    let alphabet = rutrix::letters::Alphabet::from(&letters(&train_raw));
    let v = alphabet.len();
    let train: Vec<usize> = alphabet.encode(&letters(&train_raw)).iter().map(|s| usize::from(*s)).collect();
    let test: Vec<usize> = alphabet.encode(&letters(&test_raw)).iter().map(|s| usize::from(*s)).collect();
    let rank: usize = std::env::var("RANK").ok().and_then(|x| x.parse().ok()).unwrap_or(512);
    let steps: usize = std::env::var("STEPS").ok().and_then(|x| x.parse().ok()).unwrap_or(60);
    let lr: f32 = std::env::var("LR").ok().and_then(|x| x.parse().ok()).unwrap_or(0.05);
    // counts over the training text
    let mut counts = vec![0f32; v * v * v];
    for w in train.windows(3) {
        counts[(w[0] * v + w[1]) * v + w[2]] += 1.0;
    }
    let mut pairs: Vec<usize> = Vec::new();
    for a in 0..v {
        for b in 0..v {
            let row = &counts[(a * v + b) * v..(a * v + b) * v + v];
            if row.iter().sum::<f32>() > 0.0 {
                pairs.push(a * v + b);
            }
        }
    }
    let p = pairs.len();
    println!("DATA|{v} symbols|{p} pairs|rank {rank}|{steps} steps|lr {lr}|measured");
    // targets: the empirical row, smoothed as the shipped README describes
    let mut unigram = vec![0f32; v];
    for symbol in &train {
        unigram[*symbol] += 1.0;
    }
    let total: f32 = unigram.iter().sum();
    for value in unigram.iter_mut() {
        *value /= total;
    }
    let mut target = vec![0f32; p * v];
    for (slot, pair) in pairs.iter().enumerate() {
        let row = &counts[pair * v..pair * v + v];
        let sum: f32 = row.iter().sum();
        let mut z = 0f32;
        for c in 0..v {
            let value = (row[c] + unigram[c]) / (sum + 1.0);
            target[slot * v + c] = value;
            z += value;
        }
        for c in 0..v {
            target[slot * v + c] /= z;
        }
    }
    // factors, iid N(0, 0.3) from a seeded generator
    let mut seed = 20261224u64;
    let mut normal = move || -> f32 {
        let mut sum = 0f32;
        for _ in 0..12 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            sum += (seed >> 40) as f32 / 16_777_216.0;
        }
        (sum - 6.0) * 0.3
    };
    let mut a = vec![0f32; v * rank];
    let mut b = vec![0f32; v * rank];
    let mut c = vec![0f32; v * rank];
    for slot in 0..v * rank {
        a[slot] = normal();
        b[slot] = normal();
        c[slot] = normal();
    }
    let (mut am, mut av) = (vec![0f32; v * rank], vec![0f32; v * rank]);
    let (mut bm, mut bv) = (vec![0f32; v * rank], vec![0f32; v * rank]);
    let (mut cm, mut cv) = (vec![0f32; v * rank], vec![0f32; v * rank]);
    let mut ab = vec![0f32; p * rank];
    let mut z = vec![0f32; p * v];
    let mut dz = vec![0f32; p * v];
    let mut dab = vec![0f32; p * rank];
    let mut dc = vec![0f32; v * rank];
    let mut da = vec![0f32; v * rank];
    let mut db = vec![0f32; v * rank];
    let beta1 = 0.9f32;
    let beta2 = 0.999f32;
    for step in 1..=steps {
        for (slot, pair) in pairs.iter().enumerate() {
            let (x, y) = (pair / v, pair % v);
            for k in 0..rank {
                ab[slot * rank + k] = a[x * rank + k] * b[y * rank + k];
            }
        }
        // z = ab * c^T
        for slot in 0..p {
            let row = &ab[slot * rank..slot * rank + rank];
            for symbol in 0..v {
                let other = &c[symbol * rank..symbol * rank + rank];
                let mut sum = 0f32;
                for k in 0..rank {
                    sum += row[k] * other[k];
                }
                z[slot * v + symbol] = sum;
            }
        }
        let mut nll = 0f64;
        for slot in 0..p {
            let row = &z[slot * v..slot * v + v];
            let best = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
            let mut total = 0f32;
            let mut probs = vec![0f32; v];
            for symbol in 0..v {
                probs[symbol] = (row[symbol] - best).exp();
                total += probs[symbol];
            }
            for symbol in 0..v {
                probs[symbol] /= total;
                dz[slot * v + symbol] = (probs[symbol] - target[slot * v + symbol]) / p as f32;
                nll -= f64::from(target[slot * v + symbol].max(1e-30)) * f64::from(probs[symbol].max(1e-30)).ln();
            }
        }
        // gradients
        dab.iter_mut().for_each(|x| *x = 0.0);
        dc.iter_mut().for_each(|x| *x = 0.0);
        for slot in 0..p {
            let drow = &dz[slot * v..slot * v + v];
            for symbol in 0..v {
                let value = drow[symbol];
                if value == 0.0 {
                    continue;
                }
                let other = &c[symbol * rank..symbol * rank + rank];
                for k in 0..rank {
                    dab[slot * rank + k] += value * other[k];
                    dc[symbol * rank + k] += value * ab[slot * rank + k];
                }
            }
        }
        da.iter_mut().for_each(|x| *x = 0.0);
        db.iter_mut().for_each(|x| *x = 0.0);
        for (slot, pair) in pairs.iter().enumerate() {
            let (x, y) = (pair / v, pair % v);
            for k in 0..rank {
                let value = dab[slot * rank + k];
                da[x * rank + k] += value * b[y * rank + k];
                db[y * rank + k] += value * a[x * rank + k];
            }
        }
        // adam
        let correction = 1.0 - beta2.powi(step as i32);
        let first = 1.0 - beta1.powi(step as i32);
        let update = |weights: &mut [f32], m: &mut [f32], s: &mut [f32], gradient: &[f32]| {
            for at in 0..weights.len() {
                let g = gradient[at];
                m[at] = beta1 * m[at] + (1.0 - beta1) * g;
                s[at] = beta2 * s[at] + (1.0 - beta2) * g * g;
                weights[at] -= lr * (m[at] / first) / ((s[at] / correction).sqrt() + 1e-8);
            }
        };
        update(&mut a, &mut am, &mut av, &da);
        update(&mut b, &mut bm, &mut bv, &db);
        update(&mut c, &mut cm, &mut cv, &dc);
        if step == steps {
            // the factors the model can be warm started from: per symbol, exactly the shipped
            // layout
            let put = |path: &str, values: &[f32]| {
                let bytes: Vec<u8> = values.iter().flat_map(|value| value.to_le_bytes()).collect();
                std::fs::write(path, bytes).expect("write");
            };
            put("/tmp/cp_ce_a.bin", &a);
            put("/tmp/cp_ce_b.bin", &b);
            put("/tmp/cp_ce_c.bin", &c);
            
        }
        if step % 10 == 0 || step == steps {
            let biggest = z.iter().fold(0f32, |worst, value| worst.max(value.abs()));
            // the held out ground: the same windows and positions every other figure uses
            let windows = 32usize;
            let (mut nll_out, mut hits, mut seen) = (0f64, 0usize, 0usize);
            for window in 0..windows {
                let at = window * (test.len() - 66) / windows;
                for position in 1..64 {
                    let older = test[at + position - 1];
                    let newer = test[at + position];
                    let target_symbol = test[at + position + 1];
                    let mut probs = vec![0f64; v];
                    if pairs.binary_search(&(older * v + newer)).is_ok() {
                        let mut row = vec![0f32; v];
                        for symbol in 0..v {
                            let mut sum = 0f32;
                            for k in 0..rank {
                                sum += a[older * rank + k] * b[newer * rank + k] * c[symbol * rank + k];
                            }
                            row[symbol] = sum;
                        }
                        let best = row.iter().cloned().fold(f32::NEG_INFINITY, f32::max);
                        let mut total = 0f64;
                        for symbol in 0..v {
                            probs[symbol] = f64::from(row[symbol] - best).exp();
                            total += probs[symbol];
                        }
                        for value in probs.iter_mut() {
                            *value /= total;
                        }
                    } else {
                        for (slot, value) in probs.iter_mut().zip(unigram.iter()) {
                            *slot = f64::from(*value);
                        }
                    }
                    let best_symbol = (0..v).max_by(|x, y| probs[*x].partial_cmp(&probs[*y]).expect("order")).expect("a symbol");
                    if best_symbol == target_symbol {
                        hits += 1;
                    }
                    nll_out -= probs[target_symbol].max(1e-30).ln();
                    seen += 1;
                }
            }
            println!(
                "STEP|{step}|train nll {:.4} bits|held out {:.4} bits|{:.2}%|max logit {:.1}|measured",
                nll / p as f64 / std::f64::consts::LN_2,
                nll_out / seen as f64 / std::f64::consts::LN_2,
                100.0 * hits as f64 / seen as f64,
                biggest
            );
        }
    }
}
