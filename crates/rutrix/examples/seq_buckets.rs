//! Buckets from the table's counts, and the attention inside the bucket only. The bucket of a
//! position is the count in its own row modulo the number of buckets: the split comes from what
//! the table counted, not from a hash. The baseline is the same model attending over the whole
//! sequence, everything else held.
//!
//! Run: `cargo run --release --example seq_buckets -- <steps> <buckets>`

use std::time::Instant;

struct Model {
    d: usize,
    r: usize,
    vocab: usize,
    depth: usize,
    /// Whether a feature layer divides by the weight it summed, or only shifts it.
    normalise: bool,
    /// How many buckets the positions are split into. Zero attends over the whole sequence.
    buckets: usize,
    emb: Vec<f32>,
    wq: Vec<f32>,
    wk: Vec<f32>,
    wv: Vec<f32>,
    wo: Vec<f32>,
    // per feature layer: query, key, value down to r, and back up to d
    fa: Vec<f32>,
    fb: Vec<f32>,
    fc: Vec<f32>,
    fd: Vec<f32>,
    w1: Vec<f32>,
    b1: Vec<f32>,
    w2: Vec<f32>,
    b2: Vec<f32>,
}

struct Grad {
    emb: Vec<f32>,
    wq: Vec<f32>,
    wk: Vec<f32>,
    wv: Vec<f32>,
    wo: Vec<f32>,
    fa: Vec<f32>,
    fb: Vec<f32>,
    fc: Vec<f32>,
    fd: Vec<f32>,
    w1: Vec<f32>,
    b1: Vec<f32>,
    w2: Vec<f32>,
    b2: Vec<f32>,
}

fn zeros(n: usize) -> Vec<f32> {
    vec![0.0; n]
}

fn rand(seed: &mut u64) -> f32 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    ((*seed >> 40) as f32 / 8_388_608.0) - 1.0
}

fn fill(seed: &mut u64, n: usize, scale: f32) -> Vec<f32> {
    (0..n).map(|_| rand(seed) * scale).collect()
}

fn mv(w: &[f32], x: &[f32], rows: usize, cols: usize) -> Vec<f32> {
    let mut out = zeros(rows);
    for row in 0..rows {
        let mut sum = 0f32;
        for col in 0..cols {
            sum += w[row * cols + col] * x[col];
        }
        out[row] = sum;
    }
    out
}

impl Model {
    fn new(d: usize, r: usize, vocab: usize, depth: usize, normalise: bool, buckets: usize, seed: u64) -> Self {
        let mut seed = seed;
        let mut model = Model {
            d,
            r,
            vocab,
            depth,
            normalise,
            buckets,
            emb: fill(&mut seed, vocab * d, 0.1),
            wq: fill(&mut seed, d * d, (1.0 / d as f32).sqrt()),
            wk: fill(&mut seed, d * d, (1.0 / d as f32).sqrt()),
            wv: fill(&mut seed, d * d, (1.0 / d as f32).sqrt()),
            wo: fill(&mut seed, d * d, (1.0 / d as f32).sqrt()),
            fa: fill(&mut seed, depth * d * r, (1.0 / d as f32).sqrt()),
            fb: fill(&mut seed, depth * d * r, (1.0 / d as f32).sqrt()),
            fc: fill(&mut seed, depth * d * r, (1.0 / d as f32).sqrt()),
            fd: fill(&mut seed, depth * r * d, (1.0 / r as f32).sqrt()),
            w1: fill(&mut seed, d * 2 * d, (1.0 / d as f32).sqrt()),
            b1: zeros(2 * d),
            w2: fill(&mut seed, 2 * d * vocab, (1.0 / (2 * d) as f32).sqrt()),
            b2: zeros(vocab),
        };
        for value in model.b1.iter_mut().chain(model.b2.iter_mut()) {
            *value = 0.0;
        }
        model
    }

    fn parameters(&self) -> usize {
        self.emb.len()
            + self.wq.len()
            + self.wk.len()
            + self.wv.len()
            + self.wo.len()
            + self.fa.len()
            + self.fb.len()
            + self.fc.len()
            + self.fd.len()
            + self.w1.len()
            + self.b1.len()
            + self.w2.len()
            + self.b2.len()
    }

    fn empty_grad(&self) -> Grad {
        Grad {
            emb: zeros(self.emb.len()),
            wq: zeros(self.wq.len()),
            wk: zeros(self.wk.len()),
            wv: zeros(self.wv.len()),
            wo: zeros(self.wo.len()),
            fa: zeros(self.fa.len()),
            fb: zeros(self.fb.len()),
            fc: zeros(self.fc.len()),
            fd: zeros(self.fd.len()),
            w1: zeros(self.w1.len()),
            b1: zeros(self.b1.len()),
            w2: zeros(self.w2.len()),
            b2: zeros(self.b2.len()),
        }
    }

    /// The loss on one window and every gradient of it.
    /// The same loss, with the bucket of each position given, and the attention inside the bucket.
    fn loss_and_grad_in(&self, window: &[u8], buckets: &[u8], target: u8, grad: &mut Grad) -> f32 {
        let (d, r, vocab, depth) = (self.d, self.r, self.vocab, self.depth);
        let t = window.len();
        let mut h: Vec<f32> = window
            .iter()
            .flat_map(|token| self.emb[usize::from(*token) * d..][..d].to_vec())
            .collect();
        // the sequence axis: one causal head over the positions
        let mut q = vec![0f32; t * d];
        let mut k = vec![0f32; t * d];
        let mut v = vec![0f32; t * d];
        for pos in 0..t {
            let row = &h[pos * d..][..d];
            q[pos * d..][..d].copy_from_slice(&mv(&self.wq, row, d, d));
            k[pos * d..][..d].copy_from_slice(&mv(&self.wk, row, d, d));
            v[pos * d..][..d].copy_from_slice(&mv(&self.wv, row, d, d));
        }
        let scale = 1.0 / (d as f32).sqrt();
        let mut weights = vec![0f32; t * t];
        let mut attn = vec![0f32; t * d];
        for pos in 0..t {
            let mut scores = vec![0f32; pos + 1];
            for other in 0..=pos {
                if self.buckets > 0 && buckets[other] != buckets[pos] && other != pos {
                    scores[other] = f32::NEG_INFINITY;
                    continue;
                }
                let mut dot = 0f32;
                for slot in 0..d {
                    dot += q[pos * d + slot] * k[other * d + slot];
                }
                scores[other] = dot * scale;
            }
            let top = scores.iter().copied().fold(f32::NEG_INFINITY, f32::max);
            let mut exp: Vec<f32> = scores
                .iter()
                .map(|s| if s.is_finite() { (s - top).exp() } else { 0.0 })
                .collect();
            let total: f32 = exp.iter().sum();
            for value in exp.iter_mut() {
                *value /= total;
            }
            for other in 0..=pos {
                weights[pos * t + other] = exp[other];
                for slot in 0..d {
                    attn[pos * d + slot] += exp[other] * v[other * d + slot];
                }
            }
        }
        let mut projected = vec![0f32; t * d];
        for pos in 0..t {
            projected[pos * d..][..d].copy_from_slice(&mv(&self.wo, &attn[pos * d..][..d], d, d));
            for slot in 0..d {
                h[pos * d + slot] += projected[pos * d + slot];
            }
        }
        // the feature axis: depth layers, each attending across the channels of one position
        let mut fq = vec![0f32; depth * t * r];
        let mut fk = vec![0f32; depth * t * r];
        let mut fv = vec![0f32; depth * t * r];
        let mut fw = vec![0f32; depth * t * r * r];
        let mut fo = vec![0f32; depth * t * r];
        let mut before = vec![0f32; depth * t * d];
        let rscale = 1.0 / (r as f32).sqrt();
        for layer in 0..depth {
            before[layer * t * d..][..t * d].copy_from_slice(&h);
            for pos in 0..t {
                let row = &h[pos * d..][..d];
                let a = mv(&self.fa[layer * d * r..][..d * r], row, r, d);
                let b = mv(&self.fb[layer * d * r..][..d * r], row, r, d);
                let c = mv(&self.fc[layer * d * r..][..d * r], row, r, d);
                for slot in 0..r {
                    fq[layer * t * r + pos * r + slot] = a[slot];
                    fk[layer * t * r + pos * r + slot] = b[slot];
                    fv[layer * t * r + pos * r + slot] = c[slot];
                }
                let mut scores = vec![0f32; r * r];
                for row_slot in 0..r {
                    for col_slot in 0..r {
                        scores[row_slot * r + col_slot] =
                            a[row_slot] * b[col_slot] * rscale;
                    }
                }
                let mut out = vec![0f32; r];
                for row_slot in 0..r {
                    let mut top = f32::NEG_INFINITY;
                    for col_slot in 0..r {
                        top = top.max(scores[row_slot * r + col_slot]);
                    }
                    let mut exp: Vec<f32> = (0..r)
                        .map(|col_slot| (scores[row_slot * r + col_slot] - top).exp())
                        .collect();
                    if self.normalise {
                        let total: f32 = exp.iter().sum();
                        for value in exp.iter_mut() {
                            *value /= total;
                        }
                    }
                    for col_slot in 0..r {
                        fw[layer * t * r * r + pos * r * r + row_slot * r + col_slot] = exp[col_slot];
                        out[row_slot] += exp[col_slot] * c[col_slot];
                    }
                }
                for slot in 0..r {
                    fo[layer * t * r + pos * r + slot] = out[slot];
                }
                let up = mv(&self.fd[layer * r * d..][..r * d], &out, d, r);
                for slot in 0..d {
                    h[pos * d + slot] += up[slot];
                }
            }
        }
        // the readout, on the last position only
        let last = &h[(t - 1) * d..][..d];
        let mut hidden = zeros(2 * d);
        for row in 0..2 * d {
            let mut sum = self.b1[row];
            for col in 0..d {
                sum += self.w1[row * d + col] * last[col];
            }
            hidden[row] = sum.max(0.0);
        }
        let mut logits = self.b2.clone();
        for row in 0..vocab {
            let mut sum = logits[row];
            for col in 0..2 * d {
                sum += self.w2[row * 2 * d + col] * hidden[col];
            }
            logits[row] = sum;
        }
        let top = logits.iter().copied().fold(f32::NEG_INFINITY, f32::max);
        let exp: Vec<f32> = logits.iter().map(|s| (s - top).exp()).collect();
        let total: f32 = exp.iter().sum();
        let probability = exp[usize::from(target)] / total;
        let loss = -probability.max(1e-12).ln();

        // backward
        let mut dlogits = zeros(vocab);
        for row in 0..vocab {
            let p = exp[row] / total;
            dlogits[row] = p - if row == usize::from(target) { 1.0 } else { 0.0 };
        }
        for row in 0..vocab {
            grad.b2[row] += dlogits[row];
            for col in 0..2 * d {
                grad.w2[row * 2 * d + col] += dlogits[row] * hidden[col];
            }
        }
        let mut dhidden = zeros(2 * d);
        for col in 0..2 * d {
            let mut sum = 0f32;
            for row in 0..vocab {
                sum += dlogits[row] * self.w2[row * 2 * d + col];
            }
            dhidden[col] = if hidden[col] > 0.0 { sum } else { 0.0 };
        }
        let mut dh = vec![0f32; t * d];
        for row in 0..2 * d {
            grad.b1[row] += dhidden[row];
            for col in 0..d {
                grad.w1[row * d + col] += dhidden[row] * last[col];
                dh[(t - 1) * d + col] += dhidden[row] * self.w1[row * d + col];
            }
        }
        // the feature layers, from the last one back
        for layer in (0..depth).rev() {
            let base = &before[layer * t * d..][..t * d];
            for pos in 0..t {
                let out: Vec<f32> = (0..r).map(|slot| fo[layer * t * r + pos * r + slot]).collect();
                let dout: Vec<f32> = dh[pos * d..][..d].to_vec();
                // through the way back up
                for row in 0..d {
                    for col in 0..r {
                        grad.fd[layer * r * d + row * r + col] += dout[row] * out[col];
                    }
                }
                let mut dout_r = zeros(r);
                for col in 0..r {
                    let mut sum = 0f32;
                    for row in 0..d {
                        sum += dout[row] * self.fd[layer * r * d + row * r + col];
                    }
                    dout_r[col] = sum;
                }
                let a: Vec<f32> = (0..r).map(|slot| fq[layer * t * r + pos * r + slot]).collect();
                let b: Vec<f32> = (0..r).map(|slot| fk[layer * t * r + pos * r + slot]).collect();
                let c: Vec<f32> = (0..r).map(|slot| fv[layer * t * r + pos * r + slot]).collect();
                let mut dweight = vec![0f32; r * r];
                let mut dvalue = zeros(r);
                for row_slot in 0..r {
                    for col_slot in 0..r {
                        let w = fw[layer * t * r * r + pos * r * r + row_slot * r + col_slot];
                        dweight[row_slot * r + col_slot] = dout_r[row_slot] * c[col_slot];
                        dvalue[col_slot] += dout_r[row_slot] * w;
                    }
                }
                let mut dscore = vec![0f32; r * r];
                for row_slot in 0..r {
                    let mut dot = 0f32;
                    for col_slot in 0..r {
                        dot += dweight[row_slot * r + col_slot]
                            * fw[layer * t * r * r + pos * r * r + row_slot * r + col_slot];
                    }
                    // without the denominator only the shift survives, and only at its own slot
                    let mut shifted = 0usize;
                    let mut highest = f32::NEG_INFINITY;
                    for (col_slot, b_slot) in b.iter().enumerate().take(r) {
                        let score = a[row_slot] * *b_slot * rscale;
                        if score > highest {
                            highest = score;
                            shifted = col_slot;
                        }
                    }
                    for col_slot in 0..r {
                        let w = fw[layer * t * r * r + pos * r * r + row_slot * r + col_slot];
                        dscore[row_slot * r + col_slot] = if self.normalise {
                            w * (dweight[row_slot * r + col_slot] - dot) * rscale
                        } else {
                            let own = if col_slot == shifted { dot } else { 0.0 };
                            w * (dweight[row_slot * r + col_slot] - own) * rscale
                        };
                    }
                }
                let mut da = zeros(r);
                let mut db = zeros(r);
                for row_slot in 0..r {
                    for col_slot in 0..r {
                        da[row_slot] += dscore[row_slot * r + col_slot] * b[col_slot];
                        db[col_slot] += dscore[row_slot * r + col_slot] * a[row_slot];
                    }
                }
                let row = &base[pos * d..][..d];
                for out_slot in 0..r {
                    for col in 0..d {
                        grad.fa[layer * d * r + out_slot * d + col] += da[out_slot] * row[col];
                        grad.fb[layer * d * r + out_slot * d + col] += db[out_slot] * row[col];
                        grad.fc[layer * d * r + out_slot * d + col] += dvalue[out_slot] * row[col];
                    }
                }
                for col in 0..d {
                    let mut sum = 0f32;
                    for out_slot in 0..r {
                        sum += da[out_slot] * self.fa[layer * d * r + out_slot * d + col]
                            + db[out_slot] * self.fb[layer * d * r + out_slot * d + col]
                            + dvalue[out_slot] * self.fc[layer * d * r + out_slot * d + col];
                    }
                    dh[pos * d + col] += sum;
                }
            }
        }
        // the sequence layer
        let mut dattn = vec![0f32; t * d];
        for pos in 0..t {
            let dout: Vec<f32> = dh[pos * d..][..d].to_vec();
            for row in 0..d {
                for col in 0..d {
                    grad.wo[row * d + col] += dout[row] * attn[pos * d + col];
                }
            }
            for col in 0..d {
                let mut sum = 0f32;
                for row in 0..d {
                    sum += dout[row] * self.wo[row * d + col];
                }
                dattn[pos * d + col] += sum;
            }
        }
        let mut dv = vec![0f32; t * d];
        let mut dq = vec![0f32; t * d];
        let mut dk = vec![0f32; t * d];
        for pos in 0..t {
            let mut dweight = vec![0f32; pos + 1];
            for other in 0..=pos {
                for slot in 0..d {
                    dweight[other] += dattn[pos * d + slot] * v[other * d + slot];
                    dv[other * d + slot] += dattn[pos * d + slot] * weights[pos * t + other];
                }
            }
            let mut dot = 0f32;
            for other in 0..=pos {
                dot += dweight[other] * weights[pos * t + other];
            }
            for other in 0..=pos {
                let w = weights[pos * t + other];
                let dscore = w * (dweight[other] - dot) * scale;
                for slot in 0..d {
                    dq[pos * d + slot] += dscore * k[other * d + slot];
                    dk[other * d + slot] += dscore * q[pos * d + slot];
                }
            }
        }
        for pos in 0..t {
            let input = self.emb_input(pos, window, d);
            for row in 0..d {
                for col in 0..d {
                    grad.wq[row * d + col] += dq[pos * d + row] * input[col];
                }
            }
            for row in 0..d {
                for col in 0..d {
                    grad.wk[row * d + col] += dk[pos * d + row] * input[col];
                    grad.wv[row * d + col] += dv[pos * d + row] * input[col];
                }
            }
            for col in 0..d {
                let mut sum = dh[pos * d + col];
                for row in 0..d {
                    sum += dq[pos * d + row] * self.wq[row * d + col]
                        + dk[pos * d + row] * self.wk[row * d + col]
                        + dv[pos * d + row] * self.wv[row * d + col];
                }
                let token = usize::from(window[pos]);
                grad.emb[token * d + col] += sum;
            }
        }
        loss
    }

    fn emb_input(&self, pos: usize, window: &[u8], d: usize) -> Vec<f32> {
        self.emb[usize::from(window[pos]) * d..][..d].to_vec()
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let steps: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(3000);
    let counts: Vec<usize> = match args.get(2) {
        Some(text) => text.split(',').filter_map(|part| part.parse().ok()).collect(),
        None => vec![0, 8, 32],
    };
    let _check = false;
    let normalise = true;
    let (d, r, context) = (32usize, 8usize, 16usize);

    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> =
        String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> =
        String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let mut symbols: Vec<u32> = train_letters.clone();
    symbols.sort_unstable();
    symbols.dedup();
    let vocab = symbols.len();
    let encode = |letters: &[u32]| -> Vec<u8> {
        letters
            .iter()
            .map(|c| symbols.binary_search(c).unwrap_or(0) as u8)
            .collect()
    };
    let train = encode(&train_letters);
    let test = encode(&test_letters);

    // the table's counts, and from them the bucket of every position
    let mut rows: std::collections::HashMap<u64, u32> = std::collections::HashMap::new();
    let mut fold = |bytes: &[u8]| -> u64 {
        let mut key = 0xcbf2_9ce4_8422_2325u64;
        for byte in bytes {
            key ^= u64::from(*byte);
            key = key.wrapping_mul(0x0000_0100_0000_01b3);
        }
        key
    };
    let mut totals: std::collections::HashMap<u64, u32> = std::collections::HashMap::new();
    for position in 1..train.len() {
        *totals.entry(fold(&train[position - 1..=position])).or_insert(0) += 1;
    }
    for (key, value) in &totals {
        rows.insert(*key, *value);
    }
    let _ = &mut fold;


    // the extra property: how many times two divides three times the count plus one. It is the
    // number of trailing zeros, one instruction, and it is not a relabelling of the count.
    let trailing = |n: u32| -> u32 {
        let mut value = n.saturating_mul(3).saturating_add(1);
        let mut zeros = 0;
        while value & 1 == 0 && zeros < 32 {
            value >>= 1;
            zeros += 1;
        }
        zeros
    };
    let extra = args.iter().any(|a| a == "v2");

    let held: Vec<(Vec<u8>, u8)> = (context..test.len())
        .step_by(4)
        .map(|at| (test[at - context..at].to_vec(), test[at]))
        .collect();
    let held_buckets: Vec<Vec<u8>> = (context..test.len())
        .step_by(4)
        .map(|at| {
            (at - context..at)
                .map(|position| {
                    if position == 0 {
                        return 0;
                    }
                    let key = fold(&test[position - 1..=position]);
                    let count = *rows.get(&key).unwrap_or(&0);
                    (if extra { count.wrapping_add(trailing(count)) } else { count } % 251) as u8
                })
                .collect()
        })
        .collect();
    let _train_buckets: Vec<u8> = (1..train.len())
        .map(|position| {
            let key = fold(&train[position - 1..=position]);
            ((*rows.get(&key).unwrap_or(&0)) % 251) as u8
        })
        .collect();

    for bucket_count in counts {
        let depth = 0usize;
        let mut model = Model::new(d, r, vocab, depth, normalise, bucket_count, 0x1234_5678);
        let mut first = vec![0f32; 1];
        let mut second = vec![0f32; 1];
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let (b1, b2, eps, decay) = (0.9f32, 0.999f32, 1e-8f32, 0.1f32);
        let batch = 8usize;
        let started = Instant::now();
        let mut best = (f64::INFINITY, 0usize);
        for step in 1..=steps {
            let progress = step as f32 / steps as f32;
            let warm = (step as f32 / 200.0).min(1.0);
            let schedule = 0.1 + 0.9 * 0.5 * (1.0 + (std::f32::consts::PI * progress).cos());
            let lr = 3e-3 * warm * schedule;
            let mut grad = model.empty_grad();
            for _ in 0..batch {
                let at = context + (next() as usize) % (train.len() - context - 1);
                let window = &train[at - context..at];
                let window_buckets: Vec<u8> = (at - context..at)
                    .map(|position| {
                        if position == 0 {
                            return 0;
                        }
                        let key = fold(&train[position - 1..=position]);
                        if bucket_count == 0 {
                            0
                        } else {
                            let count = *rows.get(&key).unwrap_or(&0);
                            let key_value =
                                if extra { count.wrapping_add(trailing(count)) } else { count };
                            (key_value % bucket_count as u32) as u8
                        }
                    })
                    .collect();
                let _ = model.loss_and_grad_in(window, &window_buckets, train[at], &mut grad);
            }
            let total = model.parameters();
            if first.len() < total {
                first = vec![0f32; total];
                second = vec![0f32; total];
            }
            let fields: Vec<&mut Vec<f32>> = vec![
                &mut model.emb, &mut model.wq, &mut model.wk, &mut model.wv, &mut model.wo,
                &mut model.fa, &mut model.fb, &mut model.fc, &mut model.fd,
                &mut model.w1, &mut model.b1, &mut model.w2, &mut model.b2,
            ];
            let grads: Vec<&mut Vec<f32>> = vec![
                &mut grad.emb, &mut grad.wq, &mut grad.wk, &mut grad.wv, &mut grad.wo,
                &mut grad.fa, &mut grad.fb, &mut grad.fc, &mut grad.fd,
                &mut grad.w1, &mut grad.b1, &mut grad.w2, &mut grad.b2,
            ];
            let mut offset = 0usize;
            let c1 = 1.0 - b1.powi(step as i32);
            let c2 = 1.0 - b2.powi(step as i32);
            for (values, gradients) in fields.into_iter().zip(grads) {
                for at in 0..values.len() {
                    let g = gradients[at] / batch as f32;
                    first[offset] = b1 * first[offset] + (1.0 - b1) * g;
                    second[offset] = b2 * second[offset] + (1.0 - b2) * g * g;
                    values[at] -= lr
                        * ((first[offset] / c1) / ((second[offset] / c2).sqrt() + eps)
                            + decay * values[at]);
                    offset += 1;
                }
            }
            if step % 250 == 0 || step == steps {
                let mut nll = 0f64;
                for ((window, target), buckets) in held.iter().zip(held_buckets.iter()) {
                    let loss =
                        model.loss_and_grad_in(window, buckets, *target, &mut model.empty_grad());
                    nll += f64::from(loss);
                }
                let bits = nll / held.len() as f64 / std::f64::consts::LN_2;
                if bits < best.0 {
                    best = (bits, step);
                }
                println!(
                    "CURVE|depth {depth}|step {step}|held out {bits:.4}|best {:.4} at step {}",
                    best.0, best.1
                );
            }
        }
        // how many keys a position actually scores, the cost of the attention
        let mut keys = 0f64;
        let mut positions = 0usize;
        for buckets in &held_buckets {
            for pos in 0..buckets.len() {
                positions += 1;
                for other in 0..=pos {
                    if bucket_count == 0 || buckets[other] == buckets[pos] || other == pos {
                        keys += 1.0;
                    }
                }
            }
        }
        // how the positions actually fall, and what the table would have answered
        let mut sizes = vec![0usize; bucket_count.max(1)];
        for buckets in &held_buckets {
            for bucket in buckets {
                sizes[usize::from(*bucket) % bucket_count.max(1)] += 1;
            }
        }
        let used = sizes.iter().filter(|size| **size > 0).count();
        let mean = sizes.iter().sum::<usize>() as f64 / used.max(1) as f64;
        let largest = sizes.iter().copied().max().unwrap_or(0);
        println!(
            "BUCKETS|{bucket_count} requested, {used} used|mean {mean:.1} positions a bucket, largest {largest}|key {}|measured",
            if extra { "count plus trailing zeros of 3n+1" } else { "count alone" }
        );
        println!(
            "RESULT|{bucket_count} buckets|best {:.4} bits a character at step {}|{} parameters|{:.1} keys scored a position against {} for the whole sequence|{:.0} ms|measured: trained on the arabic split, the held out is every fourth position of the test file",
            best.0,
            best.1,
            model.parameters(),
            keys / positions as f64,
            (0..context).map(|pos| (pos + 1) as f64).sum::<f64>() / context as f64,
            started.elapsed().as_secs_f64() * 1e3
        );
    }
}
