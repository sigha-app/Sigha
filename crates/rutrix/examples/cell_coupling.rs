//! Cells coupled inside one layer: a joint that is not the product of its marginals.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::letters::Alphabet;

const PARTNERS: usize = 4;

fn gelu(v: f32) -> f32 {
    0.5 * v * (1.0 + ((0.797_884_6 * (v + 0.044_715 * v * v * v)).tanh()))
}

fn dgelu(v: f32) -> f32 {
    let inner = 0.797_884_6 * (v + 0.044_715 * v * v * v);
    let th = inner.tanh();
    0.5 * (1.0 + th) + 0.5 * v * (1.0 - th * th) * 0.797_884_6 * (1.0 + 3.0 * 0.044_715 * v * v)
}

struct Model {
    w1: Vec<f32>,
    b1: Vec<f32>,
    couple: Vec<f32>,
    w2: Vec<f32>,
    b2: Vec<f32>,
    hidden: usize,
    vocab: usize,
    partners: Vec<usize>,
}

impl Model {
    fn new(hidden: usize, vocab: usize, seed: u64) -> Self {
        let mut seed = seed;
        let mut draw = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> 33) as f32 / (1u64 << 31) as f32 - 0.5) * 0.08
        };
        let partners = (0..hidden * PARTNERS)
            .map(|at| {
                let cell = at / PARTNERS;
                let which = at % PARTNERS;
                (cell + [1usize, 7, 17, 31][which]) % hidden
            })
            .collect();
        Self {
            w1: (0..hidden * vocab).map(|_| draw()).collect(),
            b1: vec![0f32; hidden],
            couple: (0..hidden * PARTNERS).map(|_| draw()).collect(),
            w2: (0..vocab * hidden).map(|_| draw()).collect(),
            b2: vec![0f32; vocab],
            hidden,
            vocab,
            partners,
        }
    }

    /// The cells, and what each one adds from the ones it couples to.
    fn cells(&self, input: usize, order: usize) -> Vec<f32> {
        let h = self.hidden;
        let mut raw = vec![0f32; h];
        for cell in 0..h {
            let mut sum = self.b1[cell];
            sum += self.w1[cell * self.vocab + input];
            raw[cell] = sum;
        }
        let mut cells: Vec<f32> = raw.iter().map(|v| gelu(*v)).collect();
        if order >= 2 {
            let mut extra = vec![0f32; h];
            for cell in 0..h {
                let mut sum = 0f32;
                for which in 0..PARTNERS {
                    let partner = self.partners[cell * PARTNERS + which];
                    let weight = self.couple[cell * PARTNERS + which];
                    if order == 2 {
                        sum += weight * cells[partner];
                    } else {
                        let other = self.partners[cell * PARTNERS + (which + 1) % PARTNERS];
                        sum += weight * cells[partner] * cells[other];
                    }
                }
                extra[cell] = sum;
            }
            for cell in 0..h {
                cells[cell] += extra[cell];
            }
        }
        cells
    }

    fn logits(&self, cells: &[f32]) -> Vec<f32> {
        let mut out = self.b2.clone();
        for token in 0..self.vocab {
            let mut sum = 0f32;
            for cell in 0..self.hidden {
                sum += self.w2[token * self.hidden + cell] * cells[cell];
            }
            out[token] += sum;
        }
        out
    }
}

fn softmax(logits: &[f32]) -> Vec<f32> {
    let top = logits.iter().copied().fold(f32::NEG_INFINITY, f32::max);
    let exp: Vec<f32> = logits.iter().map(|v| (v - top).exp()).collect();
    let total: f32 = exp.iter().sum();
    exp.iter().map(|e| e / total).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let order: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(2);
    let steps: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(3000);
    let hidden = 64usize;

    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let vocab = alphabet.len();

    let mut model = Model::new(hidden, vocab, 12345);
    let mut m = vec![vec![0f32; 0]; 5];
    m[0] = vec![0f32; model.w1.len()];
    m[1] = vec![0f32; model.b1.len()];
    m[2] = vec![0f32; model.couple.len()];
    m[3] = vec![0f32; model.w2.len()];
    m[4] = vec![0f32; model.b2.len()];
    let mut v = m.clone();

    let mut seed = 0x243f_6a88_85a3_08d3u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let batch = 16usize;
    let started = std::time::Instant::now();
    for step in 1..=steps {
        let lr = 3e-3 * (1.0 - step as f32 / steps as f32).max(0.1);
        let mut g_w1 = vec![0f32; model.w1.len()];
        let mut g_b1 = vec![0f32; model.b1.len()];
        let mut g_couple = vec![0f32; model.couple.len()];
        let mut g_w2 = vec![0f32; model.w2.len()];
        let mut g_b2 = vec![0f32; model.b2.len()];
        for _ in 0..batch {
            let at = (next() as usize) % (train.len() - 1);
            let input = usize::from(train[at]);
            let target = usize::from(train[at + 1]);
            let cells = model.cells(input, order);
            let logits = model.logits(&cells);
            let prob = softmax(&logits);
            let scale = 1.0 / batch as f32;
            let mut dlogits = prob;
            dlogits[target] -= 1.0;
            for token in 0..vocab {
                let g = dlogits[token] * scale;
                g_b2[token] += g;
                for cell in 0..hidden {
                    g_w2[token * hidden + cell] += g * cells[cell];
                }
            }
            let mut dcells = vec![0f32; hidden];
            for token in 0..vocab {
                let g = dlogits[token] * scale;
                for cell in 0..hidden {
                    dcells[cell] += g * model.w2[token * hidden + cell];
                }
            }
            // back through the coupling: the cells change each other
            let mut dpre = vec![0f32; hidden];
            if order >= 2 {
                let base: Vec<f32> = {
                    let mut raw = vec![0f32; hidden];
                    for cell in 0..hidden {
                        raw[cell] = gelu(model.b1[cell] + model.w1[cell * vocab + input]);
                    }
                    raw
                };
                for cell in 0..hidden {
                    for which in 0..PARTNERS {
                        let partner = model.partners[cell * PARTNERS + which];
                        let weight = model.couple[cell * PARTNERS + which];
                        if order == 2 {
                            g_couple[cell * PARTNERS + which] += dcells[cell] * base[partner] * scale;
                            dpre[partner] += dcells[cell] * weight;
                        } else {
                            let other = model.partners[cell * PARTNERS + (which + 1) % PARTNERS];
                            g_couple[cell * PARTNERS + which] += dcells[cell] * base[partner] * base[other] * scale;
                            dpre[partner] += dcells[cell] * weight * base[other];
                            if other != partner {
                                dpre[other] += dcells[cell] * weight * base[partner];
                            }
                        }
                    }
                }
            }
            for cell in 0..hidden {
                let total = dcells[cell] + dpre[cell];
                let raw = model.b1[cell] + model.w1[cell * vocab + input];
                let g = total * dgelu(raw) * scale;
                g_b1[cell] += g;
                g_w1[cell * vocab + input] += g;
            }
        }
        let (b1, b2, eps) = (0.9f32, 0.999f32, 1e-8f32);
        let c1 = 1.0 - b1.powi(step as i32);
        let c2 = 1.0 - b2.powi(step as i32);
        for (slot, (tensor, gradient)) in [
            (&mut model.w1, &g_w1), (&mut model.b1, &g_b1), (&mut model.couple, &g_couple),
            (&mut model.w2, &g_w2), (&mut model.b2, &g_b2),
        ].into_iter().enumerate() {
            for i in 0..tensor.len() {
                m[slot][i] = b1 * m[slot][i] + (1.0 - b1) * gradient[i];
                v[slot][i] = b2 * v[slot][i] + (1.0 - b2) * gradient[i] * gradient[i];
                tensor[i] -= lr * (m[slot][i] / c1) / ((v[slot][i] / c2).sqrt() + eps);
            }
        }
    }
    let trained = started.elapsed().as_secs_f64();

    // what a character costs, and whether the coupled cells are actually coupled
    let mut nll = 0f64;
    let mut right = 0usize;
    let mut scored = 0usize;
    let mut joint = 0f64;
    let mut apart = 0f64;
    for position in 1..test.len() {
        let input = usize::from(test[position - 1]);
        let target = usize::from(test[position]);
        let cells = model.cells(input, order);
        let logits = model.logits(&cells);
        let prob = softmax(&logits);
        nll -= f64::from(prob[target]).max(1e-12).ln() / std::f64::consts::LN_2;
        let mut best = 0usize;
        for token in 1..vocab {
            if logits[token] > logits[best] {
                best = token;
            }
        }
        if best == target {
            right += 1;
        }
        scored += 1;
        // the first two coupled cells: their product against the product of their means
        let a = cells[0];
        let b = cells[model.partners[1]];
        joint += f64::from(a * b);
        apart += f64::from(a) * f64::from(b);
        let _ = &mut joint;
        let _ = &mut apart;
    }
    let mean_a: f32 = 0.0;
    let _ = mean_a;
    // mutual information between the first coupled pair, from their joint over the held-out set
    let mut buckets = std::collections::HashMap::new();
    let mut left = std::collections::HashMap::new();
    let mut right_side = std::collections::HashMap::new();
    for position in 1..test.len() {
        let cells = model.cells(usize::from(test[position - 1]), order);
        let a = (cells[0] * 4.0).floor() as i32;
        let b = (cells[model.partners[1]] * 4.0).floor() as i32;
        *buckets.entry((a, b)).or_insert(0usize) += 1;
        *left.entry(a).or_insert(0usize) += 1;
        *right_side.entry(b).or_insert(0usize) += 1;
    }
    let total: usize = buckets.values().sum();
    let mut mutual = 0f64;
    for ((a, b), count) in &buckets {
        let p = *count as f64 / total as f64;
        let pa = left[a] as f64 / total as f64;
        let pb = right_side[b] as f64 / total as f64;
        mutual += p * (p / (pa * pb)).log2();
    }
    println!("RESULT|order {order}|hidden {hidden}|{steps} steps|bits a character {:.4}|accuracy {:.2}%|mutual information between the first coupled pair {mutual:.5} bits|cells {}", nll / scored as f64, 100.0 * right as f64 / scored as f64, buckets.len());
    println!("TIMING|order {order}|{trained:.1}s for {steps} steps = {:.2} ms a step", trained * 1e3 / steps as f64);
    let _ = (joint, apart);
}
