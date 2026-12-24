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
const WORDS: usize = D / 64;

fn rand(state: &mut u64) -> f32 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*state >> 33) as f32 / (1u64 << 31) as f32) - 0.5
}

/// One binary layer: a latent weight the gradient moves, the packed sign it is read as, and the
/// scale that puts the popcount back on a real axis.
struct Block {
    latent: Vec<f32>,
    packed: Vec<u64>,
    scale: f32,
}

impl Block {
    fn new(seed: u64, scale: f32) -> Self {
        let mut state = seed;
        let latent: Vec<f32> = (0..D * D).map(|_| rand(&mut state)).collect();
        let mut block = Block { latent, packed: vec![0u64; D * WORDS], scale };
        block.repack();
        block
    }

    fn repack(&mut self) {
        for row in 0..D {
            for word in 0..WORDS {
                let mut bits = 0u64;
                for bit in 0..64 {
                    if self.latent[row * D + word * 64 + bit] >= 0.0 {
                        bits |= 1u64 << bit;
                    }
                }
                self.packed[row * WORDS + word] = bits;
            }
        }
    }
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
}

impl Model {
    fn new(seed: u64) -> Self {
        let mut state = seed;
        let embed: Vec<f32> = (0..V * D).map(|_| rand(&mut state) * 1.0).collect();
        let head: Vec<f32> = (0..D * V).map(|_| rand(&mut state) * 1.0).collect();
        Model { embed, blocks: Vec::new(), head }
    }

    fn add_block(&mut self, seed: u64) {
        self.blocks.push(Block::new(seed, 1.0 / D as f32));
    }

    /// The forward, keeping what the backward needs.
    fn forward(&self, tokens: &[u8], record: bool) -> (Vec<f32>, Vec<Vec<f32>>, Vec<Vec<u64>>) {
        let n = tokens.len();
        let mut h = vec![0f32; n * D];
        for (at, token) in tokens.iter().enumerate() {
            let base = usize::from(*token) * D;
            h[at * D..at * D + D].copy_from_slice(&self.embed[base..base + D]);
        }
        let mut inputs: Vec<Vec<f32>> = Vec::new();
        let mut packed: Vec<Vec<u64>> = Vec::new();
        for block in &self.blocks {
            let mut layer_input = vec![0f32; n * D];
            let mut layer_packed = vec![0u64; n * WORDS];
            for at in 0..n {
                let slice = &h[at * D..at * D + D];
                layer_input[at * D..at * D + D].copy_from_slice(slice);
                pack_sign(slice, &mut layer_packed[at * WORDS..at * WORDS + WORDS]);
            }
            for at in 0..n {
                for row in 0..D {
                    let mut matches = 0u32;
                    for word in 0..WORDS {
                        let x = layer_packed[at * WORDS + word];
                        let w = block.packed[row * WORDS + word];
                        matches += (x ^ w).count_zeros();
                    }
                    let dot = 2.0 * f32::from(matches as u16) - D as f32;
                    h[at * D + row] += block.scale * dot;
                }
            }
            if record {
                inputs.push(layer_input);
                packed.push(layer_packed);
            }
        }
        (h, inputs, packed)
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

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let per_block: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(700);
    let blocks: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(3);

    let train_raw = std::fs::read_to_string("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read_to_string("/downloads/arabic_test.txt").expect("test");
    let letters = |text: &str| -> Vec<u32> { text.chars().map(|c| c as u32).collect() };
    let alphabet = Alphabet::from(&letters(&train_raw));
    let train = alphabet.encode(&letters(&train_raw));
    let test = alphabet.encode(&letters(&test_raw));

    let mut model = Model::new(424242);
    let mut head_m = vec![0f32; D * V];
    let mut head_v = vec![0f32; D * V];
    let mut embed_m = vec![0f32; V * D];
    let mut embed_v = vec![0f32; V * D];
    let mut moment = 0usize;
    let mut state = 99u64;
    let bits = |model: &Model| -> usize {
        // the embedding and the head are a byte a weight, a binary layer is a bit a weight
        V * D + D * V + model.blocks.len() * D * D / 8
    };
    println!(
        "MODEL|V {V}|d {D}|window {T}|batch {BATCH}|blocks {blocks} of {per_block} steps|measured"
    );

    for round in 1..=blocks {
        model.add_block(1000 + round as u64);
        let frozen = model.blocks.len() - 1;
        let mut lr = 1e-3f32;
        for step in 1..=per_block {
            // the last block trains, the ones before it are frozen
            let mut d_latent = vec![0f32; D * D];
            let mut d_scale = 0f32;
            let mut d_head = vec![0f32; D * V];
            let mut d_embed = vec![0f32; V * D];
            for _ in 0..BATCH {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let at = (state >> 33) as usize % (train.len() - T - 2);
                let tokens = &train[at..at + T];
                let targets = &train[at + 1..at + T + 1];
                let (h, inputs, packed) = model.forward(tokens, true);
                let probs = model.logits(&h, tokens);
                let mut d_h = vec![0f32; T * D];
                for position in 0..T {
                    let target = usize::from(targets[position]);
                    for symbol in 0..V {
                        let d = probs[position * V + symbol]
                            - if symbol == target { 1.0 } else { 0.0 };
                        if d == 0.0 {
                            continue;
                        }
                        let inverse = 1.0 / (D as f32).sqrt();
                        for col in 0..D {
                            d_head[col * V + symbol] += d * h[position * D + col] * inverse;
                            d_h[position * D + col] += d * model.head[col * V + symbol] * inverse;
                        }
                    }
                }
                // back through the blocks, newest first, and only the newest one learns
                for index in (0..model.blocks.len()).rev() {
                    let block = &model.blocks[index];
                    let input = &inputs[index];
                    let input_packed = &packed[index];
                    let mut d_input = vec![0f32; T * D];
                    for position in 0..T {
                        for row in 0..D {
                            let dout = d_h[position * D + row];
                            if dout == 0.0 {
                                continue;
                            }
                            let mut matches = 0u32;
                            for word in 0..WORDS {
                                let x = input_packed[position * WORDS + word];
                                let w = block.packed[row * WORDS + word];
                                matches += (x ^ w).count_zeros();
                            }
                            let dot = 2.0 * f32::from(matches as u16) - D as f32;
                            if index == frozen {
                                d_scale += dout * dot;
                            }
                            let gain = block.scale * dout;
                            for col in 0..D {
                                d_input[position * D + col] +=
                                    gain * if block.latent[row * D + col] >= 0.0 { 1.0 } else { -1.0 };
                                if index == frozen {
                                    d_latent[row * D + col] +=
                                        gain * if input[position * D + col] >= 0.0 { 1.0 } else { -1.0 };
                                }
                            }
                        }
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
            let step_lr = lr * (1.0 - step as f32 / per_block as f32 * 0.9);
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
            for at in 0..d_embed.len() {
                let gradient = d_embed[at] / BATCH as f32;
                embed_m[at] = 0.9 * embed_m[at] + 0.1 * gradient;
                embed_v[at] = 0.999 * embed_v[at] + 0.001 * gradient * gradient;
                let update = step_lr * (embed_m[at] / first) / ((embed_v[at] / correction).sqrt() + 1e-8);
                model.embed[at] -= update;
            }
            {
                let block = &mut model.blocks[frozen];
                let scale_lr = 1e-6f32;
                block.scale -= scale_lr * d_scale / BATCH as f32;
                for at in 0..block.latent.len() {
                    block.latent[at] -= step_lr * d_latent[at] / BATCH as f32;
                }
                block.repack();
            }
            lr = (lr * 0.9995).max(0.001);
            if step % 100 == 0 || step == per_block {
                let mut hits = 0usize;
                let mut nll = 0f64;
                let mut seen = 0usize;
                for window in 0..16 {
                    let at = window * (test.len() - T - 2) / 16;
                    let (h, _, _) = model.forward(&test[at..at + T], false);
                    let probs = model.logits(&h, &test[at..at + T]);
                    for position in 0..T {
                        let target = usize::from(test[at + position + 1]);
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
                        seen += 1;
                    }
                }
                println!(
                    "BLOCK|{round}|step {step}|{:.4} bits a character|{:.2}% accuracy|{} bytes a model|measured",
                    nll / seen as f64,
                    100.0 * hits as f64 / seen as f64,
                    bits(&model)
                );
            }
        }
    }
}
