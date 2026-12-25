//! The whole model in GF(2): XOR for the linear work, AND for the nonlinearity, and a straight
//! through for the gradient the hard bits do not have.
//!
//! The circuit, for one prediction:
//!   input    the last two characters, eight bits each, sixteen bits
//!   AND       every pair of the sixteen, a hundred and twenty bits: the only nonlinearity
//!   output   eight bits, each the parity of a learned subset of the hundred and thirty six
//! That forward is parity and AND only: no multiply, no carry, no float.
//!
//! Run: `cargo run --release --example gf2_model -- <context> <steps> <batch>`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;
use std::time::Instant;

use rutrix::letters::Alphabet;

const WRITTEN: usize = 600;
const SEED: &str = "أعلنت وزارة التربية والتعليم نتائج";

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

fn grams(text: &[u8], n: usize) -> std::collections::HashSet<u64> {
    text.windows(n).map(fold).collect()
}

fn longest_match(written: &[u8], corpus: &[u8]) -> usize {
    let (mut low, mut high, mut best) = (1usize, written.len(), 0usize);
    while low <= high {
        let middle = (low + high) / 2;
        let seen = grams(corpus, middle);
        if written.windows(middle).any(|window| seen.contains(&fold(window))) {
            best = middle;
            low = middle + 1;
        } else {
            high = middle - 1;
        }
    }
    best
}

/// The features of one window: the input bits, then every AND of two of them.
struct Circuit {
    bits: usize,
    inputs: usize,
    features: usize,
    pairs: Vec<(usize, usize)>,
    words: usize,
}

impl Circuit {
    fn new(context: usize, bits: usize) -> Self {
        let inputs = context * bits;
        let mut pairs = Vec::new();
        for first in 0..inputs {
            for second in first + 1..inputs {
                pairs.push((first, second));
            }
        }
        let features = inputs + pairs.len();
        Self { bits, inputs, features, pairs, words: features.div_ceil(64) }
    }

    /// The window as bits, and the ANDs of every pair, packed into words.
    fn pack(&self, window: &[u8]) -> Vec<u64> {
        let mut feature = vec![0u64; self.words];
        let bit = |at: usize| (u64::from(window[at / self.bits]) >> (at % self.bits)) & 1;
        for at in 0..self.inputs {
            if bit(at) == 1 {
                feature[at / 64] |= 1u64 << (at % 64);
            }
        }
        for (which, (first, second)) in self.pairs.iter().enumerate() {
            if bit(*first) == 1 && bit(*second) == 1 {
                let at = self.inputs + which;
                feature[at / 64] |= 1u64 << (at % 64);
            }
        }
        feature
    }

    /// The same features as plus and minus one, for the real side of the gradient.
    fn signs(&self, feature: &[u64]) -> Vec<f32> {
        (0..self.features)
            .map(|at| if (feature[at / 64] >> (at % 64)) & 1 == 1 { 1.0 } else { -1.0 })
            .collect()
    }
}

/// The learned masks, packed for the hard forward and kept real for the gradient.
struct Model {
    masks: Vec<Vec<u64>>,
    weights: Vec<f32>,
    outputs: usize,
    features: usize,
}

impl Model {
    fn new(outputs: usize, features: usize, seed: u64) -> Self {
        let mut seed = seed;
        let mut draw = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> 33) as f32 / (1u64 << 31) as f32 - 0.5) * 0.08
        };
        Self {
            masks: vec![vec![0u64; features.div_ceil(64)]; outputs],
            weights: (0..outputs * features).map(|_| draw()).collect(),
            outputs,
            features,
        }
    }

    /// The hard masks the circuit runs: a feature is in the parity when its weight is positive.
    fn pack_masks(&mut self) {
        for (output, mask) in self.masks.iter_mut().enumerate() {
            for word in mask.iter_mut() {
                *word = 0;
            }
            for at in 0..self.features {
                if self.weights[output * self.features + at] > 0.0 {
                    mask[at / 64] |= 1u64 << (at % 64);
                }
            }
        }
    }

    /// XOR and AND only: eight parities, no multiply and no carry.
    fn forward(&self, feature: &[u64]) -> u8 {
        let mut bits = 0u8;
        for (output, mask) in self.masks.iter().enumerate() {
            let mut parity = 0u32;
            for (index, masked) in mask.iter().enumerate() {
                parity ^= (masked & feature[index]).count_ones();
            }
            if parity & 1 == 1 {
                bits |= 1u8 << output;
            }
        }
        bits
    }

    /// The real side: how much the mask agrees with the features, through a sigmoid.
    fn probabilities(&self, signs: &[f32]) -> Vec<f32> {
        let scale = 1.0 / (self.features as f32).sqrt();
        (0..self.outputs)
            .map(|output| {
                let mut pre = 0f32;
                for at in 0..self.features {
                    pre += self.weights[output * self.features + at] * signs[at];
                }
                let z = pre * scale;
                1.0 / (1.0 + (-z).exp())
            })
            .collect()
    }
}

/// A float layer of the same shape, to time the same job the float way.
struct Float {
    weights: Vec<f32>,
    bias: Vec<f32>,
    inputs: usize,
    outputs: usize,
}

impl Float {
    fn new(inputs: usize, outputs: usize, seed: u64) -> Self {
        let mut seed = seed;
        let mut draw = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> 33) as f32 / (1u64 << 31) as f32 - 0.5) * 0.08
        };
        Self {
            weights: (0..inputs * outputs).map(|_| draw()).collect(),
            bias: vec![0f32; outputs],
            inputs,
            outputs,
        }
    }

    fn logits(&self, signs: &[f32]) -> Vec<f32> {
        let mut out = self.bias.to_vec();
        for token in 0..self.outputs {
            let mut sum = 0f32;
            for at in 0..self.inputs {
                sum += self.weights[token * self.inputs + at] * signs[at];
            }
            out[token] += sum;
        }
        out
    }
}

fn softmax(logits: &[f32]) -> Vec<f32> {
    let top = logits.iter().copied().fold(f32::NEG_INFINITY, f32::max);
    let exp: Vec<f32> = logits.iter().map(|value| (value - top).exp()).collect();
    let total: f32 = exp.iter().sum();
    exp.iter().map(|value| value / total).collect()
}

fn adam(param: &mut [f32], grad: &[f32], m: &mut [f32], v: &mut [f32], step: u32, lr: f32) {
    let (b1, b2, eps) = (0.9f32, 0.999f32, 1e-8f32);
    let c1 = 1.0 - b1.powi(step as i32);
    let c2 = 1.0 - b2.powi(step as i32);
    for at in 0..param.len() {
        m[at] = b1 * m[at] + (1.0 - b1) * grad[at];
        v[at] = b2 * v[at] + (1.0 - b2) * grad[at] * grad[at];
        param[at] -= lr * (m[at] / c1) / ((v[at] / c2).sqrt() + eps);
    }
}

fn bits_of(symbol: u8, targets: &mut [f32; 8]) {
    for (at, target) in targets.iter_mut().enumerate() {
        *target = f32::from((symbol >> at) & 1);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let context: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(2);
    let steps: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(3000);
    let batch: usize = args.get(3).and_then(|a| a.parse().ok()).unwrap_or(8);

    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> =
        String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> =
        String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let vocab = alphabet.len();
    let bits = usize::BITS as usize - (vocab - 1).leading_zeros() as usize;
    let circuit = Circuit::new(context, bits);
    let mut model = Model::new(bits, circuit.features, 12345);
    model.pack_masks();

    let mut counts: HashMap<u8, u32> = HashMap::new();
    for symbol in &train {
        *counts.entry(*symbol).or_insert(0) += 1;
    }
    let total: f64 = train.len() as f64;
    let mut unigram = vec![0f64; vocab];
    for (symbol, count) in &counts {
        unigram[usize::from(*symbol)] = f64::from(*count) / total;
    }

    let mut seed = 0x243f_6a88_85a3_08d3u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut first = vec![0f32; model.weights.len()];
    let mut second = vec![0f32; model.weights.len()];
    let scale = 1.0 / (circuit.features as f32).sqrt();
    let started = Instant::now();
    for step in 1..=steps {
        let lr = 3e-3 * (1.0 - step as f32 / steps as f32).max(0.1);
        let mut gradient = vec![0f32; model.weights.len()];
        for _ in 0..batch {
            let at = context + (next() as usize) % (train.len() - context - 1);
            let feature = circuit.pack(&train[at - context..at]);
            let signs = circuit.signs(&feature);
            let mut target = [0f32; 8];
            bits_of(train[at], &mut target);
            let probabilities = model.probabilities(&signs);
            for output in 0..model.outputs {
                let error = probabilities[output] - target[output];
                for which in 0..circuit.features {
                    // Straight through the threshold: the hard mask is what runs forward, and the
                    // gradient falls through it as if the weight were the real number it is.
                    gradient[output * circuit.features + which] +=
                        error * signs[which] * scale / batch as f32;
                }
            }
        }
        adam(&mut model.weights, &gradient, &mut first, &mut second, step as u32, lr);
        model.pack_masks();
        if step % 500 == 0 || step == 1 {
            let (mut right, mut scored) = (0usize, 0usize);
            for position in context..(context + 600).min(train.len() - 1) {
                let feature = circuit.pack(&train[position - context..position]);
                if model.forward(&feature) == train[position] {
                    right += 1;
                }
                scored += 1;
            }
            println!(
                "TRAIN|step {step}|accuracy on a training slice {:.2}%|mask bits set {}",
                100.0 * right as f64 / scored as f64,
                model.masks.iter().map(|mask| mask.iter().map(|word| word.count_ones() as usize).sum::<usize>()).sum::<usize>()
            );
        }
    }
    let trained = started.elapsed().as_secs_f64();
    println!(
        "SPEED|bit model|{:.3} ms a step of {batch}|{:.0} ns a forward|{} bits of parameter, {} bytes",
        trained * 1e3 / steps as f64,
        {
            let started = Instant::now();
            let mut sink = 0u8;
            for position in context..context + 3000 {
                sink ^= model.forward(&circuit.pack(&test[position - context..position]));
            }
            let _ = sink;
            started.elapsed().as_secs_f64() * 1e9 / 3000.0
        },
        model.outputs * circuit.features,
        model.outputs * circuit.features / 8
    );

    let started = Instant::now();
    let mut sink = 0u64;
    for position in context..context + 3000 {
        let feature = circuit.pack(&test[position - context..position]);
        sink ^= feature[0];
    }
    let _ = sink;
    println!(
        "SPLIT|features alone {:.0} ns|parities alone {:.0} ns",
        started.elapsed().as_secs_f64() * 1e9 / 3000.0,
        {
            let feature = circuit.pack(&test[context..context + context]);
            let started = Instant::now();
            let mut sink = 0u8;
            for _ in 0..3000 {
                sink ^= model.forward(&feature);
            }
            let _ = sink;
            started.elapsed().as_secs_f64() * 1e9 / 3000.0
        }
    );

    let mut float = Float::new(circuit.features, vocab, 999);
    let mut first = vec![0f32; float.weights.len()];
    let mut second = vec![0f32; float.weights.len()];
    let started = Instant::now();
    for step in 1..=steps {
        let lr = 3e-3 * (1.0 - step as f32 / steps as f32).max(0.1);
        let mut gradient = vec![0f32; float.weights.len()];
        let mut bias_gradient = vec![0f32; vocab];
        for _ in 0..batch {
            let at = context + (next() as usize) % (train.len() - context - 1);
            let feature = circuit.pack(&train[at - context..at]);
            let signs = circuit.signs(&feature);
            let logits = float.logits(&signs);
            let probability = softmax(&logits);
            let mut delta = probability;
            delta[usize::from(train[at])] -= 1.0;
            for token in 0..vocab {
                let error = delta[token] / batch as f32;
                bias_gradient[token] += error;
                for which in 0..circuit.features {
                    gradient[token * circuit.features + which] += error * signs[which];
                }
            }
        }
        adam(&mut float.weights, &gradient, &mut first, &mut second, step as u32, lr);
        adam(&mut float.bias, &bias_gradient, &mut vec![0f32; vocab], &mut vec![0f32; vocab], step as u32, lr);
    }
    let float_trained = started.elapsed().as_secs_f64();
    println!(
        "SPEED|float layer of the same shape|{:.3} ms a step of {batch}|{:.0} ns a forward|{} bytes of parameter",
        float_trained * 1e3 / steps as f64,
        {
            let started = Instant::now();
            let mut sink = 0f32;
            for position in context..context + 3000 {
                let feature = circuit.pack(&test[position - context..position]);
                let signs = circuit.signs(&feature);
                sink += float.logits(&signs)[0];
            }
            let _ = sink;
            started.elapsed().as_secs_f64() * 1e9 / 3000.0
        },
        float.weights.len() * 4 + float.bias.len() * 4
    );

    // the held-out verdict: the hard circuit for accuracy, its own probabilities for the bits
    let mut nll = 0f64;
    let mut right = 0usize;
    let mut scored = 0usize;
    let mut no_letter = 0usize;
    let (mut shadow_right, mut agreed, mut bit_total) = (0usize, 0usize, 0usize);
    let mut float_nll = 0f64;
    let mut float_right = 0usize;
    for position in context..test.len() {
        let feature = circuit.pack(&test[position - context..position]);
        let signs = circuit.signs(&feature);
        let probability = model.probabilities(&signs);
        let mut target = [0f32; 8];
        bits_of(test[position], &mut target);
        for output in 0..8 {
            let p = f64::from(probability[output]).clamp(1e-6, 1.0 - 1e-6);
            let t = f64::from(target[output]);
            nll -= (t * p.ln() + (1.0 - t) * (1.0 - p).ln()) / std::f64::consts::LN_2;
        }
        let verdict = model.forward(&feature);
        let mut shadow = 0u8;
        for (output, value) in probability.iter().enumerate().take(8) {
            if *value > 0.5 {
                shadow |= 1u8 << output;
            }
            if ((verdict >> output) & 1) == ((shadow >> output) & 1) {
                agreed += 1;
            }
            bit_total += 1;
        }
        if shadow == test[position] {
            shadow_right += 1;
        }
        if usize::from(verdict) >= vocab {
            no_letter += 1;
        }
        if verdict == test[position] {
            right += 1;
        }
        let logits = float.logits(&signs);
        let probability = softmax(&logits);
        float_nll -= f64::from(probability[usize::from(test[position])].max(1e-12)).ln()
            / std::f64::consts::LN_2;
        let best = logits
            .iter()
            .enumerate()
            .max_by(|a, b| a.1.partial_cmp(b.1).unwrap_or(std::cmp::Ordering::Equal))
            .map(|(at, _)| at)
            .unwrap_or(0);
        if best == usize::from(test[position]) {
            float_right += 1;
        }
        scored += 1;
    }
    println!(
        "RESULT|bit circuit|accuracy {:.2}%|bits a character {:.4} (eight bits, read as their own product)|unigram {:.4}|patterns with no letter {:.2}%|{} scored",
        100.0 * right as f64 / scored as f64,
        nll / scored as f64,
        {
            let mut u = 0f64;
            for position in context..test.len() {
                u -= unigram[usize::from(test[position])].max(1e-12).log2();
            }
            u / scored as f64
        },
        100.0 * no_letter as f64 / scored as f64,
        scored
    );
    println!(
        "SHADOW|real weights, no binarisation|accuracy {:.2}%|hard bits agree with the real ones {:.2}%",
        100.0 * shadow_right as f64 / scored as f64,
        100.0 * agreed as f64 / bit_total as f64
    );
    println!(
        "RESULT|float layer of the same shape|accuracy {:.2}%|bits a character {:.4}",
        100.0 * float_right as f64 / scored as f64,
        float_nll / scored as f64
    );

    let seed_symbols: Vec<u32> = SEED.chars().map(|c| c as u32).collect();
    let mut window = alphabet.encode(&seed_symbols);
    while window.len() < context {
        window.insert(0, 0);
    }
    let mut written = Vec::with_capacity(WRITTEN);
    for _ in 0..WRITTEN {
        let feature = circuit.pack(&window[window.len() - context..]);
        let symbol = model.forward(&feature);
        let symbol = if usize::from(symbol) < vocab { symbol } else { 0 };
        written.push(symbol);
        window.push(symbol);
    }
    let seen = grams(&train, 12);
    let copied = written.windows(12).filter(|window| seen.contains(&fold(window))).count();
    let mut period = 0usize;
    for candidate in 1..=64 {
        let mut start = written.len();
        while start > candidate && written[start - 1] == written[start - 1 - candidate] {
            start -= 1;
        }
        if written.len() - start >= 24 && written.len() - start >= 3 * candidate {
            period = candidate;
            break;
        }
    }
    let mut distinct = [false; 256];
    for symbol in &written {
        distinct[usize::from(*symbol)] = true;
    }
    println!(
        "GEN|bit circuit|copy {:.2}%|period {period}|longest match {}|distinct {:.1}%",
        100.0 * copied as f64 / (written.len() - 11) as f64,
        longest_match(&written, &train),
        100.0 * distinct.iter().filter(|seen| **seen).count() as f64 / written.len() as f64
    );
    let text: String = written
        .iter()
        .map(|symbol| char::from_u32(alphabet.tokens[usize::from(*symbol)]).unwrap_or('?'))
        .collect();
    let cut = text.char_indices().nth(200).map(|(at, _)| at).unwrap_or(text.len());
    println!("RAW|{}", &text[..cut]);
}
