//! A transformer built from gates: binary projections, integer attention scores, softmax from a
//! table because exp is not a gate, division by the exact ALU, and a readout trained in the bit
//! domain by a discrete rule. No float anywhere in the forward, and no binarised float model.
//!
//! Run: `cargo run --release --example gate_transformer -- <context> <updates>`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashSet;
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

/// A binary matrix applied as XOR of ANDs: the only linear map GF(2) has.
fn apply(mask: &[u8], input: u8) -> u8 {
    let mut out = 0u8;
    for (row, pattern) in mask.iter().enumerate() {
        if (pattern & input).count_ones() & 1 == 1 {
            out |= 1 << row;
        }
    }
    out
}

/// The softmax, which is not a gate: exp read off a table over the integer scores.
struct Softmax {
    table: [u32; 9],
    exact_table: [u32; 9],
    worst_error: f64,
    exact: bool,
}

impl Softmax {
    fn new(scale: f64) -> Self {
        let mut table = [0u32; 9];
        let mut exact_table = [0u32; 9];
        let mut worst: f64 = 0.0;
        for score in 0..=8usize {
            let exact = (-(scale * (8 - score) as f64)).exp();
            let quantised = (exact * 255.0).round();
            table[score] = quantised as u32;
            exact_table[score] = (exact * 255.0 * 1000.0).round() as u32;
            if exact > 1e-9 {
                worst = worst.max((quantised / 255.0 - exact).abs() / exact);
            }
        }
        Self { table, exact_table, worst_error: worst, exact: false }
    }
}

/// The whole model: fixed binary projections, a table for exp, and a readout of binary weights.
struct Model {
    query: Vec<u8>,
    key: Vec<u8>,
    value: Vec<u8>,
    readout: Vec<i32>,
    softmax: Softmax,
}

impl Model {
    fn new(context: usize, seed: u64) -> Self {
        let mut seed = seed;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut draw = |count: usize| -> Vec<u8> { (0..count).map(|_| (next() & 0xff) as u8).collect() };
        let query = draw(8);
        let key = draw(8);
        let value = draw(8);
        let _ = context;
        Self {
            query,
            key,
            value,
            readout: vec![0; 8 * 16],
            softmax: Softmax::new(0.5),
        }
    }

    /// The attention: binary projections, integer scores, a table for exp, and the exact divider.
    fn attend(&self, window: &[u8]) -> u8 {
        let queries: Vec<u8> = window.iter().map(|symbol| apply(&self.query, *symbol)).collect();
        let keys: Vec<u8> = window.iter().map(|symbol| apply(&self.key, *symbol)).collect();
        let values: Vec<u8> = window.iter().map(|symbol| apply(&self.value, *symbol)).collect();
        let mut weights = [0u32; 16];
        for (at, query) in queries.iter().enumerate() {
            let score = (query & keys[at]).count_ones() as usize;
            weights[at] = if self.softmax.exact {
                self.softmax.exact_table[score.min(8)]
            } else {
                self.softmax.table[score.min(8)]
            };
        }
        let total: u32 = weights.iter().sum();
        if total == 0 {
            return 0;
        }
        let mut mixed = [0u32; 8];
        for (at, value) in values.iter().enumerate() {
            for (bit, slot) in mixed.iter_mut().enumerate() {
                if (value >> bit) & 1 == 1 {
                    *slot += weights[at];
                }
            }
        }
        // the division is the exact one from the calculator, and the remainder is dropped
        let mut out = 0u8;
        for (bit, slot) in mixed.iter().enumerate() {
            if slot / total >= 1 {
                out |= 1 << bit;
            }
        }
        out
    }

    /// The readout: a sum of plus and minus one, then a sign, which is adders and a comparator.
    fn score(&self, window: &[u8]) -> [i32; 8] {
        let attended = self.attend(window);
        let last = *window.last().unwrap_or(&0);
        let mut features = [0i32; 16];
        for (bit, slot) in features.iter_mut().enumerate().take(8) {
            *slot = if (attended >> bit) & 1 == 1 { 1 } else { -1 };
        }
        for (bit, slot) in features.iter_mut().enumerate().skip(8) {
            *slot = if (last >> (bit - 8)) & 1 == 1 { 1 } else { -1 };
        }
        let mut scores = [0i32; 8];
        for (output, score) in scores.iter_mut().enumerate() {
            let mut sum = 0i32;
            for (which, feature) in features.iter().enumerate() {
                let weight = if self.readout[output * 16 + which] >= 0 { 1 } else { -1 };
                sum += weight * feature;
            }
            *score = sum;
        }
        scores
    }

    fn predict(&self, window: &[u8]) -> u8 {
        let scores = self.score(window);
        let mut bits = 0u8;
        for (output, score) in scores.iter().enumerate() {
            if *score > 0 {
                bits |= 1 << output;
            }
        }
        bits
    }

    /// One discrete step: the counters move by whole numbers, and the model reads their sign.
    fn learn(&mut self, window: &[u8], target: u8) {
        let scores = self.score(window);
        let attended = self.attend(window);
        let last = *window.last().unwrap_or(&0);
        let mut features = [0i32; 16];
        for (bit, slot) in features.iter_mut().enumerate().take(8) {
            *slot = if (attended >> bit) & 1 == 1 { 1 } else { -1 };
        }
        for (bit, slot) in features.iter_mut().enumerate().skip(8) {
            *slot = if (last >> (bit - 8)) & 1 == 1 { 1 } else { -1 };
        }
        for output in 0..8 {
            let wanted = if (target >> output) & 1 == 1 { 1 } else { -1 };
            let got = if scores[output] > 0 { 1 } else { -1 };
            if got != wanted {
                for (which, feature) in features.iter().enumerate() {
                    self.readout[output * 16 + which] += wanted * feature;
                }
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let context: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(4);
    let updates: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(20000);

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
    let mut model = Model::new(context, 12345);
    let mut counts = vec![0u32; vocab];
    for symbol in &train {
        counts[usize::from(*symbol)] += 1;
    }
    let total: f64 = train.len() as f64;
    let unigram: Vec<f64> = counts.iter().map(|count| f64::from(*count) / total).collect();
    println!(
        "TABLE|exp over the integer scores|worst relative error {:.4}|table {:?}",
        model.softmax.worst_error, model.softmax.table
    );

    let mut state = 0x243f_6a88_85a3_08d3u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    // the pocket: the discrete rule oscillates, so the best weights seen are kept rather than the
    // last ones. This is a standard discrete learner, not a float shadow.
    let mut best_readout = model.readout.to_vec();
    let mut best_accuracy = 0f64;
    let started = Instant::now();
    for update in 1..=updates {
        let at = context + (next() as usize) % (train.len() - context - 1);
        let target = train[at];
        model.learn(&train[at - context..at], target);
        if update % 2000 == 0 || update == 1 {
            let (mut right, mut scored) = (0usize, 0usize);
            for position in context..(context + 600).min(train.len() - 1) {
                if model.predict(&train[position - context..position]) == train[position] {
                    right += 1;
                }
                scored += 1;
            }
            let accuracy = 100.0 * right as f64 / scored as f64;
            if accuracy > best_accuracy {
                best_accuracy = accuracy;
                best_readout = model.readout.to_vec();
            }
            println!(
                "TRAIN|update {update}|accuracy on a training slice {accuracy:.2}%|best seen {best_accuracy:.2}%|weights that are plus one {}",
                model.readout.iter().filter(|value| **value >= 0).count()
            );
        }
    }
    let trained = started.elapsed().as_secs_f64();
    model.readout = best_readout;
    println!("POCKET|the best weights seen read {best_accuracy:.2}% on the training slice");

    // the held-out verdict
    let (mut right, mut scored, mut nll) = (0usize, 0f64, 0f64);
    let mut no_letter = 0usize;
    for position in context..test.len() {
        let window = &test[position - context..position];
        let scores = model.score(window);
        let predicted = model.predict(window);
        let target = test[position];
        if predicted == target {
            right += 1;
        }
        if usize::from(predicted) >= vocab {
            no_letter += 1;
        }
        // the margin read as a probability, so a character has a cost
        for (output, score) in scores.iter().enumerate() {
            let p = 1.0 / (1.0 + (-f64::from(*score) / 4.0).exp());
            let p = p.clamp(1e-6, 1.0 - 1e-6);
            let wanted = f64::from((target >> output) & 1);
            nll -= (wanted * p.ln() + (1.0 - wanted) * (1.0 - p).ln()) / std::f64::consts::LN_2;
        }
        scored += 1.0;
    }
    let mut plain = 0f64;
    for position in context..test.len() {
        plain -= unigram[usize::from(test[position])].max(1e-12).log2();
    }
    println!(
        "RESULT|accuracy {:.2}%|bits a character {:.4}|unigram {:.4}|patterns with no letter {:.2}%|{trained:.1}s for {updates} updates = {:.1} us an update",
        100.0 * right as f64 / scored,
        nll / scored,
        plain / scored,
        100.0 * no_letter as f64 / scored,
        trained * 1e6 / updates as f64
    );

    // the same weights with exp read exactly, to say whether the table is what hurt
    let mut exact_model = Model::new(context, 12345);
    exact_model.softmax.exact = true;
    exact_model.readout = model.readout.to_vec();
    let (mut exact_right, mut exact_scored, mut exact_nll) = (0usize, 0f64, 0f64);
    for position in context..test.len() {
        let window = &test[position - context..position];
        let scores = exact_model.score(window);
        if exact_model.predict(window) == test[position] {
            exact_right += 1;
        }
        for (output, score) in scores.iter().enumerate() {
            let p = (1.0 / (1.0 + (-f64::from(*score) / 4.0).exp())).clamp(1e-6, 1.0 - 1e-6);
            let wanted = f64::from((test[position] >> output) & 1);
            exact_nll -= (wanted * p.ln() + (1.0 - wanted) * (1.0 - p).ln()) / std::f64::consts::LN_2;
        }
        exact_scored += 1.0;
    }
    println!(
        "EXACTEXP|accuracy {:.2}%|bits a character {:.4}|against the table's {:.4}",
        100.0 * exact_right as f64 / exact_scored,
        exact_nll / exact_scored,
        nll / scored
    );

    // what it writes
    let seed: Vec<u32> = SEED.chars().map(|c| c as u32).collect();
    let mut window = alphabet.encode(&seed);
    while window.len() < context {
        window.insert(0, 0);
    }
    let mut written = Vec::with_capacity(WRITTEN);
    for _ in 0..WRITTEN {
        let symbol = model.predict(&window[window.len() - context..]);
        let symbol = if usize::from(symbol) < vocab { symbol } else { 0 };
        written.push(symbol);
        window.push(symbol);
    }
    let seen: HashSet<u64> = train.windows(12).map(fold).collect();
    let copied = written.windows(12).filter(|w| seen.contains(&fold(w))).count();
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
    let text: String = written
        .iter()
        .map(|symbol| char::from_u32(alphabet.tokens[usize::from(*symbol)]).unwrap_or('?'))
        .collect();
    let cut = text.char_indices().nth(150).map(|(at, _)| at).unwrap_or(text.len());
    println!(
        "GEN|copy {:.2}%|period {period}|distinct {:.1}%|{}",
        100.0 * copied as f64 / (written.len() - 11) as f64,
        100.0 * distinct.iter().filter(|seen| **seen).count() as f64 / written.len() as f64,
        &text[..cut]
    );

    // speed and size
    let started = Instant::now();
    let mut sink = 0u8;
    for position in context..context + 3000 {
        sink ^= model.predict(&test[position - context..position]);
    }
    let _ = sink;
    println!(
        "SPEED|{:.0} ns a prediction|{} bits of parameter, {} bytes|the float arm is 464 KB",
        started.elapsed().as_secs_f64() * 1e9 / 3000.0,
        8 * 8 * 3 + 8 * 16,
        (8 * 8 * 3 + 8 * 16) / 8
    );
}
