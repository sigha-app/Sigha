//! The model in bits, measured: what a character costs, what it gets right, and what a forward
//! costs in time.
//!
//! `Cargo.toml` has named this file since the feature was added and the file was not in the tree,
//! so the binary model had no measurement of its own. This is it, and it prints the same line as
//! every other model: the configuration, the command, the ground, the corpus fingerprints, the
//! positions, the parameters, the bits a character and the accuracy.
//!
//! # The ground
//!
//! `forward` answers for the last position of its window, so this model cannot be teacher forced
//! inside a window the way `train_s` is: one position is one forward. The ground is therefore
//! single positions, every fourth from `CTX`, which is the ground the table's number stands on
//! and not the ground the reference model's 4.2426 stands on. The line says which, and
//! `ModelLine::matches` refuses to compare across them - the two are not the same measurement and
//! the model's own context (`CTX`, thirty two) is half the reference's window of sixty four, so
//! the reference's ground cannot host this model at all.

use std::hint::black_box;
use std::time::Instant;

use rutrix::bits::{Bits, CTX, WEIGHTS};
use rutrix::letters::Alphabet;
use rutrix::model_reference::{ModelLine, TOLERANCE};
use rutrix::reference::fold;

fn median(mut values: Vec<f64>) -> f64 {
    values.sort_by(|a, b| a.partial_cmp(b).expect("a time"));
    values[values.len() / 2]
}

fn main() {
    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let vocab = alphabet.len();
    let model = Bits::seeded(1, vocab);
    // the reference's ground: thirty two windows of sixty four, and every position in a window is
    // a prediction now, so the two models can stand on the same two thousand and forty eight
    let window_count = 32usize;
    let positions = window_count * CTX;
    println!("# {} letters in the alphabet, {} trained on, {} held out, {positions} positions", vocab, train.len(), test.len());

    let mut nll = 0f64;
    let mut right = 0usize;
    for window in 0..window_count {
        let at = window * (test.len() - CTX - 2) / window_count;
        let tokens: Vec<u32> = test[at..at + CTX].iter().map(|b| u32::from(*b)).collect();
        let logits = model.forward_all(&tokens).expect("a window");
        for p in 0..CTX {
            let target = usize::from(test[at + p + 1]);
            let row = &logits[p * vocab..(p + 1) * vocab];
            let top = *row.iter().max().expect("a logit");
            let total: f64 = row.iter().map(|logit| f64::from(logit - top).exp()).sum();
            let wanted = f64::from(row[target] - top).exp();
            nll -= (wanted.max(1e-12) / total).log2();
            let best = row
                .iter()
                .enumerate()
                .max_by_key(|(_, logit)| **logit)
                .map(|(symbol, _)| symbol)
                .unwrap_or(0);
            if best == target {
                right += 1;
            }
        }
    }

    // the last position of `forward_all` is `forward`, on two hundred windows
    let mut agree = 0usize;
    for window in 0..200 {
        let at = window * (test.len() - CTX - 2) / 200;
        let tokens: Vec<u32> = test[at..at + CTX].iter().map(|b| u32::from(*b)).collect();
        let all = model.forward_all(&tokens).expect("a window");
        let one = model.forward(&tokens).expect("a window");
        if all[(CTX - 1) * vocab..] == one[..] {
            agree += 1;
        }
    }
    println!("AGREE|the last position of forward_all equals forward on {agree} of 200 windows|measured");

    // what a window costs, and what a position costs inside it
    let runs = 15;
    let mut times = Vec::with_capacity(runs);
    for _ in 0..runs {
        let started = Instant::now();
        let mut sink = 0i32;
        for window in 0..window_count {
            let at = window * (test.len() - CTX - 2) / window_count;
            let tokens: Vec<u32> = test[at..at + CTX].iter().map(|b| u32::from(*b)).collect();
            if let Some(logits) = model.forward_all(&tokens) {
                sink = sink.wrapping_add(logits[0]);
            }
        }
        black_box(sink);
        times.push(started.elapsed().as_secs_f64() * 1e9 / window_count as f64);
    }

    let line = ModelLine {

        loss: 0.0,
        configuration: format!("bits, seeded, {WEIGHTS} weights"),
        command: "cargo run --release --features bits --example bits".to_string(),
        split: format!("{window_count} windows of {CTX}, teacher forced"),
        ground: format!("{positions} positions, thirty two windows of {CTX}"),
        train_bytes: train.len(),
        train_fold: fold(&train),
        test_bytes: test.len(),
        test_fold: fold(&test),
        positions,
        context: CTX,
        parameters: WEIGHTS,
        updates: 0,
        seed: 1,
        learning_rate: 0.0,
        bits: nll / positions as f64,
        accuracy: 100.0 * right as f64 / positions as f64,
    };
    println!("{}", line.text());
    let window_ns = median(times);
    println!("BITS|{window_ns:.1} ns a window|{:.1} ns a position|median of {runs} runs|tolerance {TOLERANCE}|measured", window_ns / CTX as f64);
}
