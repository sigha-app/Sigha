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
    let positions: Vec<usize> = (CTX..test.len()).step_by(4).collect();
    println!("# {} letters in the alphabet, {} trained on, {} held out, {} positions", vocab, train.len(), test.len(), positions.len());

    // what a character costs and what the model gets right
    let mut nll = 0f64;
    let mut right = 0usize;
    for position in &positions {
        let window: Vec<u32> = test[position - CTX..*position].iter().map(|b| u32::from(*b)).collect();
        let logits = model.forward(&window).expect("a window");
        let target = usize::from(test[*position]);
        let top = *logits.iter().max().expect("a logit");
        let total: f64 = logits.iter().map(|logit| f64::from(logit - top).exp()).sum();
        let wanted = f64::from(logits[target] - top).exp();
        nll -= (wanted.max(1e-12) / total).log2();
        let best = logits.iter().enumerate().max_by_key(|(_, logit)| **logit).map(|(symbol, _)| symbol).unwrap_or(0);
        if best == target {
            right += 1;
        }
    }

    // what a forward costs
    let runs = 15;
    let mut times = Vec::with_capacity(runs);
    for _ in 0..runs {
        let started = Instant::now();
        let mut sink = 0i32;
        for position in &positions {
            let window: Vec<u32> = test[position - CTX..*position].iter().map(|b| u32::from(*b)).collect();
            if let Some(logits) = model.forward(&window) {
                sink = sink.wrapping_add(logits[0]);
            }
        }
        black_box(sink);
        times.push(started.elapsed().as_secs_f64() * 1e9 / positions.len() as f64);
    }

    let line = ModelLine {
        configuration: format!("bits, seeded, {WEIGHTS} weights"),
        command: "cargo run --release --features bits --example bits".to_string(),
        split: format!("every fourth position from {CTX}"),
        ground: format!("single positions from {CTX} step 4, one forward a position"),
        train_bytes: train.len(),
        train_fold: fold(&train),
        test_bytes: test.len(),
        test_fold: fold(&test),
        positions: positions.len(),
        context: CTX,
        parameters: WEIGHTS,
        updates: 0,
        seed: 1,
        learning_rate: 0.0,
        bits: nll / positions.len() as f64,
        accuracy: 100.0 * right as f64 / positions.len() as f64,
    };
    println!("{}", line.text());
    println!("BITS|{:.1} ns a forward|median of {runs} runs|tolerance {TOLERANCE}|measured", median(times));
}
