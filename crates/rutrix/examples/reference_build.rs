//! What the reference ladder costs to build, and which level pays for it.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.
use std::hint::black_box;
use std::time::Instant;

use rutrix::letters::Alphabet;
use rutrix::reference::{ReferenceLadder, LEVELS};

fn median(mut values: Vec<f64>) -> f64 {
    values.sort_by(|a, b| a.partial_cmp(b).expect("a time"));
    values[values.len() / 2]
}

fn main() {
    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    println!("# {} letters in the alphabet, {} symbols trained on", alphabet.len(), train.len());
    let runs = 9;
    for (name, lengths) in [
        ("all [3, 2, 1]", &LEVELS[..]),
        ("level 3 only", &[3usize][..]),
        ("level 2 only", &[2usize][..]),
        ("level 1 only", &[1usize][..]),
        ("levels 3 and 2", &[3usize, 2][..]),
    ] {
        let mut times = Vec::with_capacity(runs);
        for _ in 0..runs {
            let started = Instant::now();
            let ladder = ReferenceLadder::build(&train, lengths);
            black_box(&ladder);
            times.push(started.elapsed().as_secs_f64() * 1e3);
        }
        let positions = train.len() - *lengths.first().expect("a length");
        let median = median(times);
        println!(
            "BUILD|{name}|{} positions|{:.2} ms|{:.1} ns a position|median of {runs} runs|measured",
            positions,
            median,
            1e6 * median / positions as f64
        );
    }
}
