//! The tables' ceiling on the model's ground: the same thirty two windows of sixty four that the
//! model is scored on, read by the counting ladder, built from the training text and nothing else.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.
use rutrix::letters::Alphabet;
use rutrix::reference::{unigram, ReferenceLadder};

const T: usize = 64;

fn main() {
    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    println!("# {} training symbols, {} held out, {} in the alphabet", train.len(), test.len(), alphabet.len());

    let ground: Vec<usize> = (0..32)
        .flat_map(|window| {
            let at = window * (test.len() - T - 2) / 32;
            (0..T).map(move |position| at + position)
        })
        .collect();

    let uni = unigram(&train, 256);
    for levels in [
        vec![1usize],
        vec![2, 1],
        vec![3, 2, 1],
        vec![4, 3, 2, 1],
        vec![5, 4, 3, 2, 1],
        vec![6, 5, 4, 3, 2, 1],
    ] {
        let ladder = ReferenceLadder::build(&train, &levels);
        let mut sum = 0f64;
        let mut hits = 0usize;
        let mut answered = 0usize;
        let mut unanswered = 0usize;
        for &position in &ground {
            match ladder.score(&test[..position], test[position], &uni) {
                Some(read) => {
                    sum += read.cost;
                    answered += 1;
                    if read.symbol == test[position] {
                        hits += 1;
                    }
                }
                None => unanswered += 1,
            }
        }
        println!(
            "TABLE|context {}|{:.4} bits|{:.2}% accuracy|{} of {} positions|{} unanswered|built from the training text|on the model's ground of {}|measured",
            levels[0],
            sum / answered.max(1) as f64,
            100.0 * hits as f64 / answered.max(1) as f64,
            answered,
            ground.len(),
            unanswered,
            ground.len()
        );
    }
}
