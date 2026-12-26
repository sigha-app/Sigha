//! The reference ladder's number, with the line that says what it measured, and what predicting
//! costs against what scoring costs.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.
use std::time::Instant;

use rutrix::letters::Alphabet;
use rutrix::reference::{measure, unigram, ReferenceLadder, LEVELS, START};

/// The median of a list, in nanoseconds a position.
fn median(mut times: Vec<f64>) -> f64 {
    times.sort_by(|a, b| a.partial_cmp(b).expect("a time"));
    times[times.len() / 2]
}

fn main() {
    let train_path = std::env::var("TRAIN").unwrap_or_else(|_| "/downloads/arabic_train.txt".to_string());
    let test_path = std::env::var("TEST").unwrap_or_else(|_| "/downloads/arabic_test.txt".to_string());
    let train_raw = std::fs::read(&train_path).expect("train");
    let test_raw = std::fs::read(&test_path).expect("test");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    println!("# {} letters in the alphabet, {} trained on, {} held out", alphabet.len(), train.len(), test.len());
    for (name, stride) in [("every fourth letter", 4usize), ("whole test file", 1)] {
        println!("{}", measure(&train, &test, &LEVELS, START, stride, name).text());
    }

    // what the two entry points cost, on the split every number is quoted on
    let ladder = ReferenceLadder::build(&train, &LEVELS);
    let unigram = unigram(&train, 256);
    let positions: Vec<usize> = (START..test.len()).step_by(4).collect();
    let runs = 15;
    let mut score_times = Vec::with_capacity(runs);
    let mut predict_times = Vec::with_capacity(runs);
    let mut agree = 0usize;
    let mut score_hits = 0usize;
    let mut predict_hits = 0usize;
    let mut cost_sum = 0f64;
    for _ in 0..runs {
        let started = Instant::now();
        let mut cost = 0f64;
        for position in &positions {
            if let Some(read) = ladder.score(&test[..*position], test[*position], &unigram) {
                cost += read.cost;
            }
        }
        std::hint::black_box(cost);
        score_times.push(started.elapsed().as_secs_f64() * 1e9 / positions.len() as f64);

        let started = Instant::now();
        let mut seen = 0u32;
        for position in &positions {
            if let Some(prediction) = ladder.predict(&test[..*position]) {
                seen = seen.wrapping_add(u32::from(prediction.symbol));
            }
        }
        std::hint::black_box(seen);
        predict_times.push(started.elapsed().as_secs_f64() * 1e9 / positions.len() as f64);
    }
    for position in &positions {
        let window = &test[..*position];
        let target = test[*position];
        let scored = ladder.score(window, target, &unigram).expect("a row");
        let predicted = ladder.predict(window).expect("a row");
        cost_sum += scored.cost;
        if scored.symbol == predicted.symbol && scored.level == predicted.level {
            agree += 1;
        }
        if scored.symbol == target {
            score_hits += 1;
        }
        if predicted.symbol == target {
            predict_hits += 1;
        }
    }
    // the strict check: the sum of every position's cost, to the last bit it prints
    println!("COSTS|{} positions|sum {:.17e}|strict: the same integers, added in one pass or two", positions.len(), cost_sum);
    let score = median(score_times);
    let predict = median(predict_times);
    println!(
        "PREDICT|{} positions|score {:.1} ns a position|predict {:.1} ns a position|saving {:.1}%|symbols agree {}/{}|hits score {} predict {}|median of {} runs|measured",
        positions.len(),
        score,
        predict,
        100.0 * (score - predict) / score,
        agree,
        positions.len(),
        score_hits,
        predict_hits,
        runs
    );
}
