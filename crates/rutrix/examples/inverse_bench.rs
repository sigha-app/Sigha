//! The window put into every byte's set: how often one byte is left, and what the rest costs.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;

use rutrix::inverse::Inverse;
use rutrix::pattern::{Ladder, Pass};

const LENGTH: usize = 200;

fn loop_of(bytes: &[u8]) -> (usize, usize) {
    for period in 1..=64 {
        let mut start = bytes.len();
        while start > period && bytes[start - 1] == bytes[start - 1 - period] {
            start -= 1;
        }
        let tail = bytes.len() - start;
        if tail >= 24 && tail >= 3 * period {
            return (period, start);
        }
    }
    (0, bytes.len())
}

fn repeated(bytes: &[u8], n: usize) -> usize {
    let mut counts: HashMap<&[u8], usize> = HashMap::new();
    for window in bytes.windows(n) {
        *counts.entry(window).or_insert(0) += 1;
    }
    counts.values().filter(|c| **c > 1).count()
}

fn distinct(bytes: &[u8]) -> usize {
    let mut seen = [false; 256];
    for byte in bytes {
        seen[usize::from(*byte)] = true;
    }
    seen.iter().filter(|s| **s).count()
}

fn generate(model: &Inverse, seed: &[u8]) -> Vec<u8> {
    let start = seed.len().saturating_sub(model.width());
    let mut window: Vec<u8> = seed[start..].to_vec();
    while window.len() < model.width() {
        window.insert(0, b' ');
    }
    let mut out = Vec::with_capacity(LENGTH);
    for _ in 0..LENGTH {
        let byte = model.write(&window);
        out.push(byte);
        window.push(byte);
        window.remove(0);
    }
    out
}

fn measure(label: &str, model: &Inverse, test: &[u8]) {
    let mut total = 0usize;
    let mut solved = 0usize;
    let mut solved_right = 0usize;
    let mut ambiguous = 0usize;
    let mut ambiguity = 0usize;
    let mut empty = 0usize;
    let mut holds = 0usize;
    let mut written_right = 0usize;
    
    for position in model.width()..test.len() - 1 {
        let window = &test[position - model.width()..position];
        let truth = test[position];
        let answer = model.read(window);
        total += 1;
        let left = answer.candidates.count();
        if left == 0 {
            empty += 1;
        } else if left == 1 {
            solved += 1;
            if answer.candidates.lowest() == Some(truth) {
                solved_right += 1;
            }
        } else {
            ambiguous += 1;
            ambiguity += left as usize;
        }
        if answer.candidates.holds(truth) {
            holds += 1;
        }
        if model.write(window) == truth {
            written_right += 1;
        }
    }
    println!("--- {label}");
    println!("positions {total}");
    println!("solved to one byte: {solved} ({:.2}%), of them right {solved_right} ({:.2}% of solved, {:.2}% of all)", 100.0 * solved as f64 / total as f64, 100.0 * solved_right as f64 / solved.max(1) as f64, 100.0 * solved_right as f64 / total as f64);
    println!("ambiguous: {ambiguous} ({:.2}%), mean {:.2} bytes", 100.0 * ambiguous as f64 / total as f64, ambiguity as f64 / ambiguous.max(1) as f64);
    println!("empty intersection: {empty} ({:.2}%)", 100.0 * empty as f64 / total as f64);
    println!("the truth survives: {holds} ({:.2}%)", 100.0 * holds as f64 / total as f64);
    println!("written by the rule: {written_right} ({:.2}%)", 100.0 * written_right as f64 / total as f64);
}

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");

    // the ladder, read in the same process on the same positions, so the comparison is one run
    let ladder = Ladder::build(&train, Pass::binary(3), &[32, 16, 8, 4]).with_ratio(0.0).with_min_top(1);
    let mut right = 0usize;
    let mut levels = [0usize; 5];
    let mut total = 0usize;
    for position in 32..test.len() - 1 {
        let window: Vec<u32> = test[position - 32..position].iter().map(|b| u32::from(*b)).collect();
        let (byte, level) = ladder.read(&window);
        if byte == test[position] {
            right += 1;
        }
        let slot = match level.length {
            0 => 4,
            32 => 0,
            16 => 1,
            8 => 2,
            _ => 3,
        };
        levels[slot] += 1;
        total += 1;
    }
    println!("=== the ladder, same run: {right}/{total} = {:.2}%, levels 32/16/8/4/majority {levels:?}", 100.0 * right as f64 / total as f64);

    for width in [16usize, 32, 64] {
        let views: Vec<(usize, usize)> = vec![(0, width), (width / 2, width), (3 * width / 4, width), (width - 4, width), (width - 2, width)];
        let model = Inverse::build(&train, width, &views);
        let label = format!("nested, width {width}");
        println!("=== {label}: views {views:?}, {} cells", model.parameters() / 32);
        measure(&label, &model, &test);
        let mut best = f64::INFINITY;
        let mut checksum = 0u64;
        for _ in 0..3 {
            let started = std::time::Instant::now();
            let mut sum = 0u64;
            for position in model.width()..test.len() - 1 {
                let window = &test[position - model.width()..position];
                sum += u64::from(model.read(window).candidates.count());
            }
            best = best.min(started.elapsed().as_secs_f64() * 2.7e9 / (test.len() - 1 - model.width()) as f64);
            checksum = sum;
        }
        println!("{best:.0} cycles a byte (checksum {checksum})");
        for (name, seed) in [
            ("modern", "أعلنت وزارة التربية والتعليم نتائج"),
            ("egyptian", "النهاردة الجو حر قوي وانا رايح"),
            ("corpus", "بسم الله الرحمن الرحيم"),
        ] {
            let out = generate(&model, seed.as_bytes());
            let (period, start) = loop_of(&out);
            println!("{name}: loop {period} at {start}, repeated 2/3/4 {}/{}/{}, distinct {}/{LENGTH}", repeated(&out, 2), repeated(&out, 3), repeated(&out, 4), distinct(&out));
            println!("  raw {}", String::from_utf8_lossy(&out));
        }
    }
}
