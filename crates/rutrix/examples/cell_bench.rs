//! The cell as a function: the polynomial through what it saw, averaged, on text and on numbers.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;

use rutrix::cell::LagrangeCell;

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

/// A number as a window of bytes, so the same model reads numbers and letters.
fn window_of(value: u32) -> Vec<u8> {
    value.to_be_bytes().to_vec()
}

fn main() {
    let width: usize = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(4);
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");

    // the arithmetic: add a fixed number, multiply by a fixed number, on inputs the model
    // has not seen
    let mut exact_add = 0usize;
    let mut exact_mul = 0usize;
    let mut asked = 0usize;
    for (label, factor, multiply) in [("add", 7u32, false), ("add", 123, false), ("mul", 3, true), ("mul", 11, true)] {
        let mut model = LagrangeCell::new(4, 16384);
        for a in 0..600u32 {
            let result = if multiply { a * factor } else { a + factor };
            model.learn(&window_of(a), (result & 0xff) as u8);
        }
        // the learning is done, so the cells sort into the plan the reads run on
        model.seal();
        let mut right = 0usize;
        for a in 600..900u32 {
            let result = if multiply { a * factor } else { a + factor };
            if model.read(&window_of(a)) == (result & 0xff) as u8 {
                right += 1;
            }
            asked += 1;
        }
        if multiply { exact_mul += right } else { exact_add += right }
        println!("{label} {factor}: {right}/300 exact on unseen inputs");
    }
    println!("arithmetic exact: add {exact_add}/600, mul {exact_mul}/600, of {asked}");

    // the text
    let stride: i64 = std::env::args().nth(2).and_then(|a| a.parse().ok()).unwrap_or(16384);
    let mut model = LagrangeCell::new(width, stride);
    let started = std::time::Instant::now();
    model.read_through(&train);
    let learned = started.elapsed().as_secs_f64();
    println!("text: width {width}, {} cells, learned {} bytes in {learned:.2}s = {:.2} MB/s", model.cells(), train.len(), train.len() as f64 / 1e6 / learned);

    let mut right = 0usize;
    let mut total = 0usize;
    let mut answers = [0usize; 256];
    for position in width..test.len() - 1 {
        let byte = model.read(&test[position - width..position]);
        if byte == test[position] {
            right += 1;
        }
        answers[usize::from(byte)] += 1;
        total += 1;
    }
    println!("accuracy {right}/{total} = {:.2}%, distinct answers {}", 100.0 * right as f64 / total as f64, answers.iter().filter(|c| **c > 0).count());

    let mut best = f64::INFINITY;
    for _ in 0..3 {
        let started = std::time::Instant::now();
        let mut sum = 0u64;
        for position in width..test.len() - 1 {
            sum += u64::from(model.read(&test[position - width..position]));
        }
        best = best.min(started.elapsed().as_secs_f64() * 2.7e9 / (test.len() - 1 - width) as f64);
        let _ = sum;
    }
    println!("{best:.0} cycles a byte");

    for (label, seed) in [
        ("modern", "أعلنت وزارة التربية والتعليم نتائج"),
        ("egyptian", "النهاردة الجو حر قوي وانا رايح"),
    ] {
        let mut window: Vec<u8> = seed.as_bytes()[seed.len().saturating_sub(width)..].to_vec();
        while window.len() < width {
            window.insert(0, b' ');
        }
        let mut out: Vec<u8> = Vec::new();
        for _ in 0..600 {
            let byte = model.read(&window);
            out.push(byte);
            model.learn(&window, byte);
            window.push(byte);
            window.remove(0);
        }
        let (period, at) = loop_of(&out);
        let same = out[200..400] == out[0..200];
        let overlap = out[0..200].iter().zip(out[200..400].iter()).filter(|(a, b)| a == b).count();
        println!("{label}: loop {period} at {at}, distinct {}/{}, repeated 2/3/4 {}/{}/{}, first-200 vs next-200 identical {same}, equal {overlap}/200", distinct(&out), out.len(), repeated(&out, 2), repeated(&out, 3), repeated(&out, 4));
        println!("  raw {}", String::from_utf8_lossy(&out[..LENGTH]));
        println!("  later {}", String::from_utf8_lossy(&out[400..600]));
    }
}
