//! One pass, no gradient: the state read as it grows, and what it writes from a seed it never saw.

use std::collections::HashMap;

use rutrix::stream::Stream;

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

fn main() {
    let width: usize = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(4);
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");

    let mut model = Stream::new(width);
    let started = std::time::Instant::now();
    model.read_through(&train);
    let learned = started.elapsed().as_secs_f64();
    println!("width {width}, {} cells, learned {} bytes in {learned:.2}s = {:.2} MB/s", model.cells(), train.len(), train.len() as f64 / 1e6 / learned);

    let mut right = 0usize;
    let mut total = 0usize;
    let mut levels = [0usize; 256];
    for position in width..test.len() - 1 {
        let window = &test[position - width..position];
        let byte = model.read(window);
        if byte == test[position] {
            right += 1;
        }
        levels[usize::from(byte)] += 1;
        total += 1;
    }
    println!("accuracy {right}/{total} = {:.2}%", 100.0 * right as f64 / total as f64);
    println!("distinct answers {}/{total}", levels.iter().filter(|c| **c > 0).count());

    let mut best = f64::INFINITY;
    let mut checksum = 0u64;
    for _ in 0..3 {
        let started = std::time::Instant::now();
        let mut sum = 0u64;
        for position in width..test.len() - 1 {
            let window = &test[position - width..position];
            sum += u64::from(model.read(window));
        }
        best = best.min(started.elapsed().as_secs_f64() * 2.7e9 / (test.len() - 1 - width) as f64);
        checksum = sum;
    }
    println!("{best:.0} cycles a byte (checksum {checksum})");

    // generation: the state keeps growing as it writes
    for (label, seed) in [
        ("modern", "أعلنت وزارة التربية والتعليم نتائج"),
        ("egyptian", "النهاردة الجو حر قوي وانا رايح"),
        ("corpus", "بسم الله الرحمن الرحيم"),
    ] {
        let window: Vec<u8> = seed.as_bytes().to_vec();
        let start = window.len().saturating_sub(width);
        let mut window: Vec<u8> = window[start..].to_vec();
        while window.len() < width {
            window.insert(0, b' ');
        }
        let mut out: Vec<u8> = Vec::new();
        let mut early = 0usize;
        let mut marks = Vec::new();
        for step in 0..600 {
            let byte = model.read(&window);
            out.push(byte);
            model.learn(&window, byte);
            window.push(byte);
            window.remove(0);
            if step == 199 || step == 399 || step == 599 {
                let sum: i64 = model.scores(&window).iter().sum();
                marks.push(sum);
                if step == 199 {
                    early = out.len();
                }
            }
        }
        let (period, at) = loop_of(&out);
        let same = out[200..400] == out[0..200];
        let overlap = out[0..200].iter().zip(out[200..400].iter()).filter(|(a, b)| a == b).count();
        println!("{label}: loop {period} at {at}, distinct {}/{}, repeated 2/3/4 {}/{}/{}, first-200 vs next-200 identical {same}, bytes equal {overlap}/200", distinct(&out), out.len(), repeated(&out, 2), repeated(&out, 3), repeated(&out, 4));
        println!("  state sums at 200/400/600: {marks:?} (early {early})");
        println!("  raw {}", String::from_utf8_lossy(&out[..LENGTH.min(out.len())]));
        println!("  later {}", String::from_utf8_lossy(&out[400..600]));
    }
}
