//! The NNUE shape on this data: a sparse binary input, an accumulator that is the sum of the
//! weight vectors of the active features, and a small second layer of integer weights on top.
//! The features are engineered from the text rather than being raw context bits.
//!
//! Run: `cargo run --release --example nnue_shape -- <steps>`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::letters::Alphabet;

const WIDTH: usize = 8;

fn features(sequence: &[u8], at: usize, space_code: u8) -> Vec<usize> {
    let mut out = Vec::with_capacity(6);
    let symbol = usize::from(sequence[at]);
    // where the symbol sits in its word, four buckets
    let mut back = 0usize;
    while back < at && sequence[at - 1 - back] != space_code && back < 3 {
        back += 1;
    }
    out.push(symbol * 4 + back);
    // the last two symbols as one entity
    let previous = if at >= 1 { usize::from(sequence[at - 1]) } else { 0 };
    let before = if at >= 2 { usize::from(sequence[at - 2]) } else { 0 };
    out.push(153 * 4 + previous * 153 + before);
    // the length of the word so far, capped
    let mut length = 0usize;
    while length < at && sequence[at - 1 - length] != space_code && length < WIDTH {
        length += 1;
    }
    out.push(153 * 4 + 153 * 153 + length);
    // the class of the previous symbol against this one
    let class = |value: u8| -> usize {
        let letter = char::from(value);
        if letter.is_alphabetic() {
            0
        } else if letter.is_numeric() {
            1
        } else if letter.is_whitespace() {
            2
        } else {
            3
        }
    };
    out.push(153 * 4 + 153 * 153 + WIDTH + class(sequence[at - 1]) * 4 + class(sequence[at]));
    // the symbol right after a space, which is where words begin
    let after_space = if at >= 1 && sequence[at - 1] == space_code { 1 } else { 0 };
    out.push(153 * 4 + 153 * 153 + WIDTH + 16 + after_space * 153 + symbol);
    // the class of the symbol itself
    out.push(153 * 4 + 153 * 153 + WIDTH + 16 + 306 + class(sequence[at]));
    out
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let steps: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(12000);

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
    let space = b' ';

    let space_code = alphabet.encode(&[u32::from(space)])[0];

    let feature_count = 153 * 4 + 153 * 153 + WIDTH + 16 + 306 + 4 + 8;
    println!("FEATURES|{feature_count} feature slots|six features a position|measured");

    let mut weights = vec![0i16; vocab * feature_count];
    let mut counts = vec![0u32; vocab];
    for symbol in &train {
        counts[usize::from(*symbol)] += 1;
    }
    let unigram: Vec<f64> = counts.iter().map(|c| f64::from(*c) / train.len() as f64).collect();

    let mut state = 0x243f_6a88_85a3_08d3u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut active_total = 0usize;
    let started = std::time::Instant::now();
    for _ in 0..steps {
        let at = 3 + (next() as usize) % (train.len() - 4);
        let active = features(&train, at - 1, space_code);
        active_total += active.len();
        let target = usize::from(train[at]);
        let mut scores = vec![0i32; vocab];
        for (symbol, score) in scores.iter_mut().enumerate() {
            let mut sum = 0i32;
            for feature in &active {
                sum += i32::from(weights[symbol * feature_count + feature]);
            }
            *score = sum;
        }
        let mut best = 0usize;
        for (symbol, score) in scores.iter().enumerate() {
            if *score > scores[best] {
                best = symbol;
            }
        }
        if best != target {
            for feature in &active {
                let up = target * feature_count + feature;
                weights[up] = (weights[up] + 1).clamp(-128, 127);
                let down = best * feature_count + feature;
                weights[down] = (weights[down] - 1).clamp(-128, 127);
            }
        }
    }
    let trained = started.elapsed().as_secs_f64();
    println!(
        "TRAINING|{steps} updates|{:.1} active features a position|{:.1}s = {:.1} us an update|measured",
        active_total as f64 / steps as f64,
        trained,
        trained * 1e6 / steps as f64
    );

    // the verdict, on every fourth position
    let mut right = 0usize;
    let mut nll = 0f64;
    let mut plain = 0f64;
    let mut scored = 0usize;
    let started = std::time::Instant::now();
    for at in (3..test.len()).step_by(4) {
        let active = features(&test, at - 1, space_code);
        let mut scores = vec![0i32; vocab];
        for (symbol, score) in scores.iter_mut().enumerate() {
            let mut sum = 0i32;
            for feature in &active {
                sum += i32::from(weights[symbol * feature_count + feature]);
            }
            *score = sum;
        }
        let mut best = 0usize;
        for (symbol, score) in scores.iter().enumerate() {
            if *score > scores[best] {
                best = symbol;
            }
        }
        let target = test[at];
        if best as u8 == target {
            right += 1;
        }
        if scored < 5 {
            println!("PAIR|predicted {best} target {target}");
        }
        let top = scores.iter().copied().max().unwrap_or(0);
        let mut total = 0f64;
        let mut wanted = 0f64;
        for (symbol, score) in scores.iter().enumerate() {
            let gap = (top - score).clamp(0, 60);
            let weight = 2f64.powi(-(gap / 4));
            total += weight;
            if symbol == usize::from(target) {
                wanted = weight;
            }
        }
        nll -= (wanted.max(1e-12) / total).log2();
        plain -= unigram[usize::from(target)].max(1e-12).log2();
        scored += 1;
    }
    let inference = started.elapsed().as_secs_f64() * 1e9 / scored as f64;
    let zeros = (3..test.len()).step_by(4).filter(|at| test[*at] == 0).count();
    println!(
        "CHECK|{zeros} of {scored} scored positions are symbol zero|vocab {vocab}|space code {space_code}|measured"
    );
    println!(
        "RESULT|accuracy {:.2}%|bits a character {:.4}|unigram {:.4}|ladder 3.2386|{scored} positions|{inference:.0} ns a position|measured",
        100.0 * right as f64 / scored as f64,
        nll / scored as f64,
        plain / scored as f64
    );

    // the incremental update: one feature out, one in, against recomputing the accumulator
    let mut accumulator = vec![0i32; vocab];
    let at = 100usize;
    let active = features(&train, at - 1, space_code);
    for feature in &active {
        for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
            accumulator[symbol] += i32::from(weights[symbol * feature_count + feature]);
        }
    }
    let started = std::time::Instant::now();
    for _ in 0..10000 {
        let leaving = active[0];
        for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
            accumulator[symbol] -= i32::from(weights[symbol * feature_count + leaving]);
        }
        let entering = active[1];
        for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
            accumulator[symbol] += i32::from(weights[symbol * feature_count + entering]);
        }
    }
    let incremental = started.elapsed().as_secs_f64() * 1e9 / 10000.0;
    let started = std::time::Instant::now();
    for _ in 0..10000 {
        for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
            let mut sum = 0i32;
            for feature in &active {
                sum += i32::from(weights[symbol * feature_count + feature]);
            }
            accumulator[symbol] = sum;
        }
    }
    let rebuilt = started.elapsed().as_secs_f64() * 1e9 / 10000.0;
    println!(
        "UPDATE|one feature out and one in {incremental:.0} ns a step|rebuilding the whole accumulator {rebuilt:.0} ns|{:.1} times|sink {}|measured",
        rebuilt / incremental,
        accumulator[0] % 7
    );
}
