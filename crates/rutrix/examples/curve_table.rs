//! The learning curve of the cumulative table: the counts accumulate in order, and the cost of a
//! character is read at ten, twenty-five, fifty and a hundred percent of the corpus. The question
//! is whether the error falls like one over the root of the text seen, which is what says time is
//! the only currency, or whether it stops, which is what says coverage is the wall.
//!
//! Run: `cargo run --release --example curve_table`

use std::collections::HashMap;

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

fn main() {
    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> =
        String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> =
        String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let mut symbols: Vec<u32> = train_letters.clone();
    symbols.sort_unstable();
    symbols.dedup();
    let vocab = symbols.len();
    let encode = |letters: &[u32]| -> Vec<u8> {
        letters.iter().map(|c| symbols.binary_search(c).unwrap_or(0) as u8).collect()
    };
    let train = encode(&train_letters);
    let test = encode(&test_letters);
    let held: Vec<(u64, u8)> =
        (2..test.len()).step_by(4).map(|at| (fold(&test[at - 2..at]), test[at])).collect();

    let mut curve: Vec<(f64, f64, usize, usize)> = Vec::new();
    for fraction in [0.10f64, 0.25, 0.50, 1.00] {
        let take = ((train.len() as f64 * fraction) as usize).min(train.len());
        let mut rows: HashMap<u64, Vec<u32>> = HashMap::new();
        for position in 2..take {
            rows.entry(fold(&train[position - 2..position])).or_insert_with(|| vec![0; vocab])
                [usize::from(train[position])] += 1;
        }
        let mut counts = vec![0u32; vocab];
        for symbol in &train[..take] {
            counts[usize::from(*symbol)] += 1;
        }
        let total: f64 = take as f64;
        let unigram: Vec<f64> = counts.iter().map(|count| f64::from(*count) / total).collect();
        let mut nll = 0f64;
        // the split the whole question turns on: the context was in the text, or it was not
        let (mut seen_nll, mut seen_positions, mut new_nll, mut new_positions) = (0f64, 0usize, 0f64, 0usize);
        let mut seen_unique: std::collections::HashSet<u64> = std::collections::HashSet::new();
        let mut new_unique: std::collections::HashSet<u64> = std::collections::HashSet::new();
        let mut seen_once = 0usize;
        let mut seen_five = 0usize;
        for (key, target) in &held {
            match rows.get(key) {
                None => {
                    seen_once += 1;
                    new_positions += 1;
                    new_unique.insert(*key);
                    let cost = unigram[usize::from(*target)].max(1e-12).log2();
                    nll -= cost;
                    new_nll -= cost;
                }
                Some(row) => {
                    let sum: u32 = row.iter().sum();
                    if sum <= 1 {
                        seen_once += 1;
                    }
                    if sum >= 5 {
                        seen_five += 1;
                    }
                    let cost = ((f64::from(row[usize::from(*target)]) + unigram[usize::from(*target)])
                        / (f64::from(sum) + 1.0))
                        .log2();
                    nll -= cost;
                    seen_nll -= cost;
                    seen_positions += 1;
                    seen_unique.insert(*key);
                }
            }
        }
        let bits = nll / held.len() as f64;
        let rows_seen = rows.len();
        println!(
            "CURVE|{:.0}% of the corpus|{take} characters|{bits:.4} bits a character|{rows_seen} contexts in the table|{seen_once} held out positions whose context was seen once or not at all|{seen_five} seen five times or more|measured",
            fraction * 100.0
        );
        println!(
            "SPLIT|{:.0}%|seen {:.4} bits on {seen_positions} positions, {} distinct contexts|new {:.4} bits on {new_positions} positions, {} distinct contexts|measured",
            fraction * 100.0,
            seen_nll / seen_positions.max(1) as f64,
            seen_unique.len(),
            new_nll / new_positions.max(1) as f64,
            new_unique.len()
        );
        curve.push((take as f64, bits, seen_once, seen_five));
    }
    // the slope against one over the root of the text
    for pair in curve.windows(2) {
        let (left_n, left_bits, _, _) = pair[0];
        let (right_n, right_bits, _, _) = pair[1];
        let slope = (right_bits - left_bits) / (left_n.ln() - right_n.ln());
        println!(
            "SLOPE|{left_n:.0} to {right_n:.0} characters|exponent {slope:.4}|a root fall is 0.5 for the error and 0.5 for the bits|measured"
        );
    }
    let (first_n, first_bits, _, _) = curve[0];
    let (last_n, last_bits, _, _) = curve[curve.len() - 1];
    let exponent = (last_bits - first_bits) / (first_n.ln() - last_n.ln());
    println!(
        "FIT|{first_n:.0} to {last_n:.0}|bits {first_bits:.4} to {last_bits:.4}|exponent {exponent:.4}|ten times the text would take the bits to {:.4} at that exponent|measured",
        first_bits * (first_n / last_n).powf(exponent)
    );
}
