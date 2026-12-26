//! A counter over bits, with no weights and no gradient.
//!
//! The input is eight bits a byte, so the alphabet is two and there are no letters, no buckets and
//! no frequency order. The state is a table of counts keyed by the bits that came before - the
//! context, which is the content and not a position - and the output is a probability for every
//! byte, computed as a fraction of those counts, so a byte the table has never seen still gets a
//! number and nothing is ever zero.
//!
//! Backoff: a key whose total is under `THRESHOLD` is too thin to answer, so the prediction walks
//! down to the next shorter key and answers there. The chain ends at the bit position and the bits
//! of the current byte already known, which is never thin.
//!
//! `ORDER` sets the size: how many bytes of context the key carries. The small arm and the large
//! arm differ in that one number and nothing else.
//!
//! The comparison the number is judged against is computed here too, on the same text and the same
//! positions: a character trigram with add-one smoothing. A number from another run on another
//! corpus is not a comparison.

use std::collections::HashMap;
use std::env;

/// The prior on each of the two bits. A half is the Krichevsky-Trofimov figure: the estimator that
/// minimises the worst-case regret, and the one that keeps a fresh key from claiming certainty.
const ALPHA: f64 = 0.5;

/// A key with fewer than this many observations is too thin to answer with, so the walk backs off.
const THRESHOLD: u32 = 4;

/// The key of one bit: the context bytes, the bit position in the byte, and the bits of this byte
/// already known. Content only - nothing about where in the text the byte sits.
fn key(context: u128, at: usize, partial: u32) -> u128 {
    (context << 11) | ((at as u128) << 8) | u128::from(partial)
}

fn main() {
    let train_path = env::var("TRAIN")
        .unwrap_or_else(|_| "/downloads/arabic_train-98ded7d1.txt".to_string());
    let test_path =
        env::var("TEST").unwrap_or_else(|_| "/downloads/arabic_test-7c1e1cf0.txt".to_string());
    let positions: usize = env::var("EVAL_POS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(512);
    let order: usize = env::var("ORDER").ok().and_then(|value| value.parse().ok()).unwrap_or(2);
    let threshold: u32 = env::var("THRESHOLD")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(THRESHOLD);

    let train = std::fs::read(&train_path).expect("the training bytes");
    let test = std::fs::read(&test_path).expect("the test bytes");

    // the counts, one table an order, the longest first: the walk reads from the front
    let mut tables: Vec<HashMap<u128, [u32; 2]>> = (0..=order).map(|_| HashMap::new()).collect();
    // fifteen bytes of context is the ceiling of a hundred and twenty eight bit key with the bit
    // position and the partial byte in the low eleven bits
    let mask: u128 = if order == 0 { 0 } else { (1u128 << (8 * order.min(15))) - 1 };
    // how many low bits of a context byte the key throws away: zero keeps the exact byte
    let drop: u32 = 8u32.saturating_sub(
        env::var("CLASS").ok().and_then(|value| value.parse::<u32>().ok()).unwrap_or(8).min(8),
    );

    let mut context: u128 = 0;
    for byte in &train {
        let mut partial = 0u32;
        for at in 0..8 {
            let bit = (byte >> (7 - at)) & 1;
            for (level, table) in tables.iter_mut().enumerate() {
                let shorter = if level == 0 { 0 } else { context & ((1u128 << (8 * level)) - 1) };
                let entry = table.entry(key(shorter, at, partial)).or_insert([0u32; 2]);
                entry[usize::from(bit)] += 1;
            }
            partial = (partial << 1) | u32::from(bit);
        }
        context = ((context << 8) | u128::from(*byte)) & mask;
    }

    // the class: how many of a context byte's top bits the key keeps. Eight is the exact byte;
    // fewer is the byte's shape, so two contexts that differ only in their low bits share a key and
    // a table that has seen one answers for the other. The partial byte stays exact - it is the
    // thing being predicted, not context.
    let mix: f64 = env::var("MIX").ok().and_then(|value| value.parse().ok()).unwrap_or(1.0);
    let mode = env::var("MODE").unwrap_or_else(|_| "mix".to_string());
    // the walk: the longest key that carries enough counts answers, and the shorter ones are the
    // backoff. Returns the probability of a one, and how deep the walk had to go.
    let predict = |context: u128, at: usize, partial: u32| -> (f64, usize) {
        if mode == "mix" {
            // interpolation: every order contributes, weighted by how many observations it has. A
            // key seen once moves the answer a little instead of being thrown away for a shorter
            // one - which is the difference between a rare key being useless and being weak.
            let mut p = 0.5;
            let mut deepest = 0usize;
            for (level, table) in tables.iter().enumerate() {
                let shorter =
                    if level == 0 { 0 } else { context & ((1u128 << (8 * level)) - 1) };
                let (c0, c1) = match table.get(&key(shorter, at, partial)) {
                    Some(entry) => (f64::from(entry[0]), f64::from(entry[1])),
                    None => (0.0, 0.0),
                };
                if c0 + c1 > 0.0 {
                    deepest = level;
                }
                p = (c1 + mix * p) / (c0 + c1 + mix);
            }
            return (p, deepest);
        }
        for level in (0..=order).rev() {
            let shorter = if level == 0 { 0 } else { context & ((1u128 << (8 * level)) - 1) };
            if let Some(entry) = tables[level].get(&key(shorter, at, partial)) {
                let total = entry[0] + entry[1];
                if total >= threshold || level == 0 {
                    let one = (f64::from(entry[1]) + ALPHA) / (f64::from(total) + 2.0 * ALPHA);
                    return (one, level);
                }
            }
        }
        (0.5, 0)
    };

    // the evaluation: the first `positions` characters of the test text, and every byte of them.
    // A character is one lead byte plus its continuations, so the cost is per byte and the divisor
    // is characters - the same units the other arms report in.
    let mut cost = 0f64;
    let mut bytes = 0usize;
    let mut characters = 0usize;
    let mut deep = 0usize;
    let mut context: u128 = 0;
    let mut seen = 0usize;
    let start = order;
    // the context for the first evaluated byte comes from the test text before it
    for byte in &test[..start.min(test.len())] {
        context = ((context << 8) | u128::from(*byte & (0xFFu8 << drop))) & mask;
    }
    for byte in &test[start..] {
        if characters >= positions {
            break;
        }
        if byte & 0xC0 != 0x80 {
            characters += 1;
        }
        let mut partial = 0u32;
        for at in 0..8 {
            let bit = (byte >> (7 - at)) & 1;
            let (one, level) = predict(context, at, partial);
            deep += level;
            let p = if bit == 1 { one } else { 1.0 - one };
            cost -= p.max(1e-12).log2();
            partial = (partial << 1) | u32::from(bit);
            seen += 1;
        }
        bytes += 1;
        context = ((context << 8) | u128::from(*byte)) & mask;
    }
    let bits_a_byte = cost / bytes as f64;
    let bits_a_char = cost / characters as f64;
    let table: usize = tables.iter().map(HashMap::len).sum();
    // the memory the tables actually took, from the kernel and not from a sum of constants
    let peak = std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|status| {
            status
                .lines()
                .find(|line| line.starts_with("VmHWM:"))
                .and_then(|line| line.split_whitespace().nth(1).map(|kb| kb.to_string()))
        })
        .unwrap_or_else(|| "?".to_string());
    println!(
        "COUNT|order {order}|threshold {threshold}|{table} keys|{bits_a_byte:.4} bits a byte|{bits_a_char:.4} bits a character|{characters} characters|{bytes} bytes|mean backoff {:.2}|peak {peak} kB|measured",
        deep as f64 / seen as f64
    );

    // the comparison on the same text and the same positions: a character trigram, add one
    let train_chars: Vec<char> = String::from_utf8_lossy(&train).chars().collect();
    let test_chars: Vec<char> = String::from_utf8_lossy(&test).chars().collect();
    let mut counts: HashMap<(char, char), HashMap<char, u32>> = HashMap::new();
    for index in 1..train_chars.len() - 1 {
        let back = counts
            .entry((train_chars[index - 1], train_chars[index]))
            .or_default();
        *back.entry(train_chars[index + 1]).or_insert(0) += 1;
    }
    let alphabet: Vec<char> = {
        let mut set: Vec<char> = train_chars.clone();
        set.sort_unstable();
        set.dedup();
        set
    };
    // the same trigram, four ways, so the measure itself is settled and not just the model: add one,
    // add a tenth, add a hundredth, and the trigram interpolated with the unigram. A reference
    // number is only a reference if the arithmetic behind it is named.
    let mut unigram: HashMap<char, u32> = HashMap::new();
    for index in 1..train_chars.len() - 1 {
        *unigram.entry(train_chars[index + 1]).or_insert(0) += 1;
    }
    let unigram_total: u32 = unigram.values().sum();
    for (label, add) in [("add one", 1.0), ("add a tenth", 0.1), ("add a hundredth", 0.01)] {
        let mut cost = 0f64;
        let mut n = 0usize;
        for index in 1..test_chars.len() - 1 {
            if n >= positions {
                break;
            }
            let (a, b, c) = (test_chars[index - 1], test_chars[index], test_chars[index + 1]);
            let row = counts.get(&(a, b));
            let total: u32 = row.map(|r| r.values().sum()).unwrap_or(0);
            let seen_count = row.and_then(|r| r.get(&c)).copied().unwrap_or(0);
            let p = (f64::from(seen_count) + add) / (f64::from(total) + add * alphabet.len() as f64);
            cost -= p.max(1e-12).log2();
            n += 1;
        }
        println!(
            "TRIGRAM|{label}|{} letters|{:.4} bits a character|{n} characters|measured",
            alphabet.len(),
            cost / n as f64
        );
    }
    for weight in [0.5f64, 1.0, 2.0] {
        let mut cost = 0f64;
        let mut n = 0usize;
        for index in 1..test_chars.len() - 1 {
            if n >= positions {
                break;
            }
            let (a, b, c) = (test_chars[index - 1], test_chars[index], test_chars[index + 1]);
            let uni = (f64::from(unigram.get(&c).copied().unwrap_or(0)) + 1.0)
                / (f64::from(unigram_total) + alphabet.len() as f64);
            let row = counts.get(&(a, b));
            let total: u32 = row.map(|r| r.values().sum()).unwrap_or(0);
            let seen_count = row.and_then(|r| r.get(&c)).copied().unwrap_or(0);
            let p = (f64::from(seen_count) + weight * uni) / (f64::from(total) + weight);
            cost -= p.max(1e-12).log2();
            n += 1;
        }
        println!(
            "TRIGRAM|interpolated weight {weight}|{} letters|{:.4} bits a character|{n} characters|measured",
            alphabet.len(),
            cost / n as f64
        );
    }
    // and the same trigram scored on the training text itself: if a reference number sits near this
    // one it was an in-sample figure and never a held-out measurement
    let mut in_cost = 0f64;
    let mut in_n = 0usize;
    for index in 1..train_chars.len() - 1 {
        if in_n >= positions {
            break;
        }
        let (a, b, c) = (train_chars[index - 1], train_chars[index], train_chars[index + 1]);
        let row = counts.get(&(a, b));
        let total: u32 = row.map(|r| r.values().sum()).unwrap_or(0);
        let seen_count = row.and_then(|r| r.get(&c)).copied().unwrap_or(0);
        let p = (f64::from(seen_count) + 1.0) / (f64::from(total) + alphabet.len() as f64);
        in_cost -= p.max(1e-12).log2();
        in_n += 1;
    }
    println!(
        "TRIGRAM|add one on the training text|{} letters|{:.4} bits a character|{in_n} characters|measured",
        alphabet.len(),
        in_cost / in_n as f64
    );
}
