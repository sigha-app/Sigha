//! Is the ladder's probability formula leaving mass on the table? The old formula is
//! `(count + unigram) / (total + 1)`, which is an interpolation between the row and the unigram
//! with a weight of one count. This measures how much it sums to, and prices two proper backoffs
//! over the same counts: Witten-Bell interpolation with the weight taken from the row's own types,
//! and absolute discounting with the discount taken from the count of singletons.
//!
//! Run: `cargo run --release --example backoff_normalized`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::letters::Alphabet;
use std::collections::HashMap;

const POLY: u64 = 257;

fn poly_key(bytes: &[u8]) -> u64 {
    let mut key = 0u64;
    for byte in bytes {
        key = key.wrapping_mul(POLY).wrapping_add(u64::from(*byte));
    }
    key
}

fn bump(row: &mut Vec<(u8, u32)>, symbol: u8) {
    match row.iter_mut().find(|(seen, _)| *seen == symbol) {
        Some((_, count)) => *count += 1,
        None => row.push((symbol, 1)),
    }
}

fn count_of(row: &[(u8, u32)], symbol: usize) -> u32 {
    row.iter()
        .find(|(seen, _)| usize::from(*seen) == symbol)
        .map(|(_, count)| *count)
        .unwrap_or(0)
}

fn total_of(row: &[(u8, u32)]) -> u32 {
    row.iter().map(|(_, count)| *count).sum()
}

fn main() {
    // one argument is a corpus split nine to one by line, two are a corpus and a test
    let args: Vec<String> = std::env::args().collect();
    let first = args.get(1).cloned().unwrap_or("/downloads/arabic_train.txt".to_string());
    let (train_raw, test_raw) = match args.get(2) {
        Some(second) => (
            std::fs::read_to_string(&first).expect("train"),
            std::fs::read_to_string(second).expect("test"),
        ),
        None => {
            let whole = std::fs::read_to_string(&first).expect("corpus");
            let lines: Vec<&str> = whole.lines().filter(|line| !line.trim().is_empty()).collect();
            let cut = lines.len() * 9 / 10;
            println!(
                "CORPUS|{first}|{} lines|{cut} for training|{} held out|measured",
                lines.len(),
                lines.len() - cut
            );
            (lines[..cut].join("\n"), lines[cut..].join("\n"))
        }
    };
    let train_letters: Vec<u32> = train_raw.chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = test_raw.chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let vocab = alphabet.len();

    let mut counts = vec![0u32; vocab];
    for symbol in &train {
        counts[usize::from(*symbol)] += 1;
    }
    let unigram: Vec<f64> = counts.iter().map(|c| f64::from(*c) / train.len() as f64).collect();
    let positions: Vec<usize> = (16..test.len()).step_by(4).collect();
    println!("SPLIT|arabic_test.txt, every fourth position, {} positions|train arabic_train.txt|vocab {vocab}|measured", positions.len());

    let lengths = [3usize, 2, 1];
    let mut tables: Vec<HashMap<u64, Vec<(u8, u32)>>> = Vec::new();
    for length in lengths {
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in length..train.len() {
            bump(table.entry(poly_key(&train[position - length..position])).or_default(), train[position]);
        }
        tables.push(table);
    }

    // one: what the old formula actually sums to over the whole vocabulary, on a thousand rows
    let mut sums: Vec<f64> = Vec::new();
    for (index, table) in tables.iter().enumerate() {
        for (taken, (key, row)) in table.iter().enumerate() {
            if taken >= 334 {
                break;
            }
            let total = total_of(row);
            let mut sum = 0f64;
            for (symbol, prior) in unigram.iter().enumerate().take(vocab) {
                let count = count_of(row, symbol);
                sum += (f64::from(count) + *prior) / (f64::from(total) + 1.0);
            }
            let _ = key;
            sums.push(sum);
        }
        let _ = index;
    }
    sums.sort_by(|left, right| left.partial_cmp(right).unwrap_or(std::cmp::Ordering::Equal));
    println!(
        "DEFICIT|{} rows|smallest {:.9}|median {:.9}|largest {:.9}|measured",
        sums.len(),
        sums[0],
        sums[sums.len() / 2],
        sums[sums.len() - 1]
    );

    // the discounts, taken from the counts rather than chosen
    let mut discount = [0f64; 3];
    for (index, table) in tables.iter().enumerate() {
        let mut one = 0u64;
        let mut two = 0u64;
        for row in table.values() {
            for (_, count) in row {
                match *count {
                    1 => one += 1,
                    2 => two += 1,
                    _ => {}
                }
            }
        }
        discount[index] = if one + 2 * two == 0 {
            0.5
        } else {
            one as f64 / (one as f64 + 2.0 * two as f64)
        };
    }
    println!(
        "DISCOUNT|three {:.4}|two {:.4}|one {:.4}|measured",
        discount[0], discount[1], discount[2]
    );

    // the three readouts on the same positions
    let mut old_nll = 0f64;
    let mut old_hits = 0usize;
    let mut wb_nll = 0f64;
    let mut wb_hits = 0usize;
    let mut ad_nll = 0f64;
    let mut ad_hits = 0usize;
    let mut chain_nll = 0f64;
    let mut chain_hits = 0usize;
    let mut norm_nll = 0f64;
    let mut norm_hits = 0usize;
    let mut scored = 0usize;
    let mut lambdas = [0f64; 3];
    let mut lambda_count = 0usize;
    for position in &positions {
        let target = usize::from(test[*position]);
        // the rows that exist at this position, deepest first
        let mut rows: Vec<(usize, &Vec<(u8, u32)>)> = Vec::new();
        for (index, length) in lengths.iter().enumerate() {
            if let Some(row) = tables[index].get(&poly_key(&test[position - length..*position])) {
                rows.push((index, row));
            }
        }
        if rows.is_empty() {
            continue;
        }
        // the old formula reads only the deepest row
        let (_, deepest) = rows[0];
        let total = total_of(deepest);
        let count = count_of(deepest, target);
        old_nll -= ((f64::from(count) + unigram[target]) / (f64::from(total) + 1.0))
            .max(1e-12)
            .log2();
        let mut best = 0f64;
        let mut pick = 0usize;
        for (symbol, prior) in unigram.iter().enumerate().take(vocab) {
            let value = (f64::from(count_of(deepest, symbol)) + *prior)
                / (f64::from(total) + 1.0);
            if value > best {
                best = value;
                pick = symbol;
            }
        }
        if pick == target {
            old_hits += 1;
        }

        // a normalised mixture over the three levels and the unigram, weights taken from the counts
        // so they sum to one: p = (unigram + sum of the rows' counts) / (1 + sum of their totals)
        let mut norm = unigram.clone();
        let mut denominator = 1f64;
        for (_, row) in rows.iter() {
            denominator += f64::from(total_of(row));
            for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                norm[symbol] += f64::from(count_of(row, symbol));
            }
        }
        for value in norm.iter_mut() {
            *value /= denominator;
        }
        norm_nll -= norm[target].max(1e-12).log2();
        let mut best = 0f64;
        let mut pick = 0usize;
        for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
            if norm[symbol] > best {
                best = norm[symbol];
                pick = symbol;
            }
        }
        if pick == target {
            norm_hits += 1;
        }

        // the old formula carried up the chain: the same one count of weight, but the lower order
        // is the shorter context's distribution rather than the flat unigram
        let mut chain = unigram.clone();
        for (_, row) in rows.iter().rev() {
            let total = total_of(row);
            for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                let count = f64::from(count_of(row, symbol));
                chain[symbol] = (count + chain[symbol]) / (f64::from(total) + 1.0);
            }
        }
        chain_nll -= chain[target].max(1e-12).log2();
        let mut best = 0f64;
        let mut pick = 0usize;
        for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
            if chain[symbol] > best {
                best = chain[symbol];
                pick = symbol;
            }
        }
        if pick == target {
            chain_hits += 1;
        }

        // Witten-Bell: the weight is the row's own number of types
        let mut wb = unigram.clone();
        for (_, row) in rows.iter().rev() {
            let total = total_of(row);
            let types = row.len() as f64;
            for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                let count = f64::from(count_of(row, symbol));
                wb[symbol] = (count + types * wb[symbol]) / (f64::from(total) + types);
            }
        }
        wb_nll -= wb[target].max(1e-12).log2();
        let mut best = 0f64;
        let mut pick = 0usize;
        for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
            if wb[symbol] > best {
                best = wb[symbol];
                pick = symbol;
            }
        }
        if pick == target {
            wb_hits += 1;
        }
        // the effective weight on the lower order at the deepest row
        let (index, row) = rows[0];
        let total = total_of(row);
        lambdas[index] += row.len() as f64 / (f64::from(total) + row.len() as f64);
        lambda_count += 1;

        // absolute discounting: the discount comes from the singletons, and what it frees is shared
        // out by the lower order
        let mut ad = unigram.clone();
        for (index, row) in rows.iter().rev() {
            let total = total_of(row);
            let types = row.len() as f64;
            let discount = discount[*index];
            let freed = discount * types;
            for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                let count = f64::from(count_of(row, symbol));
                let kept = (count - discount).max(0.0) / f64::from(total);
                ad[symbol] = kept + (freed / f64::from(total)) * ad[symbol];
            }
        }
        ad_nll -= ad[target].max(1e-12).log2();
        let mut best = 0f64;
        let mut pick = 0usize;
        for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
            if ad[symbol] > best {
                best = ad[symbol];
                pick = symbol;
            }
        }
        if pick == target {
            ad_hits += 1;
        }
        scored += 1;
    }
    println!(
        "OLD|{:.4} bits a character|{:.2}% accuracy|{scored} positions|measured",
        old_nll / scored as f64,
        100.0 * old_hits as f64 / scored as f64
    );
    println!(
        "NORMMIX|{:.4} bits a character|{:.2}% accuracy|measured",
        norm_nll / scored as f64,
        100.0 * norm_hits as f64 / scored as f64
    );
    println!(
        "OLDCHAIN|{:.4} bits a character|{:.2}% accuracy|measured",
        chain_nll / scored as f64,
        100.0 * chain_hits as f64 / scored as f64
    );
    println!(
        "WITTENBELL|{:.4} bits a character|{:.2}% accuracy|mean weight on the lower order {:.4}|measured",
        wb_nll / scored as f64,
        100.0 * wb_hits as f64 / scored as f64,
        lambdas[0] / lambda_count as f64
    );
    println!(
        "ABSOLUTE|{:.4} bits a character|{:.2}% accuracy|measured",
        ad_nll / scored as f64,
        100.0 * ad_hits as f64 / scored as f64
    );
}
