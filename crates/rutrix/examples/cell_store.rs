//! The cells as the memory itself: how big a cell is, how many cells a kilobyte of text needs, how
//! much of the reading a small hot set covers, and what a cell costs in each format. The bits and
//! the accuracy are read on the same positions, because this is a storage design and must not move
//! the model.
//!
//! Run: `cargo run --release --example cell_store -- <chars|words>`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `hadith_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;

const POLY: u64 = 257;

fn pack(symbols: &[u32]) -> u64 {
    let mut key = 0u64;
    for symbol in symbols {
        key = key.wrapping_mul(POLY).wrapping_add(u64::from(*symbol));
    }
    key
}

fn bump(row: &mut Vec<(u32, u32)>, symbol: u32) {
    match row.iter_mut().find(|(seen, _)| *seen == symbol) {
        Some((_, count)) => *count += 1,
        None => row.push((symbol, 1)),
    }
}

fn percentile(sorted: &[f64], share: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    let at = ((sorted.len() - 1) as f64 * share).round() as usize;
    sorted[at]
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let which = args.get(1).cloned().unwrap_or("chars".to_string());
    let is_letter = |c: char| matches!(c, '\u{0621}'..='\u{064A}' | '\u{0671}'..='\u{06D3}');
    let (name, train, test, unigram, vocab) = if which == "words" {
        let whole = std::fs::read_to_string(std::env::var("RUTRIX_CORPUS").unwrap_or_else(|_| "/downloads/hadith_train.txt".to_string())).expect("corpus");
        let lines: Vec<&str> = whole.lines().filter(|line| !line.trim().is_empty()).collect();
        let cut = lines.len() * 9 / 10;
        let words = |text: &str| -> Vec<String> {
            let mut out = Vec::new();
            let mut current = String::new();
            for c in text.chars() {
                if is_letter(c) {
                    current.push(c);
                } else if !current.is_empty() {
                    out.push(std::mem::take(&mut current));
                }
            }
            if !current.is_empty() {
                out.push(current);
            }
            out
        };
        let train_words = words(&lines[..cut].join("\n"));
        let test_words = words(&lines[cut..].join("\n"));
        let mut index: HashMap<&str, u32> = HashMap::new();
        for word in &train_words {
            let next = index.len() as u32;
            index.entry(word.as_str()).or_insert(next);
        }
        let train: Vec<u32> = train_words.iter().map(|w| *index.get(w.as_str()).unwrap()).collect();
        let test: Vec<u32> = test_words.iter().filter_map(|w| index.get(w.as_str()).copied()).collect();
        let mut counts = vec![0u64; index.len()];
        for symbol in &train {
            counts[*symbol as usize] += 1;
        }
        let unigram: Vec<f64> = counts.iter().map(|c| *c as f64 / train.len() as f64).collect();
        (format!("hadith words, {} types", index.len()), train, test, unigram, index.len())
    } else {
        let train_raw = std::fs::read_to_string("/downloads/arabic_train.txt").expect("train");
        let test_raw = std::fs::read_to_string("/downloads/arabic_test.txt").expect("test");
        let letters = |text: &str| -> Vec<u32> { text.chars().map(|c| c as u32).collect() };
        let alphabet = rutrix::letters::Alphabet::from(&letters(&train_raw));
        let train: Vec<u32> =
            alphabet.encode(&letters(&train_raw)).iter().map(|s| u32::from(*s)).collect();
        let test: Vec<u32> =
            alphabet.encode(&letters(&test_raw)).iter().map(|s| u32::from(*s)).collect();
        let mut counts = vec![0u64; alphabet.len()];
        for symbol in &train {
            counts[*symbol as usize] += 1;
        }
        let unigram: Vec<f64> = counts.iter().map(|c| *c as f64 / train.len() as f64).collect();
        ("arabic characters".to_string(), train, test, unigram, alphabet.len())
    };

    let lengths = [3usize, 2, 1];
    let mut tables: Vec<HashMap<u64, Vec<(u32, u32)>>> = Vec::new();
    for length in lengths {
        let mut table: HashMap<u64, Vec<(u32, u32)>> = HashMap::new();
        for position in length..train.len() {
            bump(table.entry(pack(&train[position - length..position])).or_default(), train[position]);
        }
        tables.push(table);
    }
    let cells: usize = tables.iter().map(|table| table.len()).sum();
    let pairs: usize = tables
        .iter()
        .map(|table| table.values().map(|row| row.len()).sum::<usize>())
        .sum();
    println!(
        "CORPUS|{name}|{} training symbols|{} test symbols|vocab {vocab}|measured",
        train.len(),
        test.len()
    );
    println!(
        "CELLS|{cells} cells|{pairs} pairs|{} cells a kilobyte of text|{:.1} bytes a cell before the format|measured",
        cells as f64 / (train.len() as f64 / 1000.0),
        pairs as f64 * 5.0 / cells as f64
    );

    // the size of a cell: how many pairs it holds, and what that costs in each format
    let mut sizes: Vec<f64> = Vec::new();
    for table in &tables {
        for row in table.values() {
            sizes.push(row.len() as f64);
        }
    }
    sizes.sort_by(|left, right| left.partial_cmp(right).unwrap_or(std::cmp::Ordering::Equal));
    let bytes = |per_pair: f64| -> String {
        format!(
            "median {:.1}|p90 {:.1}|p99 {:.1}|largest {:.1}",
            percentile(&sizes, 0.5) * per_pair,
            percentile(&sizes, 0.9) * per_pair,
            percentile(&sizes, 0.99) * per_pair,
            sizes[sizes.len() - 1] * per_pair
        )
    };
    println!(
        "SIZES|pairs a cell: median {:.1}|p90 {:.1}|p99 {:.1}|largest {:.1}|measured",
        percentile(&sizes, 0.5),
        percentile(&sizes, 0.9),
        percentile(&sizes, 0.99),
        sizes[sizes.len() - 1]
    );
    println!("FORMAT-A|symbol and a thirty two bit count, five bytes a pair|{}|measured", bytes(5.0));
    println!("FORMAT-B|symbol and a sixteen bit count, three bytes a pair|{}|measured", bytes(3.0));
    println!("FORMAT-C|symbol and an eight bit probability, two bytes a pair|{}|measured", bytes(2.0));
    // how many counts would overflow sixteen bits
    let mut wide = 0usize;
    for table in &tables {
        for row in table.values() {
            for (_, count) in row {
                if *count > u16::MAX as u32 {
                    wide += 1;
                }
            }
        }
    }
    println!("OVERFLOW|{wide} counts over sixty five thousand five hundred and thirty five|measured");

    // the total on disk, key included
    let key_bytes = if tables.iter().all(|table| table.keys().copied().max().unwrap_or(0) < u32::MAX as u64) {
        4
    } else {
        8
    };
    for (label, per_pair) in [("A", 5usize), ("B", 3), ("C", 2)] {
        let total = key_bytes * cells + per_pair * pairs;
        println!(
            "DISK-{label}|{total} bytes|{} kilobytes|measured",
            total / 1024
        );
    }

    // the reading: which cell each position asks for, and how few cells cover most of the reads
    let positions: Vec<usize> = (3..test.len()).step_by(4).collect();
    let mut reads: HashMap<u64, u64> = HashMap::new();
    let mut nll = 0f64;
    let mut hits = 0usize;
    for position in &positions {
        let mut found = None;
        for (index, length) in lengths.iter().enumerate() {
            if let Some(row) = tables[index].get(&pack(&test[position - length..*position])) {
                found = Some((index, length, row));
                break;
            }
        }
        let Some((_, _, row)) = found else { continue };
        let key = pack(&test[position - 3..*position]);
        *reads.entry(key).or_insert(0) += 1;
        let target = test[*position];
        let total: u64 = row.iter().map(|(_, c)| u64::from(*c)).sum();
        let count = row.iter().find(|(s, _)| *s == target).map(|(_, c)| u64::from(*c)).unwrap_or(0);
        nll -= ((count as f64 + unigram[target as usize]) / (total as f64 + 1.0))
            .max(1e-12)
            .log2();
        let mut best = 0f64;
        let mut pick = 0u32;
        for symbol in 0..vocab as u32 {
            let seen = row.iter().find(|(s, _)| *s == symbol).map(|(_, c)| *c).unwrap_or(0);
            let value = (f64::from(seen) + unigram[symbol as usize]) / (total as f64 + 1.0);
            if value > best {
                best = value;
                pick = symbol;
            }
        }
        if pick == target {
            hits += 1;
        }
    }
    let scored = positions.len();
    println!(
        "QUALITY|{:.4} bits a character|{:.2}% accuracy|{scored} positions|measured",
        nll / scored as f64,
        100.0 * hits as f64 / scored as f64
    );
    let mut ordered: Vec<u64> = reads.values().copied().collect();
    ordered.sort_by(|left, right| right.cmp(left));
    let total_reads: u64 = ordered.iter().sum();
    let mut running = 0u64;
    let mut report = String::new();
    for (at, count) in ordered.iter().enumerate() {
        running += count;
        let place = at + 1;
        if [1000usize, 10_000, 100_000].contains(&place) || place == ordered.len() {
            report.push_str(&format!(
                "top {place} cells cover {:.2}%|",
                100.0 * running as f64 / total_reads as f64
            ));
        }
    }
    println!("CACHE|{total_reads} reads over {} cells|{report}measured", ordered.len());
}
