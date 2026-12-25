//! A table on words instead of symbols: the context is the last one, two or three words and the
//! cell is a distribution over the next word. Bits are per character, so the figure is comparable
//! with the symbol ladder, and the words' own characters are the denominator.
//!
//! Run: `cargo run --release --example word_cells`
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

/// The words of a text with the character index each one starts at.
fn words_at(text: &str) -> Vec<(usize, String)> {
    let mut out: Vec<(usize, String)> = Vec::new();
    let mut current = String::new();
    let mut start = 0usize;
    for (at, c) in text.chars().enumerate() {
        if is_letter(c) {
            if current.is_empty() {
                start = at;
            }
            current.push(c);
        } else if !current.is_empty() {
            out.push((start, std::mem::take(&mut current)));
        }
    }
    if !current.is_empty() {
        out.push((start, current));
    }
    out
}

fn is_letter(c: char) -> bool {
    matches!(c, '\u{0621}'..='\u{064A}' | '\u{0671}'..='\u{06D3}')
}

fn words(text: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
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
}

fn pack(ids: &[u32]) -> u64 {
    let mut key = 0u64;
    for (at, id) in ids.iter().enumerate() {
        key |= u64::from(*id) << (16 * at);
    }
    key
}

fn main() {
    // one argument is a corpus split nine to one by line, two arguments are a corpus and a test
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
                "CORPUS|{first}|{} lines|{} for training|{} held out|measured",
                lines.len(),
                cut,
                lines.len() - cut
            );
            (lines[..cut].join("\n"), lines[cut..].join("\n"))
        }
    };
    let train_words = words(&train_raw);
    let test_words = words(&test_raw);

    let mut index: HashMap<&str, u32> = HashMap::new();
    for word in &train_words {
        let next = index.len() as u32;
        index.entry(word.as_str()).or_insert(next);
    }
    let vocab = index.len() as u64;
    let train_ids: Vec<u32> =
        train_words.iter().map(|word| *index.get(word.as_str()).unwrap()).collect();
    let test_ids: Vec<Option<u32>> =
        test_words.iter().map(|word| index.get(word.as_str()).copied()).collect();

    let mut counts = vec![0u64; vocab as usize];
    for id in &train_ids {
        counts[*id as usize] += 1;
    }
    let total_words = train_ids.len() as u64;
    let chars: u64 = train_words.iter().map(|word| word.chars().count() as u64).sum();

    println!(
        "CORPUS|{} training words|{} types|{} characters|{:.2} characters a word|test {} words|measured",
        total_words,
        vocab,
        chars,
        chars as f64 / total_words as f64,
        test_words.len()
    );

    // the split: every fourth word of the test text, the same rule the symbol split uses
    let positions: Vec<usize> = (3..test_words.len()).step_by(4).collect();
    let target_chars: u64 = positions
        .iter()
        .map(|at| test_words[*at].chars().count() as u64)
        .sum();
    let unseen = positions.iter().filter(|at| test_ids[**at].is_none()).count();
    println!(
        "SPLIT|{} positions|{} characters in the targets|{} unseen words ({:.2}%)|measured",
        positions.len(),
        target_chars,
        unseen,
        100.0 * unseen as f64 / positions.len() as f64
    );

    for depth in [1usize, 2, 3] {
        let mut table: HashMap<u64, Vec<(u32, u32)>> = HashMap::new();
        for position in depth..train_ids.len() {
            let key = pack(&train_ids[position - depth..position]);
            let row = table.entry(key).or_default();
            let symbol = train_ids[position];
            match row.iter_mut().find(|(seen, _)| *seen == symbol) {
                Some((_, count)) => *count += 1,
                None => row.push((symbol, 1)),
            }
        }
        let mut nll = 0f64;
        let mut hits = 0usize;
        let mut scored = 0usize;
        for position in &positions {
            if *position < depth {
                continue;
            }
            let key = pack(&test_ids[position - depth..*position].iter().map(|id| id.unwrap_or(0)).collect::<Vec<u32>>());
            let row = table.get(&key);
            let total: u64 = row.map(|row| row.iter().map(|(_, count)| u64::from(*count)).sum()).unwrap_or(0);
            let target = test_ids[*position];
            // add one over the vocabulary and one more for a word the corpus never held
            let probability = match (row, target) {
                (_, None) => 1.0 / (total as f64 + vocab as f64 + 1.0),
                (Some(row), Some(target)) => {
                    let count = row
                        .iter()
                        .find(|(seen, _)| *seen == target)
                        .map(|(_, count)| u64::from(*count))
                        .unwrap_or(0);
                    (count as f64 + 1.0) / (total as f64 + vocab as f64 + 1.0)
                }
                (None, Some(_)) => 1.0 / (total as f64 + vocab as f64 + 1.0),
            };
            nll -= probability.max(1e-12).log2();
            if let Some(target) = target
                && let Some(row) = row {
                    let mut best = 0u32;
                    let mut pick = u32::MAX;
                    for (seen, count) in row {
                        if *count > best {
                            best = *count;
                            pick = *seen;
                        }
                    }
                    if pick == target {
                        hits += 1;
                    }
                }
            scored += 1;
        }
        let mut entries = 0usize;
        let mut row_counts = 0usize;
        for row in table.values() {
            entries += 1;
            row_counts += row.len();
        }
        // eight for the key, eight for a word and its count
        let payload = 8 * entries + 8 * row_counts;
        println!(
            "WORDS|depth {depth}|{:.4} bits a word|{:.4} bits a character|{:.2}% accuracy|{entries} entries|{row_counts} counts|{payload} bytes|measured",
            nll / scored as f64,
            nll / target_chars as f64,
            100.0 * hits as f64 / scored as f64
        );
    }

    // the symbol ladder on exactly the characters the word table is scored on, so the two figures
    // share a denominator instead of only sharing a corpus
    let train_letters: Vec<u32> = train_raw.chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = test_raw.chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let mut symbol_counts = vec![0u32; alphabet.len()];
    for symbol in &train {
        symbol_counts[usize::from(*symbol)] += 1;
    }
    let unigram: Vec<f64> =
        symbol_counts.iter().map(|c| f64::from(*c) / train.len() as f64).collect();
    let lengths = [3usize, 2, 1];
    let mut tables: Vec<HashMap<u64, Vec<(u8, u32)>>> = Vec::new();
    for length in lengths {
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in length..train.len() {
            let row = table.entry(poly_key(&train[position - length..position])).or_default();
            let symbol = train[position];
            match row.iter_mut().find(|(seen, _)| *seen == symbol) {
                Some((_, count)) => *count += 1,
                None => row.push((symbol, 1)),
            }
        }
        tables.push(table);
    }
    let test_at = words_at(&test_raw);
    let mut ladder_nll = 0f64;
    let mut ladder_chars = 0u64;
    let mut ladder_nll_space = 0f64;
    let mut ladder_chars_space = 0u64;
    for position in &positions {
        let (start, word) = &test_at[*position];
        let width = word.chars().count();
        for offset in 0..=width {
            let at = start + offset;
            if at < 3 || at >= test.len() {
                continue;
            }
            let target = test[at];
            let mut cost = f64::NAN;
            for (index, length) in lengths.iter().enumerate() {
                let Some(row) = tables[index].get(&poly_key(&test[at - length..at])) else {
                    continue;
                };
                let total: u32 = row.iter().map(|(_, count)| *count).sum();
                let count = row
                    .iter()
                    .find(|(seen, _)| *seen == target)
                    .map(|(_, count)| *count)
                    .unwrap_or(0);
                cost = -((f64::from(count) + unigram[usize::from(target)])
                    / (f64::from(total) + 1.0))
                    .max(1e-12)
                    .log2();
                break;
            }
            if cost.is_nan() {
                continue;
            }
            if offset < width {
                ladder_nll += cost;
                ladder_chars += 1;
            }
            ladder_nll_space += cost;
            ladder_chars_space += 1;
        }
    }
    println!(
        "LADDER-SAME|{:.4} bits a character on the same letters|{ladder_chars} characters|measured",
        ladder_nll / ladder_chars as f64
    );
    println!(
        "LADDER-SAME-SPACE|{:.4} bits a character including the space after each word|{ladder_chars_space} characters|measured",
        ladder_nll_space / ladder_chars_space as f64
    );

    // the honest total: the word table names a word it has seen, and a word it has not seen has to
    // be spelled, so the unseen ones pay the ladder over their own characters
    let mut one: HashMap<u64, Vec<(u32, u32)>> = HashMap::new();
    for position in 1..train_ids.len() {
        let key = pack(&train_ids[position - 1..position]);
        let row = one.entry(key).or_default();
        let symbol = train_ids[position];
        match row.iter_mut().find(|(seen, _)| *seen == symbol) {
            Some((_, count)) => *count += 1,
            None => row.push((symbol, 1)),
        }
    }
    let mut seen_bits = 0f64;
    let mut seen_chars = 0u64;
    let mut unseen_bits = 0f64;
    let mut unseen_chars = 0u64;
    let mut hybrid_bits = 0f64;
    for position in &positions {
        let (start, word) = &test_at[*position];
        let width = word.chars().count();
        let mut spelled = 0f64;
        for offset in 0..width {
            let at = start + offset;
            if at < 3 || at >= test.len() {
                continue;
            }
            let target = test[at];
            for (index, length) in lengths.iter().enumerate() {
                let Some(row) = tables[index].get(&poly_key(&test[at - length..at])) else {
                    continue;
                };
                let total: u32 = row.iter().map(|(_, count)| *count).sum();
                let count = row
                    .iter()
                    .find(|(seen, _)| *seen == target)
                    .map(|(_, count)| *count)
                    .unwrap_or(0);
                spelled += -((f64::from(count) + unigram[usize::from(target)])
                    / (f64::from(total) + 1.0))
                    .max(1e-12)
                    .log2();
                break;
            }
        }
        match test_ids[*position] {
            Some(target) => {
                let key = pack(&test_ids[position - 1..*position].iter().map(|id| id.unwrap_or(0)).collect::<Vec<u32>>());
                let row = one.get(&key);
                let total: u64 =
                    row.map(|row| row.iter().map(|(_, count)| u64::from(*count)).sum()).unwrap_or(0);
                let count = row
                    .map(|row| {
                        row.iter()
                            .find(|(seen, _)| *seen == target)
                            .map(|(_, count)| u64::from(*count))
                            .unwrap_or(0)
                    })
                    .unwrap_or(0);
                let probability =
                    (count as f64 + 1.0) / (total as f64 + vocab as f64 + 1.0);
                let bits = -probability.max(1e-12).log2();
                seen_bits += bits;
                seen_chars += width as u64;
                hybrid_bits += bits;
            }
            None => {
                unseen_bits += spelled;
                unseen_chars += width as u64;
                hybrid_bits += spelled;
            }
        }
    }
    println!(
        "HYBRID|{:.4} bits a character|seen words {:.4} bits a character on {seen_chars} characters|unseen words spelled {:.4} bits a character on {unseen_chars} characters|measured",
        hybrid_bits / target_chars as f64,
        seen_bits / seen_chars as f64,
        unseen_bits / unseen_chars as f64
    );
}
