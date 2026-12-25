//! What one character costs, in bits, under every shape we have measured.
//!
//! One measure for all of them: the negative log of the probability each shape gives the letter
//! that actually came, summed over the held-out text and divided by the characters in it. A shape
//! that answers with counts is read through its own cell, smoothed with the training unigram at a
//! weight of one; a shape that answers with a set is read as that set, smoothed the same way.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;

use rutrix::letters::{Alphabet, LetterLadder};
use rutrix::pattern::{Ladder, Pass};

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

/// The bits a letter costs when the cell's counters are mixed with the unigram at weight one.
fn bits_from_slots(slots: &[u16], unigram: &[f64], target: u8) -> f64 {
    let mut total = 0.0f64;
    let mut hit = 0.0f64;
    for slot in slots {
        let count = f64::from(*slot >> 8);
        total += count;
        if (*slot & 0xff) as u8 == target {
            hit += count;
        }
    }
    -(((hit + unigram[usize::from(target)]) / (total + 1.0)).log2())
}

fn bits_from_pairs(pairs: &[(u8, u32)], unigram: &[f64], target: u8) -> f64 {
    let mut total = 0.0f64;
    let mut hit = 0.0f64;
    for (symbol, count) in pairs {
        total += f64::from(*count);
        if *symbol == target {
            hit += f64::from(*count);
        }
    }
    -(((hit + unigram[usize::from(target)]) / (total + 1.0)).log2())
}

/// The bits a letter costs when the shape answers with a set of candidates.
fn bits_from_set(set: &[bool], unigram: &[f64], target: u8) -> f64 {
    let members = set.iter().filter(|m| **m).count() as f64;
    let inside = if set[usize::from(target)] { 1.0 } else { 0.0 };
    -(((inside + unigram[usize::from(target)]) / (members + 1.0)).log2())
}

fn line(name: &str, sum: f64, right: usize, total: usize, chars: usize) {
    println!("{name}|{:.4}|{:.2}|{total}|{chars}", sum / chars as f64, 100.0 * right as f64 / total.max(1) as f64);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let label = args.get(1).cloned().unwrap_or_else(|| "web".into());
    let (train_path, test_path) = if label == "quran" {
        ("/downloads/quran_train.txt", "/downloads/quran_test.txt")
    } else {
        ("/downloads/arabic_train.txt", "/downloads/arabic_test.txt")
    };
    let train_raw = std::fs::read(train_path).expect("train");
    let test_raw = std::fs::read(test_path).expect("test");
    let train_letters: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let chars = test_letters.len();
    let alphabet = Alphabet::from(&train_letters);
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let n = alphabet.len();
    println!("# {label}: {} characters held out, {} letters in the alphabet, {} bytes trained on", chars, n, train_raw.len());

    let mut tally = vec![0f64; 256];
    for token in &train {
        tally[usize::from(*token)] += 1.0;
    }
    let all: f64 = tally.iter().sum();
    let unigram: Vec<f64> = tally.iter().map(|count| (count + 0.5) / (all + 0.5 * 256.0)).collect();

    // the unigram alone
    let mut sum = 0f64;
    let mut right = 0usize;
    let mut most = 0usize;
    for slot in 1..n {
        if tally[slot] > tally[most] {
            most = slot;
        }
    }
    for symbol in &test {
        let target = *symbol;
        sum -= unigram[usize::from(target)].log2();
        if usize::from(target) == most {
            right += 1;
        }
    }
    line("unigram", sum, right, test.len(), chars);

    // the letters, one window length at a time and then as a ladder
    for width in [1usize, 2, 4] {
        let ladder = LetterLadder::build(&train, &[width]);
        let mut sum = 0f64;
        let mut right = 0usize;
        let mut total = 0usize;
        for position in width..test.len() {
            let window = &test[position - width..position];
            let target = test[position];
            let key = fold(window);
            match ladder.table(0).get(&key) {
                Some(cell) => {
                    sum += bits_from_pairs(cell, &unigram, target);
                    if cell.iter().max_by_key(|(_, count)| *count).map(|(symbol, _)| *symbol) == Some(target) {
                        right += 1;
                    }
                }
                None => {
                    sum -= unigram[usize::from(target)].log2();
                    if target == ladder.common() {
                        right += 1;
                    }
                }
            }
            total += 1;
        }
        line(&format!("letter {width}-gram"), sum, right, total, chars);
    }

    let widths = [32usize, 16, 8, 4, 2];
    let ladder = LetterLadder::build(&train, &widths);
    let mut sum = 0f64;
    let mut right = 0usize;
    let mut total = 0usize;
    for position in 32..test.len() {
        let target = test[position];
        let mut answered = false;
        for (slot, width) in widths.iter().enumerate() {
            if position < *width {
                continue;
            }
            if let Some(cell) = ladder.table(slot).get(&fold(&test[position - *width..position])) {
                sum += bits_from_pairs(cell, &unigram, target);
                if cell.iter().max_by_key(|(_, count)| *count).map(|(symbol, _)| *symbol) == Some(target) {
                    right += 1;
                }
                answered = true;
                break;
            }
        }
        if !answered {
            sum -= unigram[usize::from(target)].log2();
            if target == ladder.common() {
                right += 1;
            }
        }
        total += 1;
    }
    line("letter ladder 32/16/8/4/2", sum, right, total, chars);

    // the bytes: the same ladder read on the raw text, smoothed by the byte's own unigram
    let mut bytes_tally = vec![0f64; 256];
    for byte in &train_raw {
        bytes_tally[usize::from(*byte)] += 1.0;
    }
    let byte_all: f64 = bytes_tally.iter().sum();
    let byte_unigram: Vec<f64> = bytes_tally.iter().map(|count| (count + 0.5) / (byte_all + 0.5 * 256.0)).collect();
    for lengths in [vec![32usize, 16, 8, 4, 2], vec![2usize]] {
        let name = if lengths.len() == 1 { "byte [2]".to_string() } else { "byte ladder 32/16/8/4/2".to_string() };
        let longest = *lengths.first().expect("a length");
        let pass = Pass::binary(3);
        let ladder = Ladder::build(&train_raw, pass, &lengths).with_ratio(0.0).with_min_top(1);
        let pass = Pass::binary(3);
        let mut sum = 0f64;
        let mut right = 0usize;
        let mut total = 0usize;
        for position in longest..test_raw.len() - 1 {
            let tokens: Vec<u32> = test_raw[position - longest..position].iter().map(|b| u32::from(*b)).collect();
            let target = test_raw[position];
            let mut answered = false;
            for (slot, length) in lengths.iter().enumerate() {
                let prefix = pass.prefix_all(&tokens, &lengths);
                let key = pass.pattern_of_level(&prefix, slot);
                let _ = length;
                if let Some(cell) = ladder.tables()[slot].cell(key) {
                    sum += bits_from_slots(cell, &byte_unigram, target);
                    if cell.iter().max_by_key(|slot| *slot >> 8).map(|slot| (*slot & 0xff) as u8) == Some(target) {
                        right += 1;
                    }
                    answered = true;
                    break;
                }
            }
            if !answered {
                sum -= byte_unigram[usize::from(target)].log2();
                if target == ladder.common() {
                    right += 1;
                }
            }
            total += 1;
        }
        line(&name, sum, right, total, chars);
    }

    // the filter: what came after a six-letter window and what came before the next one
    const WIDTH: usize = 6;
    let mut after: HashMap<u64, [u64; 4]> = HashMap::new();
    let mut before: HashMap<u64, [u64; 4]> = HashMap::new();
    for position in WIDTH..train.len() {
        let next = train[position];
        let cell = after.entry(fold(&train[position - WIDTH..position])).or_insert([0u64; 4]);
        cell[usize::from(next) / 64] |= 1u64 << (usize::from(next) % 64);
        if position + 1 < train.len() {
            let right = fold(&train[position - WIDTH + 1..=position]);
            let cell = before.entry(right).or_insert([0u64; 4]);
            let back = train[position - WIDTH];
            cell[usize::from(back) / 64] |= 1u64 << (usize::from(back) % 64);
        }
    }
    let mut sum = 0f64;
    let mut right = 0usize;
    let mut total = 0usize;
    let mut outside = 0usize;
    for position in WIDTH..test.len() {
        let target = test[position];
        let mut set = [false; 256];
        if let Some(cell) = after.get(&fold(&test[position - WIDTH..position])) {
            for slot in 0..n {
                set[slot] = (cell[slot / 64] >> (slot % 64)) & 1 == 1;
            }
        } else {
            set[..n].fill(true);
        }
        sum += bits_from_set(&set, &unigram, target);
        if !set[usize::from(target)] {
            outside += 1;
        }
        let lowest = (0..n).find(|slot| set[*slot]);
        if lowest == Some(usize::from(target)) {
            right += 1;
        }
        total += 1;
    }
    line("filter + count", sum, right, total, chars);
    println!("# filter: the truth fell outside the set {:.2}% of the time", 100.0 * outside as f64 / total as f64);

    // the projection: a letter coded by the company it keeps, pushed onto sixty-four bits
    const BITS: usize = 64;
    const NEAR: usize = 4;
    let mut together = vec![vec![0u32; n]; n];
    for position in 0..train.len() {
        let a = usize::from(train[position]);
        let from = position.saturating_sub(NEAR);
        let to = (position + NEAR + 1).min(train.len());
        for other in from..to {
            if other != position {
                together[a][usize::from(train[other])] += 1;
            }
        }
    }
    let mut seed = 0x243f_6a88_85a3_08d3u64;
    let mut sign = vec![vec![0i32; n]; BITS];
    for row in sign.iter_mut() {
        for slot in row.iter_mut() {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            *slot = if seed & 1 == 0 { -1 } else { 1 };
        }
    }
    let mut code = vec![vec![0i32; BITS]; n];
    for a in 0..n {
        for d in 0..BITS {
            let mut sum = 0i64;
            for other in 0..n {
                sum += i64::from(together[a][other]) * i64::from(sign[d][other]);
            }
            code[a][d] = (sum / 64) as i32;
        }
    }
    let key_of = |window: &[u8]| -> u64 {
        let mut total = vec![0i64; BITS];
        for token in window {
            for d in 0..BITS {
                total[d] += i64::from(code[usize::from(*token)][d]);
            }
        }
        let mut key = 0u64;
        for (d, value) in total.iter().enumerate().take(BITS) {
            if *value > 0 {
                key |= 1u64 << d;
            }
        }
        key
    };
    for width in [4usize] {
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in width..train.len() {
            let cell = table.entry(key_of(&train[position - width..position])).or_default();
            let next = train[position];
            match cell.iter_mut().find(|(token, _)| *token == next) {
                Some((_, count)) => *count += 1,
                None => cell.push((next, 1)),
            }
        }
        let mut sum = 0f64;
        let mut right = 0usize;
        let mut total = 0usize;
        for position in width..test.len() {
            let target = test[position];
            match table.get(&key_of(&test[position - width..position])) {
                Some(cell) => {
                    sum += bits_from_pairs(cell, &unigram, target);
                    if cell.iter().max_by_key(|(_, count)| *count).map(|(symbol, _)| *symbol) == Some(target) {
                        right += 1;
                    }
                }
                None => {
                    sum -= unigram[usize::from(target)].log2();
                    if target == 0 {
                        right += 1;
                    }
                }
            }
            total += 1;
        }
        line(&format!("projection width {width}"), sum, right, total, chars);
    }

    // the reservoir: two hundred and fifty-six cells turning over, read by their key
    const CELLS: usize = 256;
    fn step(state: &mut [u32; CELLS], symbol: u32) {
        let mut next = [0u32; CELLS];
        for i in 0..CELLS {
            let neighbour = state[(i + 1) % CELLS].rotate_left(7);
            next[i] = state[i]
                .wrapping_mul(1_664_525)
                .wrapping_add(1_013_904_223)
                ^ neighbour
                ^ symbol.wrapping_mul(2_654_435_761);
        }
        *state = next;
    }
    fn reservoir_key(state: &[u32; CELLS], bits: u32) -> u64 {
        let mixed = state[0] ^ state[17] ^ state[63] ^ state[127] ^ state[200] ^ state[255];
        u64::from(mixed) & ((1u64 << bits) - 1)
    }
    for bits in [16u32] {
        let mut state = [0u32; CELLS];
        for (i, slot) in state.iter_mut().enumerate() {
            *slot = (i as u32).wrapping_mul(2_654_435_761).wrapping_add(12345);
        }
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in 0..train.len() {
            step(&mut state, u32::from(train[position]));
            if position + 1 < train.len() {
                let cell = table.entry(reservoir_key(&state, bits)).or_default();
                let next = train[position + 1];
                match cell.iter_mut().find(|(token, _)| *token == next) {
                    Some((_, count)) => *count += 1,
                    None => cell.push((next, 1)),
                }
            }
        }
        let mut sum = 0f64;
        let mut right = 0usize;
        let mut total = 0usize;
        for position in 0..test.len() {
            step(&mut state, u32::from(test[position]));
            if position + 1 < test.len() {
                let target = test[position + 1];
                match table.get(&reservoir_key(&state, bits)) {
                    Some(cell) => {
                        sum += bits_from_pairs(cell, &unigram, target);
                        if cell.iter().max_by_key(|(_, count)| *count).map(|(symbol, _)| *symbol) == Some(target) {
                            right += 1;
                        }
                    }
                    None => {
                        sum -= unigram[usize::from(target)].log2();
                        if target == 0 {
                            right += 1;
                        }
                    }
                }
                total += 1;
            }
        }
        line(&format!("reservoir {bits} bits"), sum, right, total, chars);
    }
}
