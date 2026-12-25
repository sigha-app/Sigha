//! The word the writer is inside, as one more table above the windows.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;

use rutrix::letters::{Alphabet, LetterLadder};

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

/// The letters of the word being written, from the space before it.
fn word_before(text: &[u8], at: usize) -> Vec<u8> {
    let mut start = at;
    while start > 0 && text[start - 1] != 0 {
        start -= 1;
    }
    text[start..at].to_vec()
}

fn main() {
    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train: Vec<u32> = String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test: Vec<u32> = String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train);
    let train = alphabet.encode(&train);
    let test = alphabet.encode(&test);

    let ladder = LetterLadder::build(&train, &[32, 16, 8, 4, 2]);
    let mut right = 0usize;
    let mut total = 0usize;
    for position in 32..test.len() {
        if ladder.read(&test[position - 32..position]) == test[position] {
            right += 1;
        }
        total += 1;
    }
    println!("windows 32/16/8/4/2: {right}/{total} = {:.2}%", 100.0 * right as f64 / total as f64);

    // one table over the word so far, up to twelve letters
    let mut words: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
    for position in 0..train.len() {
        let word = word_before(&train, position);
        if word.len() > 12 || word.is_empty() {
            continue;
        }
        let cell = words.entry(fold(&word)).or_default();
        let next = train[position];
        match cell.iter_mut().find(|(token, _)| *token == next) {
            Some((_, count)) => *count += 1,
            None => cell.push((next, 1)),
        }
    }
    let mut right = 0usize;
    let mut used = 0usize;
    let mut total = 0usize;
    for position in 32..test.len() {
        let word = word_before(&test, position);
        let guess = if word.len() <= 12
            && let Some(cell) = words.get(&fold(&word))
            && let Some((token, _)) = cell.iter().max_by_key(|(_, count)| *count)
        {
            used += 1;
            *token
        } else {
            ladder.read(&test[position - 32..position])
        };
        if guess == test[position] {
            right += 1;
        }
        total += 1;
    }
    println!("word table over the windows: {right}/{total} = {:.2}%, the word answered {used} ({:.1}%)", 100.0 * right as f64 / total as f64, 100.0 * used as f64 / total as f64);

    // the word table only when the longest window has nothing
    let mut right = 0usize;
    let mut total = 0usize;
    for position in 32..test.len() {
        let (token, length) = ladder.read_at(&test[position - 32..position]);
        let guess = if length == 0 || length <= 2 {
            let word = word_before(&test, position);
            if word.len() <= 12
                && let Some(cell) = words.get(&fold(&word))
                && let Some((token, _)) = cell.iter().max_by_key(|(_, count)| *count)
            {
                *token
            } else {
                token
            }
        } else {
            token
        };
        if guess == test[position] {
            right += 1;
        }
        total += 1;
    }
    println!("word table only where the window is blind: {right}/{total} = {:.2}%", 100.0 * right as f64 / total as f64);
}
