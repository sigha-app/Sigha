//! The table as a calculator: exact answers and the same answer every time.
//!
//! The table is not measured in bits. It is a machine that answers, and the question it is asked
//! is whether the answer is the one stored and whether the second asking gives the same one. So
//! this builds a table over arithmetic facts written as text, asks every fact, and counts exact
//! answers; then it asks all of them again and compares the text character for character, which
//! is what determinism means here.
//!
//! Two things are measured beside the count: a fact the table never saw (the answer there must be
//! wrong, and saying so is the point), and a retrieval of whole strings by their opening.

use std::collections::HashMap;

const POLY: u64 = 257;
const ORDER: usize = 5;

fn pack(symbols: &[u8]) -> u64 {
    let mut key = 0u64;
    for symbol in symbols {
        key = key.wrapping_mul(POLY).wrapping_add(u64::from(*symbol));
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
    row.iter().find(|(seen, _)| usize::from(*seen) == symbol).map(|(_, count)| *count).unwrap_or(0)
}

fn total_of(row: &[(u8, u32)]) -> u32 {
    row.iter().map(|(_, count)| *count).sum()
}

struct Table {
    rows: Vec<HashMap<u64, Vec<(u8, u32)>>>,
    unigram: Vec<f64>,
}

impl Table {
    fn build(text: &[u8], vocab: usize) -> Self {
        let mut rows = Vec::with_capacity(ORDER);
        for length in 1..=ORDER {
            let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
            for position in length..text.len() {
                bump(table.entry(pack(&text[position - length..position])).or_default(), text[position]);
            }
            rows.push(table);
        }
        let mut counts = vec![0u32; vocab];
        for symbol in text {
            counts[usize::from(*symbol)] += 1;
        }
        let unigram = counts.iter().map(|c| f64::from(*c) / text.len() as f64).collect();
        Self { rows, unigram }
    }

    /// The answer: the longest window that has a row, one symbol at a time, to the terminator.
    fn answer(&self, prompt: &[u8], terminator: u8, limit: usize) -> Vec<u8> {
        let mut out = prompt.to_vec();
        for _ in 0..limit {
            let at = out.len();
            let mut row = None;
            for length in (1..=ORDER).rev() {
                if at >= length
                    && let Some(found) = self.rows[length - 1].get(&pack(&out[at - length..at]))
                {
                    row = Some(found);
                    break;
                }
            }
            let mut best = 0usize;
            match row {
                Some(row) => {
                    let mut best_cost = f64::INFINITY;
                    for (symbol, prior) in self.unigram.iter().enumerate() {
                        let cost = -((f64::from(count_of(row, symbol)) + prior)
                            / (f64::from(total_of(row)) + 1.0))
                            .max(1e-12)
                            .ln();
                        if cost < best_cost {
                            best_cost = cost;
                            best = symbol;
                        }
                    }
                }
                None => {
                    for symbol in 1..self.unigram.len() {
                        if self.unigram[symbol] > self.unigram[best] {
                            best = symbol;
                        }
                    }
                }
            }
            out.push(best as u8);
            if best as u8 == terminator {
                break;
            }
        }
        out
    }
}

fn main() {
    // The facts: every sum below twenty, written as the text a person would type.
    let mut facts = String::new();
    let mut cases: Vec<(String, String)> = Vec::new();
    for a in 0..20u32 {
        for b in 0..20u32 {
            let line = format!("{a}+{b}={}\n", a + b);
            facts.push_str(&line);
            cases.push((format!("{a}+{b}="), format!("{}\n", a + b)));
        }
    }
    let text = facts.as_bytes();
    let table = Table::build(text, 256);
    println!("the table: {} facts, {} symbols, order {ORDER}", cases.len(), text.len());

    let mut first: Vec<Vec<u8>> = Vec::new();
    let mut right = 0usize;
    for (prompt, expected) in &cases {
        let got = table.answer(prompt.as_bytes(), b'\n', 8);
        let answer = &got[prompt.len()..];
        if answer == expected.as_bytes() {
            right += 1;
        }
        first.push(got);
    }
    println!("asked: {right}/{} exact", cases.len());

    let mut same = 0usize;
    for (place, (prompt, _)) in cases.iter().enumerate() {
        let again = table.answer(prompt.as_bytes(), b'\n', 8);
        if again == first[place] {
            same += 1;
        }
    }
    println!("asked twice: {same}/{} character for character", cases.len());

    // The same facts asked of a store keyed on the whole prompt and not on its last five symbols:
    // a calculator answers the question it was asked, and a backoff ladder answers the question its
    // longest window recognises.
    let mut store: HashMap<Vec<u8>, Vec<u8>> = HashMap::new();
    for (prompt, expected) in &cases {
        store.insert(prompt.as_bytes().to_vec(), expected.as_bytes().to_vec());
    }
    let mut exact_hits = 0usize;
    let mut exact_same = 0usize;
    for (prompt, expected) in &cases {
        let got = store.get(prompt.as_bytes());
        if got == Some(&expected.as_bytes().to_vec()) {
            exact_hits += 1;
        }
        let again = store.get(prompt.as_bytes());
        if again == got {
            exact_same += 1;
        }
    }
    println!("keyed store: {exact_hits}/{} exact, {exact_same}/{} the same on the second asking", cases.len(), cases.len());

    // A fact the table never saw: the answer must be wrong, and the run says so.
    let unseen = table.answer(b"25+25=", b'\n', 8);
    let unseen_text = String::from_utf8_lossy(&unseen[b"25+25=".len()..]).to_string();
    println!("unseen 25+25= gives {unseen_text:?} (the true answer is 50)");

    // Retrieval: whole strings by their opening, which is what a store that does not forget is for.
    let strings: Vec<String> = (0..100).map(|i| format!("record {i}: the value is {}", i * 7)).collect();
    let mut store = String::new();
    for line in &strings {
        store.push_str(line);
        store.push('\n');
    }
    let store_table = Table::build(store.as_bytes(), 256);
    let mut found = 0usize;
    for line in &strings {
        let opening = &line[..12];
        let got = store_table.answer(opening.as_bytes(), b'\n', 64);
        if got == format!("{line}\n").as_bytes() {
            found += 1;
        }
    }
    println!("retrieval by the ladder: {found}/{} whole strings back", strings.len());

    let mut whole: HashMap<Vec<u8>, Vec<u8>> = HashMap::new();
    for line in &strings {
        whole.insert(line.as_bytes().to_vec(), format!("{line}\n").into_bytes());
    }
    let back = strings.iter().filter(|line| whole.get(line.as_bytes()) == Some(&format!("{line}\n").into_bytes())).count();
    println!("retrieval by the keyed store: {back}/{} whole strings back", strings.len());
}
