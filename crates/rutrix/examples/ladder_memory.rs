//! What a table of each order costs: rows, and the memory the process actually held.
//!
//! The question is whether counting can hold all the text. Rows are counted, and memory is read
//! from the process's own high-water mark (`VmHWM` in `/proc/self/status`), not computed from a
//! row count times a guessed row size: the map's own overhead is most of it and none of it is in
//! the count.
//!
//! `TRAIN` names the text, and the run prints one line an order, then the whole ladder held at
//! once.

use std::collections::HashMap;

const POLY: u64 = 257;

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

/// The peak resident set this process has reached, in bytes, from the kernel's own count.
fn peak_bytes() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            let kb: u64 = rest.split_whitespace().next().and_then(|v| v.parse().ok()).unwrap_or(0);
            return kb * 1024;
        }
    }
    0
}

fn main() {
    let path = std::env::var("TRAIN").unwrap_or_else(|_| String::from("/downloads/wiki_ar_big_train.txt"));
    let text = match std::fs::read(&path) {
        Ok(bytes) => bytes,
        Err(error) => {
            eprintln!("cannot read the corpus at {path}: {error}");
            eprintln!("this harness measures on a text kept outside the repo; set TRAIN to the file to use");
            std::process::exit(2);
        }
    };
    let letters: Vec<u8> = text.to_vec();
    println!("{path}: {} symbols", letters.len());
    println!("before any table: peak {} bytes", peak_bytes());

    let mut ladder: Vec<HashMap<u64, Vec<(u8, u32)>>> = Vec::new();
    for order in 1..=5usize {
        let mut table: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in order..letters.len() {
            bump(table.entry(pack(&letters[position - order..position])).or_default(), letters[position]);
        }
        let rows = table.len();
        let values: usize = table.values().map(|row| row.len()).sum();
        println!(
            "order {order}: {rows} rows, {values} follower entries, peak {} bytes with orders one to {order} held",
            peak_bytes()
        );
        ladder.push(table);
    }
    let rows: usize = ladder.iter().map(|table| table.len()).sum();
    println!("the ladder to five held at once: {rows} rows, peak {} bytes", peak_bytes());
}
