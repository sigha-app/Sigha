//! What a real text says about the model's job: how many contexts repeat, and how many of them
//! answer with more than one target.
//!
//! ```text
//! cargo run --release --example corpus_stats -- /path/to/text.txt
//! ```
//!
//! The text stays where it is: nothing is copied into the tree.

use std::collections::{HashMap, HashSet};

fn main() {
    let path = std::env::args().nth(1).unwrap_or_else(|| {
        eprintln!("usage: corpus_stats <path to a UTF-8 text>");
        std::process::exit(2);
    });
    let bytes = std::fs::read(&path).expect("the text is readable");
    let mut contexts: HashMap<[u8; 4], HashSet<u8>> = HashMap::new();
    let mut seen: HashMap<[u8; 4], usize> = HashMap::new();
    let mut windows = 0usize;
    for start in 0..bytes.len().saturating_sub(4) {
        let mut key = [0u8; 4];
        key.copy_from_slice(&bytes[start..start + 4]);
        contexts.entry(key).or_default().insert(bytes[start + 4]);
        *seen.entry(key).or_insert(0) += 1;
        windows += 1;
    }
    let repeated = seen.values().filter(|n| **n > 1).count();
    let outliers = contexts.values().filter(|t| t.len() > 1).count();
    let most = contexts.values().map(|t| t.len()).max().unwrap_or(0);
    let mean = contexts.values().map(|t| t.len()).sum::<usize>() as f64 / contexts.len().max(1) as f64;
    println!(
        "{} bytes, {windows} windows, {} distinct contexts, {repeated} of them repeat, {outliers} answer with more than one target ({:.2} targets a context, {most} the most)",
        bytes.len(),
        contexts.len(),
        mean
    );
}
