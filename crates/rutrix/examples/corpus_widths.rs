//! How wide a context has to be before a text stops answering twice.

use std::collections::{HashMap, HashSet};

fn main() {
    let path = std::env::args().nth(1).unwrap_or_else(|| {
        eprintln!("usage: corpus_widths <path to a UTF-8 text>");
        std::process::exit(2);
    });
    let bytes = std::fs::read(&path).expect("the text is readable");
    for width in [4usize, 8, 16] {
        let mut contexts: HashMap<Vec<u8>, HashSet<u8>> = HashMap::new();
        let mut seen: HashMap<Vec<u8>, usize> = HashMap::new();
        for start in 0..bytes.len().saturating_sub(width) {
            let key = bytes[start..start + width].to_vec();
            contexts.entry(key.clone()).or_default().insert(bytes[start + width]);
            *seen.entry(key).or_insert(0) += 1;
        }
        let repeated = seen.values().filter(|n| **n > 1).count();
        let outliers = contexts.values().filter(|t| t.len() > 1).count();
        let mean = contexts.values().map(|t| t.len()).sum::<usize>() as f64 / contexts.len().max(1) as f64;
        let most = contexts.values().map(|t| t.len()).max().unwrap_or(0);
        println!(
            "width {width:2}: {} contexts, {repeated} repeat, {outliers} answer with more than one target ({:.1} per cent), {mean:.2} targets a context, {most} the most",
            contexts.len(),
            outliers as f64 * 100.0 / contexts.len().max(1) as f64
        );
        if width == 4 {
            let mut top: Vec<(&Vec<u8>, &HashSet<u8>)> = contexts.iter().collect();
            top.sort_by_key(|(_, t)| std::cmp::Reverse(t.len()));
            for (key, targets) in top.iter().take(10) {
                let mut ts: Vec<u8> = targets.iter().copied().collect();
                ts.sort_unstable();
                println!(
                    "    {} -> {} targets {:02x?}",
                    key.iter().map(|b| format!("{b:02x}")).collect::<Vec<_>>().join(" "),
                    targets.len(),
                    ts
                );
            }
        }
    }
}
