//! The same window split three ways: does any decomposition give a different key?
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_test.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::eis::Eis;
use rutrix::pattern::Pass;

const LONG: usize = 32;

fn key_of(pass: &Pass, sums: &[Vec<Eis>], spans: &[(usize, usize)]) -> u64 {
    // the state of each span, added: the fold is a sum, so a split is a regrouping of the same
    // terms and the sum cannot change
    let mut total = Vec::new();
    for running in sums {
        let mut sum = Eis::ZERO;
        for (from, to) in spans {
            let part = running[*to].checked_sub(running[*from]).expect("fits");
            sum = sum.checked_add(part).expect("fits");
        }
        total.push(sum);
    }
    pass.pattern_from_states(&total)
}

fn main() {
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    let pass = Pass::binary(3);
    let tokens = |data: &[u8], start: usize| -> Vec<u32> {
        data[start..start + LONG].iter().map(|b| u32::from(*b)).collect()
    };
    let splits: [&[(usize, usize)]; 4] = [
        &[(0, 16), (16, 32)],
        &[(0, 8), (8, 16), (16, 24), (24, 32)],
        &[(0, 12), (12, 24), (24, 32)],
        &[(0, 32)],
    ];
    let count = test.len().saturating_sub(LONG).min(20000);
    let mut keys: Vec<Vec<u64>> = vec![Vec::new(); splits.len()];
    for start in 0..count {
        let window = tokens(&test, start);
        let sums: Vec<Vec<Eis>> = (0..3).map(|c| pass.prefix_folds(&window, c)).collect();
        for (slot, spans) in splits.iter().enumerate() {
            keys[slot].push(key_of(&pass, &sums, spans));
        }
    }
    for (slot, spans) in splits.iter().enumerate() {
        let differ = (0..keys[0].len()).filter(|i| keys[slot][*i] != keys[0][*i]).count();
        println!("{spans:?}: {differ} keys differ from the whole, of {}", keys[0].len());
    }
}
