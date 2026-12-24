//! The Kneser-Ney reference: three levels, an absolute discount of three quarters, interpolated.
//!
//! The counts are raw on the three-symbol context and continuation counts below it: a symbol
//! that follows many different predecessors is a symbol that belongs to the language, and one
//! that follows a single context is a symbol that belongs to that context. That is the whole
//! difference between this and the ladder in [`crate::reference`], which takes the longest
//! context that exists and never weighs the shorter ones.
//!
//! # The ground
//!
//! Trained on `arabic_train.txt` (218,639 symbols, alphabet built by
//! [`crate::letters::Alphabet::from`]), measured on `arabic_test.txt` at every position from
//! `START` - **10,780 positions** - and it reads **2.9929 bits a character**.
//! Run: `cargo run --release --example kn`.

use std::collections::HashMap;

use crate::reference::poly_key;

/// The absolute discount, in counts.
pub const DISCOUNT: f64 = 0.75;

/// Where the measurement starts, so a window is always three symbols long.
pub const START: usize = 32;

/// The number the ground above reads, and the tolerance its test holds it to.
pub const GROUND_BITS: f64 = 2.9929;
pub const TOLERANCE: f64 = 0.001;

/// The three levels, counted once.
pub struct KneserNey {
    /// Raw counts: the three-symbol context to the symbols that followed it.
    trigram: HashMap<u64, Vec<(u8, u32)>>,
    /// Continuation counts: the two-symbol context to the symbols that followed it, weighted by
    /// how many different predecessors that context had.
    pair: HashMap<u64, Vec<(u8, u32)>>,
    /// Continuation counts of the one-symbol context, the same way.
    single: HashMap<u64, Vec<(u8, u32)>>,
    unigram: Vec<f64>,
}

/// The tail of a three-symbol key: its last two symbols, which is the key modulo 257 squared.
///
/// The prefix is what dividing by 257 gives, and the prefix is not the tail: a continuation count
/// belongs to the context one symbol shorter at its *end*, so `(a, b, c)` continues `(b, c)` and
/// not `(a, b)`. Taking the prefix keys every lower level with a context that never occurs and
/// leaves those levels dead, which reads as a model that never weighs a shorter context.
fn tail(key: u64) -> u64 {
    key % (257 * 257)
}

/// The last symbol of a key.
fn last_symbol(key: u64) -> u64 {
    key % 257
}

/// Count one symbol into one row, first appearance first, which is the order every row in this
/// tree keeps.
fn count_into(table: &mut HashMap<u64, Vec<(u8, u32)>>, key: u64, symbol: u8) {
    let row = table.entry(key).or_default();
    match row.iter_mut().find(|(seen, _)| *seen == symbol) {
        Some((_, count)) => *count += 1,
        None => row.push((symbol, 1)),
    }
}

/// The row's total.
fn total(row: &[(u8, u32)]) -> f64 {
    row.iter().map(|(_, count)| f64::from(*count)).sum()
}

/// One symbol's count in one row.
fn counted(row: &[(u8, u32)], symbol: u8) -> f64 {
    row.iter().find(|(seen, _)| *seen == symbol).map(|(_, count)| f64::from(*count)).unwrap_or(0.0)
}

impl KneserNey {
    /// Count a corpus: one pass for the raw counts, one walk for the continuation counts.
    pub fn build(train: &[u8]) -> Self {
        let mut trigram: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        let mut raw_pair: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        let mut unigram_counts = vec![0u32; 256];
        for position in 1..train.len() {
            let next = train[position];
            unigram_counts[usize::from(next)] += 1;
            if position >= 2 {
                count_into(&mut raw_pair, poly_key(&train[position - 2..position]), next);
            }
            if position >= 3 {
                count_into(&mut trigram, poly_key(&train[position - 3..position]), next);
            }
        }
        // A continuation count is a number of distinct predecessors, not a number of counts, and
        // it belongs to the context one symbol shorter at its *end*: the tail of `(a, b, c)` is
        // `(b, c)`. The key is a polynomial in 257, so the tail is the key modulo 257 squared,
        // and the last symbol is the key modulo 257. Dividing by 257 gives the *prefix* instead,
        // which reads every lower level as a context that never occurs.
        let mut pair: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for (key, row) in trigram.iter() {
            let short = tail(*key);
            for (next, _) in row.iter() {
                count_into(&mut pair, short, *next);
            }
        }
        let mut single: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for (key, row) in raw_pair.iter() {
            let short = last_symbol(*key);
            for (next, _) in row.iter() {
                count_into(&mut single, short, *next);
            }
        }
        let total: f64 = unigram_counts.iter().map(|count| f64::from(*count)).sum::<f64>().max(1.0);
        let unigram: Vec<f64> = unigram_counts.iter().map(|count| f64::from(*count) / total).collect();
        Self { trigram, pair, single, unigram }
    }

    /// The probability of `target` after `window`, interpolated from the unigram up.
    pub fn probability(&self, window: &[u8], target: u8) -> f64 {
        let mut p = *self.unigram.get(usize::from(target)).unwrap_or(&1e-12);
        if let Some(last) = window.last()
            && let Some(row) = self.single.get(&poly_key(&[*last]))
        {
            p = self.level(row, target, p);
        }
        if window.len() >= 2
            && let Some(row) = self.pair.get(&poly_key(&window[window.len() - 2..]))
        {
            p = self.level(row, target, p);
        }
        if window.len() >= 3
            && let Some(row) = self.trigram.get(&poly_key(&window[window.len() - 3..]))
        {
            p = self.level(row, target, p);
        }
        p
    }

    /// One level: the discounted count, and the discount's mass spread over the level below.
    fn level(&self, row: &[(u8, u32)], target: u8, below: f64) -> f64 {
        let n = total(row);
        let t = row.len() as f64;
        let lambda = DISCOUNT * t / n;
        (counted(row, target) - DISCOUNT).max(0.0) / n + lambda * below
    }

    /// The bits one position costs.
    pub fn cost(&self, window: &[u8], target: u8) -> f64 {
        -self.probability(window, target).max(1e-12).log2()
    }

    /// The bits a character over a held-out text, and the positions it was measured on.
    pub fn measure(&self, test: &[u8], start: usize) -> (f64, usize) {
        let mut sum = 0f64;
        let mut positions = 0usize;
        for position in start..test.len() {
            sum += self.cost(&test[..position], test[position]);
            positions += 1;
        }
        (sum / positions.max(1) as f64, positions)
    }
}

#[cfg(test)]
mod tests {
    use super::{DISCOUNT, KneserNey, last_symbol, tail};
    use crate::reference::poly_key;

    /// The tail is the last two symbols and not the first two. This is the one bug this file had:
    /// `(key - key % 257) / 257` is the prefix `(a, b)`, and every level below the trigram was
    /// keyed by a context that never occurs.
    #[test]
    fn the_tail_of_a_key_is_its_last_two_symbols() {
        let key = poly_key(&[2, 3, 4]);
        assert_eq!(tail(key), poly_key(&[3, 4]), "the tail of (2, 3, 4) is (3, 4)");
        assert_ne!(tail(key), poly_key(&[2, 3]), "the tail is not the prefix (2, 3)");
        assert_eq!(last_symbol(key), 4);
        assert_eq!(last_symbol(poly_key(&[2, 3])), 3);
    }

    /// A window's probabilities are a distribution: every level takes the discount off the counts
    /// and hands its mass to the level below, and the unigram is already a distribution.
    #[test]
    fn the_probabilities_of_one_window_sum_to_one() {
        let model = KneserNey::build(b"abcabcabdabeabfabcabcabdabeabfabcab");
        for window in [&b"a"[..], &b"ab"[..], &b"abc"[..], &b"zzz"[..]] {
            let sum: f64 = (0..=255u8).map(|target| model.probability(window, target)).sum();
            assert!((sum - 1.0).abs() < 1e-9, "the window {window:?} summed to {sum}");
        }
    }

    /// A continuation count is a number of distinct contexts, not a number of counts. Here `X`
    /// follows `B` from three different contexts and `Y` from one, so the continuation table says
    /// `X` belongs to the language and `Y` belongs to that one context.
    #[test]
    fn a_symbol_that_follows_three_contexts_beats_one_that_follows_one() {
        let model = KneserNey::build(b"1BX2BX3BX4BY");
        let x = model.probability(b"B", b'X');
        let y = model.probability(b"B", b'Y');
        assert!(x > y, "X after B reads {x}, Y after B reads {y}");
        assert_eq!(model.trigram.get(&poly_key(b"1BX")).map(|row| row.len()), Some(1));
    }

    #[test]
    fn the_discount_is_three_quarters() {
        assert_eq!(DISCOUNT, 0.75);
    }
}
