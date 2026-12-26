//! The alphabet as letters: a code point a symbol, and a ladder of windows over them.

use std::collections::HashMap;

use super::reference::fold;

/// The letters a text uses, in order of how often they appear.
pub struct Alphabet {
    pub tokens: Vec<u32>,
    index: HashMap<u32, u8>,
}

impl Alphabet {
    /// Every letter the text uses, most common first.
    pub fn from(tokens: &[u32]) -> Self {
        let mut counts: HashMap<u32, usize> = HashMap::new();
        for token in tokens {
            *counts.entry(*token).or_insert(0) += 1;
        }
        let mut ranked: Vec<(u32, usize)> = counts.into_iter().collect();
        ranked.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
        let tokens: Vec<u32> = ranked.iter().map(|(token, _)| *token).collect();
        let index = tokens.iter().enumerate().map(|(slot, token)| (*token, slot as u8)).collect();
        Self { tokens, index }
    }

    /// The same alphabet from a list already in order: the dump carries the letters as they were
    /// ranked, so a reader rebuilds the identical map instead of ranking again and hoping.
    pub fn from_order(tokens: Vec<u32>) -> Self {
        let index = tokens.iter().enumerate().map(|(slot, token)| (*token, slot as u8)).collect();
        Self { tokens, index }
    }

    /// How many letters it holds.
    pub fn len(&self) -> usize {
        self.tokens.len()
    }

    /// Whether it holds none.
    pub fn is_empty(&self) -> bool {
        self.tokens.is_empty()
    }

    /// The letter written most.
    pub fn common(&self) -> u8 {
        0
    }

    /// The text as symbols of the alphabet. A letter the alphabet has never seen reads as the
    /// first symbol.
    pub fn encode(&self, tokens: &[u32]) -> Vec<u8> {
        tokens.iter().map(|token| self.index.get(token).copied().unwrap_or(0)).collect()
    }

    /// How many of the tokens it holds.
    pub fn covers(&self, tokens: &[u32]) -> usize {
        tokens.iter().filter(|token| self.index.contains_key(token)).count()
    }
}

/// Tables of several window lengths over the letters, longest first.
///
/// **Not the reference.** [`crate::reference`] is: three letters, two, one, then the unigram,
/// which is 3.2386 bits a character. This shape with `[32, 16, 8, 4, 2]` is 3.4083 on the same
/// corpus, so a number taken from it is a number about this shape.
pub struct LetterLadder {
    lengths: Vec<usize>,
    tables: Vec<HashMap<u64, Vec<(u8, u32)>>>,
    common: u8,
}

impl LetterLadder {
    /// Build one table a length from a text already encoded as symbols.
    pub fn build(text: &[u8], lengths: &[usize]) -> Self {
        let longest = *lengths.first().expect("a length");
        let mut tables: Vec<HashMap<u64, Vec<(u8, u32)>>> = lengths.iter().map(|_| HashMap::new()).collect();
        let mut counts = vec![0u32; 256];
        for position in longest..text.len() {
            let next = text[position];
            counts[usize::from(next)] += 1;
            for (slot, length) in lengths.iter().enumerate() {
                let key = fold(&text[position - length..position]);
                let cell = tables[slot].entry(key).or_default();
                match cell.iter_mut().find(|(token, _)| *token == next) {
                    Some((_, count)) => *count += 1,
                    None => cell.push((next, 1)),
                }
            }
        }
        let common = (0..256).max_by_key(|slot| counts[*slot]).unwrap_or(0) as u8;
        Self { lengths: lengths.to_vec(), tables, common }
    }

    /// The most common follower in the longest table that holds the window, and which length gave it.
    pub fn read_at(&self, window: &[u8]) -> (u8, usize) {
        for (slot, length) in self.lengths.iter().enumerate() {
            if window.len() < *length {
                continue;
            }
            let key = fold(&window[window.len() - length..]);
            if let Some(cell) = self.tables[slot].get(&key) {
                return (cell.iter().max_by_key(|(_, count)| *count).map(|(token, _)| *token).unwrap_or(self.common), *length);
            }
        }
        (self.common, 0)
    }

    /// The most common follower in the longest table that holds the window.
    pub fn read(&self, window: &[u8]) -> u8 {
        self.read_at(window).0
    }

    /// One table of counts, by its place in the ladder.
    pub fn table(&self, slot: usize) -> &HashMap<u64, Vec<(u8, u32)>> {
        &self.tables[slot]
    }

    /// The byte written most, for a window no table holds.
    pub fn common(&self) -> u8 {
        self.common
    }
}
