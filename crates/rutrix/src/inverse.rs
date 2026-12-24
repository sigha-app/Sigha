//! The table turned around: a byte, and every window that produces it.
//!
//! The forward table answers "which bytes may follow this window". This one is asked the other
//! way: the window we hold is put into every byte's set of windows, and the bytes whose set holds
//! it are the candidates. Every view of the window is one constraint, and the answer is what is
//! left after all of them.

use std::collections::HashMap;

/// The table, one map a view.
pub struct Inverse {
    width: usize,
    views: Vec<(usize, usize)>,
    tables: Vec<HashMap<u64, Set>>,
    common: u8,
}

/// A set of bytes: two hundred and fifty-six bits, four words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Set([u64; 4]);

impl Set {
    /// Every byte.
    pub const ALL: Self = Self([u64::MAX; 4]);
    /// No byte.
    pub const NONE: Self = Self([0; 4]);

    /// The set holding one byte.
    pub fn of(byte: u8) -> Self {
        let mut words = [0u64; 4];
        words[usize::from(byte) / 64] |= 1u64 << (usize::from(byte) % 64);
        Self(words)
    }

    /// The bytes in both.
    pub fn and(self, other: Self) -> Self {
        Self([self.0[0] & other.0[0], self.0[1] & other.0[1], self.0[2] & other.0[2], self.0[3] & other.0[3]])
    }

    /// The bytes in either.
    pub fn or(self, other: Self) -> Self {
        Self([self.0[0] | other.0[0], self.0[1] | other.0[1], self.0[2] | other.0[2], self.0[3] | other.0[3]])
    }

    /// How many bytes are in it.
    pub fn count(self) -> u32 {
        self.0.iter().map(|word| word.count_ones()).sum()
    }

    /// Whether the byte is in it.
    pub fn holds(self, byte: u8) -> bool {
        self.0[usize::from(byte) / 64] & (1u64 << (usize::from(byte) % 64)) != 0
    }

    /// The lowest byte in it, if any.
    pub fn lowest(self) -> Option<u8> {
        for (slot, word) in self.0.iter().enumerate() {
            if *word != 0 {
                return Some((slot * 64 + word.trailing_zeros() as usize) as u8);
            }
        }
        None
    }

    /// Whether nothing is in it.
    pub fn is_empty(self) -> bool {
        self.0.iter().all(|word| *word == 0)
    }
}

/// What the constraints left.
#[derive(Clone, Copy, Debug)]
pub struct Answer {
    /// The candidates still standing.
    pub candidates: Set,
    /// How many views had something to say.
    pub spoken: usize,
    /// Whether the views disagreed with each other.
    pub contradiction: bool,
}

/// A chunk as one number: FNV-1a over its bytes.
fn pack(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

impl Inverse {
    /// Build the sets from the corpus, one map for each view of the window.
    pub fn build(train: &[u8], width: usize, views: &[(usize, usize)]) -> Self {
        let mut tables: Vec<HashMap<u64, Set>> = views.iter().map(|_| HashMap::new()).collect();
        let mut counts = [0usize; 256];
        for position in width..train.len() - 1 {
            let window = &train[position - width..position];
            let next = train[position];
            counts[usize::from(next)] += 1;
            for (slot, (from, to)) in views.iter().enumerate() {
                let key = pack(&window[*from..*to]);
                *tables[slot].entry(key).or_insert(Set::NONE) = tables[slot].get(&key).copied().unwrap_or(Set::NONE).or(Set::of(next));
            }
        }
        let common = (0..256).max_by_key(|byte| counts[*byte]).unwrap_or(0) as u8;
        Self { width, views: views.to_vec(), tables, common }
    }

    /// Every weight the model carries.
    pub fn parameters(&self) -> usize {
        self.tables.iter().map(|table| table.len() * 32).sum()
    }

    /// How wide the window it reads is.
    pub fn width(&self) -> usize {
        self.width
    }

    /// The byte the corpus writes most, for a window no view has seen.
    pub fn common(&self) -> u8 {
        self.common
    }

    /// Ask every view, and keep what all of them allow.
    pub fn read(&self, window: &[u8]) -> Answer {
        let window = &window[window.len() - self.width..];
        let mut candidates = Set::ALL;
        let mut spoken = 0;
        let mut contradiction = false;
        for (slot, (from, to)) in self.views.iter().enumerate() {
            let key = pack(&window[*from..*to]);
            if let Some(set) = self.tables[slot].get(&key) {
                spoken += 1;
                let narrowed = candidates.and(*set);
                if narrowed.is_empty() && !candidates.is_empty() {
                    contradiction = true;
                }
                candidates = narrowed;
            }
        }
        Answer { candidates, spoken, contradiction }
    }

    /// The answer when the constraints leave exactly one byte.
    pub fn solved(&self, window: &[u8]) -> Option<u8> {
        let answer = self.read(window);
        if answer.candidates.count() == 1 {
            answer.candidates.lowest()
        } else {
            None
        }
    }

    /// The byte to write when a choice has to be made: the lowest one the constraints left.
    ///
    /// This is a rule, not a vote: no counter is weighed and no probability is formed.
    pub fn write(&self, window: &[u8]) -> u8 {
        let answer = self.read(window);
        if answer.candidates.is_empty() {
            return self.common;
        }
        answer.candidates.lowest().unwrap_or(self.common)
    }
}
