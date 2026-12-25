//! The corpus, and nothing else.
//!
//! This file used to hold a second pass - a `Weights` struct, its own `Eis` tables, its own
//! loss and its own gradient - and nothing outside its own tests called it. A tree with two
//! passes that answer a number has a number nobody can check, so the pass is gone and the
//! corpus stays: [`crate::train::scattered`] is the fixture the fit's tests measure on, and it is the only
//! thing here that anything still calls.

/// A corpus whose windows are not one statement repeated.
///
/// The corpus of `abcabc...` has three distinct four-byte windows, so every
/// training and every accuracy number measured on it is a statement about three windows.
/// This one is thirty bytes from a seeded recurrence over eight letters, so its twenty-six
/// windows are twenty-six different windows and a number measured on it says something about
/// twenty-six of them.
///
/// It exists to tell a fit of the rule from a fit of the examples. On a repeated corpus every
/// window is the same statement and every target is the letter after it, so a held-out loss of
/// zero there says the rule is trivial and not that the model found it. Here the next letter
/// is not a function of the last three in any way the model can state, so a training loss that
/// reaches zero while the held-out one stays up is the model holding the examples.
pub fn scattered() -> Vec<u8> {
    let mut state: u64 = 0x2545_F491_4F6C_DD1D;
    let mut out = Vec::new();
    for _ in 0..30 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        out.push(b'a' + ((state >> 33) % 8) as u8);
    }
    out
}

/// A corpus that needs no file: the same bytes on every machine, from a seeded generator.
///
/// The trainers used to read `/downloads/arabic_train.txt`, which made a run a measurement of
/// whatever was in that directory on the machine that ran it: the same binary answered
/// different numbers, and a machine without the file answered nothing at all. This is the
/// corpus a run gets when it is not handed one - the letters `a` to `z` from the same linear
/// generator `scattered` uses, so the bytes are the seed's and not the machine's.
///
/// It is not a smaller version of the Arabic corpus and does not stand in for one: a number
/// measured on it is a number about twenty-six letters. A run that wants the other corpus
/// names it with `TRAIN` and `TEST`, and the report says which one it read.
pub fn generated(seed: u64, symbols: usize) -> Vec<u8> {
    let mut state = seed | 1;
    let mut out = Vec::with_capacity(symbols);
    for _ in 0..symbols {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        out.push(b'a' + ((state >> 33) % 26) as u8);
    }
    out
}
