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
///
/// WHAT THAT CORPUS IS, as far as anyone here can say. `/downloads/arabic_train.txt` is
/// 394,704 bytes in 505 lines, and `/downloads/arabic_test.txt` is 19,724 bytes in 56, both
/// one paragraph a line, each paragraph the opening of a different Arabic Wikipedia article -
/// Cairo, the Semitic languages, Egypt's climate, the Nile, the scientific method, the
/// Muhammad Ali Mosque. The train file's name carries a content hash (`arabic_train-98ded7d1
/// .txt`), so it was written by a tool that names files that way rather than typed.
///
/// NOTHING RECORDS WHERE IT CAME FROM. There is no dump date, no article list, no license,
/// and no note in this tree or in the machine's memory that says which Wikipedia snapshot it
/// was cut from. A number measured on it is therefore a number about *this file*, and the
/// file cannot be rebuilt from anything written down here. That is the second reason the
/// generated corpus exists: not only is the machine's directory not the tree's, the tree
/// cannot even say what the directory holds.
pub fn generated(seed: u64, symbols: usize) -> Vec<u8> {
    let mut state = seed | 1;
    let mut out = Vec::with_capacity(symbols);
    for _ in 0..symbols {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        out.push(b'a' + ((state >> 33) % 26) as u8);
    }
    out
}

/// A corpus with a language in it: fifty words, in the order a generator picks them.
///
/// [`generated`] has no structure at all, so it can tell a loop that memorises from a loop that
/// learns nothing, and it cannot tell a loop that learns from one that does not: there is nothing
/// in it to learn. This one has the structure text has and a generator does not - the next letter
/// inside a word is close to fixed by the two before it, and the word after a space is not - so a
/// refinement of the context can be measured against a corpus that rewards the ones that are
/// real and refutes the ones that are noise.
///
/// The words are common English and the order is a linear generator's, so two seeds give two
/// texts in the same language and no shared sentences: a number measured on one of them is a
/// number about the language and not about the text.
pub fn prose(seed: u64, symbols: usize) -> Vec<u8> {
    const WORDS: [&str; 50] = [
        "the", "of", "and", "to", "in", "that", "it", "is", "was", "for", "on", "are", "as",
        "with", "his", "they", "at", "be", "this", "have", "from", "or", "one", "had", "by",
        "word", "but", "not", "what", "all", "were", "when", "we", "there", "can", "an", "your",
        "which", "their", "said", "if", "do", "will", "each", "about", "how", "up", "out", "them",
        "then",
    ];
    let mut state = seed | 1;
    let mut out = Vec::with_capacity(symbols + 8);
    while out.len() < symbols {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let word = WORDS[(state >> 33) as usize % WORDS.len()];
        if !out.is_empty() {
            out.push(b' ');
        }
        out.extend_from_slice(word.as_bytes());
    }
    out.truncate(symbols);
    out
}
