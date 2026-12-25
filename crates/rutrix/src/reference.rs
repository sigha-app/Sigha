//! The reference ladder: the one every comparison is against, in one named place.
//!
//! Three letters of context, then two, then one, then the unigram. A row is the letters that
//! followed a window, counted; the cost of the letter that came is `(count + unigram) / (sum + 1)`,
//! and the first window length with a row answers. This is the ladder the model's comparisons were
//! built on, so it lives here rather than in a benchmark: a number measured from an example is a
//! number about that example.
//!
//! # Why three letters and not thirty two
//!
//! `[3, 2, 1]` beats `[32, 16, 8, 4, 2]` by **0.17 bits a character** on the arabic corpus
//! (394,704 bytes trained on, 10,812 letters held out). A long window is a rare key: it matches
//! once, and a row seen once answers with total confidence and is wrong. The short window is the
//! same key many times, and its answer is a count. On a corpus this size the count wins.
//!
//! # Two other ladders live in this tree and neither is the reference
//!
//! [`crate::letters::LetterLadder`] (widths `[32, 16, 8, 4, 2]`, 3.4083 bits) and
//! [`crate::pattern::Ladder`] (pattern keys through `Pass`, 3.7800 bits a character on the bytes)
//! are both measured shapes and both still run. They are not the reference: a number taken from
//! either is a number about that shape, and the three differ by more than the differences anyone
//! is trying to settle.
//!
//! # Two entry points: predicting and scoring
//!
//! The number is a cost, and a cost needs a logarithm. Predicting does not: the answer is the
//! row's most counted symbol and that is a comparison. [`crate::reference::ReferenceLadder::predict`] therefore
//! takes no target and no unigram - it cannot pay for what it does not read - and
//! [`crate::reference::ReferenceLadder::score`] is the one the bits come from. The two must agree on the symbol at
//! every position, which `the_two_entry_points_agree` checks.
//!
//! # Every number prints its own line
//!
//! `Line` carries the corpus fingerprint, the split, the positions, the lengths, the
//! smoothing, the bits and the accuracy. A number without that line is not comparable and should
//! not be quoted.
//!
//! The bits are the benchmark's number and reproduce it exactly: 3.2386 on 2,699 positions from
//! 16 step 4. The **accuracy is not** - the benchmark that defined this ladder printed the shares
//! of its levels and never an accuracy - so 44.20% on that split and 44.66% over the whole file
//! are computed here, as the share of positions where the row that answered named the letter that
//! came. They are not comparable to any accuracy printed before this module existed.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

/// The hasher the tables use: one multiply on a key that is already a polynomial of its window.
///
/// `std`'s default is SipHash, which is built for keys an attacker chooses. These keys are our
/// own polynomial over the symbols before the position, so the multiply is the whole job: 218,638
/// positions a level, and the hash was the largest single item in the build.
#[derive(Default)]
struct Multiply(u64);

impl Hasher for Multiply {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.0 = (self.0 ^ u64::from(*byte)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        }
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = value.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
}

/// One length's table: a window key to the symbols that followed it and how often.
type Table = HashMap<u64, Vec<(u8, u32)>, BuildHasherDefault<Multiply>>;

/// The lengths of the reference ladder, longest first.
pub const LEVELS: [usize; 3] = [3, 2, 1];

/// The smoothing the reference applies to a row: the unigram at weight one, and a denominator
/// grown by the same one.
pub const SMOOTHING: f64 = 1.0;

/// Where the reference starts reading: `max(context, top)`, as the benchmark that defined it did.
pub const START: usize = 16;

/// The model's held-out figure with the window's state on, at the rate the state needs.
///
/// The ground, in full, because a number without it is the number of some other run: seed
/// 424242, seven hundred steps, one block, the pair on and Adam on the pair's tables, the
/// window's state on, its gain at thirty times the run's rate, the Arabic corpus, the same
/// thirty two windows of sixty four that examples/train_binary_attn.rs prints - 2,048 held out
/// positions. Without the state the same run reads 3.2608; at one times the rate 3.2409, at ten
/// 3.2269, at a hundred 3.2360.
///
/// It is measured, not guarded by the gate: the corpus is not in this repository, and a test
/// that needs it is a test no runner can run. `cargo run --example train_binary_attn -- 700 32`
/// with `STATE=1 PAIR=1 PAIRADAM=1 SEED=424242` prints it, and a run that moves it is a run
/// that changed the model.
pub const MODEL_STATE_BITS: f64 = 3.2240;

/// The multiplier of the window key, the same polynomial the rest of the tree folds with.
const POLY: u64 = 257;

/// A window's key: a polynomial in `257` over its symbols.
pub fn poly_key(bytes: &[u8]) -> u64 {
    let mut key = 0u64;
    for byte in bytes {
        key = key.wrapping_mul(POLY).wrapping_add(u64::from(*byte));
    }
    key
}

/// A fingerprint of a corpus, so a printed number says which bytes it was
/// measured on: FNV-1a over the bytes, in 64 bits.
///
/// The whole of the hash is these three lines - the offset basis, the xor, the
/// multiply by the prime - and it was written out three times in this crate, as
/// `fold` here, as `fold` again in `letters`, and as `pack` in `inverse`. A
/// fingerprint that differs between two of them is two numbers about the same
/// bytes, which is the one thing a fingerprint may not be.
pub fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

/// The reference ladder: one table a length, longest first.
pub struct ReferenceLadder {
    lengths: Vec<usize>,
    tables: Vec<Level>,
}

/// What one read answered: the symbol, which length answered, and what it cost.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Read {
    /// The symbol the row names most often.
    pub symbol: u8,
    /// Which length answered, as an index into the ladder's lengths.
    pub level: usize,
    /// The bits the true symbol cost under that row.
    pub cost: f64,
}

/// What a prediction answers: the symbol the row names most, and which length named it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prediction {
    /// The symbol the row counts most.
    pub symbol: u8,
    /// Which length answered, as an index into the ladder's lengths.
    pub level: usize,
}

/// One level's rows: a window key to the symbols that followed it and how often.
///
/// A window of three or more symbols is hashed, because its key space is far too sparse to index:
/// 14,293 keys in 153^3 places. A window of two is not hashed at all - `first * radix + second`
/// is the index, one multiply and one array read - and that measured 1.2 ns a lookup against 8.7
/// for the hash, with the build 35.9% shorter.
enum Level {
    /// The key is hashed, the shape a window of three or more symbols takes.
    Hashed(Table),
    /// The key is two symbols, so it is its own index: `first * radix + second`.
    Indexed {
        radix: usize,
        start: Vec<u32>,
        len: Vec<u16>,
        rows: Vec<(u8, u32)>,
    },
}

impl Level {
    /// The row a window answers from, or `None` when no length has one.
    fn row(&self, window: &[u8], length: usize) -> Option<&[(u8, u32)]> {
        match self {
            Level::Hashed(table) => table.get(&poly_key(&window[window.len() - length..])).map(Vec::as_slice),
            Level::Indexed { radix, start, len, rows } => {
                let cell = usize::from(window[window.len() - 2]) * radix + usize::from(window[window.len() - 1]);
                let at = *start.get(cell)?;
                if at == u32::MAX {
                    return None;
                }
                let at = at as usize;
                let count = usize::from(*len.get(cell)?);
                rows.get(at..at + count)
            }
        }
    }
}

/// The two-symbol table as an index, or `None` when the alphabet is too wide to index.
///
/// `radix` is the widest symbol in the text plus one, so nothing about a corpus is assumed: the
/// table is `radix * radix` cells and grows with the square of the alphabet, which is why a text
/// with more than a thousand symbols falls back to the hash instead. The rows are laid out in the
/// order the text first showed each symbol - a cell opens when it is first seen and its symbols
/// are appended as they first appear - so the tie-break in `score` and `predict` does not move.
fn two_symbols(train: &[u8]) -> Option<Level> {
    let radix = usize::from(*train.iter().max()?) + 1;
    // A symbol is a byte, so the radix is at most 256 and the table at most 65,536 cells: there is
    // no width to guard against here, and the fallback that used to stand below could not be reached.
    let cells = radix * radix;
    let mut slot = vec![u32::MAX; cells];
    let mut laid: Vec<Vec<(u8, u32)>> = Vec::new();
    for position in 2..train.len() {
        let cell = usize::from(train[position - 2]) * radix + usize::from(train[position - 1]);
        if slot[cell] == u32::MAX {
            slot[cell] = laid.len() as u32;
            laid.push(Vec::new());
        }
        let row = &mut laid[slot[cell] as usize];
        match row.iter_mut().find(|(seen, _)| *seen == train[position]) {
            Some((_, count)) => *count += 1,
            None => row.push((train[position], 1)),
        }
    }
    let mut start = vec![u32::MAX; cells];
    let mut len = vec![0u16; cells];
    let mut rows: Vec<(u8, u32)> = Vec::new();
    for (cell, at) in slot.iter().enumerate() {
        if *at == u32::MAX {
            continue;
        }
        let row = &laid[*at as usize];
        if row.len() > usize::from(u16::MAX) {
            return None;
        }
        start[cell] = u32::try_from(rows.len()).ok()?;
        len[cell] = row.len() as u16;
        rows.extend_from_slice(row);
    }
    Some(Level::Indexed { radix, start, len, rows })
}

/// The one-symbol table, counted flat and then laid into rows.
///
/// A single symbol's row is a distribution over the whole alphabet - 14.5 distinct symbols on
/// average here - so the incremental build's linear search through the row is the work this
/// removes: the count goes to `counts[b * 256 + t]` and nothing is searched. The rows are then
/// laid out in the order the text first showed each symbol, which is the order the incremental
/// build would have produced, so the tie-break in `score` and `predict` does not move.
fn one_symbol(train: &[u8]) -> Table {
    const CELLS: usize = 256 * 256;
    let mut counts = vec![0u32; CELLS];
    let mut first = vec![u32::MAX; CELLS];
    for position in 1..train.len() {
        let cell = usize::from(train[position - 1]) * 256 + usize::from(train[position]);
        counts[cell] += 1;
        if first[cell] == u32::MAX {
            first[cell] = position as u32;
        }
    }
    let mut table = Table::with_capacity_and_hasher(256, BuildHasherDefault::default());
    let mut row: Vec<(u8, u32, u32)> = Vec::new();
    for symbol in 0..256usize {
        row.clear();
        for next in 0..256usize {
            let cell = symbol * 256 + next;
            if counts[cell] > 0 {
                row.push((next as u8, counts[cell], first[cell]));
            }
        }
        if row.is_empty() {
            continue;
        }
        row.sort_by_key(|(_, _, at)| *at);
        let laid: Vec<(u8, u32)> = row.iter().map(|(next, count, _)| (*next, *count)).collect();
        table.insert(poly_key(&[symbol as u8]), laid);
    }
    table
}

impl ReferenceLadder {
    /// Count a row a length, from a text already encoded as symbols.
    pub fn build(train: &[u8], lengths: &[usize]) -> Self {
        let mut tables = Vec::with_capacity(lengths.len());
        for length in lengths {
            if *length == 1 {
                tables.push(Level::Hashed(one_symbol(train)));
                continue;
            }
            let indexed = if *length == 2 { two_symbols(train) } else { None };
            if let Some(indexed) = indexed {
                tables.push(indexed);
                continue;
            }
            let mut table: Table = Table::default();
            for position in *length..train.len() {
                let row = table.entry(poly_key(&train[position - length..position])).or_default();
                let symbol = train[position];
                match row.iter_mut().find(|(seen, _)| *seen == symbol) {
                    Some((_, count)) => *count += 1,
                    None => row.push((symbol, 1)),
                }
            }
            tables.push(Level::Hashed(table));
        }
        Self { lengths: lengths.to_vec(), tables }
    }

    /// The lengths, longest first.
    pub fn lengths(&self) -> &[usize] {
        &self.lengths
    }

    /// Predict one position: the row's most counted symbol, and no cost.
    ///
    /// This is the path a generator takes. It reads the row, compares counts, and stops: no
    /// unigram, no target, no logarithm. `None` when no length has a row.
    pub fn predict(&self, window: &[u8]) -> Option<Prediction> {
        for (level, length) in self.lengths.iter().enumerate() {
            if *length > window.len() {
                continue;
            }
            let Some(row) = self.tables[level].row(window, *length) else { continue };
            let mut best = 0u32;
            let mut best_symbol = row.first().map(|(symbol, _)| *symbol).unwrap_or(0);
            for (symbol, seen) in row.iter() {
                if *seen > best {
                    best = *seen;
                    best_symbol = *symbol;
                }
            }
            return Some(Prediction { symbol: best_symbol, level });
        }
        None
    }

    /// Score one position: what the true symbol cost under the row that answered.
    ///
    /// This is the path a measurement takes, and the only one that pays for the logarithm.
    /// `None` when no length has a row, which the benchmark answered with the model. The
    /// reference itself has nothing to say there, so the caller counts it and moves on.
    pub fn score(&self, window: &[u8], target: u8, unigram: &[f64]) -> Option<Read> {
        for (level, length) in self.lengths.iter().enumerate() {
            if *length > window.len() {
                continue;
            }
            let Some(row) = self.tables[level].row(window, *length) else { continue };
            // One pass: the row's total, its most counted symbol, and the target's count, in
            // the same walk. The total is a sum of integers, so adding it here and adding it in
            // a second walk are the same number, in the same order, with nothing rounded.
            let mut best = 0u32;
            let mut best_symbol = row.first().map(|(symbol, _)| *symbol).unwrap_or(0);
            let mut count = 0u32;
            let mut sum = 0u32;
            for (symbol, seen) in row.iter() {
                sum += *seen;
                if *seen > best {
                    best = *seen;
                    best_symbol = *symbol;
                }
                if *symbol == target {
                    count = *seen;
                }
            }
            let wanted = (f64::from(count) + SMOOTHING * unigram[usize::from(target)])
                / (f64::from(sum) + SMOOTHING);
            return Some(Read { symbol: best_symbol, level, cost: -wanted.max(1e-12).log2() });
        }
        None
    }
}

/// The unigram a text implies: each symbol's count over the symbols in it.
pub fn unigram(train: &[u8], symbols: usize) -> Vec<f64> {
    let mut counts = vec![0u32; symbols.max(256)];
    for symbol in train {
        counts[usize::from(*symbol)] += 1;
    }
    let total = train.len().max(1) as f64;
    counts.iter().map(|count| f64::from(*count) / total).collect()
}

/// One measurement of the reference, with everything needed to compare it to another.
#[derive(Clone, Debug)]
pub struct Line {
    /// The name of the split, as it should be quoted.
    pub split: String,
    /// The training bytes, and their fingerprint.
    pub train_bytes: usize,
    pub train_fold: u64,
    /// The test bytes, and their fingerprint.
    pub test_bytes: usize,
    pub test_fold: u64,
    /// How many positions were read, and where the read started and how it stepped.
    pub positions: usize,
    pub start: usize,
    pub stride: usize,
    /// The ladder's lengths, the smoothing, the bits a character and the accuracy.
    pub lengths: Vec<usize>,
    pub smoothing: f64,
    pub bits: f64,
    pub accuracy: f64,
    /// Positions no length answered.
    pub fell_through: usize,
}

impl Line {
    /// The line a number has to carry to be comparable.
    pub fn text(&self) -> String {
        format!(
            "REFERENCE|split {}|train {} bytes fold {:016x}|test {} bytes fold {:016x}|positions {} from {} step {}|lengths {:?}|smoothing {}|{:.4} bits|accuracy {:.2}%|no length answered {}",
            self.split,
            self.train_bytes,
            self.train_fold,
            self.test_bytes,
            self.test_fold,
            self.positions,
            self.start,
            self.stride,
            self.lengths,
            self.smoothing,
            self.bits,
            self.accuracy,
            self.fell_through
        )
    }
}

/// Measure the reference on a held-out text.
pub fn measure(train: &[u8], test: &[u8], lengths: &[usize], start: usize, stride: usize, split: &str) -> Line {
    let ladder = ReferenceLadder::build(train, lengths);
    let unigram = unigram(train, 256);
    let mut sum = 0f64;
    let mut right = 0usize;
    let mut positions = 0usize;
    let mut fell_through = 0usize;
    let mut position = start;
    while position < test.len() {
        let target = test[position];
        match ladder.score(&test[..position], target, &unigram) {
            Some(read) => {
                sum += read.cost;
                if read.symbol == target {
                    right += 1;
                }
            }
            None => fell_through += 1,
        }
        positions += 1;
        position += stride;
    }
    Line {
        split: split.to_string(),
        train_bytes: train.len(),
        train_fold: fold(train),
        test_bytes: test.len(),
        test_fold: fold(test),
        positions,
        start,
        stride,
        lengths: lengths.to_vec(),
        smoothing: SMOOTHING,
        bits: sum / positions.max(1) as f64,
        accuracy: 100.0 * right as f64 / positions.max(1) as f64,
        fell_through,
    }
}

#[cfg(test)]
mod tests {
    use super::{fold, measure, poly_key, unigram, ReferenceLadder, LEVELS, START};

    /// The fingerprint is FNV-1a in 64 bits, pinned against the three values the
    /// algorithm's own description gives: the empty string is the offset basis,
    /// "a" is one xor and one multiply later, and "foobar" is the one everybody
    /// quotes. Every digest this crate prints comes through here, so a moved
    /// constant would silently relabel every corpus it ever measured.
    #[test]
    fn the_fingerprint_is_fnv_1a_in_64_bits() {
        assert_eq!(fold(b""), 0xcbf2_9ce4_8422_2325);
        assert_eq!(fold(b"a"), 0xaf63_dc4c_8601_ec8c);
        assert_eq!(fold(b"foobar"), 0x8594_4171_f739_67e8);
    }

    /// A window's key is a polynomial in 257, and a different window is a different key.
    #[test]
    fn the_key_is_the_polynomial() {
        assert_eq!(poly_key(&[]), 0);
        assert_eq!(poly_key(&[1]), 1);
        assert_eq!(poly_key(&[1, 2]), 257 + 2);
        assert_eq!(poly_key(&[2, 1]), 2 * 257 + 1);
        assert_ne!(poly_key(&[1, 2]), poly_key(&[2, 1]));
    }

    /// A ladder built on a text that repeats one pattern answers with the letter after it.
    #[test]
    fn a_repeating_text_is_answered_by_its_longest_row() {
        let train: Vec<u8> = b"abcabcabcabcabcabcabcabc".to_vec();
        let ladder = ReferenceLadder::build(&train, &LEVELS);
        let unigram = unigram(&train, 256);
        let read = ladder.score(b"abcabc", u8::try_from('a').unwrap(), &unigram).expect("a row");
        assert_eq!(read.symbol, b'a');
        assert_eq!(read.level, 0, "the three letter row answers");
        // A row that was always right still pays for the smoothing: 7 of 7 with a unigram of
        // 8/24 is 0.917 of the mass, and that is 0.13 bits.
        assert!(read.cost < 0.2, "a certain row costs about a tenth of a bit: {}", read.cost);
    }

    /// A window the ladder never saw falls through, and the caller counts it.
    #[test]
    fn an_unseen_window_falls_through() {
        let train: Vec<u8> = b"aaaa".to_vec();
        let ladder = ReferenceLadder::build(&train, &LEVELS);
        let unigram = unigram(&train, 256);
        assert!(ladder.score(b"zzz", b'a', &unigram).is_none());
        assert!(ladder.predict(b"zzz").is_none());
    }

    /// The two entry points name the same symbol, and the predicting one reads no unigram.
    #[test]
    fn the_two_entry_points_agree() {
        let train: Vec<u8> = b"abcabcabdabcabcabdabcabcabdabc".to_vec();
        let test: Vec<u8> = b"abcabcabdabcabcabd".to_vec();
        let ladder = ReferenceLadder::build(&train, &LEVELS);
        let unigram = unigram(&train, 256);
        for position in 1..test.len() {
            let window = &test[..position];
            let predicted = ladder.predict(window).expect("a row");
            let scored = ladder.score(window, test[position], &unigram).expect("a row");
            assert_eq!(predicted.symbol, scored.symbol, "position {position}");
            assert_eq!(predicted.level, scored.level, "position {position}");
        }
    }

    /// A tie at the top of a row is broken by the order the text first showed the symbols, and by
    /// nothing else: the same two counts in the other order answer the other way.
    ///
    /// This is the rule 5.74% of the quoted split stands on - 155 of the 2,699 answering rows
    /// have a tie at the top - and it was carried by the build's insertion order without anything
    /// saying so. A rebuild, a different row type, or a derivation from another level can move
    /// it, and the accuracy moves with it while the bits stay still. The test is the guard: same
    /// counts, opposite order, opposite answer, and the same answer every time.
    #[test]
    fn a_tie_is_broken_by_the_first_showing() {
        for (train, expected) in [
            (b"abXabY".to_vec(), b'X'),
            (b"abYabX".to_vec(), b'Y'),
        ] {
            let ladder = ReferenceLadder::build(&train, &LEVELS);
            let unigram = unigram(&train, 256);
            // "ab" is followed once by X and once by Y, so the row is a tie; "zab" has no row of
            // three symbols, so the two symbol row answers.
            let window = b"zab";
            let predicted = ladder.predict(window).expect("a row");
            assert_eq!(predicted.level, 1, "the two symbol row answers");
            assert_eq!(predicted.symbol, expected, "the symbol the text showed first wins");
            let scored = ladder.score(window, expected, &unigram).expect("a row");
            assert_eq!(scored.symbol, expected, "and scoring names the same one");
            for _ in 0..8 {
                assert_eq!(ladder.predict(window).expect("a row").symbol, expected, "the same every time");
            }
            let rebuilt = ReferenceLadder::build(&train, &LEVELS);
            assert_eq!(rebuilt.predict(window).expect("a row").symbol, expected, "and from a rebuild");
        }
    }

    /// The line carries every field a comparison needs, and the fingerprint is the corpus's.
    #[test]
    fn the_line_says_what_it_measured() {
        let train: Vec<u8> = b"abcabcabcabcabcabcabcabc".to_vec();
        let test: Vec<u8> = b"abcabcabcabc".to_vec();
        let line = measure(&train, &test, &LEVELS, 3, 1, "a small split");
        let text = line.text();
        assert!(text.starts_with("REFERENCE|split a small split|"), "{text}");
        assert!(text.contains(&format!("train 24 bytes fold {:016x}", fold(&train))), "{text}");
        assert!(text.contains(&format!("positions {} from 3 step 1", line.positions)), "{text}");
        assert!(text.contains("lengths [3, 2, 1]|smoothing 1|"), "{text}");
        assert_eq!(line.positions, 9);
    }

    /// The reference starts where the benchmark that defined it started.
    #[test]
    fn the_start_is_the_benchmarks() {
        assert_eq!(START, 16);
        assert_eq!(LEVELS, [3, 2, 1]);
    }
}
