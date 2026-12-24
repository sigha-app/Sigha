//! The model: a state in the dual Eisenstein ring, a pattern in bits, and a readout that is a
//! match or a fallback.
//!
//! [`Pass`] folds a window into a pattern, [`Table`] counts the byte that followed it, and
//! [`measure`] says how often the table is right on a held-out text.
//!
//! The pattern is the whole state: one lane, twelve numbers, six bits each, seventy-two bits,
//! and nothing mixed.

use std::cell::Cell;
use std::collections::HashMap;

use crate::algebra::Dual;
use crate::eis::Eis;

const WIDTH: usize = 16;
/// The most coordinates the state can hold: five twenty-four-bit patterns is a hundred and
/// twenty bits, which is the most a `u128` key takes.
const COORDINATES: usize = 5;

fn settle(p: Dual) -> Dual {
    let d = Eis::new(63, 0);
    let v = p.v.divmod(d).map(|(_, r)| r).unwrap_or(p.v);
    let e = p.e.divmod(d).map(|(_, r)| r).unwrap_or(p.e);
    Dual::new(v, e)
}

/// Six bits a coordinate, four coordinates, in one word: the state's own pattern.
fn pattern(st: &Dual) -> u64 {
    let bits = |x: i64| ((x + 32).clamp(0, 63) as u64) & 0x3f;
    bits(st.v.a) | bits(st.v.b) << 6 | bits(st.e.a) << 12 | bits(st.e.b) << 18
}

/// The state: one `Dual` a coordinate, every coordinate folded in the same pass over the tokens.
///
/// The tokens' contribution is the same for every coordinate - `addr` and `pos` never look at
/// the weights - so the pass folds it once and every coordinate carries it, and the six ops
/// then split the coordinates apart with their own weights.
fn run(tokens: &[u32], pos: &[Dual], addr: &[Dual], weights: &[[Dual; 6]], one: Dual, state: &mut [Dual]) {
    for s in state.iter_mut() {
        *s = Dual::ZERO;
    }
    for (i, &t) in tokens.iter().enumerate() {
        let term = addr[usize::try_from(t).expect("byte")].times(pos[i]).expect("fits");
        for s in state.iter_mut() {
            *s = settle(s.plus(term).expect("fits"));
        }
    }
    for (s, w) in state.iter_mut().zip(weights) {
        let q = settle(s.times(w[0]).expect("fits"));
        let k = settle(s.times(w[1]).expect("fits"));
        let v = settle(s.times(w[2]).expect("fits"));
        let _weight = q.times(k).expect("fits").plus(one).expect("fits").norm().expect("fits");
        let o = settle(v.times(w[3]).expect("fits"));
        *s = settle(s.plus(o).expect("fits"));
        let h = settle(s.times(w[4]).expect("fits"));
        let d = settle(h.times(w[5]).expect("fits"));
        *s = settle(s.plus(d).expect("fits"));
    }
}

/// The pass: the address table a byte reads, the position table a slot reads, and one weight a
/// coordinate an op. The same seed every time, so two runs of the same text give the same
/// patterns.
pub struct Pass {
    pos: Vec<Dual>,
    addr: Vec<Dual>,
    weights: Vec<[Dual; 6]>,
    one: Dual,
    clipped_numbers: Cell<usize>,
    clipped_windows: Cell<usize>,
}

impl Pass {
    /// The pass with `coordinates` coordinates in its state.
    pub fn new(coordinates: usize) -> Self {
        let mut seed = 7u64;
        let mut next = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> 33) % 63) as i64 - 31
        };
        let mut draw = || Dual::new(Eis::new(next(), next()), Eis::new(next(), next()));
        let addr: Vec<Dual> = (0..256i64)
            .map(|i| {
                let a = (i / 16 - 8) * 4;
                let b = (i % 16 - 8) * 4;
                Dual::value(Eis::new(a, b))
            })
            .collect();
        let pos: Vec<Dual> = (0..WIDTH * 2).map(|_| draw()).collect();
        let weights: Vec<[Dual; 6]> =
            (0..coordinates).map(|_| [draw(), draw(), draw(), draw(), draw(), draw()]).collect();
        Self {
            pos,
            addr,
            weights,
            one: Dual::ONE,
            clipped_numbers: Cell::new(0),
            clipped_windows: Cell::new(0),
        }
    }

    /// The pattern a window folds to: every coordinate's twenty-four bits, side by side.
    pub fn pattern(&self, tokens: &[u32]) -> u128 {
        let mut state = [Dual::ZERO; COORDINATES];
        let n = self.weights.len().min(COORDINATES);
        run(tokens, &self.pos, &self.addr, &self.weights[..n], self.one, &mut state[..n]);
        let mut out = 0u128;
        let mut clipped = false;
        for (i, st) in state[..n].iter().enumerate() {
            for x in [st.v.a, st.v.b, st.e.a, st.e.b] {
                if !(-31..=31).contains(&x) {
                    self.clipped_numbers.set(self.clipped_numbers.get() + 1);
                    clipped = true;
                }
            }
            out |= u128::from(pattern(st)) << (24 * i as u32);
        }
        if clipped {
            self.clipped_windows.set(self.clipped_windows.get() + 1);
        }
        out
    }

    /// Each coordinate's twenty-four bits on its own, for a measurement that mixes them itself.
    pub fn lanes(&self, tokens: &[u32]) -> Vec<u64> {
        let mut state = [Dual::ZERO; COORDINATES];
        let n = self.weights.len().min(COORDINATES);
        run(tokens, &self.pos, &self.addr, &self.weights[..n], self.one, &mut state[..n]);
        state[..n].iter().map(pattern).collect()
    }

    /// Numbers the six-bit box clipped, and how many windows had at least one.
    pub fn clipped(&self) -> (usize, usize) {
        (self.clipped_numbers.get(), self.clipped_windows.get())
    }
}

/// A cell in the index: where its counters start in the flat array, and how many there are.
#[derive(Clone, Copy, Debug)]
struct Run {
    at: u32,
    len: u16,
}

/// The table: one flat array of packed counters, and an index from a pattern to its cell.
///
/// A counter is one `u16`: the byte in the low eight bits, the count in the high eight. Zero is
/// an empty slot, so a cell is a run of live counters and nothing else. A count stops at 255,
/// and every increment it turned away is counted in [`Table::saturated`].
///
/// A cell that grows moves its run to the end of the array, because the array has to stay
/// contiguous and other cells may sit behind it. The slots it leaves behind are zeroed, counted
/// in [`Table::dead`], and dropped by [`Table::compact`].
#[derive(Default)]
pub struct Table {
    index: HashMap<u128, Run>,
    slots: Vec<u16>,
    dead: usize,
    saturated: usize,
}

impl Table {
    /// An empty table.
    pub fn new() -> Self {
        Self::default()
    }

    /// Count one more `byte` under `pattern`.
    pub fn add(&mut self, pattern: u128, byte: u8) {
        let packed = u16::from(byte);
        let mut capped = false;
        match self.index.get(&pattern).copied() {
            Some(cell) => {
                let start = cell.at as usize;
                let len = usize::from(cell.len);
                match self.slots[start..start + len].iter().position(|slot| *slot & 0xff == packed) {
                    Some(at) => {
                        let slot = &mut self.slots[start + at];
                        if *slot >> 8 == 255 {
                            capped = true;
                        } else {
                            *slot += 256;
                        }
                    }
                    None => {
                        let to = self.slots.len();
                        for i in 0..len {
                            let slot = self.slots[start + i];
                            self.slots.push(slot);
                        }
                        self.slots.push(256 | packed);
                        for i in 0..len {
                            self.slots[start + i] = 0;
                        }
                        self.dead += len;
                        self.index.insert(pattern, Run { at: to as u32, len: cell.len + 1 });
                    }
                }
            }
            None => {
                self.index.insert(pattern, Run { at: self.slots.len() as u32, len: 1 });
                self.slots.push(256 | packed);
            }
        }
        if capped {
            self.saturated += 1;
        }
    }

    /// The byte the cell's counters favour, or `None` for a pattern the table never saw.
    #[inline]
    pub fn read(&self, pattern: u128) -> Option<u8> {
        let cell = self.index.get(&pattern)?;
        let start = cell.at as usize;
        let mut best = (0u16, 0u8);
        for slot in &self.slots[start..start + usize::from(cell.len)] {
            if *slot >> 8 > best.0 {
                best = (*slot >> 8, (*slot & 0xff) as u8);
            }
        }
        Some(best.1)
    }

    /// Drop the slots a growing cell left behind, so every slot is a live counter.
    pub fn compact(&mut self) {
        if self.dead == 0 {
            return;
        }
        let mut slots: Vec<u16> = Vec::with_capacity(self.slots.len() - self.dead);
        let mut index: HashMap<u128, Run> = HashMap::with_capacity(self.index.len());
        for (pattern, cell) in &self.index {
            let start = cell.at as usize;
            let at = slots.len() as u32;
            slots.extend_from_slice(&self.slots[start..start + usize::from(cell.len)]);
            index.insert(*pattern, Run { at, len: cell.len });
        }
        self.index = index;
        self.slots = slots;
        self.dead = 0;
    }

    /// Whether the table has a cell for `pattern`.
    #[inline]
    pub fn known(&self, pattern: u128) -> bool {
        self.index.contains_key(&pattern)
    }

    /// How many cells the table holds.
    pub fn len(&self) -> usize {
        self.index.len()
    }

    /// Whether the table holds nothing.
    pub fn is_empty(&self) -> bool {
        self.index.is_empty()
    }

    /// How many (cell, byte) counters the table holds.
    pub fn entries(&self) -> usize {
        self.slots.len()
    }

    /// How many slots a growing cell left behind.
    pub fn dead(&self) -> usize {
        self.dead
    }

    /// How many increments the 255 ceiling turned away.
    pub fn saturated(&self) -> usize {
        self.saturated
    }

    /// The bytes the table occupies: the flat array, the index, and its control bytes.
    pub fn bytes(&self) -> usize {
        self.slots.capacity() * 2 + self.index.capacity() * 16 + self.index.capacity() / 8
    }

    /// Every pattern the table has a cell for.
    pub fn patterns(&self) -> impl Iterator<Item = u128> + '_ {
        self.index.keys().copied()
    }
}

/// What a measurement on a held-out text says.
#[derive(Clone, Copy, Debug, Default)]
pub struct Report {
    /// Windows that found their pattern exactly.
    pub exact: usize,
    /// Of those, the ones the counters answered right.
    pub exact_right: usize,
    /// Windows that fell back to the most common byte.
    pub fallback: usize,
    /// Of those, the ones the fallback answered right.
    pub fallback_right: usize,
    /// Increments the 255 ceiling turned away while the table was built.
    pub saturated: usize,
    /// State numbers the six-bit box clipped while the test windows were folded.
    pub clipped_numbers: usize,
    /// Test windows with at least one clipped number.
    pub clipped_windows: usize,
    /// The bytes the table occupies.
    pub bytes: usize,
}

impl Report {
    /// Windows right.
    pub fn right(&self) -> usize {
        self.exact_right + self.fallback_right
    }
    /// Windows seen.
    pub fn total(&self) -> usize {
        self.exact + self.fallback
    }
}

/// Measure the model on a held-out text: build the table from `train`, then answer every
/// window of `test` - the pattern's own counters where the pattern is known, and the most
/// common byte where it is not.
pub fn measure(train: &[u8], test: &[u8], lanes: usize) -> Report {
    let pass = Pass::new(lanes);
    let windows = |data: &[u8]| -> Vec<(Vec<u32>, u8)> {
        (0..data.len().saturating_sub(WIDTH))
            .map(|start| {
                let tokens = data[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
                (tokens, data[start + WIDTH])
            })
            .collect()
    };

    let seen = windows(train);
    let mut table = Table::new();
    for (tokens, target) in &seen {
        table.add(pass.pattern(tokens), *target);
    }

    let mut tally = [0usize; 256];
    for (tokens, _) in &seen {
        tally[*tokens.last().expect("tokens") as usize] += 1;
    }
    let common = tally
        .iter()
        .enumerate()
        .fold((0usize, 0usize), |acc, (i, &n)| if n > acc.1 { (i, n) } else { acc })
        .0;

    table.compact();
    let (clipped_numbers, clipped_windows) = pass.clipped();
    let mut report = Report {
        saturated: table.saturated(),
        bytes: table.bytes(),
        clipped_numbers,
        clipped_windows,
        ..Report::default()
    };
    for (tokens, target) in &windows(test) {
        match table.read(pass.pattern(tokens)) {
            Some(byte) => {
                report.exact += 1;
                if usize::from(byte) == usize::from(*target) {
                    report.exact_right += 1;
                }
            }
            None => {
                report.fallback += 1;
                if usize::from(*target) == common {
                    report.fallback_right += 1;
                }
            }
        }
    }
    println!(
        "{} cells, {} counters, {} bytes, {} saturated, {} clipped numbers in {} windows; {} windows, {} right",
        table.len(),
        table.entries(),
        table.bytes(),
        table.saturated(),
        report.clipped_numbers,
        report.clipped_windows,
        report.total(),
        report.right()
    );
    report
}
#[cfg(test)]
mod tests {
    use super::*;

    /// A text the test builds itself: no fixture, no file, and the same bytes every run.
    fn corpus() -> (Vec<u8>, Vec<u8>) {
        let mut train = Vec::new();
        for _ in 0..40 {
            train.extend_from_slice(b"the pattern is the same every time. ");
        }
        let mut test = Vec::new();
        for _ in 0..3 {
            test.extend_from_slice(b"the pattern is the same every time. ");
        }
        // bytes the training text never carries, so the fallback is exercised and not only
        // the exact path
        test.extend_from_slice(&[
            0xF0, 0xE1, 0xD2, 0xC3, 0xB4, 0xA5, 0x96, 0x87, 0x78, 0x69, 0x5A, 0x4B, 0x3C, 0x2D,
            0x1E, 0x0F, 0xF0, 0xE1, 0xD2, 0xC3, 0xB4, 0xA5, 0x96, 0x87,
        ]);
        (train, test)
    }

    /// The reading is the answer: the counts, both paths, and how many the model gets right.
    ///
    /// The numbers are exact on purpose. A change to the pattern's bits, the table's keys, the
    /// settle, or the fallback moves one of them, and this is the test that says so.
    #[test]
    fn the_reading_is_the_number_it_was_measured_to_be() {
        let (train, test) = corpus();
        let r = measure(&train, &test, 1);
        assert_eq!(r.exact, 93, "windows whose pattern the table knows");
        assert_eq!(r.exact_right, 92, "of those, the ones answered right");
        assert_eq!(r.fallback, 23, "windows that fell back");
        assert_eq!(r.fallback_right, 0, "of those, the ones answered right");
        assert_eq!(r.right(), 92, "windows right");
        assert_eq!(r.total(), 116, "windows seen");
    }

    /// The same text twice is the same answer twice: the pass carries no clock and no state
    /// between runs.
    #[test]
    fn the_same_text_is_the_same_answer() {
        let (train, test) = corpus();
        let first = measure(&train, &test, 1);
        let second = measure(&train, &test, 1);
        assert_eq!(first.exact, second.exact);
        assert_eq!(first.exact_right, second.exact_right);
        assert_eq!(first.fallback, second.fallback);
        assert_eq!(first.fallback_right, second.fallback_right);
        assert_eq!(first.right(), second.right());
        assert_eq!(first.total(), second.total());
    }

    /// Every byte packs into a counter and comes back: the low eight bits carry the byte and
    /// nothing else does.
    #[test]
    fn every_byte_packs_and_unpacks() {
        for byte in 0u16..=255 {
            let mut t = Table::new();
            t.add(42, byte as u8);
            assert_eq!(t.read(42), Some(byte as u8), "byte {byte} round trips");
            assert_eq!(t.saturated(), 0, "one count is under the ceiling");
        }
    }

    /// A count stops at 255 and the increments it turned away are counted, not lost.
    #[test]
    fn the_ceiling_is_255_and_the_rest_is_counted() {
        let mut t = Table::new();
        for _ in 0..300 {
            t.add(7, 9);
        }
        assert_eq!(t.read(7), Some(9), "the byte survives the ceiling");
        assert_eq!(t.saturated(), 45, "300 increments, 255 kept, 45 turned away");
    }

    /// Two bytes under one pattern are two counters, and the table reads the one that leads.
    #[test]
    fn the_counter_that_leads_is_the_byte_the_cell_reads() {
        let mut t = Table::new();
        for _ in 0..3 {
            t.add(11, 200);
        }
        for _ in 0..5 {
            t.add(11, 100);
        }
        assert_eq!(t.read(11), Some(100), "five beats three");
        assert_eq!(t.read(12), None, "a pattern the table never saw reads nothing");
    }

    /// A window shorter than the width reads nothing, and says so with zeroes rather than a
    /// guess.
    #[test]
    fn a_text_shorter_than_the_width_reads_nothing() {
        let r = measure(b"short", b"short", 1);
        assert_eq!(r.total(), 0, "no window fits");
        assert_eq!(r.right(), 0);
    }
}
