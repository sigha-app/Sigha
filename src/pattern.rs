//! The model: a state in the Eisenstein ring, a pattern in bits, and a readout that is a match
//! or a fallback.
//!
//! [`Pass`] folds a window into a pattern, [`Table`] counts the byte that followed it, and
//! [`measure`] says how often the table is right on a held-out text.
//!
//! The state is three Eisenstein coordinates - six numbers - each folded on its own, and the
//! pattern is all six: twelve bits a coordinate, thirty-six bits.
//!
//! The six ops the state used to run are an identity and not a stack. `s + s·w2·w3` is
//! `s·(1 + w2·w3)`, and the same again with `w4·w5`, so a coordinate closes with two factors
//! and one product instead of six steps.

use std::cell::Cell;

use crate::eis::Eis;

const WIDTH: usize = 16;
/// The most coordinates the state can hold: twelve bits a coordinate, and a `u64` key.
const COORDINATES: usize = 5;
/// How many windows the lane pass takes at once.
const LANES: usize = 4;
/// How many buckets the index spreads the keys over: the key's top twelve bits.
const BUCKETS: usize = 1 << 12;
/// The odd constant the mixed bucket multiplies a key by before it takes the top bits.
const MIX: u64 = 0x9e37_79b9_7f4a_7c15;

/// Which bucket a key lands in: its top twelve bits, or the top twelve of a mixed key.
fn bucket_of(key: u64, mix: bool) -> usize {
    // the key is thirty-six bits, so its own top twelve are a shift of twenty-four; a mixed key
    // is a full word, and its top twelve are a shift of fifty-two
    let word = if mix { key.wrapping_mul(MIX) >> 52 } else { key >> 24 };
    usize::try_from(word).expect("fits")
}

/// The fold: the state back into the box, modulo sixty-one.
///
/// Sixty-one is prime, so the ring it leaves has no zero divisors and a multiplication cannot
/// collapse two states onto one the way sixty-three's did. The remainder comes back centred, in
/// `-30 ..= 30`, which the six-bit box holds without clipping.
fn settle(p: Eis) -> Eis {
    p.divmod(Eis::new(61, 0)).map(|(_, r)| r).unwrap_or(p)
}

/// Six bits a number, two numbers a coordinate: the coordinate's own pattern.
fn pattern(st: &Eis) -> u64 {
    let bits = |x: i64| ((x + 32).clamp(0, 63) as u64) & 0x3f;
    bits(st.a) | bits(st.b) << 6
}

/// What the identity leaves of the six ops: two factors, and a state that is their product.
///
/// `s + s·(w2·w3)` is `s·(1 + w2·w3)`, and then `s + s·(w4·w5)` is `s·(1 + w4·w5)`. So the six
/// ops are one product, and the state never climbs a stack to get there.
#[derive(Clone, Copy, Debug)]
struct Closure {
    first: Eis,
    second: Eis,
}

impl Closure {
    /// The closure of one coordinate's weights, with the one degenerate pair refused.
    ///
    /// `1 + w4·w5` is zero exactly when `w4·w5` is minus one, and then the closure sends every
    /// state to zero: the coordinate would have nothing to say. The identity is what makes that
    /// case visible, so it is refused here instead of showing up as a dead coordinate later.
    fn new(weights: &[Eis; 6], one: Eis) -> Self {
        let first = weights[2].checked_mul(weights[3]).expect("fits");
        let second = weights[4].checked_mul(weights[5]).expect("fits");
        Self {
            first: settle(first.checked_add(one).expect("fits")),
            second: settle(second.checked_add(one).expect("fits")),
        }
    }

    /// Whether the closure sends every state to zero, which is a coordinate with nothing to say.
    fn collapses(&self) -> bool {
        self.first == Eis::ZERO || self.second == Eis::ZERO
    }

    /// The state the closure leaves: one product, and one fold back into the box at the end.
    fn close(&self, s: Eis) -> Eis {
        let first = s.checked_mul(self.first).expect("fits");
        settle(first.checked_mul(self.second).expect("fits"))
    }
}

/// One coordinate's fold: the window's addresses times its own positions, summed raw.
///
/// The modulus is a homomorphism of both the sum and the product, so settling after every token
/// and settling once at the end answer the same number. The raw sum is kept here and settled
/// once by the closure.
fn fold(tokens: &[u32], addr: &[Eis], pos: &[Eis]) -> Eis {
    let mut s = Eis::ZERO;
    for (i, &t) in tokens.iter().enumerate() {
        let term = addr[usize::try_from(t).expect("byte")].checked_mul(pos[i]).expect("fits");
        s = s.checked_add(term).expect("fits");
    }
    s
}

/// The pass: an address table, a position table and a closure a coordinate. The same seed every
/// time, so two runs of the same text give the same patterns.
pub struct Pass {
    addr: Vec<Vec<Eis>>,
    pos: Vec<Vec<Eis>>,
    closures: Vec<Closure>,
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
        let mut draw = || Eis::new(next(), next());
        let grid: Vec<Eis> =
            (0..256i64).map(|i| Eis::new((i / 16 - 8) * 4, (i % 16 - 8) * 4)).collect();
        let mut addr: Vec<Vec<Eis>> = Vec::with_capacity(coordinates);
        let mut pos: Vec<Vec<Eis>> = Vec::with_capacity(coordinates);
        let mut closures: Vec<Closure> = Vec::with_capacity(coordinates);
        for j in 0..coordinates {
            addr.push(if j == 0 { grid.clone() } else { (0..256).map(|_| draw()).collect() });
            pos.push((0..WIDTH * 2).map(|_| draw()).collect());
            let mut weights = [draw(), draw(), draw(), draw(), draw(), draw()];
            let mut closure = Closure::new(&weights, Eis::ONE);
            while closure.collapses() {
                weights[5] = draw();
                closure = Closure::new(&weights, Eis::ONE);
            }
            closures.push(closure);
        }
        Self {
            addr,
            pos,
            closures,
            clipped_numbers: Cell::new(0),
            clipped_windows: Cell::new(0),
        }
    }

    /// One coordinate's state, computed from both ends of the window and met in the middle.
    ///
    /// The fold is a sum, so it splits: the first half and the second half are folded on their
    /// own and added front to back and back to front. The two answers must be the same state -
    /// a debug assert says so, and it is a check on this file rather than on the text, because
    /// the arithmetic is exact and the two directions cannot part.
    fn meet(&self, tokens: &[u32], coordinate: usize) -> Eis {
        let mid = tokens.len() / 2;
        let addr = &self.addr[coordinate];
        let pos = &self.pos[coordinate];
        let front = fold(&tokens[..mid], addr, &pos[..mid]);
        let back = fold(&tokens[mid..], addr, &pos[mid..]);
        let there = self.closures[coordinate].close(front.checked_add(back).expect("fits"));
        let and_back = self.closures[coordinate].close(back.checked_add(front).expect("fits"));
        debug_assert_eq!(there, and_back, "the two directions of a window must meet");
        there
    }

    /// The bytes the identity leaves for a window.
    ///
    /// `x³ + y³ = 0` holds exactly when `y = -u·x` for one of the three cube roots of unity, so
    /// the state names three targets, and each target names the byte whose address times the
    /// last position settles to it. Three candidates instead of a search.
    pub fn identity_candidates(&self, tokens: &[u32]) -> [Option<u8>; 3] {
        let state = self.meet(tokens, 0);
        let pos = self.pos[0][WIDTH - 1];
        let mut out = [None; 3];
        for (slot, unit) in [1u32, 2, 3].into_iter().enumerate() {
            let turned = state.checked_mul(Eis::unit_pow(unit)).expect("fits");
            let target = settle(turned.checked_neg().expect("fits"));
            for (byte, addr) in self.addr[0].iter().enumerate() {
                if settle(addr.checked_mul(pos).expect("fits")) == target {
                    out[slot] = Some(u8::try_from(byte).expect("byte"));
                    break;
                }
            }
        }
        out
    }

    /// Each coordinate's state, settled, for a measurement that wants the numbers themselves.
    pub fn states(&self, tokens: &[u32]) -> Vec<(i64, i64)> {
        (0..self.closures.len().min(COORDINATES))
            .map(|coordinate| {
                let st = self.meet(tokens, coordinate);
                (st.a, st.b)
            })
            .collect()
    }

    /// The raw state a coordinate carries before the modulus, for a measurement of the bound.
    pub fn raw(&self, tokens: &[u32], coordinate: usize) -> (i64, i64) {
        let mid = tokens.len() / 2;
        let addr = &self.addr[coordinate];
        let pos = &self.pos[coordinate];
        let front = fold(&tokens[..mid], addr, &pos[..mid]);
        let back = fold(&tokens[mid..], addr, &pos[mid..]);
        let sum = front.checked_add(back).expect("fits");
        let first = sum.checked_mul(self.closures[coordinate].first).expect("fits");
        let raw = first.checked_mul(self.closures[coordinate].second).expect("fits");
        (raw.a, raw.b)
    }

    /// The pattern a window folds to: every coordinate's twelve bits, side by side.
    ///
    /// The pattern a window folds to: every coordinate's twelve bits, side by side.
    pub fn pattern(&self, tokens: &[u32]) -> u64 {
        let mut out = 0u64;
        let mut clipped = false;
        for coordinate in 0..self.closures.len().min(COORDINATES) {
            let st = self.meet(tokens, coordinate);
            for x in [st.a, st.b] {
                if !(-31..=31).contains(&x) {
                    self.clipped_numbers.set(self.clipped_numbers.get() + 1);
                    clipped = true;
                }
            }
            out |= pattern(&st) << (12 * coordinate as u32);
        }
        if clipped {
            self.clipped_windows.set(self.clipped_windows.get() + 1);
        }
        out
    }

    /// Four windows at once: the lanes sit side by side, so one instruction can take four.
    pub fn pattern_lanes(&self, windows: &[[u32; WIDTH]; LANES]) -> [u64; LANES] {
        let mut out = [0u64; LANES];
        for coordinate in 0..self.closures.len().min(COORDINATES) {
            let mut state = [Eis::ZERO; LANES];
            for i in 0..WIDTH {
                for (lane, window) in windows.iter().enumerate() {
                    let t = usize::try_from(window[i]).expect("byte");
                    let term = self.addr[coordinate][t]
                        .checked_mul(self.pos[coordinate][i])
                        .expect("fits");
                    state[lane] = state[lane].checked_add(term).expect("fits");
                }
            }
            for (lane, st) in state.iter().enumerate() {
                out[lane] |= pattern(&self.closures[coordinate].close(*st)) << (12 * coordinate as u32);
            }
        }
        out
    }

    /// Each coordinate's twelve bits on its own, for a measurement that mixes them itself.
    pub fn lanes(&self, tokens: &[u32]) -> Vec<u64> {
        (0..self.closures.len().min(COORDINATES))
            .map(|coordinate| pattern(&self.meet(tokens, coordinate)))
            .collect()
    }

    /// The numbers the six-bit box clipped.
    pub fn counts(&self) -> (usize, usize) {
        (self.clipped_numbers.get(), self.clipped_windows.get())
    }
}

/// The table: the keys sorted, the counters flat, and a bucket a twelfth of the key.
///
/// A counter is one `u16`: the byte in the low eight bits, the count in the high eight. A cell
/// is a run of counters, and its run is `offsets[i] .. offsets[i + 1]`. The buckets are the
/// key's top twelve bits, so a read lands in one bucket and binary-searches inside it.
#[derive(Default)]
pub struct Table {
    buckets: Vec<u32>,
    keys: Vec<u64>,
    offsets: Vec<u32>,
    slots: Vec<u16>,
    saturated: usize,
    mix: bool,
}

impl Table {
    /// Build the table from the pairs a text gives: one pair a window, bucketed by the key.
    pub fn build(pairs: Vec<(u64, u8)>) -> Self {
        Self::build_with(pairs, false)
    }

    /// The same table, bucketed by a mixed key: the top twelve bits of the key times an odd
    /// constant, so a key whose own top bits repeat lands somewhere else.
    pub fn build_mixed(pairs: Vec<(u64, u8)>) -> Self {
        Self::build_with(pairs, true)
    }

    fn build_with(mut pairs: Vec<(u64, u8)>, mix: bool) -> Self {
        pairs.sort_by_key(|p| (bucket_of(p.0, mix), p.0));
        let mut keys: Vec<u64> = Vec::new();
        let mut offsets: Vec<u32> = Vec::new();
        let mut slots: Vec<u16> = Vec::new();
        let mut saturated = 0usize;
        let mut i = 0;
        while i < pairs.len() {
            let key = pairs[i].0;
            let mut run: Vec<(u8, u16)> = Vec::new();
            let mut j = i;
            while j < pairs.len() && pairs[j].0 == key {
                let byte = pairs[j].1;
                match run.iter_mut().find(|e| e.0 == byte) {
                    Some(e) => {
                        if e.1 == 255 {
                            saturated += 1;
                        } else {
                            e.1 += 1;
                        }
                    }
                    None => run.push((byte, 1)),
                }
                j += 1;
            }
            keys.push(key);
            offsets.push(slots.len() as u32);
            for (byte, count) in run {
                slots.push(count << 8 | u16::from(byte));
            }
            i = j;
        }
        offsets.push(slots.len() as u32);

        let mut buckets = vec![0u32; BUCKETS + 1];
        for key in &keys {
            buckets[bucket_of(*key, mix) + 1] += 1;
        }
        for b in 1..=BUCKETS {
            buckets[b] += buckets[b - 1];
        }

        buckets.shrink_to_fit();
        keys.shrink_to_fit();
        offsets.shrink_to_fit();
        slots.shrink_to_fit();

        Self { buckets, keys, offsets, slots, saturated, mix }
    }

    /// The byte the cell's counters favour, or `None` for a key the table never saw.
    pub fn read(&self, key: u64) -> Option<u8> {
        self.read_evidence(key).map(|(byte, _, _)| byte)
    }

    /// The byte and the witness it rests on, built on request and never on the read path.
    pub fn read_with_witness(&self, key: u64) -> Option<(u8, Witness)> {
        let bucket = bucket_of(key, self.mix);
        let start = self.buckets[bucket] as usize;
        let end = self.buckets[bucket + 1] as usize;
        let at = self.keys[start..end].binary_search(&key).ok()? + start;
        let from = self.offsets[at] as usize;
        let mut counters: Vec<(u8, u16)> = Vec::new();
        let mut total = 0u16;
        for slot in &self.slots[from..self.offsets[at + 1] as usize] {
            let count = *slot >> 8;
            counters.push(((*slot & 0xff) as u8, count));
            total = total.saturating_add(count);
        }
        let mut order: Vec<u16> = (0..counters.len() as u16).collect();
        order.sort_by_key(|i| std::cmp::Reverse(counters[usize::from(*i)].1));
        let value = counters[usize::from(order[0])].0;
        Some((value, Witness { key, counters, order, total }))
    }

    /// The byte, the count that won, and the count the cell holds: what the answer rests on.
    pub fn read_evidence(&self, key: u64) -> Option<(u8, u16, u16)> {
        let bucket = bucket_of(key, self.mix);
        let start = self.buckets[bucket] as usize;
        let end = self.buckets[bucket + 1] as usize;
        let at = self.keys[start..end].binary_search(&key).ok()? + start;
        let from = self.offsets[at] as usize;
        let mut best = (0u16, 0u8);
        let mut total = 0u16;
        for slot in &self.slots[from..self.offsets[at + 1] as usize] {
            let count = *slot >> 8;
            total = total.saturating_add(count);
            if count > best.0 {
                best = (count, (*slot & 0xff) as u8);
            }
        }
        Some((best.1, best.0, total))
    }

    /// The bucket starts: `BUCKETS + 1` of them, so a bucket is a slice of the keys.
    pub fn buckets(&self) -> &[u32] {
        &self.buckets
    }

    /// How many cells the table holds.
    pub fn len(&self) -> usize {
        self.keys.len()
    }

    /// Whether the table holds nothing.
    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    /// How many (cell, byte) counters the table holds.
    pub fn entries(&self) -> usize {
        self.slots.len()
    }

    /// How many increments the 255 ceiling turned away.
    pub fn saturated(&self) -> usize {
        self.saturated
    }

    /// The bytes the table occupies: the buckets, the keys, the offsets, and the counters.
    pub fn bytes(&self) -> usize {
        self.buckets.capacity() * 4
            + self.keys.capacity() * 8
            + self.offsets.capacity() * 4
            + self.slots.capacity() * 2
    }
}

/// What a read rested on: the key, the cell's counters, and the order they were read in.
///
/// The order is the triangulation: every counter once, and never an increase, so its head is
/// the largest and the walk over it says the maximum was found rather than guessed. The total
/// is the cell's own sum, so a witness carries its own check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    /// The key the cell belongs to.
    pub key: u64,
    /// The byte and the count, one pair a counter.
    pub counters: Vec<(u8, u16)>,
    /// The counters by count, largest first: the order the answer was taken from.
    pub order: Vec<u16>,
    /// The sum of the counters.
    pub total: u16,
}

impl Witness {
    /// The bytes this witness occupies: the key, the pairs, the order, and the total.
    pub fn bytes(&self) -> usize {
        8 + self.counters.len() * 3 + self.order.len() * 2 + 2
    }
}

/// Whether a value is the one its witness says it is.
///
/// The check never looks at the table: it is the witness against itself, and it costs the
/// witness's length and nothing else.
pub fn verify(value: u8, witness: &Witness) -> bool {
    let len = witness.counters.len();
    if len == 0 || witness.order.len() != len {
        return false;
    }
    let mut seen = [false; 256];
    let mut total = 0u16;
    for (byte, count) in &witness.counters {
        if *count == 0 || seen[usize::from(*byte)] {
            return false;
        }
        seen[usize::from(*byte)] = true;
        total = total.saturating_add(*count);
    }
    if total != witness.total {
        return false;
    }
    let mut covered = [false; 256];
    let mut previous = u16::MAX;
    for index in &witness.order {
        let at = usize::from(*index);
        if at >= len || covered[at] {
            return false;
        }
        covered[at] = true;
        let count = witness.counters[at].1;
        if count > previous {
            return false;
        }
        previous = count;
    }
    value == witness.counters[usize::from(witness.order[0])].0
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
    /// Windows the evidence was too weak to answer, so the model said so.
    pub unknown: usize,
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
        self.exact + self.fallback + self.unknown
    }
    /// Windows the model answered at all.
    pub fn answered(&self) -> usize {
        self.exact + self.fallback
    }
}

/// Measure the model on a held-out text: build the table from `train`, then answer every
/// window of `test` - the pattern's own counters where the pattern is known, and the most
/// common byte where it is not.
pub fn measure(train: &[u8], test: &[u8], coordinates: usize) -> Report {
    let pass = Pass::new(coordinates);
    let windows = |data: &[u8]| -> Vec<(Vec<u32>, u8)> {
        (0..data.len().saturating_sub(WIDTH))
            .map(|start| {
                let tokens = data[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
                (tokens, data[start + WIDTH])
            })
            .collect()
    };

    let seen = windows(train);
    let mut pairs: Vec<(u64, u8)> = Vec::with_capacity(seen.len());
    for (tokens, target) in &seen {
        pairs.push((pass.pattern(tokens), *target));
    }
    let table = Table::build(pairs);

    let mut tally = [0usize; 256];
    for (tokens, _) in &seen {
        tally[*tokens.last().expect("tokens") as usize] += 1;
    }
    let common = tally
        .iter()
        .enumerate()
        .fold((0usize, 0usize), |acc, (i, &n)| if n > acc.1 { (i, n) } else { acc })
        .0;

    let mut report = Report { saturated: table.saturated(), bytes: table.bytes(), ..Report::default() };
    for (tokens, target) in &windows(test) {
        let key = pass.pattern(tokens);
        match table.read(key) {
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
    let (clipped_numbers, clipped_windows) = pass.counts();
    report.clipped_numbers = clipped_numbers;
    report.clipped_windows = clipped_windows;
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
            let t = Table::build(vec![(42, byte as u8)]);
            assert_eq!(t.read(42), Some(byte as u8), "byte {byte} round trips");
            assert_eq!(t.saturated(), 0, "one count is under the ceiling");
        }
    }

    /// A count stops at 255 and the increments it turned away are counted, not lost.
    #[test]
    fn the_ceiling_is_255_and_the_rest_is_counted() {
        let t = Table::build(vec![(7, 9); 300]);
        assert_eq!(t.read(7), Some(9), "the byte survives the ceiling");
        assert_eq!(t.entries(), 1, "one key, one byte, one counter");
        assert_eq!(t.saturated(), 45, "300 increments, 255 kept, 45 turned away");
    }

    /// Two bytes under one pattern are two counters, and the table reads the one that leads.
    #[test]
    fn the_counter_that_leads_is_the_byte_the_cell_reads() {
        let mut pairs = vec![(11u64, 200u8); 3];
        pairs.extend(std::iter::repeat_n((11u64, 100u8), 5));
        let t = Table::build(pairs);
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
