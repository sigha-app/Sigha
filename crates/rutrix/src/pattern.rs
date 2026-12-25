//! The model: a state in the Eisenstein ring, a pattern in bits, and a readout that is a match
//! or a fallback.
//!
//! [`crate::pattern::Pass`] folds a window into a pattern, [`crate::pattern::Table`] counts the
//! byte that followed it, and [`crate::pattern::measure`] says how often the table is right on a
//! held-out text.
//!
//! The state is three Eisenstein coordinates - six numbers - each folded on its own, and the
//! pattern is all six: twelve bits a coordinate, thirty-six bits.
//!
//! The six ops the state used to run are an identity and not a stack. `s + s·w2·w3` is
//! `s·(1 + w2·w3)`, and the same again with `w4·w5`, so a coordinate closes with two factors
//! and one product instead of six steps.

use std::cell::Cell;
use std::collections::HashMap;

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
    // a key wider than the thirty-six bits of the pass is a state a layer wrote, and its own
    // bits are not the pass's, so it is mixed into a bucket like a full word
    let word = if mix || key >> 36 != 0 { key.wrapping_mul(MIX) >> 52 } else { key >> 24 };
    usize::try_from(word).expect("fits")
}

/// The fold: the state back into the box, modulo sixty-one.
///
/// Sixty-one is prime, so the ring it leaves has no zero divisors and a multiplication cannot
/// collapse two states onto one the way sixty-three's did. The remainder comes back centred, in
/// `-30 ..= 30`, which the six-bit box holds without clipping.
pub(crate) fn settle(p: Eis) -> Eis {
    p.divmod(Eis::new(61, 0)).map(|(_, r)| r).unwrap_or(p)
}

/// Six bits a number, two numbers a coordinate: the coordinate's own pattern.
pub(crate) fn pattern(st: &Eis) -> u64 {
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

/// `value` times a signed power of two: a shift, and a sign, and no multiply.
fn shift(value: i64, weight: i64) -> i64 {
    let magnitude = value << weight.unsigned_abs().trailing_zeros();
    if weight < 0 { -magnitude } else { magnitude }
}

/// `a` times a weight whose two coefficients are signed powers of two: shifts and sums.
fn mul_shift(a: Eis, weight: Eis) -> Eis {
    Eis {
        a: shift(a.a, weight.a).wrapping_sub(shift(a.b, weight.b)),
        b: shift(a.a, weight.b).wrapping_add(shift(a.b, weight.a)).wrapping_sub(shift(a.b, weight.b)),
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

/// The tables and the two closure weights of each coordinate, as a measurement takes them.
pub type Parts = (Vec<Vec<Eis>>, Vec<Vec<Eis>>, Vec<(Eis, Eis)>);

/// The pass: an address table, a position table and a closure a coordinate. The same seed every
/// time, so two runs of the same text give the same patterns.
pub struct Pass {
    addr: Vec<Vec<Eis>>,
    pos: Vec<Vec<Eis>>,
    closures: Vec<Closure>,
    shifts: bool,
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
            shifts: false,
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
        let front = self.fold(&tokens[..mid], coordinate, 0);
        let back = self.fold(&tokens[mid..], coordinate, mid);
        let closure = self.closures[coordinate];
        let there = self.close(closure, front.checked_add(back).expect("fits"));
        let and_back = self.close(closure, back.checked_add(front).expect("fits"));
        debug_assert_eq!(there, and_back, "the two directions of a window must meet");
        there
    }

    /// The pass with room for a window of `window` bytes, so a ladder may read longer than the
    /// sixteen the pass was drawn for. The seed and the order of the draws are the same, but a
    /// longer position table takes more of them, so this pass is its own pass.
    pub fn wide(coordinates: usize, window: usize) -> Self {
        let mut seed = 7u64;
        let mut next = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) as i64
        };
        let mut signed_power = || {
            let bits = next();
            let sign = if bits & 1 == 0 { 1 } else { -1 };
            let exponent = u32::try_from((bits >> 1) % 6).expect("six exponents");
            sign * (1i64 << exponent)
        };
        let mut draw = || Eis::new(signed_power(), signed_power());
        let grid: Vec<Eis> = (0..256i64)
            .map(|i| {
                let a = (1i64 << ((i / 16) % 6)) * if (i / 16) % 2 == 0 { 1 } else { -1 };
                let b = (1i64 << ((i % 16) % 6)) * if (i % 16) % 2 == 0 { 1 } else { -1 };
                Eis::new(a, b)
            })
            .collect();
        let mut addr: Vec<Vec<Eis>> = Vec::with_capacity(coordinates);
        let mut pos: Vec<Vec<Eis>> = Vec::with_capacity(coordinates);
        let mut closures: Vec<Closure> = Vec::with_capacity(coordinates);
        for j in 0..coordinates {
            addr.push(if j == 0 { grid.clone() } else { (0..256).map(|_| draw()).collect() });
            pos.push((0..window).map(|_| draw()).collect());
            let mut closure = Closure { first: draw(), second: draw() };
            while closure.collapses() {
                closure = Closure { first: draw(), second: draw() };
            }
            closures.push(closure);
        }
        Self { addr, pos, closures, shifts: true, clipped_numbers: Cell::new(0), clipped_windows: Cell::new(0) }
    }

    /// The pass with every weight a signed power of two, so its arithmetic is shifts and sums.
    ///
    /// A weight that is a power of two multiplies by a shift, and a sum of shifted numbers is a
    /// sum: the pass keeps no product of two arbitrary numbers anywhere. The address grid and the
    /// closure are drawn the same way, so the whole pass is a shift and an add a token.
    pub fn binary(coordinates: usize) -> Self {
        let mut seed = 7u64;
        let mut next = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) as i64
        };
        let mut signed_power = || {
            let bits = next();
            let sign = if bits & 1 == 0 { 1 } else { -1 };
            let exponent = u32::try_from((bits >> 1) % 6).expect("six exponents");
            sign * (1i64 << exponent)
        };
        let mut draw = || Eis::new(signed_power(), signed_power());
        let grid: Vec<Eis> = (0..256i64)
            .map(|i| {
                let a = (1i64 << ((i / 16) % 6)) * if (i / 16) % 2 == 0 { 1 } else { -1 };
                let b = (1i64 << ((i % 16) % 6)) * if (i % 16) % 2 == 0 { 1 } else { -1 };
                Eis::new(a, b)
            })
            .collect();
        let mut addr: Vec<Vec<Eis>> = Vec::with_capacity(coordinates);
        let mut pos: Vec<Vec<Eis>> = Vec::with_capacity(coordinates);
        let mut closures: Vec<Closure> = Vec::with_capacity(coordinates);
        for j in 0..coordinates {
            addr.push(if j == 0 { grid.clone() } else { (0..256).map(|_| draw()).collect() });
            pos.push((0..WIDTH * 2).map(|_| draw()).collect());
            let mut closure = Closure { first: draw(), second: draw() };
            while closure.collapses() {
                closure = Closure { first: draw(), second: draw() };
            }
            closures.push(closure);
        }
        Self {
            addr,
            pos,
            closures,
            shifts: true,
            clipped_numbers: Cell::new(0),
            clipped_windows: Cell::new(0),
        }
    }

    /// The same power-of-two weights, multiplied rather than shifted: the measurement that says
    /// what the shift is worth.
    pub fn binary_multiply(coordinates: usize) -> Self {
        Self { shifts: false, ..Self::binary(coordinates) }
    }

    /// Whether every weight in the pass is a signed power of two, which is what makes its
    /// arithmetic shifts and sums instead of products.
    pub fn weights_are_powers_of_two(&self) -> bool {
        let power = |value: i64| value != 0 && value.unsigned_abs().is_power_of_two();
        self.addr.iter().flatten().chain(self.pos.iter().flatten()).all(|e| power(e.a) && power(e.b))
            && self.closures.iter().all(|c| power(c.first.a) && power(c.first.b) && power(c.second.a) && power(c.second.b))
    }

    /// The tables and closures, so a measurement can rebuild this pass as a circuit.
    pub fn parts(&self) -> Parts {
        (self.addr.clone(), self.pos.clone(), self.closures.iter().map(|c| (c.first, c.second)).collect())
    }

    /// The pattern of a state a caller has already summed.
    pub fn pattern_from_states(&self, states: &[Eis]) -> u64 {
        let mut out = 0u64;
        for (coordinate, sum) in states.iter().enumerate().take(self.closures.len().min(COORDINATES)) {
            let st = self.close(self.closures[coordinate], *sum);
            out |= pattern(&st) << (12 * coordinate as u32);
        }
        out
    }

    /// The pattern of a window whose positions start at `offset`, so a long window carries the
    /// shorter ones at its end.
    pub fn pattern_at(&self, tokens: &[u32], offset: usize) -> u64 {
        let mut out = 0u64;
        for coordinate in 0..self.closures.len().min(COORDINATES) {
            let mut sum = Eis::ZERO;
            for (i, &t) in tokens.iter().enumerate() {
                let term = self.term(coordinate, usize::try_from(t).expect("byte"), offset + i);
                sum = sum.checked_add(term).expect("fits");
            }
            let st = self.close(self.closures[coordinate], sum);
            out |= pattern(&st) << (12 * coordinate as u32);
        }
        out
    }

    /// The running fold of a window, one entry a prefix: `sums[i]` is the fold of `tokens[..i]`.
    ///
    /// The fold is a sum, so a suffix's fold is the whole minus the prefix before it, and every
    /// length of a window comes out of one pass.
    pub fn prefix_folds(&self, tokens: &[u32], coordinate: usize) -> Vec<Eis> {
        let mut sums = Vec::with_capacity(tokens.len() + 1);
        let mut running = Eis::ZERO;
        sums.push(running);
        for (i, &t) in tokens.iter().enumerate() {
            let term = self.term(coordinate, usize::try_from(t).expect("byte"), i);
            running = running.checked_add(term).expect("fits");
            sums.push(running);
        }
        sums
    }

    /// The running folds of every coordinate, at the offsets the ladder asks for, in one pass.
    pub fn prefix_all(&self, tokens: &[u32], lengths: &[usize]) -> Prefix {
        let whole = tokens.len().min(MAX_WINDOW);
        let mut prefix = Prefix { sums: [[Eis::ZERO; MAX_LEVELS + 1]; COORDINATES], at: [0; MAX_LEVELS + 1], count: 1 };
        prefix.at[0] = whole;
        for length in lengths.iter().take(MAX_LEVELS) {
            prefix.at[prefix.count] = whole - (*length).min(whole);
            prefix.count += 1;
        }
        for coordinate in 0..self.closures.len().min(COORDINATES) {
            let mut running = Eis::ZERO;
            for (i, &t) in tokens.iter().take(whole).enumerate() {
                let term = self.term(coordinate, usize::try_from(t).expect("byte"), i);
                running = running.checked_add(term).expect("fits");
                for slot in 0..prefix.count {
                    if prefix.at[slot] == i + 1 {
                        prefix.sums[coordinate][slot] = running;
                    }
                }
            }
        }
        prefix
    }

    /// The pattern of the level whose start the prefix holds at `slot`.
    pub fn pattern_of_level(&self, prefix: &Prefix, slot: usize) -> u64 {
        let mut out = 0u64;
        for coordinate in 0..self.closures.len().min(COORDINATES) {
            let whole = prefix.sums[coordinate][0];
            let before = prefix.sums[coordinate][slot + 1];
            let sum = whole.checked_sub(before).expect("fits");
            let st = self.close(self.closures[coordinate], sum);
            out |= pattern(&st) << (12 * coordinate as u32);
        }
        out
    }

    /// The pattern of a suffix of a window from its running folds: the whole less the prefix.
    pub fn pattern_suffix(&self, sums: &[Vec<Eis>], length: usize) -> u64 {
        let whole = sums.first().map_or(0, Vec::len).saturating_sub(1);
        let mut out = 0u64;
        for (coordinate, running) in sums.iter().enumerate().take(self.closures.len().min(COORDINATES)) {
            let total = running[whole];
            let before = running[whole - length];
            let sum = total.checked_sub(before).expect("fits");
            let st = self.close(self.closures[coordinate], sum);
            out |= pattern(&st) << (12 * coordinate as u32);
        }
        out
    }

    /// One token's term: the address times the position, shifted when the weights are powers of
    /// two and multiplied when they are not.
    fn term(&self, coordinate: usize, token: usize, i: usize) -> Eis {
        let address = self.addr[coordinate][token];
        let position = self.pos[coordinate][i];
        if self.shifts {
            mul_shift(address, position)
        } else {
            address.checked_mul(position).expect("fits")
        }
    }

    /// One coordinate's fold over a run of tokens, starting at `offset`.
    fn fold(&self, tokens: &[u32], coordinate: usize, offset: usize) -> Eis {
        let mut sum = Eis::ZERO;
        for (i, &t) in tokens.iter().enumerate() {
            let term = self.term(coordinate, usize::try_from(t).expect("byte"), offset + i);
            sum = sum.checked_add(term).expect("fits");
        }
        sum
    }

    /// The closure, shifted or multiplied.
    fn close(&self, closure: Closure, state: Eis) -> Eis {
        if self.shifts {
            settle(mul_shift(mul_shift(state, closure.first), closure.second))
        } else {
            closure.close(state)
        }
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
                    let term = self.term(coordinate, t, i);
                    state[lane] = state[lane].checked_add(term).expect("fits");
                }
            }
            for (lane, st) in state.iter().enumerate() {
                out[lane] |= pattern(&self.close(self.closures[coordinate], *st)) << (12 * coordinate as u32);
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

/// An order-sensitive key: the bytes folded one after another, each turning the last.
///
/// The algebraic key is a sum, and a sum forgets the order. This one does not: every byte
/// multiplies the running word and then turns it, so moving one byte changes every bit after it.
pub fn hash_key(tokens: &[u32]) -> u64 {
    let mut word = 0xcbf2_9ce4_8422_2325u64;
    for token in tokens {
        word ^= u64::from(*token) & 0xff;
        word = word.wrapping_mul(0x0000_0100_0000_01b3);
        word = word.rotate_left(9);
    }
    word & 0x0000_000f_ffff_ffff
}

/// The longest window the pass folds, and the room a prefix of one takes.
pub const MAX_WINDOW: usize = 128;

/// The running folds of a window at the points a ladder needs, a coordinate a row.
pub struct Prefix {
    sums: [[Eis; MAX_LEVELS + 1]; COORDINATES],
    at: [usize; MAX_LEVELS + 1],
    count: usize,
}

/// The most lengths a ladder may hold.
pub const MAX_LEVELS: usize = 8;

/// Where an answer came from: the window length that gave it, or zero for the general majority.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Level {
    /// The window length whose table answered, and zero when none did.
    pub length: usize,
    /// The key that answered, and zero for the majority.
    pub key: u64,
    /// The cell's observations, and zero for the majority.
    pub cell: u16,
    /// The count behind the byte.
    pub top: u16,
}

/// Tables of several window lengths, longest first.
///
/// A long window is a rare key and a sharp answer; a short one is a common key and a blunt
/// answer. The ladder reads the longest table that has a cell with enough evidence, and falls
/// through to the next length, and answers with the general majority when every table is empty.
///
/// **Not the reference.** [`crate::reference`] is: three letters, two, one, then the unigram,
/// which is 3.2386 bits a character. This shape with `[32, 16, 8, 4, 2]` over the bytes is
/// 3.7800 bits a character on the same corpus, so a number taken from it is a number about this
/// shape and not about the ladder the model is compared to.
pub struct Ladder {
    pass: Pass,
    lengths: Vec<usize>,
    tables: Vec<Table>,
    /// One history a table, in the same order: `history[i]` is `tables[i]`'s
    /// cells, keyed by the same key. Empty unless the ladder was built by
    /// `build_with_history`, so the plain path pays nothing for it.
    history: Vec<HashMap<u64, History>>,
    /// Whether a read composes the cell's history into the key. Off unless the
    /// ladder was built by `build_keyed`, so the plain path is untouched.
    keyed: bool,
    common: u8,
    ratio: f64,
    min_top: u16,
    hashed: bool,
}

impl Ladder {
    /// Build one table a length, from a training text, and find the byte it carries most.
    pub fn build(train: &[u8], pass: Pass, lengths: &[usize]) -> Self {
        let longest = lengths.first().copied().unwrap_or(WIDTH).max(1);
        let mut tables = Vec::with_capacity(lengths.len());
        for &length in lengths {
            let mut pairs: Vec<(u64, u8)> = Vec::new();
            for start in 0..train.len().saturating_sub(length) {
                let tokens: Vec<u32> = train[start..start + length].iter().map(|b| u32::from(*b)).collect();
                // every length sits at the end of the longest window, so one pass over the
                // longest answers them all
                pairs.push((pass.pattern_at(&tokens, longest - length), train[start + length]));
            }
            tables.push(Table::build(pairs));
        }
        let mut tally = [0usize; 256];
        for byte in train {
            tally[usize::from(*byte)] += 1;
        }
        let common = tally
            .iter()
            .enumerate()
            .fold((0usize, 0usize), |acc, (i, &n)| if n > acc.1 { (i, n) } else { acc })
            .0 as u8;
        Self { pass, lengths: lengths.to_vec(), tables, history: Vec::new(), keyed: false, common, ratio: 0.75, min_top: 1, hashed: false }
    }

    /// The same ladder, with each cell's history counted as it is built.
    ///
    /// The walk is in order, which is what the counting needs: a cell's answer
    /// can only be compared with the byte that follows it if the cell is read
    /// before that byte is counted into it. `Table::build` sorts its pairs and
    /// so cannot answer that question; this walks the text a second time, keeps
    /// the counts it has seen so far, and stamps every read with `pass`.
    pub fn build_with_history(train: &[u8], pass: Pass, lengths: &[usize], pass_index: u16) -> Self {
        let history = histories(train, &pass, lengths, pass_index);
        let mut ladder = Self::build(train, pass, lengths);
        ladder.history = history;
        ladder
    }

    /// The same ladder with every cell's history composed into its key.
    ///
    /// The history is counted first, in order, and then the tables are rebuilt
    /// from the same text with `keyed_by_history` applied to every pair: a
    /// rarely-read pattern and a well-read one become two cells, each counted on
    /// its own. A read composes the same way, so the key a read looks for is the
    /// key the pair was counted under.
    pub fn build_keyed(train: &[u8], pass: Pass, lengths: &[usize], pass_index: u16) -> Self {
        let history = histories(train, &pass, lengths, pass_index);
        let longest = lengths.first().copied().unwrap_or(WIDTH).max(1);
        let mut tables = Vec::with_capacity(lengths.len());
        for (at, &length) in lengths.iter().enumerate() {
            let mut pairs: Vec<(u64, u8)> = Vec::new();
            for start in 0..train.len().saturating_sub(length) {
                let tokens: Vec<u32> = train[start..start + length].iter().map(|b| u32::from(*b)).collect();
                let key = pass.pattern_at(&tokens, longest - length);
                let cell = history[at].get(&key).copied().unwrap_or_default();
                pairs.push((keyed_by_history(key, &cell), train[start + length]));
            }
            tables.push(Table::build(pairs));
        }
        let mut tally = [0usize; 256];
        for byte in train {
            tally[usize::from(*byte)] += 1;
        }
        let common = tally
            .iter()
            .enumerate()
            .fold((0usize, 0usize), |acc, (i, &n)| if n > acc.1 { (i, n) } else { acc })
            .0 as u8;
        Self {
            pass,
            lengths: lengths.to_vec(),
            tables,
            history,
            keyed: true,
            common,
            ratio: 0.75,
            min_top: 1,
            hashed: false,
        }
    }

    /// One history a table, keyed the way the table's cells are keyed.
    pub fn history(&self) -> &[HashMap<u64, History>] {
        &self.history
    }

    /// The same levels, counted again on the hash of each window.
    pub fn rebuild_hashed(&mut self, train: &[u8]) {
        self.tables.clear();
        for &length in &self.lengths {
            let mut pairs: Vec<(u64, u8)> = Vec::new();
            for start in 0..train.len().saturating_sub(length) {
                let tokens: Vec<u32> = train[start..start + length].iter().map(|b| u32::from(*b)).collect();
                pairs.push((hash_key(&tokens), train[start + length]));
            }
            self.tables.push(Table::build(pairs));
        }
        self.hashed = true;
    }

    /// The answer, and the level it came from.
    pub fn read(&self, tokens: &[u32]) -> (u8, Level) {
        // one pass over the window: every length is a suffix of it, and a suffix's fold is the
        // whole less the prefix before it
        let prefix = self.pass.prefix_all(tokens, &self.lengths);
        for (slot, (length, table)) in self.lengths.iter().zip(self.tables.iter()).enumerate() {
            if tokens.len() < *length {
                continue;
            }
            let mut key = if self.hashed {
                hash_key(&tokens[tokens.len() - *length..])
            } else {
                self.pass.pattern_of_level(&prefix, slot)
            };
            if self.keyed {
                let cell = self.history.get(slot).and_then(|h| h.get(&key)).copied().unwrap_or_default();
                key = keyed_by_history(key, &cell);
            }
            if let Some((byte, top, cell)) = table.read_evidence(key)
                && top >= self.min_top
                && f64::from(top) / f64::from(cell.max(1)) >= self.ratio
            {
                return (byte, Level { length: *length, key, cell, top });
            }
        }
        (self.common, Level { length: 0, key: 0, cell: 0, top: 0 })
    }

    /// Read the levels by an order-sensitive hash of the window instead of the pass's key.
    pub fn with_hash(mut self) -> Self {
        self.hashed = true;
        self
    }

    /// The share of a cell the top byte must carry before the level answers.
    pub fn with_ratio(mut self, ratio: f64) -> Self {
        self.ratio = ratio;
        self
    }

    /// The fewest observations a cell must carry before the level answers.
    pub fn with_min_top(mut self, min_top: u16) -> Self {
        self.min_top = min_top;
        self
    }

    /// The answer as a flat mean of the levels' distributions, in integers.
    pub fn read_mean(&self, tokens: &[u32], present_only: bool) -> (u8, Level) {
        let prefix = self.pass.prefix_all(tokens, &self.lengths);
        let mut cells: Vec<(&[u16], u64)> = Vec::new();
        let mut last = Level { length: 0, key: 0, cell: 0, top: 0 };
        for (slot, (length, table)) in self.lengths.iter().zip(self.tables.iter()).enumerate() {
            if tokens.len() < *length {
                continue;
            }
            let key = if self.hashed {
                hash_key(&tokens[tokens.len() - *length..])
            } else {
                self.pass.pattern_of_level(&prefix, slot)
            };
            let Some(cell) = table.cell(key) else { continue };
            let total: u64 = cell.iter().map(|c| u64::from(*c >> 8)).sum();
            if total == 0 {
                continue;
            }
            cells.push((cell, total));
            last = Level { length: *length, key, cell: 0, top: 0 };
        }
        if cells.is_empty() {
            return (self.common, Level { length: 0, key: 0, cell: 0, top: 0 });
        }
        let missing = if present_only { 0 } else { self.lengths.len().saturating_sub(cells.len()) };
        let mut best = (0u64, self.common);
        for byte in 0..256u16 {
            let mut score = 0u64;
            for (cell, total) in &cells {
                let count: u64 = cell
                    .iter()
                    .filter(|c| (*c & 0xff) == byte)
                    .map(|c| u64::from(*c >> 8))
                    .sum();
                score += count.saturating_mul(1_000_000 / (*total).max(1));
            }
            if u16::from(self.common) == byte {
                score += (missing as u64) * 1_000_000;
            }
            if score > best.0 {
                best = (score, byte as u8);
            }
        }
        (best.1, last)
    }

    /// The answer by composition: the longest window's key, or, when that key is unknown, the
    /// two halves of the window each looked up, and the answer only when they name the same
    /// byte. No blend, no average: a cell answers or it does not, and two cells that disagree
    /// say nothing between them.
    pub fn read_composed(&self, tokens: &[u32]) -> (u8, Level, bool) {
        let prefix = self.pass.prefix_all(tokens, &self.lengths);
        let whole = tokens.len().min(MAX_WINDOW);
        for (slot, (length, table)) in self.lengths.iter().zip(self.tables.iter()).enumerate() {
            if tokens.len() < *length {
                continue;
            }
            let key = self.pass.pattern_of_level(&prefix, slot);
            if let Some((byte, top, cell)) = table.read_evidence(key) {
                return (byte, Level { length: *length, key, cell, top }, false);
            }
            // the halves: the same length halved, both looked up in that length's table
            let half = length / 2;
            if let Some(side) = self.lengths.iter().position(|l| *l == half) {
                let half_table = &self.tables[side];
                let first = &tokens[whole - *length..whole - half];
                let second = &tokens[whole - half..];
                // the half table was counted with its positions at the end of the longest
                // window, so the halves are read the same way
                let longest = self.lengths.first().copied().unwrap_or(*length);
                let offset = longest.saturating_sub(half);
                let a = half_table.read_evidence(self.pass.pattern_at(first, offset));
                let b = half_table.read_evidence(self.pass.pattern_at(second, offset));
                if let (Some((left, _, _)), Some((right, _, _))) = (a, b)
                    && left == right
                {
                    return (left, Level { length: *length, key, cell: 0, top: 0 }, true);
                }
            }
        }
        (self.common, Level { length: 0, key: 0, cell: 0, top: 0 }, false)
    }

    /// The answer with the cells mixed: at every level the `k` nearest cells are blended by how
    /// much of the key they share, and the level answers from the blend.
    pub fn read_mix(&self, tokens: &[u32], k: usize) -> (u8, Level, [u32; 6]) {
        let prefix = self.pass.prefix_all(tokens, &self.lengths);
        for (slot, (length, table)) in self.lengths.iter().zip(self.tables.iter()).enumerate() {
            if tokens.len() < *length {
                continue;
            }
            let key = self.pass.pattern_of_level(&prefix, slot);
            // a level answers only when it has seen this very key: a neighbouring key is not a
            // neighbouring meaning, and blending on one answers a window the table never met
            if table.read_evidence(key).is_none() {
                continue;
            }
            let nearest = table.nearest(key, k);
            let (byte, summary) = mix_of(table, &nearest);
            let cell = nearest.iter().map(|(at, _)| u16::try_from(*at).unwrap_or(0)).max().unwrap_or(0);
            return (byte, Level { length: *length, key, cell, top: 0 }, summary);
        }
        (self.common, Level { length: 0, key: 0, cell: 0, top: 0 }, [0; 6])
    }

    /// The tables, longest first, for a measurement that wants their sizes.
    pub fn tables(&self) -> &[Table] {
        &self.tables
    }

    /// The lengths, longest first.
    pub fn lengths(&self) -> &[usize] {
        &self.lengths
    }

    /// The byte the training text carries most.
    pub fn common(&self) -> u8 {
        self.common
    }
}

/// The history of every cell in every table a ladder holds, counted in order.
///
/// A cell costs about twenty bytes in the table it lives in and six beside it,
/// so what this counts is not what limits the size: a corpus of several
/// megabytes is where the table itself stops fitting in a gigabyte, and the
/// lever there is `Table`'s cell - a sixty-four-bit key holding a thirty-six-bit
/// pattern, and a thirty-two-bit offset - not this walk.
///
/// The walk counts in a vector indexed by the cell's own number, and that
/// vector is transient: it is sized by the table, it dies when the window is
/// done, and it is never handed back. What a caller keeps is the map, one a
/// window, keyed by the cell's u64, so a budget for a built ladder is the
/// table plus that map, and not the walk.
///
/// Measured on a release build over Gutenberg text, eight lengths from 8 down
/// to 1 under `Pass::binary(2)`: the ladder with the history holds 39 MB at
/// 394 KB of text and 81 MB at a megabyte, against 23 MB and 44 MB for the
/// same ladder built without it. The map is a real part of that - sixteen of
/// the thirty-nine megabytes at the smaller corpus - and the tables are the
/// rest. In both cases the peak equals what is held afterwards, so the
/// counting does not rise above what stays.
///
/// For each window: the cell's answer is what its counters say at that moment,
/// the read is a hit when that answer is the byte that follows, and only then is
/// the byte counted into the cell. Counting first and comparing after would
/// score every cell against its own final answer, which is the one answer it
/// cannot have had at the time.
fn histories(train: &[u8], pass: &Pass, lengths: &[usize], pass_index: u16) -> Vec<HashMap<u64, History>> {
    let longest = lengths.first().copied().unwrap_or(WIDTH).max(1);
    let mut out = Vec::with_capacity(lengths.len());
    for &length in lengths {
        // The table first, so the running counts can be held by cell number
        // instead of by key: a cell number is four bytes and needs no hashing,
        // and the counts are the bulk of what this pass allocates.
        let mut pairs: Vec<(u64, u8)> = Vec::new();
        for start in 0..train.len().saturating_sub(length) {
            let tokens: Vec<u32> = train[start..start + length].iter().map(|b| u32::from(*b)).collect();
            pairs.push((pass.pattern_at(&tokens, longest - length), train[start + length]));
        }
        let table = Table::build(pairs);
        let mut seen: Vec<Vec<(u8, u16)>> = vec![Vec::new(); table.len()];
        let mut history = vec![History::default(); table.len()];
        for start in 0..train.len().saturating_sub(length) {
            let tokens: Vec<u32> = train[start..start + length].iter().map(|b| u32::from(*b)).collect();
            let key = pass.pattern_at(&tokens, longest - length);
            let Some(at) = table.cell_index(key) else { continue };
            let byte = train[start + length];
            let row = &mut seen[at];
            let correct = !row.is_empty() && top_of(row) == byte;
            history[at].bump(correct, pass_index);
            match row.iter_mut().find(|(seen, _)| *seen == byte) {
                Some((_, count)) => *count = count.saturating_add(1),
                None => row.push((byte, 1)),
            }
        }
        // The running counts have done their work; the history is what stays.
        drop(seen);
        out.push(table.keys().iter().copied().zip(history).collect());
    }
    out
}

/// A stack of tables, each reading the state the one below it wrote.
pub struct Mixer {
    pass: Pass,
    layers: Vec<Table>,
    k: usize,
}

impl Mixer {
    /// Walk the training text through `depth` layers, counting a table a layer.
    pub fn build(train: &[u8], pass: Pass, k: usize, depth: usize) -> Self {
        let mut layers: Vec<Table> = Vec::with_capacity(depth);
        let count = train.len().saturating_sub(WIDTH);
        let mut states: Vec<u64> = (0..count)
            .map(|start| {
                let tokens: Vec<u32> = train[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
                pass.pattern(&tokens)
            })
            .collect();
        let targets: Vec<u8> = (0..count).map(|start| train[start + WIDTH]).collect();
        for layer in 0..depth {
            let pairs: Vec<(u64, u8)> = states.iter().copied().zip(targets.iter().copied()).collect();
            let table = Table::build(pairs);
            if layer + 1 < depth {
                states = states
                    .iter()
                    .map(|state| {
                        let (byte, summary) = mix(&table, *state, k);
                        compress(byte, summary)
                    })
                    .collect();
            }
            layers.push(table);
        }
        Self { pass, layers, k }
    }

    /// The answer, walking the layers in order.
    pub fn read(&self, tokens: &[u32]) -> u8 {
        let mut state = self.pass.pattern(tokens);
        let mut answer = 0u8;
        for table in &self.layers {
            let (byte, summary) = mix(table, state, self.k);
            answer = byte;
            state = compress(byte, summary);
        }
        answer
    }

    /// The layers, for a measurement that wants their sizes.
    pub fn layers(&self) -> &[Table] {
        &self.layers
    }
}

/// The distribution a layer mixes from its nearest cells, and the byte it is highest at.
fn mix(table: &Table, state: u64, k: usize) -> (u8, [u32; 6]) {
    let nearest = table.nearest(state, k);
    mix_of(table, &nearest)
}

/// The blend of the cells a search found, and the byte it is highest at.
fn mix_of(table: &Table, nearest: &[(usize, u32)]) -> (u8, [u32; 6]) {
    let mut weights = [0u32; 256];
    for (at, share) in nearest {
        for slot in table.counters_at(*at) {
            let byte = usize::from(*slot & 0xff);
            let count = u32::from(*slot >> 8);
            weights[byte] += count * share;
        }
    }
    let mut best = (0u32, 0u8);
    for (byte, weight) in weights.iter().enumerate() {
        if *weight > best.0 {
            best = (*weight, byte as u8);
        }
    }
    let mut second = (0u32, 0u8);
    for (byte, weight) in weights.iter().enumerate() {
        if byte != usize::from(best.1) && *weight > second.0 {
            second = (*weight, byte as u8);
        }
    }
    let total: u32 = weights.iter().sum();
    let carrying = weights.iter().filter(|w| **w > 0).count() as u32;
    let scale = |value: u32| -> u32 { value.saturating_mul(63) / total.max(1) };
    let summary = [
        scale(best.0),
        u32::from(second.1),
        scale(second.0),
        scale(total),
        carrying.min(63),
        u32::from(best.1),
    ];
    (best.1, summary)
}

/// The state a layer hands the next: the byte it chose and six numbers of six bits.
fn compress(byte: u8, summary: [u32; 6]) -> u64 {
    let mut word = u64::from(byte);
    for (slot, value) in summary.iter().enumerate() {
        word |= u64::from(value & 0x3f) << (8 + 6 * slot as u32);
    }
    word
}

/// The ladder with the cells mixed, and layers above it that read the state it wrote.
pub struct Stack {
    ladder: Ladder,
    layers: Vec<Table>,
    k: usize,
}

impl Stack {
    /// Count the ladder and `depth - 1` layers above it by walking the training text through.
    pub fn build(train: &[u8], pass: Pass, lengths: &[usize], k: usize, depth: usize) -> Self {
        let ladder = Ladder::build(train, pass, lengths);
        let longest = lengths.first().copied().unwrap_or(WIDTH).max(1);
        let count = train.len().saturating_sub(longest);
        let mut states: Vec<u64> = Vec::with_capacity(count);
        for start in 0..count {
            let tokens: Vec<u32> = train[start..start + longest].iter().map(|b| u32::from(*b)).collect();
            let (byte, _, summary) = ladder.read_mix(&tokens, k);
            states.push(compress(byte, summary));
        }
        let targets: Vec<u8> = (0..count).map(|start| train[start + longest]).collect();
        let mut layers = Vec::with_capacity(depth.saturating_sub(1));
        for layer in 0..depth.saturating_sub(1) {
            let pairs: Vec<(u64, u8)> = states.iter().copied().zip(targets.iter().copied()).collect();
            let table = Table::build(pairs);
            if layer + 2 < depth {
                states = states
                    .iter()
                    .map(|state| {
                        let (byte, summary) = mix(&table, *state, k);
                        compress(byte, summary)
                    })
                    .collect();
            }
            layers.push(table);
        }
        Self { ladder, layers, k }
    }

    /// The answer: the ladder's blend, then a layer at a time.
    pub fn read(&self, tokens: &[u32]) -> u8 {
        let (byte, _, summary) = self.ladder.read_mix(tokens, self.k);
        let mut answer = byte;
        let mut state = compress(byte, summary);
        for table in &self.layers {
            let (byte, summary) = mix(table, state, self.k);
            answer = byte;
            state = compress(byte, summary);
        }
        answer
    }

    /// The layers above the ladder, for a measurement that wants their sizes.
    pub fn layers(&self) -> &[Table] {
        &self.layers
    }

    /// The ladder itself.
    pub fn ladder(&self) -> &Ladder {
        &self.ladder
    }
}

/// The ceiling every cell counter saturates at.
///
/// One number, stated here and not discovered by a clamp somewhere else: a
/// counter that wrapped would read as a cell that was never used, and a cell
/// that was never used is the one case the history exists to tell apart from a
/// cell that was used and was right.
pub const HISTORY_CEILING: u16 = u16::MAX;

/// What one cell remembers about being read: how often, how often its top
/// answer was the byte that followed, and the pass it was last read in.
///
/// This is not a weight. It is counted while the table is built and read back by
/// a measurement; nothing here changes what a cell counts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct History {
    pub reads: u16,
    pub hits: u16,
    pub last_pass: u16,
}

impl History {
    /// One read of the cell, in `pass`, whose top answer was `correct` or not.
    fn bump(&mut self, correct: bool, pass: u16) {
        self.reads = self.reads.saturating_add(1);
        if correct {
            self.hits = self.hits.saturating_add(1);
        }
        self.last_pass = pass;
    }

    /// How often the cell has been read, as a bucket: the key arm composes this
    /// into the key, so a handful of buckets and not two thousand reads.
    pub fn bucket(&self) -> u64 {
        match self.reads {
            0 => 0,
            1..=3 => 1,
            4..=15 => 2,
            16..=255 => 3,
            _ => 4,
        }
    }

    /// The byte this cell's answers were right `hits` times out of `reads`.
    pub fn accuracy(&self) -> f64 {
        if self.reads == 0 { 0.0 } else { f64::from(self.hits) / f64::from(self.reads) }
    }
}

/// The key a read composes when the cell's history enters the key: the pattern
/// with the cell's read bucket in three low bits.
///
/// A cell that has been read rarely and one that has been read often are then
/// two different keys, which is the whole of the key arm: the ladder learns what
/// follows a rarely-read pattern separately from what follows a well-read one,
/// instead of averaging the two into one answer.
pub fn keyed_by_history(key: u64, history: &History) -> u64 {
    key.wrapping_mul(8).wrapping_add(history.bucket())
}

/// The byte a cell's counters favour: the highest count, and the lowest byte
/// when two counts are equal, which is the rule `mix_of` applies to a blend.
fn top_of(row: &[(u8, u16)]) -> u8 {
    let mut best = (0u16, 0u8);
    for &(byte, count) in row {
        if count > best.0 || (count == best.0 && byte < best.1) {
            best = (count, byte);
        }
    }
    best.1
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

    /// The `k` cells whose keys are nearest this one, with the share of the thirty-six bits
    /// they agree on, scaled to a thousand.
    ///
    /// The search looks in the key's own bucket, which is the key's top twelve bits: a key that
    /// differs in those bits is not near it, and the bucket holds about a hundred keys.
    pub fn nearest(&self, key: u64, k: usize) -> Vec<(usize, u32)> {
        let bucket = bucket_of(key, self.mix);
        let start = self.buckets[bucket] as usize;
        let end = self.buckets[bucket + 1] as usize;
        let mut found: Vec<(u32, usize)> = Vec::with_capacity(end - start);
        for (at, other) in self.keys[start..end].iter().enumerate() {
            let agree = (key ^ other).count_ones();
            let share = (36 - agree.min(36)) * 1000 / 36;
            found.push((share, start + at));
        }
        found.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        found.truncate(k);
        found.into_iter().map(|(share, at)| (at, share)).collect()
    }

    /// One cell's counters, by index.
    pub fn counters_at(&self, at: usize) -> &[u16] {
        &self.slots[self.offsets[at] as usize..self.offsets[at + 1] as usize]
    }

    /// Where the cell for `key` sits, or nothing when the table never saw it.
    pub fn cell_index(&self, key: u64) -> Option<usize> {
        let bucket = bucket_of(key, self.mix);
        let start = self.buckets[bucket] as usize;
        let end = self.buckets[bucket + 1] as usize;
        Some(self.keys[start..end].binary_search(&key).ok()? + start)
    }

    /// The cell's counters, or nothing when the key is not in the table.
    pub fn cell(&self, key: u64) -> Option<&[u16]> {
        let bucket = bucket_of(key, self.mix);
        let start = self.buckets[bucket] as usize;
        let end = self.buckets[bucket + 1] as usize;
        let at = self.keys[start..end].binary_search(&key).ok()? + start;
        Some(&self.slots[self.offsets[at] as usize..self.offsets[at + 1] as usize])
    }

    /// The keys, sorted, a key a cell.
    pub fn keys(&self) -> &[u64] {
        &self.keys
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

    /// The observations the table holds: every counter, all added up.
    pub fn observations(&self) -> usize {
        let mut total = 0usize;
        for (at, _) in self.keys.iter().enumerate() {
            let from = self.offsets[at] as usize;
            for slot in &self.slots[from..self.offsets[at + 1] as usize] {
                total += usize::from(*slot >> 8);
            }
        }
        total
    }

    /// Cells whose counters add up to exactly one: a cell that has been seen once.
    pub fn singles(&self) -> usize {
        let mut singles = 0usize;
        for (at, _) in self.keys.iter().enumerate() {
            let from = self.offsets[at] as usize;
            let mut total = 0u16;
            for slot in &self.slots[from..self.offsets[at + 1] as usize] {
                total = total.saturating_add(*slot >> 8);
            }
            if total == 1 {
                singles += 1;
            }
        }
        singles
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
    let pass = Pass::binary(coordinates);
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
    /// The ladder reads the longest table that has evidence, and the majority when none has.
    #[test]
    fn the_ladder_answers_from_the_longest_level_with_evidence() {
        let mut train = Vec::new();
        for _ in 0..64 {
            train.extend_from_slice(b"the ladder reads the longest window it has seen. ");
        }
        let ladder = Ladder::build(&train, Pass::binary(3), &[16, 8, 4]);
        // sixteen bytes, the length of the longest level
        let mut tail: Vec<u32> = b"the longest wind".iter().map(|b| u32::from(*b)).collect();
        let (_, level) = ladder.read(&tail);
        assert_eq!(level.length, 16, "a window the text carries answers from the longest level");
        assert_eq!(level.cell, 64, "the text carries that window sixty-four times");
        assert_ne!(level.key, 0, "and the level carries the key it answered from");
        tail = vec![0xF0u32; 16];
        let (byte, level) = ladder.read(&tail);
        assert_eq!(level.length, 0, "a window the text never carried falls to the majority");
        assert_eq!(byte, ladder.common(), "and the majority is the answer");
    }
    #[test]
    fn the_reading_is_the_number_it_was_measured_to_be() {
        let (train, test) = corpus();
        let r = measure(&train, &test, 1);
        assert_eq!(r.exact, 94, "windows whose pattern the table knows");
        assert_eq!(r.exact_right, 92, "of those, the ones answered right");
        assert_eq!(r.fallback, 22, "windows that fell back");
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

    /// The binary pass is shifts and sums only when every weight it draws is a power of two.
    #[test]
    fn the_binary_pass_keeps_every_weight_a_power_of_two() {
        for coordinates in 1..=3 {
            assert!(
                Pass::binary(coordinates).weights_are_powers_of_two(),
                "a weight that is not a power of two at {coordinates}"
            );
        }
        assert!(!Pass::new(3).weights_are_powers_of_two(), "the pass as it stands draws freely");
    }

    /// The shift is the multiply: the same weights, the same key, and the arithmetic that
    /// costs less says the same thing.
    #[test]
    fn the_shift_and_the_multiply_name_the_same_key() {
        let shifted = Pass::binary(3);
        let multiplied = Pass::binary_multiply(3);
        let text: Vec<u32> = (0..512u32).map(|i| i.wrapping_mul(37) % 256).collect();
        for start in 0..text.len() - WIDTH {
            let window = &text[start..start + WIDTH];
            assert_eq!(shifted.pattern(window), multiplied.pattern(window), "at {start}");
        }
    }

    /// One layer that mixes its nearest cells answers a window the text repeats, and the layers
    /// above it answer through the state it wrote.
    #[test]
    fn the_mixer_answers_a_window_the_text_repeats() {
        let mut train = Vec::new();
        for _ in 0..64 {
            train.extend_from_slice(b"the mixer reads a window and hands the next layer a state. ");
        }
        let mixer = Mixer::build(&train, Pass::binary(3), 1, 1);
        // sixteen bytes, the width of the pass, so the window is one the text carries
        let tokens: Vec<u32> = b"ands the next la".iter().map(|b| u32::from(*b)).collect();
        let answer = mixer.read(&tokens);
        assert!(train.contains(&answer), "an answer the text carries: {answer}");
        assert_eq!(mixer.layers().len(), 1, "one layer, as asked");
        let deep = Mixer::build(&train, Pass::binary(3), 1, 2);
        assert_eq!(deep.layers().len(), 2, "two layers, as asked");
    }

    #[test]
    fn a_text_shorter_than_the_width_reads_nothing() {
        let r = measure(b"short", b"short", 1);
        assert_eq!(r.total(), 0, "no window fits");
        assert_eq!(r.right(), 0);
    }

    /// One cell, read every window of a text that always says the same byte: the
    /// first read has no answer to be right about, and every read after it is
    /// right. The numbers are the text's, not the code's.
    #[test]
    fn the_history_counts_every_read_of_a_cell() {
        let train = [7u8; 20];
        let ladder = Ladder::build_with_history(&train, Pass::binary(1), &[1], 3);
        let history = ladder.history();
        assert_eq!(history.len(), 1, "one table, one history");
        assert_eq!(history[0].len(), 1, "a text of one byte has one window shape");
        let cell = history[0].values().next().copied().expect("the cell was read");
        assert_eq!(cell.reads, 19, "nineteen windows of length one in twenty bytes");
        assert_eq!(cell.hits, 18, "the first read had nothing to be right about");
        assert_eq!(cell.last_pass, 3);
        assert_eq!(cell.bucket(), 3, "sixteen reads or more");
        assert!((cell.accuracy() - 18.0 / 19.0).abs() < 1e-12);
    }

    /// Every window is counted exactly once, no cell is right more often than it
    /// was read, and no cell's first read is a hit - the three inequalities the
    /// counting has to satisfy whatever the text is.
    #[test]
    fn the_history_accounts_for_every_window() {
        let train: Vec<u8> = (0..300u32).map(|i| ((i * 7 + i / 5) % 6) as u8).collect();
        let lengths = [4usize, 2, 1];
        let ladder = Ladder::build_with_history(&train, Pass::binary(2), &lengths, 1);
        let history = ladder.history();
        assert_eq!(history.len(), lengths.len());
        for (at, &length) in lengths.iter().enumerate() {
            let windows = train.len() - length;
            let reads: u64 = history[at].values().map(|h| u64::from(h.reads)).sum();
            assert_eq!(reads, windows as u64, "length {length} counted {reads} of {windows}");
            for (key, cell) in &history[at] {
                assert!(cell.hits <= cell.reads, "key {key:#x} is right more often than it was read");
                assert!(cell.hits < cell.reads, "key {key:#x} was right before it had an answer");
                assert_eq!(cell.last_pass, 1);
            }
            // every cell the history names is a cell the table holds
            for key in history[at].keys() {
                assert!(ladder.tables[at].cell(*key).is_some(), "key {key:#x} is not in the table");
            }
        }
    }


    /// The key arm: one pattern and two histories are two keys, and a cell that
    /// was never read composes to the pattern itself, so a table built with no
    /// history reads exactly as it did.
    #[test]
    fn the_key_arm_separates_a_read_cell_from_an_unread_one() {
        let never = History::default();
        assert_eq!(keyed_by_history(0x1234, &never), 0x1234 * 8);
        let once = History { reads: 1, hits: 1, last_pass: 1 };
        let often = History { reads: 40, hits: 30, last_pass: 1 };
        assert_ne!(keyed_by_history(0x1234, &once), keyed_by_history(0x1234, &often));
        assert_eq!(keyed_by_history(0x1234, &often), 0x1234 * 8 + 3);
        // the bucket is the only thing that moves the key: two histories in the
        // same bucket compose to the same key whatever their hit counts are
        let lucky = History { reads: 5, hits: 5, last_pass: 9 };
        let unlucky = History { reads: 5, hits: 0, last_pass: 2 };
        assert_eq!(keyed_by_history(7, &lucky), keyed_by_history(7, &unlucky));
    }


    /// The keyed ladder counts a pair under the key its history composes, and a
    /// read looks for that same key: the cell a window reaches is the cell the
    /// window was counted into.
    #[test]
    fn the_keyed_ladder_reads_the_cell_it_counted() {
        let train: Vec<u8> = (0..400u32).map(|i| ((i * 11 + i / 7) % 5) as u8).collect();
        let lengths = [2usize, 1];
        let keyed = Ladder::build_keyed(&train, Pass::binary(2), &lengths, 0);
        for (at, &length) in lengths.iter().enumerate() {
            let history = &keyed.history()[at];
            assert!(!history.is_empty(), "length {length} counted nothing");
            for (base, cell) in history.iter() {
                let composed = keyed_by_history(*base, cell);
                assert!(
                    keyed.tables[at].cell(composed).is_some(),
                    "length {length}: {base:#x} in bucket {} is not a cell of the keyed table",
                    cell.bucket()
                );
            }
        }
        // a window of the training text answers, and answers from a composed cell
        let window = &train[10..12];
        let tokens: Vec<u32> = window.iter().map(|b| u32::from(*b)).collect();
        let (byte, level) = keyed.read(&tokens);
        assert!(usize::from(byte) < 5, "the answer is a byte the text carries");
        assert!(level.length > 0, "the keyed ladder answered from a level");
    }

}
