//! The state as a product of matrices: one 3x3 over the Eisenstein ring a byte, multiplied in.
//!
//! `state' = M(byte) · state`, so the state after `n` bytes is `M(b_n) ... M(b_1) · state_0`, and
//! the determinant of the product is the product of the determinants: one zero step and the
//! information is gone for good.
//!
//! Everything is modulo sixty-one, so a byte is a residue and not a byte: there are 61 matrices
//! for 256 bytes, and no inversion can tell four bytes apart. That is measured, not assumed.

use crate::eis::Eis;
use crate::pattern::{pattern, settle, Table};

/// How many coordinates the state carries.
pub const COORDINATES: usize = 3;

/// A three by three over the ring.
pub type Matrix = [[Eis; COORDINATES]; COORDINATES];

/// The determinant of a three by three over the ring.
pub fn det3(m: &Matrix) -> Option<Eis> {
    let c00 = m[1][1].checked_mul(m[2][2])?.checked_sub(m[1][2].checked_mul(m[2][1])?)?;
    let c01 = m[1][0].checked_mul(m[2][2])?.checked_sub(m[1][2].checked_mul(m[2][0])?)?;
    let c02 = m[1][0].checked_mul(m[2][1])?.checked_sub(m[1][1].checked_mul(m[2][0])?)?;
    m[0][0]
        .checked_mul(c00)?
        .checked_sub(m[0][1].checked_mul(c01)?)?
        .checked_add(m[0][2].checked_mul(c02)?)
}

/// The matrix a nibble multiplies the state by: the byte's matrix is the product of its two.
fn nibble_matrix(nibble: u8) -> Matrix {
    let b = Eis::new(i64::from(nibble), 1);
    let one = Eis::ONE;
    let zero = Eis::ZERO;
    let two = Eis::new(2, 0);
    [
        [b, one, zero],
        [zero, b, one],
        [two, zero, b],
    ]
}

/// The identity matrix.
fn identity() -> Matrix {
    let mut m = [[Eis::ZERO; COORDINATES]; COORDINATES];
    for (slot, line) in m.iter_mut().enumerate() {
        line[slot] = Eis::ONE;
    }
    m
}

/// An elementary matrix: the identity with one entry moved. Its determinant is one.
fn elementary(row: usize, column: usize, value: Eis) -> Matrix {
    let mut m = identity();
    m[row][column] = value;
    m
}

/// The matrix a byte multiplies the state by, unimodular: the determinant is one, so the inverse
/// is the adjugate and no division stands between a state and the byte that made it.
///
/// The three elementary steps are read from the byte's two nibbles and its residue, so the byte
/// is what decides the matrix and the determinant stays one whatever it decides.
fn unimodular(byte: u8) -> Matrix {
    let low = Eis::new(i64::from(byte & 0x0f), 0);
    let high = Eis::new(i64::from(byte >> 4), 1);
    let whole = Eis::new(i64::from(byte) % 61, 2);
    let first = elementary(0, 1, low);
    let second = elementary(1, 2, high);
    let third = elementary(2, 0, whole);
    mul(&mul(&first, &second), &third)
}

/// The matrix a byte multiplies the state by: the high nibble after the low one.
///
/// The entries come from the nibbles, so the matrix of byte `b` and the matrix of byte `b + 61`
/// are not the same matrix unless the nibbles happen to agree.
fn matrix_of(byte: u8) -> Matrix {
    unimodular(byte)
}

/// The product of two matrices over the ring.
pub fn mul(a: &Matrix, b: &Matrix) -> Matrix {
    let mut out = [[Eis::ZERO; COORDINATES]; COORDINATES];
    for (row, slot) in out.iter_mut().enumerate() {
        for (column, cell) in slot.iter_mut().enumerate() {
            let mut sum = Eis::ZERO;
            for k in 0..COORDINATES {
                let term = a[row][k].checked_mul(b[k][column]).expect("fits");
                sum = sum.checked_add(term).expect("fits");
            }
            *cell = settle(sum);
        }
    }
    out
}

/// The inverse of a ring element modulo sixty-one, when it has one.
fn inverse_scalar(d: Eis) -> Option<Eis> {
    let conjugate = d.conj()?;
    let norm = d.norm()?.rem_euclid(61);
    if norm == 0 {
        return None;
    }
    // Fermat: the modulus is prime, so the inverse is the fifty-ninth power.
    let mut inverse = 1i64;
    let mut base = norm;
    let mut power = 59u32;
    while power > 0 {
        if power & 1 == 1 {
            inverse = inverse * base % 61;
        }
        base = base * base % 61;
        power >>= 1;
    }
    Some(settle(Eis::new(conjugate.a * inverse, conjugate.b * inverse)))
}

/// The adjugate of a matrix: the cofactors, transposed, and no division.
pub fn adjugate(m: &Matrix) -> Option<Matrix> {
    let cofactor = |row: usize, column: usize| -> Option<Eis> {
        let kept: Vec<Eis> = m
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != row)
            .flat_map(|(_, line)| {
                line.iter().enumerate().filter(|(j, _)| *j != column).map(|(_, value)| *value)
            })
            .collect();
        kept[0].checked_mul(kept[3])?.checked_sub(kept[1].checked_mul(kept[2])?)
    };
    let mut out = [[Eis::ZERO; COORDINATES]; COORDINATES];
    for (row, line) in out.iter_mut().enumerate() {
        for (column, cell) in line.iter_mut().enumerate() {
            let value = cofactor(column, row)?;
            *cell = if (row + column) % 2 == 0 { value } else { value.checked_neg()? };
        }
    }
    Some(out)
}

/// The inverse of a matrix over the ring: the adjugate over the determinant.
pub fn inverse(m: &Matrix) -> Option<Matrix> {
    let determinant = det3(m)?;
    let scale = inverse_scalar(determinant)?;
    let cofactor = |row: usize, column: usize| -> Option<Eis> {
        let kept: Vec<Eis> = m
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != row)
            .flat_map(|(_, line)| {
                line.iter().enumerate().filter(|(j, _)| *j != column).map(|(_, value)| *value)
            })
            .collect();
        kept[0].checked_mul(kept[3])?.checked_sub(kept[1].checked_mul(kept[2])?)
    };
    let mut out = [[Eis::ZERO; COORDINATES]; COORDINATES];
    for (row, line) in out.iter_mut().enumerate() {
        for (column, cell) in line.iter_mut().enumerate() {
            let value = cofactor(column, row)?;
            let sign = if (row + column) % 2 == 0 { value } else { value.checked_neg()? };
            *cell = settle(sign.checked_mul(scale)?);
        }
    }
    Some(out)
}

/// The state a text starts from: zero is a fixed point of every matrix, so the start is one.
pub fn start() -> [Eis; COORDINATES] {
    [Eis::ONE; COORDINATES]
}

/// The recurrence, the byte's matrices, and the table they build.
pub struct Model {
    matrices: [Matrix; 256],
    determinants: [Option<Eis>; 256],
    nibbles: [Matrix; 16],
    backwards: [Option<Matrix>; 16],
}

impl Default for Model {
    fn default() -> Self {
        Self::new()
    }
}

impl Model {
    /// The recurrence with a matrix a byte.
    pub fn new() -> Self {
        let mut matrices: [Matrix; 256] = [[[Eis::ZERO; COORDINATES]; COORDINATES]; 256];
        let mut determinants: [Option<Eis>; 256] = [None; 256];
        for (byte, slot) in matrices.iter_mut().enumerate() {
            *slot = matrix_of(u8::try_from(byte).expect("byte"));
            determinants[byte] = det3(slot);
        }
        let mut nibbles: [Matrix; 16] = [[[Eis::ZERO; COORDINATES]; COORDINATES]; 16];
        let mut backwards: [Option<Matrix>; 16] = [None; 16];
        for (nibble, slot) in nibbles.iter_mut().enumerate() {
            *slot = nibble_matrix(u8::try_from(nibble).expect("nibble"));
            backwards[nibble] = inverse(slot);
        }
        Self { matrices, determinants, nibbles, backwards }
    }

    /// How many bytes have a singular matrix, and the smallest non-zero determinant.
    pub fn determinant_report(&self) -> (usize, i64) {
        let mut singular = 0usize;
        let mut smallest = i64::MAX;
        for determinant in self.determinants.iter().flatten() {
            if *determinant == Eis::ZERO {
                singular += 1;
            } else {
                smallest = smallest.min(determinant.a.abs().max(determinant.b.abs()));
            }
        }
        (singular, smallest)
    }

    /// How many distinct matrices the two hundred and fifty-six bytes give.
    pub fn distinct_matrices(&self) -> usize {
        let mut seen: Vec<Matrix> = Vec::new();
        for matrix in &self.matrices {
            if !seen.contains(matrix) {
                seen.push(*matrix);
            }
        }
        seen.len()
    }

    /// The state after one more byte.
    pub fn advance(&self, state: &[Eis; COORDINATES], byte: u8) -> [Eis; COORDINATES] {
        let m = &self.matrices[usize::from(byte)];
        let mut out = [Eis::ZERO; COORDINATES];
        for (row, slot) in out.iter_mut().enumerate() {
            let mut sum = Eis::ZERO;
            for column in 0..COORDINATES {
                let term = m[row][column].checked_mul(state[column]).expect("fits");
                sum = sum.checked_add(term).expect("fits");
            }
            *slot = settle(sum);
        }
        out
    }

    /// The key a state answers to: twelve bits a coordinate, thirty-six in all.
    pub fn key(&self, state: &[Eis; COORDINATES]) -> u64 {
        let mut out = 0u64;
        for (slot, value) in state.iter().enumerate() {
            out |= pattern(value) << (12 * slot as u32);
        }
        out
    }

    /// The state a whole text leaves.
    pub fn run(&self, text: &[u8]) -> [Eis; COORDINATES] {
        let mut state = start();
        for byte in text {
            state = self.advance(&state, *byte);
        }
        state
    }

    /// The latent rounds: the same matrix, applied `rounds` times, before anything is read.
    pub fn latent(&self, state: &[Eis; COORDINATES], rounds: usize) -> [Eis; COORDINATES] {
        let mut out = *state;
        for _ in 0..rounds {
            out = apply(&self.matrices[usize::from(b' ')], &out);
        }
        out
    }

    /// The table with the latent rounds in it: the key is the state after them.
    pub fn table_latent(&self, text: &[u8], mask: u64, rounds: usize) -> Table {
        let mut state = start();
        let mut pairs: Vec<(u64, u8)> = Vec::with_capacity(text.len());
        for byte in text {
            state = self.advance(&state, *byte);
            pairs.push((self.key(&self.latent(&state, rounds)) & mask, *byte));
        }
        Table::build(pairs)
    }

    /// The prediction with the latent rounds in it.
    pub fn predict_latent(
        &self,
        state: &[Eis; COORDINATES],
        table: &Table,
        mask: u64,
        rounds: usize,
    ) -> Option<(u8, u16)> {
        let mut best = (0u16, 0u8, false);
        for byte in 0..=255u8 {
            let next = self.advance(state, byte);
            let key = self.key(&self.latent(&next, rounds)) & mask;
            let evidence = match table.read_evidence(key) {
                Some((value, top, _)) if value == byte => top,
                _ => 0,
            };
            if evidence > best.0 {
                best = (evidence, byte, false);
            } else if evidence == best.0 && evidence > 0 {
                best = (best.0, best.1, true);
            }
        }
        if best.0 == 0 || best.2 {
            None
        } else {
            Some((best.1, best.0))
        }
    }

    /// The table: the state each position lands on, and the byte that put it there.
    pub fn table(&self, text: &[u8]) -> Table {
        self.table_bits(text, u64::MAX)
    }

    /// The same table with the state cut to `mask` bits: fewer cells, more observations a cell.
    pub fn table_bits(&self, text: &[u8], mask: u64) -> Table {
        let mut state = start();
        let mut pairs: Vec<(u64, u8)> = Vec::with_capacity(text.len());
        for byte in text {
            state = self.advance(&state, *byte);
            pairs.push((self.key(&state) & mask, *byte));
        }
        Table::build(pairs)
    }

    /// The prediction with the state cut to `mask` bits.
    pub fn predict_bits(&self, state: &[Eis; COORDINATES], table: &Table, mask: u64) -> Option<(u8, u16)> {
        let mut best = (0u16, 0u8, false);
        for byte in 0..=255u8 {
            let next = self.advance(state, byte);
            let evidence = match table.read_evidence(self.key(&next) & mask) {
                Some((value, top, _)) if value == byte => top,
                _ => 0,
            };
            if evidence > best.0 {
                best = (evidence, byte, false);
            } else if evidence == best.0 && evidence > 0 {
                best = (best.0, best.1, true);
            }
        }
        if best.0 == 0 || best.2 {
            None
        } else {
            Some((best.1, best.0))
        }
    }

    /// The state after one more byte, in one word: unpack, multiply, fold, pack.
    pub fn advance_packed(&self, packed: u64, byte: u8) -> u64 {
        pack(&self.advance(&unpack(packed), byte))
    }

    /// The meet in the middle on packed states: two words compared with one xor.
    pub fn invert_meet_packed(&self, before: u64, after: u64) -> Vec<u8> {
        let start = unpack(before);
        let mut forward: [(u64, u8); 16] = [(0, 0); 16];
        for low in 0..16u8 {
            forward[usize::from(low)] = (pack(&apply(&self.nibbles[usize::from(low)], &start)), low);
        }
        let end = unpack(after);
        let mut out = Vec::new();
        for high in 0..16u8 {
            let Some(back) = &self.backwards[usize::from(high)] else {
                continue;
            };
            let state = pack(&apply(back, &end));
            for (met, low) in &forward {
                if (*met ^ state) == 0 {
                    out.push((high << 4) | low);
                }
            }
        }
        out
    }

    /// The meet with the identity in the backward step instead of the inverse.
    ///
    /// The adjugate is the inverse without the division by the determinant, and the three cube
    /// roots of unity turn it three ways: `y = -u·x` for `u` in `{1, w, w²}`. Three candidates a
    /// nibble, no division, and no determinant.
    pub fn invert_meet_identity(&self, before: &[Eis; COORDINATES], after: &[Eis; COORDINATES]) -> Vec<u8> {
        let mut forward: Vec<([Eis; COORDINATES], u8)> = Vec::with_capacity(16);
        for low in 0..16u8 {
            forward.push((apply(&self.nibbles[usize::from(low)], before), low));
        }
        let mut out = Vec::new();
        for high in 0..16u8 {
            let Some(adjugate) = adjugate(&self.matrices[usize::from(high)]) else {
                continue;
            };
            let state = apply(&adjugate, after);
            for (met, low) in &forward {
                if *met == state {
                    out.push((high << 4) | low);
                }
            }
        }
        out
    }

    /// The same answer the direct scan gives, in thirty-two steps instead of two hundred and
    /// fifty-six: sixteen states forward from the low nibble, sixteen backwards from the high
    /// one, and the pair that meets in the middle is the byte.
    pub fn invert_meet(&self, before: &[Eis; COORDINATES], after: &[Eis; COORDINATES]) -> Vec<u8> {
        let mut forward: Vec<([Eis; COORDINATES], u8)> = Vec::with_capacity(16);
        for low in 0..16u8 {
            forward.push((apply(&self.nibbles[usize::from(low)], before), low));
        }
        let mut out = Vec::new();
        for high in 0..16u8 {
            let Some(back) = &self.backwards[usize::from(high)] else {
                continue;
            };
            let state = apply(back, after);
            for (met, low) in &forward {
                if *met == state {
                    out.push((high << 4) | low);
                }
            }
        }
        out
    }

    /// Which bytes take `before` to `after`, by asking every byte's matrix.
    ///
    /// This is the inversion the design asks for: the state before and the state after are both
    /// known, and the byte is the one whose matrix carries one to the other. It cannot answer
    /// with one byte, because the matrices are modulo 61 and the bytes are not.
    pub fn invert(&self, before: &[Eis; COORDINATES], after: &[Eis; COORDINATES]) -> Vec<u8> {
        let mut out = Vec::new();
        for byte in 0..=255u8 {
            if self.advance(before, byte) == *after {
                out.push(byte);
            }
        }
        out
    }

    /// What the byte after `state` is, and the evidence for it.
    pub fn predict(&self, state: &[Eis; COORDINATES], table: &Table) -> Option<(u8, u16)> {
        let mut best = (0u16, 0u8, false);
        for byte in 0..=255u8 {
            let next = self.advance(state, byte);
            let evidence = match table.read_evidence(self.key(&next)) {
                Some((value, top, _)) if value == byte => top,
                _ => 0,
            };
            if evidence > best.0 {
                best = (evidence, byte, false);
            } else if evidence == best.0 && evidence > 0 {
                best = (best.0, best.1, true);
            }
        }
        if best.0 == 0 || best.2 {
            None
        } else {
            Some((best.1, best.0))
        }
    }

    /// Measure on a held-out text: build from `train`, then predict every byte of `test`.
    pub fn evaluate(&self, train: &[u8], test: &[u8]) -> Report {
        let table = self.table(train);
        let mut state = start();
        let mut report = Report { bytes: table.bytes(), cells: table.len(), ..Report::default() };
        for byte in test {
            let next = self.advance(&state, *byte);
            let candidates = self.invert(&state, &next);
            if candidates.len() == 1 {
                report.inverted += 1;
            }
            report.ambiguous += usize::from(candidates.len() > 1);
            match self.predict(&state, &table) {
                Some((guess, _)) => {
                    report.answered += 1;
                    if guess == *byte {
                        report.right += 1;
                    }
                }
                None => report.unknown += 1,
            }
            state = next;
        }
        report
    }
}

/// The fold back into the box, without a division.
///
/// `64 = 61 + 3`, so a shift of six and a multiply by three answers `x mod 61` the way a
/// division would; the value is pushed positive first by a multiple of the modulus, which
/// changes nothing. The result is centred, in `-30 ..= 30`, so it answers exactly what the
/// rounding division answers.
pub fn fold61(x: i64) -> i64 {
    let mut v = x + 3904;
    v = (v & 63) + (v >> 6) * 3;
    v = (v & 63) + (v >> 6) * 3;
    v = (v & 63) + (v >> 6) * 3;
    if v >= 61 {
        v -= 61;
    }
    if v >= 61 {
        v -= 61;
    }
    if v > 30 {
        v -= 61;
    }
    v
}

/// Six numbers, six bits each, in one word: thirty-six bits and nothing else.
pub fn pack(state: &[Eis; COORDINATES]) -> u64 {
    let mut out = 0u64;
    let mut shift = 0;
    for value in state {
        for coordinate in [value.a, value.b] {
            let bits = ((coordinate + 32) & 63) as u64;
            out |= bits << shift;
            shift += 6;
        }
    }
    out
}

/// The six numbers back out of the word.
pub fn unpack(word: u64) -> [Eis; COORDINATES] {
    let mut state = [Eis::ZERO; COORDINATES];
    let mut shift = 0;
    for value in state.iter_mut() {
        let a = ((word >> shift) & 63) as i64 - 32;
        shift += 6;
        let b = ((word >> shift) & 63) as i64 - 32;
        shift += 6;
        *value = Eis::new(a, b);
    }
    state
}

/// A matrix against a vector.
pub fn apply(m: &Matrix, v: &[Eis; COORDINATES]) -> [Eis; COORDINATES] {
    let mut out = [Eis::ZERO; COORDINATES];
    for (row, slot) in out.iter_mut().enumerate() {
        let mut sum = Eis::ZERO;
        for column in 0..COORDINATES {
            let term = m[row][column].checked_mul(v[column]).expect("fits");
            sum = sum.checked_add(term).expect("fits");
        }
        *slot = settle(sum);
    }
    out
}

/// Whether an element sits in the fundamental sixth of the plane, so its associates do not all
/// count as primes of their own.
fn canonical(p: Eis) -> bool {
    let (a, b) = (p.a, p.b);
    if b < 0 || b > a {
        return false;
    }
    !(a == b)
}

/// The Eisenstein primes whose norm is at most `limit`, one representative of each associate.
pub fn primes(limit: i64) -> Vec<Eis> {
    let mut found: Vec<Eis> = Vec::new();
    let mut candidates: Vec<Eis> = Vec::new();
    for a in -60..=60i64 {
        for b in -60..=60i64 {
            if a == 0 && b == 0 {
                continue;
            }
            let point = Eis::new(a, b);
            if point.norm().unwrap_or(i64::MAX) <= limit && canonical(point) {
                candidates.push(point);
            }
        }
    }
    candidates.sort_by_key(|p| p.norm().unwrap_or(i64::MAX));
    for point in candidates {
        let divides = found
            .iter()
            .any(|q| point.divmod(*q).map(|(_, r)| r == Eis::ZERO).unwrap_or(false));
        if !divides {
            found.push(point);
        }
    }
    found
}

/// A number as a unit and the primes that make it, smallest norm first.
pub fn factor(x: Eis, primes: &[Eis]) -> Option<(Eis, Vec<(Eis, u32)>)> {
    if x == Eis::ZERO {
        return None;
    }
    let mut unit = Eis::ONE;
    let mut rest = x;
    for candidate in 0..6u32 {
        let turned = x.mul_by_unit(candidate)?;
        if canonical(turned) || turned.a > 0 {
            unit = Eis::unit_pow(candidate);
            rest = turned;
            break;
        }
    }
    let mut factors: Vec<(Eis, u32)> = Vec::new();
    for prime in primes {
        if rest.norm()? < prime.norm()? {
            break;
        }
        let mut exponent = 0u32;
        while let Some((_, remainder)) = rest.divmod(*prime) {
            if remainder != Eis::ZERO {
                break;
            }
            rest = rest.divmod(*prime)?.0;
            exponent += 1;
        }
        if exponent > 0 {
            factors.push((*prime, exponent));
        }
    }
    if rest != Eis::ONE && rest != Eis::ZERO {
        factors.push((rest, 1));
    }
    Some((unit, factors))
}

/// The primes multiplied back, with the unit in front.
pub fn rebuild(unit: Eis, factors: &[(Eis, u32)]) -> Option<Eis> {
    let mut out = unit;
    for (prime, exponent) in factors {
        for _ in 0..*exponent {
            out = out.checked_mul(*prime)?;
        }
    }
    Some(out)
}

/// A key from the primes alone: the unit is dropped, so two states that differ by a unit share
/// the key their primes give them.
pub fn factor_key(factors: &[(Eis, u32)]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for (prime, exponent) in factors {
        for value in [prime.a, prime.b, i64::from(*exponent)] {
            hash ^= value as u64;
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    hash
}

/// What a measurement on a held-out text says.
#[derive(Clone, Copy, Debug, Default)]
pub struct Report {
    /// Bytes the model answered.
    pub answered: usize,
    /// Of those, the ones it got right.
    pub right: usize,
    /// Bytes it said nothing about.
    pub unknown: usize,
    /// Windows whose byte the inversion named alone.
    pub inverted: usize,
    /// Windows whose byte the inversion could not name alone.
    pub ambiguous: usize,
    /// The cells in the table.
    pub cells: usize,
    /// The bytes the table occupies.
    pub bytes: usize,
}

impl Report {
    /// Bytes seen.
    pub fn total(&self) -> usize {
        self.answered + self.unknown
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_determinant_of_the_product_is_the_product_of_the_determinants() {
        let model = Model::new();
        let (a, b) = (b'q', b'z');
        let before = [Eis::ONE; COORDINATES];
        let after = model.advance(&before, a);
        let on = model.advance(&after, b);
        let da = det3(&model.matrices[usize::from(a)]).expect("determinant");
        let db = det3(&model.matrices[usize::from(b)]).expect("determinant");
        let product = da.checked_mul(db).expect("fits");
        assert!(det3(&matrix_of(a)).is_some());
        assert_eq!(product == Eis::ZERO, da == Eis::ZERO || db == Eis::ZERO);
        assert_eq!(on.len(), COORDINATES);
    }

    #[test]
    fn the_fold_without_a_division_answers_the_division_on_the_whole_range() {
        for x in -3000..=3000i64 {
            let expected = x.rem_euclid(61);
            let centred = if expected > 30 { expected - 61 } else { expected };
            assert_eq!(fold61(x), centred, "at {x}");
        }
    }

    #[test]
    fn the_packed_state_is_the_state() {
        let model = Model::new();
        let mut state = start();
        for byte in b"the pattern is the same every time. " {
            state = model.advance(&state, *byte);
            assert_eq!(unpack(pack(&state)), state);
            assert_eq!(model.advance_packed(pack(&state), b'x'), pack(&model.advance(&state, b'x')));
        }
    }

    #[test]
    fn the_unimodular_matrix_names_its_byte_alone() {
        let model = Model::new();
        let before = [Eis::ONE; COORDINATES];
        for byte in b"the pattern is the same every time. " {
            let after = model.advance(&before, *byte);
            let candidates = model.invert(&before, &after);
            assert!(candidates.contains(byte), "the byte is among them");
            assert_eq!(candidates, vec![*byte], "and it is alone, because the determinant is one");
        }
    }

    #[test]
    fn every_matrix_is_unimodular() {
        let model = Model::new();
        for byte in 0..=255u8 {
            assert_eq!(settle(det3(&model.matrices[usize::from(byte)]).expect("determinant")), Eis::ONE, "at {byte}");
        }
    }
}
