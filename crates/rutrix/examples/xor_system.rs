//! The table as a system of XOR constraints over character bits: relations, not answers.
//!
//! Every arm measured so far stored an answer per context. This one stores relations between
//! bits and derives the answer by elimination over GF(2). Two systems are built:
//!
//!   global      one relation set for the whole corpus, shift-invariant. That is what makes it
//!               a system and not a table: nothing in it is indexed by a context.
//!   conditional the relations may depend on the context, which is the same freedom the ladder
//!               takes with answers, and is measured so the two can be compared.
//!
//! Run: `cargo run --release --example xor_system -- <context> <code>`
//!   code 0 = the symbol's rank by frequency, 1 = its rank in codepoint order.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::{HashMap, HashSet};
use std::time::Instant;

use rutrix::letters::Alphabet;

/// The span of held-out text the learned arms were measured on.
const SPAN: usize = 3000;
const WRITTEN: usize = 600;
const SEED: &str = "أعلنت وزارة التربية والتعليم نتائج";

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

fn grams(text: &[u8], n: usize) -> HashSet<u64> {
    text.windows(n).map(fold).collect()
}

fn longest_match(written: &[u8], corpus: &[u8]) -> usize {
    let (mut low, mut high, mut best) = (1usize, written.len(), 0usize);
    while low <= high {
        let middle = (low + high) / 2;
        let seen = grams(corpus, middle);
        if written.windows(middle).any(|window| seen.contains(&fold(window))) {
            best = middle;
            low = middle + 1;
        } else {
            high = middle - 1;
        }
    }
    best
}

/// The bit vector each symbol is written as, and the way back.
struct Code {
    bits: usize,
    value: Vec<u64>,
    letter: Vec<Option<u8>>,
}

impl Code {
    fn new(alphabet: &Alphabet, vocab: usize, by_codepoint: bool) -> Self {
        let bits = usize::BITS as usize - (vocab - 1).leading_zeros() as usize;
        let mut order: Vec<usize> = (0..vocab).collect();
        if by_codepoint {
            order.sort_by_key(|slot| alphabet.tokens[*slot]);
        }
        let mut value = vec![0u64; vocab];
        for (place, slot) in order.iter().enumerate() {
            value[*slot] = place as u64;
        }
        let mut letter = vec![None; 1usize << bits];
        for (slot, vector) in value.iter().enumerate() {
            letter[*vector as usize] = Some(slot as u8);
        }
        Self { bits, value, letter }
    }

    /// The window's slots as one mask: bit `position * bits + j` is bit `j` of that symbol.
    fn slots(&self, window: &[u8]) -> u64 {
        let mut mask = 0u64;
        for (position, symbol) in window.iter().enumerate() {
            let vector = self.value[usize::from(*symbol)];
            for j in 0..self.bits {
                if (vector >> j) & 1 == 1 {
                    mask |= 1u64 << (position * self.bits + j);
                }
            }
        }
        mask
    }

    /// The bit vector of one symbol, as a mask over its own `bits`.
    fn vector(&self, symbol: u8) -> u64 {
        self.value[usize::from(symbol)]
    }

    /// The symbol a bit pattern stands for; `None` when no letter has that pattern.
    fn decode(&self, pattern: u64) -> Option<u8> {
        self.letter[pattern as usize]
    }
}

/// Reduce rows to an independent basis over GF(2), in place. Returns the rank.
fn reduce(rows: &mut Vec<u64>) -> usize {
    let mut rank = 0usize;
    for bit in (0..64).rev() {
        if rank == rows.len() {
            break;
        }
        let found = (rank..rows.len()).find(|row| (rows[*row] >> bit) & 1 == 1);
        if let Some(pivot) = found {
            rows.swap(rank, pivot);
            let pivot_row = rows[rank];
            for (row, value) in rows.iter_mut().enumerate() {
                if row != rank && (*value >> bit) & 1 == 1 {
                    *value ^= pivot_row;
                }
            }
            rank += 1;
        }
    }
    rows.truncate(rank);
    rank
}

fn parity(mask: u64) -> bool {
    mask.count_ones() & 1 == 1
}

/// What one arm did over the span.
struct Tally {
    right: usize,
    scored: usize,
    nll: f64,
    system: f64,
    forced: f64,
    contradiction: usize,
    no_letter: usize,
    forward: f64,
    backward: f64,
}

impl Tally {
    fn new() -> Self {
        Self {
            right: 0,
            scored: 0,
            nll: 0.0,
            system: 0.0,
            forced: 0.0,
            contradiction: 0,
            no_letter: 0,
            forward: 0.0,
            backward: 0.0,
        }
    }

    /// One prediction: the letter that came, the letter the arm picked, how many the system left
    /// open, and whether the system could have produced the letter that came at all. The
    /// probability is the counts mixed with the unigram at weight one, the same smoothing every
    /// arm today was read through.
    fn score(
        &mut self,
        target: u8,
        picked: Option<u8>,
        outcome: &Outcome,
        counts: &HashMap<u8, u32>,
        unigram: &[f64],
    ) {
        let total: u32 = counts.values().sum();
        let hit = f64::from(counts.get(&target).copied().unwrap_or(0));
        self.nll -= ((hit + unigram[usize::from(target)]) / (f64::from(total) + 1.0)).log2();
        if picked == Some(target) {
            self.right += 1;
        }
        self.forced += outcome.forced as f64;
        if outcome.contradiction {
            self.contradiction += 1;
        }
        if picked.is_none() {
            self.no_letter += 1;
        }
        self.system += (outcome.open.len() as f64).log2();
        self.forward += outcome.forward_time;
        self.backward += outcome.backward_time;
        self.scored += 1;
    }

    fn accuracy(&self) -> f64 {
        100.0 * self.right as f64 / self.scored as f64
    }

    fn bits(&self) -> f64 {
        self.nll / self.scored as f64
    }

    /// What the system alone says a character costs: the log of how many answers it left open.
    fn bits_system(&self) -> f64 {
        self.system / self.scored as f64
    }

    fn forced_bits(&self) -> f64 {
        self.forced / self.scored as f64
    }

    fn contradiction_rate(&self) -> f64 {
        100.0 * self.contradiction as f64 / self.scored as f64
    }

    fn forward_nanoseconds(&self) -> f64 {
        self.forward * 1e9 / self.scored as f64
    }

    fn backward_nanoseconds(&self) -> f64 {
        self.backward * 1e9 / self.scored as f64
    }
}

/// What the equations force in the answer, and what they leave free.
struct Split {
    forced: u64,
    value: u64,
}

/// Forward: substitute the prefix, reduce, and read off the answer bits the system forces.
fn forward(rows: &[u64], fixed: u64, shift: u32, bits: usize) -> Split {
    let answer = (1u64 << bits) - 1;
    let mut equations: Vec<u64> = Vec::with_capacity(rows.len());
    let mut values: Vec<bool> = Vec::with_capacity(rows.len());
    for row in rows {
        let unknown = (row >> shift) & answer;
        if unknown != 0 {
            equations.push(unknown);
            values.push(parity(row & fixed));
        }
    }
    let mut taken: Vec<usize> = Vec::new();
    for bit in (0..bits).rev() {
        let found = (0..equations.len())
            .find(|row| (equations[*row] >> bit) & 1 == 1 && !taken.contains(row));
        if let Some(row) = found {
            taken.push(row);
            let pivot = equations[row];
            let pivot_value = values[row];
            for other in 0..equations.len() {
                if other != row && (equations[other] >> bit) & 1 == 1 {
                    equations[other] ^= pivot;
                    values[other] ^= pivot_value;
                }
            }
        }
    }
    let mut forced = 0u64;
    let mut value = 0u64;
    for row in 0..equations.len() {
        if equations[row].count_ones() == 1 {
            let bit = equations[row].trailing_zeros();
            forced |= 1u64 << bit;
            if values[row] {
                value |= 1u64 << bit;
            }
        }
    }
    Split { forced, value }
}

/// Backward: which answers the equations could have produced, tested one by one.
fn backward(rows: &[u64], fixed: u64, shift: u32, bits: usize) -> Vec<u64> {
    let mut preimage = Vec::new();
    for pattern in 0..(1u64 << bits) {
        let window = fixed | (pattern << shift);
        if rows.iter().all(|row| !parity(row & window)) {
            preimage.push(pattern);
        }
    }
    preimage
}

/// One prediction: both directions, and what they agree on.
struct Outcome {
    open: Vec<u64>,
    forced: usize,
    contradiction: bool,
    forward_time: f64,
    backward_time: f64,
}

fn solve(rows: &[u64], fixed: u64, shift: u32, bits: usize, target: u8, code: &Code) -> Outcome {
    let started = Instant::now();
    let split = forward(rows, fixed, shift, bits);
    let forward_time = started.elapsed().as_secs_f64();
    let started = Instant::now();
    let preimage = backward(rows, fixed, shift, bits);
    let backward_time = started.elapsed().as_secs_f64();
    // The intersection is the preimage narrowed to the bits the forward reduction forced. The two
    // are computed apart, so their sizes check each other.
    let open: Vec<u64> = preimage
        .iter()
        .copied()
        .filter(|pattern| pattern & split.forced == split.value)
        .collect();
    Outcome {
        contradiction: !open.contains(&code.vector(target)),
        forced: split.forced.count_ones() as usize,
        open,
        forward_time,
        backward_time,
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Pick {
    /// No table: the smallest pattern the system allows that is a letter.
    First,
    /// A table: the most frequent letter the system allows.
    Frequent,
}

/// Every pattern the equations leave open, given the slots already fixed.
fn solutions_from(rows: &[u64], fixed: u64, shift: u32, bits: usize) -> Vec<u64> {
    let mut open = Vec::new();
    for pattern in 0..(1u64 << bits) {
        let window = fixed | (pattern << shift);
        if rows.iter().all(|row| !parity(row & window)) {
            open.push(pattern);
        }
    }
    open
}

fn pick(open: &[u64], code: &Code, counts: &HashMap<u8, u32>, how: Pick) -> Option<u8> {
    match how {
        Pick::First => open.iter().find_map(|pattern| code.decode(*pattern)),
        Pick::Frequent => open
            .iter()
            .filter_map(|pattern| code.decode(*pattern))
            .max_by_key(|symbol| (counts.get(symbol).copied().unwrap_or(0), std::cmp::Reverse(*symbol))),
    }
}

/// One relation set for the whole corpus: shift-invariant, so nothing in it names a context.
struct Global {
    rows: Vec<u64>,
    slots: usize,
    shift: u32,
}

impl Global {
    /// Every pair and triple of slots whose XOR is zero on every training window.
    fn extract(context: usize, code: &Code, train: &[u8], scan: &mut Scan) -> Self {
        let slots = (context + 1) * code.bits;
        let shift = (context * code.bits) as u32;
        let mut windows: Vec<u64> = Vec::with_capacity(train.len() - context);
        for position in context..train.len() {
            windows.push(code.slots(&train[position - context..=position]));
        }
        let mut rows: Vec<u64> = Vec::new();
        let mut best: Vec<(usize, u64)> = Vec::new();
        for first in 0..slots {
            for second in first + 1..slots {
                let candidate = (1u64 << first) | (1u64 << second);
                let broken = windows.iter().filter(|window| parity(*window & candidate)).count();
                scan.candidates += 1;
                if broken == 0 {
                    rows.push(candidate);
                } else {
                    best.push((broken, candidate));
                }
                for third in second + 1..slots {
                    let candidate = (1u64 << first) | (1u64 << second) | (1u64 << third);
                    let broken =
                        windows.iter().filter(|window| parity(*window & candidate)).count();
                    scan.candidates += 1;
                    if broken == 0 {
                        rows.push(candidate);
                    } else {
                        best.push((broken, candidate));
                    }
                }
            }
        }
        scan.exact = rows.len();
        scan.windows = windows.len();
        best.sort_by_key(|(broken, _)| *broken);
        scan.closest = best.into_iter().take(3).collect();
        reduce(&mut rows);
        Self { rows, slots, shift }
    }

    fn open(&self, code: &Code, window: &[u8]) -> Vec<u64> {
        solutions_from(&self.rows, code.slots(window), self.shift, code.bits)
    }
}

/// What the scan for relations found, including the ones that just missed.
struct Scan {
    candidates: usize,
    exact: usize,
    windows: usize,
    closest: Vec<(usize, u64)>,
}

/// Relations that may depend on the context: the same freedom the ladder takes with answers.
struct Conditional {
    context: usize,
    shift: u32,
    rows: HashMap<u64, Vec<u64>>,
    counts: HashMap<u64, Vec<(u8, u32)>>,
    contexts: usize,
    bits_window: usize,
    independent: usize,
    degrees: usize,
    distinct: usize,
    unique: usize,
    over: usize,
}

fn key_of(window: &[u8]) -> u64 {
    let mut key = 0u64;
    for symbol in window {
        key = (key << 8) | u64::from(*symbol);
    }
    key
}

/// The relations a set of continuations obeys, and the rank of the differences between them.
fn relation_rows(list: &[(u8, u32)], code: &Code, shift: u32) -> (Vec<u64>, usize) {
    let base = code.vector(list[0].0);
    let mut differences: Vec<u64> = list.iter().map(|(y, _)| code.vector(*y) ^ base).collect();
    let rank = reduce(&mut differences);
    let mut rows = Vec::new();
    for vector in 1..(1u64 << code.bits) {
        if differences.iter().all(|difference| !parity(vector & *difference)) {
            rows.push(vector << shift);
        }
    }
    // The null space holds every combination of its basis, so keep the basis: the graph and the
    // solve are measured on independent relations, not on their duplicates.
    reduce(&mut rows);
    (rows, rank)
}

impl Conditional {
    fn build(context: usize, code: &Code, train: &[u8], ordered: bool) -> Self {
        let shift = (context * code.bits) as u32;
        let mut counts: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
        for position in context..train.len() {
            let key = key_of(&train[position - context..position]);
            let list = counts.entry(key).or_default();
            match list.iter_mut().find(|(symbol, _)| *symbol == train[position]) {
                Some((_, count)) => *count += 1,
                None => list.push((train[position], 1)),
            }
        }
        for list in counts.values_mut() {
            list.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
        }
        let mut rows: HashMap<u64, Vec<u64>> = HashMap::new();
        let mut sets: HashSet<Vec<u64>> = HashSet::new();
        let (mut independent, mut degrees, mut unique, mut over) = (0usize, 0usize, 0, 0);
        for (key, list) in &counts {
            let (relation, rank) = relation_rows(list, code, shift);
            independent += code.bits - rank;
            degrees += rank;
            if rank == 0 {
                unique += 1;
            }
            if (1usize << rank) > list.len() {
                over += 1;
            }
            sets.insert(relation.to_vec());
            let mut relation = relation;
            // Radix order at the only level where it can matter: the rows one prediction reads.
            if ordered {
                relation.sort_unstable();
            }
            rows.insert(*key, relation);
        }
        let contexts = counts.len();
        Self {
            context,
            shift,
            rows,
            counts,
            contexts,
            bits_window: (context + 1) * code.bits,
            independent,
            degrees,
            distinct: sets.len(),
            unique,
            over,
        }
    }

    fn open(&self, code: &Code, window: &[u8]) -> Vec<u64> {
        let key = key_of(&window[window.len() - self.context..]);
        let empty: Vec<u64> = Vec::new();
        let rows = self.rows.get(&key).unwrap_or(&empty);
        solutions_from(rows, code.slots(window), self.shift, code.bits)
    }

    fn counts_of(&self, window: &[u8]) -> Vec<(u8, u32)> {
        let key = key_of(&window[window.len() - self.context..]);
        match self.counts.get(&key) {
            Some(list) => list.to_vec(),
            None => Vec::new(),
        }
    }
}

fn map_of(list: &[(u8, u32)]) -> HashMap<u8, u32> {
    list.iter().copied().collect()
}

fn run_conditional(
    system: &Conditional,
    code: &Code,
    test: &[u8],
    unigram: &[f64],
    how: Pick,
) -> Tally {
    let mut tally = Tally::new();
    for position in system.context..test.len() {
        let window = &test[position - system.context..position];
        let key = key_of(window);
        let empty: Vec<u64> = Vec::new();
        let rows = system.rows.get(&key).unwrap_or(&empty);
        let outcome = solve(rows, code.slots(window), system.shift, code.bits, test[position], code);
        let counts = map_of(&system.counts_of(window));
        let picked = pick(&outcome.open, code, &counts, how);
        tally.score(test[position], picked, &outcome, &counts, unigram);
    }
    tally
}

fn run_global(
    system: &Global,
    code: &Code,
    test: &[u8],
    context: usize,
    unigram: &[f64],
    counts: &HashMap<u8, u32>,
    how: Pick,
) -> Tally {
    let mut tally = Tally::new();
    for position in context..test.len() {
        let window = &test[position - context..position];
        let outcome =
            solve(&system.rows, code.slots(window), system.shift, code.bits, test[position], code);
        let picked = pick(&outcome.open, code, counts, how);
        tally.score(test[position], picked, &outcome, counts, unigram);
    }
    tally
}

/// The constraint graph: a node per relation, an edge when two relations share a bit of the answer.
struct Graph {
    nodes: usize,
    edges: usize,
    degree: usize,
    cliques: usize,
    cyclic: usize,
}

fn graph_of(system: &Conditional, code: &Code) -> Graph {
    let answer = (1u64 << code.bits) - 1;
    let (mut nodes, mut edges, mut degree, mut cliques, mut cyclic) = (0, 0, 0, 0, 0);
    for relation in system.rows.values() {
        let masks: Vec<u64> = relation.iter().map(|row| (row >> system.shift) & answer).collect();
        let count = masks.len();
        nodes += count;
        let mut here = 0usize;
        let mut triangle = false;
        for first in 0..count {
            for second in first + 1..count {
                if masks[first] & masks[second] != 0 {
                    here += 1;
                }
            }
        }
        for first in 0..count {
            for second in first + 1..count {
                for third in second + 1..count {
                    if masks[first] & masks[second] != 0
                        && masks[second] & masks[third] != 0
                        && masks[first] & masks[third] != 0
                    {
                        triangle = true;
                    }
                }
            }
        }
        edges += here;
        degree += if count > 0 { 2 * here } else { 0 };
        if count > 1 && here == count * (count - 1) / 2 {
            cliques += 1;
        }
        if triangle {
            cyclic += 1;
        }
    }
    Graph { nodes, edges, degree, cliques, cyclic }
}

/// Propagation over the graph: resolve a relation once a single bit in it is unknown, repeat.
fn propagate(rows: &[u64], fixed: u64, shift: u32, bits: usize) -> (usize, u64) {
    let answer = (1u64 << bits) - 1;
    let (mut known, mut value) = (0u64, 0u64);
    loop {
        let mut moved = false;
        for row in rows {
            let unknown = (row >> shift) & answer;
            if unknown & !known == 0 {
                continue;
            }
            let left = unknown & !known;
            if left.count_ones() == 1 {
                let bit = left.trailing_zeros();
                let rest = parity(row & fixed) ^ parity(unknown & known & value);
                known |= 1u64 << bit;
                if rest {
                    value |= 1u64 << bit;
                }
                moved = true;
            }
        }
        if !moved {
            break;
        }
    }
    (known.count_ones() as usize, value)
}

fn run_propagation(system: &Conditional, code: &Code, test: &[u8]) -> (f64, f64, f64, usize) {
    let (mut forced, mut walk_time, mut eliminate_time, mut scored) = (0usize, 0f64, 0f64, 0usize);
    for position in system.context..test.len() {
        let window = &test[position - system.context..position];
        let key = key_of(window);
        let empty: Vec<u64> = Vec::new();
        let rows = system.rows.get(&key).unwrap_or(&empty);
        let fixed = code.slots(window);
        let started = Instant::now();
        let (bits, _) = propagate(rows, fixed, system.shift, code.bits);
        walk_time += started.elapsed().as_secs_f64();
        let started = Instant::now();
        let split = forward(rows, fixed, system.shift, code.bits);
        eliminate_time += started.elapsed().as_secs_f64();
        forced += bits;
        let _ = split;
        scored += 1;
    }
    (
        forced as f64 / scored as f64,
        walk_time * 1e9 / scored as f64,
        eliminate_time * 1e9 / scored as f64,
        scored,
    )
}

fn run_ladder(train: &[u8], test: &[u8], context: usize, unigram: &[f64]) -> (f64, f64) {
    let mut counts: HashMap<u64, Vec<(u8, u32)>> = HashMap::new();
    for position in context..train.len() {
        let key = key_of(&train[position - context..position]);
        let list = counts.entry(key).or_default();
        match list.iter_mut().find(|(symbol, _)| *symbol == train[position]) {
            Some((_, count)) => *count += 1,
            None => list.push((train[position], 1)),
        }
    }
    let (mut right, mut nll, mut scored) = (0usize, 0f64, 0usize);
    for position in context..test.len() {
        let key = key_of(&test[position - context..position]);
        let empty: Vec<(u8, u32)> = Vec::new();
        let list = counts.get(&key).unwrap_or(&empty);
        let total: u32 = list.iter().map(|(_, count)| *count).sum();
        let hit = list.iter().find(|(symbol, _)| *symbol == test[position]).map_or(0, |(_, c)| *c);
        nll -= ((f64::from(hit) + unigram[usize::from(test[position])]) / (f64::from(total) + 1.0))
            .log2();
        let best = list
            .iter()
            .max_by_key(|(symbol, count)| (*count, std::cmp::Reverse(*symbol)))
            .map(|(symbol, _)| *symbol);
        if best == Some(test[position]) || (best.is_none() && test[position] == 0) {
            right += 1;
        }
        scored += 1;
    }
    (100.0 * right as f64 / scored as f64, nll / scored as f64)
}

fn generate_conditional(
    system: &Conditional,
    code: &Code,
    alphabet: &Alphabet,
    steps: usize,
) -> Vec<u8> {
    let seed: Vec<u32> = SEED.chars().map(|c| c as u32).collect();
    let mut window = alphabet.encode(&seed);
    while window.len() < system.context {
        window.insert(0, 0);
    }
    let mut written = Vec::with_capacity(steps);
    for _ in 0..steps {
        let tail = &window[window.len() - system.context..];
        let open = system.open(code, tail);
        let counts = map_of(&system.counts_of(tail));
        let picked = pick(&open, code, &counts, Pick::Frequent).unwrap_or(0);
        written.push(picked);
        window.push(picked);
    }
    written
}

fn generate_global(
    system: &Global,
    code: &Code,
    alphabet: &Alphabet,
    context: usize,
    counts: &HashMap<u8, u32>,
    steps: usize,
) -> Vec<u8> {
    let seed: Vec<u32> = SEED.chars().map(|c| c as u32).collect();
    let mut window = alphabet.encode(&seed);
    while window.len() < context {
        window.insert(0, 0);
    }
    let mut written = Vec::with_capacity(steps);
    for _ in 0..steps {
        let tail = &window[window.len() - context..];
        let open = system.open(code, tail);
        let picked = pick(&open, code, counts, Pick::Frequent).unwrap_or(0);
        written.push(picked);
        window.push(picked);
    }
    written
}

fn report_generation(label: &str, written: &[u8], train: &[u8], alphabet: &Alphabet) {
    let seen = grams(train, 12);
    let copied = written.windows(12).filter(|window| seen.contains(&fold(window))).count();
    let copy = 100.0 * copied as f64 / (written.len() - 11) as f64;
    let mut period = 0usize;
    for candidate in 1..=64 {
        let mut start = written.len();
        while start > candidate && written[start - 1] == written[start - 1 - candidate] {
            start -= 1;
        }
        if written.len() - start >= 24 && written.len() - start >= 3 * candidate {
            period = candidate;
            break;
        }
    }
    let mut distinct = [false; 256];
    for symbol in written {
        distinct[usize::from(*symbol)] = true;
    }
    let share = 100.0 * distinct.iter().filter(|seen| **seen).count() as f64 / written.len() as f64;
    let longest = longest_match(written, train);
    println!(
        "GEN|{label}|copy {copy:.2}%|period {period}|longest match {longest}|distinct {share:.1}%"
    );
    let text: String = written
        .iter()
        .map(|symbol| char::from_u32(alphabet.tokens[usize::from(*symbol)]).unwrap_or('?'))
        .collect();
    let cut = text.char_indices().nth(200).map(|(at, _)| at).unwrap_or(text.len());
    println!("RAW|{label}|{}", &text[..cut]);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let context: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(2);
    let by_codepoint: bool = args.get(2).and_then(|a| a.parse::<usize>().ok()).unwrap_or(0) == 1;
    let span: usize = args.get(3).and_then(|a| a.parse().ok()).unwrap_or(SPAN);
    let limit: usize = args.get(4).and_then(|a| a.parse().ok()).unwrap_or(0);

    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> =
        String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> =
        String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let vocab = match limit {
        0 => alphabet.len(),
        cap => cap.min(alphabet.len()),
    };
    // Everything past the cap reads as the commonest letter, which is what a smaller alphabet
    // does with a letter it does not hold.
    let keep = |symbol: u8| if usize::from(symbol) < vocab { symbol } else { 0 };
    let train: Vec<u8> = alphabet.encode(&train_letters).into_iter().map(keep).collect();
    let test: Vec<u8> = alphabet.encode(&test_letters).into_iter().map(keep).collect();
    let code = Code::new(&alphabet, vocab, by_codepoint);
    let mut counts: HashMap<u8, u32> = HashMap::new();
    for symbol in &train {
        *counts.entry(*symbol).or_insert(0) += 1;
    }
    let total: f64 = train.len() as f64;
    let mut unigram = vec![0f64; vocab];
    for (symbol, count) in &counts {
        unigram[usize::from(*symbol)] = f64::from(*count) / total;
    }
    let empty_patterns = code.letter.iter().filter(|letter| letter.is_none()).count();
    println!(
        "NOTE|context {context}|code {}|vocabulary {vocab} of {}|bits a symbol {}|patterns with no letter {empty_patterns}",
        if by_codepoint { "codepoint order" } else { "frequency order" },
        alphabet.len(),
        code.bits
    );

    let end = (context + span).min(test.len() - 1);
    let held = &test[..end];

    let started = Instant::now();
    let mut scan = Scan { candidates: 0, exact: 0, windows: 0, closest: Vec::new() };
    let global = Global::extract(context, &code, &train, &mut scan);
    let extract_time = started.elapsed().as_secs_f64();
    println!(
        "GLOBAL|slots {}|candidates {}|windows {}|exact relations {}|independent {}|degrees of freedom {}|constraint to bit {:.4}|{:.2}%|extract {extract_time:.2}s",
        global.slots,
        scan.candidates,
        scan.windows,
        scan.exact,
        global.rows.len(),
        global.slots - global.rows.len(),
        global.rows.len() as f64 / global.slots as f64,
        100.0 * global.rows.len() as f64 / global.slots as f64
    );
    for (broken, mask) in &scan.closest {
        println!(
            "CLOSEST|mask {mask:016x}|slots {}|broken {broken} of {} = {:.4}%",
            (0..64).filter(|bit| (mask >> bit) & 1 == 1).count(),
            scan.windows,
            100.0 * *broken as f64 / scan.windows as f64
        );
    }

    let started = Instant::now();
    let conditional = Conditional::build(context, &code, &train, false);
    let ordered = Conditional::build(context, &code, &train, true);
    let build_time = started.elapsed().as_secs_f64();
    let contexts = conditional.contexts as f64;
    let answer_bits = code.bits as f64;
    println!(
        "CONDITIONAL|contexts {}|bits an answer {}|bits a window {}|mean constraints {:.3} ({:.2}% of the answer)|mean degrees of freedom {:.3}|mean solutions {:.2}|constraint to window bit {:.4}|distinct relation sets {}|unique contexts {} ({:.2}%)|over-generating {} ({:.2}%)|build {build_time:.2}s",
        conditional.contexts,
        code.bits,
        conditional.bits_window,
        conditional.independent as f64 / contexts,
        100.0 * conditional.independent as f64 / contexts / answer_bits,
        conditional.degrees as f64 / contexts,
        ((conditional.degrees as f64 / contexts) as f64).exp2(),
        conditional.independent as f64 / contexts / conditional.bits_window as f64,
        conditional.distinct,
        conditional.unique,
        100.0 * conditional.unique as f64 / contexts,
        conditional.over,
        100.0 * conditional.over as f64 / contexts
    );

    let graph = graph_of(&conditional, &code);
    let nodes = graph.nodes as f64;
    println!(
        "DAG|nodes {}|edges {}|edges per node {:.3}|mean degree {:.3}|contexts that are cliques {} of {} ({:.2}%)|contexts with a cycle {} ({:.2}%)",
        graph.nodes,
        graph.edges,
        graph.edges as f64 / nodes,
        graph.degree as f64 / nodes,
        graph.cliques,
        conditional.contexts,
        100.0 * graph.cliques as f64 / conditional.contexts as f64,
        graph.cyclic,
        100.0 * graph.cyclic as f64 / conditional.contexts as f64
    );
    let (propagated, propagate_ns, eliminate_ns, counted) = run_propagation(&conditional, &code, held);
    let (sorted_bits, sorted_ns, _, _) = run_propagation(&ordered, &code, held);
    println!(
        "RADIX|propagate as built {propagate_ns:.0} ns|propagate in signature order {sorted_ns:.0} ns|bits forced {propagated:.3} against {sorted_bits:.3}"
    );
    let eliminated = run_conditional(&conditional, &code, held, &unigram, Pick::Frequent);
    println!(
        "PROPAGATE|bits forced by walking the graph {propagated:.3}|bits forced by elimination {:.3}|propagate {propagate_ns:.0} ns|eliminate {eliminate_ns:.0} ns|{counted} predictions",
        eliminated.forced_bits()
    );

    for how in [Pick::First, Pick::Frequent] {
        let name = if how == Pick::First { "first" } else { "frequent" };
        let tally = run_global(&global, &code, held, context, &unigram, &counts, how);
        println!(
            "RESULT|global|{name}|{:.2}|{:.4}|{:.4}|{:.3}|{:.2}|{:.0}|{:.0}|{}",
            tally.accuracy(),
            tally.bits(),
            tally.bits_system(),
            tally.forced_bits(),
            tally.contradiction_rate(),
            tally.forward_nanoseconds(),
            tally.backward_nanoseconds(),
            tally.scored
        );
        let tally = run_conditional(&conditional, &code, held, &unigram, how);
        println!(
            "RESULT|conditional|{name}|{:.2}|{:.4}|{:.4}|{:.3}|{:.2}|{:.0}|{:.0}|{}",
            tally.accuracy(),
            tally.bits(),
            tally.bits_system(),
            tally.forced_bits(),
            tally.contradiction_rate(),
            tally.forward_nanoseconds(),
            tally.backward_nanoseconds(),
            tally.scored
        );
    }

    let (ladder_accuracy, ladder_bits) = run_ladder(&train, held, context, &unigram);
    println!(
        "RESULT|ladder|frequent|{ladder_accuracy:.2}|{ladder_bits:.4}|-|-|-|-|{}",
        held.len() - context
    );

    let written = generate_conditional(&conditional, &code, &alphabet, WRITTEN);
    report_generation("conditional", &written, &train, &alphabet);
    let written = generate_global(&global, &code, &alphabet, context, &counts, WRITTEN);
    report_generation("global", &written, &train, &alphabet);
}
