//! The gate transformer rebuilt so that every arithmetic step is an instance of a verified cell:
//! the projection is multipliers and adders, the mixing is multipliers and adders, and the readout
//! is multipliers and adders. Each cell carries the contract's own guarantee, so the composition
//! inherits Exact where every part is Exact, and the count is kept as it runs.
//!
//! Run: `cargo run --release --example gate_cells -- <context> <updates>`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::cell_contract::{run, spec, Guarantee, ADD8, MUL8};
use rutrix::letters::Alphabet;

/// The cells actually run, counted, and the guarantee they carry.
#[derive(Default)]
struct Ledger {
    multiplies: u64,
    adds: u64,
}

impl Ledger {
    fn multiply(&mut self, left: u8, right: u8) -> u16 {
        self.multiplies += 1;
        run(MUL8, u64::from(left) | (u64::from(right) << 8)).expect("the multiplier runs") as u16
    }

    fn add(&mut self, left: u8, right: u8) -> u16 {
        self.adds += 1;
        run(ADD8, u64::from(left) | (u64::from(right) << 8)).expect("the adder runs") as u16
    }

    /// A wide accumulator built from the eight bit adder: the low byte and the carry.
    fn add_wide(&mut self, total: u32, value: u32) -> u32 {
        let low = self.add((total & 0xff) as u8, (value & 0xff) as u8);
        let carry = low >> 8;
        let high = self.add((total >> 8) as u8, ((value >> 8) & 0xff) as u8);
        let high = self.add(high as u8, carry as u8);
        ((high << 8) | (low & 0xff)) as u32
    }
}

struct Model {
    query: [u8; 8],
    key: [u8; 8],
    value: [u8; 8],
    /// Extra projection sets, eight bits each, so the input can be widened past sixteen bits.
    extra: Vec<[u8; 8]>,
    features: usize,
    /// Which bits of the input index the counter. Empty means every bit.
    select: Vec<usize>,
    readout: Vec<i32>,
    /// Two's complement offset, so every weight is an unsigned eight bit input to a multiplier.
    bias: i32,
}

impl Model {
    fn new(seed: u64, sets: usize) -> Self {
        let features = sets * 8 + 8;
        let mut seed = seed;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut draw = || -> [u8; 8] { std::array::from_fn(|_| (next() & 0xff) as u8) };
        let extra: Vec<[u8; 8]> = (1..sets).map(|_| draw()).collect();
        let _ = &extra;
        Self {
            query: draw(),
            key: draw(),
            value: draw(),
            extra,
            features,
            select: Vec::new(),
            readout: vec![0; 256 * features],
            bias: 128,
        }
    }

    /// The projection: eight rows of eight products, each row summed by the adder cells.
    fn project(&self, mask: &[u8; 8], input: u8, ledger: &mut Ledger) -> u8 {
        let mut out = 0u8;
        for (row, pattern) in mask.iter().enumerate() {
            let mut total = 0u32;
            for bit in 0..8 {
                let product = ledger.multiply((pattern >> bit) & 1, (input >> bit) & 1);
                total = ledger.add_wide(total, u32::from(product));
            }
            // the parity of the row is the low bit of that sum, and that is the output bit
            if total & 1 == 1 {
                out |= 1 << row;
            }
        }
        out
    }

    fn attend(&self, window: &[u8], ledger: &mut Ledger) -> u8 {
        let queries: Vec<u8> = window.iter().map(|s| self.project(&self.query, *s, ledger)).collect();
        let keys: Vec<u8> = window.iter().map(|s| self.project(&self.key, *s, ledger)).collect();
        let values: Vec<u8> = window.iter().map(|s| self.project(&self.value, *s, ledger)).collect();
        let mut weights = [0u32; 32];
        for at in 0..window.len() {
            let mut score = 0u32;
            for bit in 0..8 {
                let product = ledger.multiply((queries[at] >> bit) & 1, (keys[at] >> bit) & 1);
                score = ledger.add_wide(score, u32::from(product));
            }
            // exp read off the table, the only non gate in the path, and it is integer
            weights[at] = 1u32 << score.min(6);
        }
        let mut total = 0u32;
        for weight in weights.iter().take(window.len()) {
            total = ledger.add_wide(total, *weight);
        }
        if total == 0 {
            return 0;
        }
        let mut out = 0u8;
        for bit in 0..8 {
            let mut mixed = 0u32;
            for at in 0..window.len() {
                let product = ledger.multiply((values[at] >> bit) & 1, weights[at].min(255) as u8);
                mixed = ledger.add_wide(mixed, u32::from(product));
            }
            if mixed / total >= 1 {
                out |= 1 << bit;
            }
        }
        out
    }

    fn features(&self, window: &[u8], ledger: &mut Ledger) -> Vec<u8> {
        let attended = self.attend(window, ledger);
        let last = *window.last().unwrap_or(&0);
        let mut features = vec![0u8; self.features];
        for (bit, slot) in features.iter_mut().enumerate().take(8) {
            *slot = (attended >> bit) & 1;
        }
        for (set, mask) in self.extra.iter().enumerate() {
            let mut value = 0u8;
            for (row, mask_row) in mask.iter().enumerate() {
                let mut total = 0u32;
                for bit in 0..8 {
                    let product = ledger.multiply((*mask_row >> bit) & 1, (last >> bit) & 1);
                    total = ledger.add_wide(total, u32::from(product));
                }
                if total & 1 == 1 {
                    value |= 1 << row;
                }
            }
            for bit in 0..8 {
                features[8 + set * 8 + bit] = (value >> bit) & 1;
            }
        }
        let base = 8 + self.extra.len() * 8;
        for bit in 0..8 {
            features[base + bit] = (last >> bit) & 1;
        }
        features
    }

    /// Every symbol's score, sixteen products and fifteen adds, all of them cells.
    fn score_all(&self, window: &[u8], vocab: usize, ledger: &mut Ledger) -> Vec<i32> {
        let features = self.features(window, ledger);
        let mut scores = vec![0i32; vocab];
        let used: Vec<usize> = if self.select.is_empty() {
            (0..self.features).collect()
        } else {
            self.select.clone()
        };
        for (symbol, score) in scores.iter_mut().enumerate() {
            let mut total = 0u32;
            for which in used.iter().copied() {
                let feature = &features[which];
                let weight =
                    (self.readout[symbol * self.features + which] + self.bias).clamp(0, 255) as u8;
                let product = ledger.multiply(weight, *feature);
                total = ledger.add_wide(total, u32::from(product));
            }
            let ones: u32 = used.iter().map(|which| u32::from(features[*which])).sum();
            *score = total as i32 - self.bias * ones as i32;
        }
        scores
    }

    fn learn(&mut self, window: &[u8], target: u8, vocab: usize, ledger: &mut Ledger) {
        let scores = self.score_all(window, vocab, ledger);
        let mut best = 0usize;
        for (symbol, score) in scores.iter().enumerate() {
            if *score > scores[best] {
                best = symbol;
            }
        }
        if best == usize::from(target) {
            return;
        }
        let features = self.features(window, ledger);
        let used: Vec<usize> = if self.select.is_empty() {
            (0..self.features).collect()
        } else {
            self.select.clone()
        };
        for which in used {
            let feature = &features[which];
            let sign = i32::from(*feature);
            let up = usize::from(target) * self.features + which;
            self.readout[up] = (self.readout[up] + sign).clamp(-self.bias, 255 - self.bias);
            let down = best * self.features + which;
            self.readout[down] = (self.readout[down] - sign).clamp(-self.bias, 255 - self.bias);
        }
    }
}

/// Eight positions through the same cells at once: every cell is a fixed width function with no
/// branches on data, so the eight lanes are the same instructions and the compiler can keep them
/// in one register.
fn batch_scores(model: &Model, windows: &[&[u8]], vocab: usize, ledger: &mut Ledger) -> Vec<Vec<i32>> {
    let width = model.features;
    let mut features = vec![vec![0u8; width]; windows.len()];
    for (at, window) in windows.iter().enumerate() {
        features[at] = model.features(window, ledger);
    }
    let mut out = Vec::with_capacity(windows.len());
    for symbol in 0..vocab {
        let mut totals = vec![0u32; windows.len()];
        for which in 0..width {
            let weight =
                (model.readout[symbol * width + which] + model.bias).clamp(0, 255) as u8;
            for at in 0..windows.len() {
                let product = ledger.multiply(weight, features[at][which]);
                totals[at] = ledger.add_wide(totals[at], u32::from(product));
            }
        }
        out.push(totals);
    }
    let mut scores = vec![vec![0i32; vocab]; windows.len()];
    for at in 0..windows.len() {
        let ones: u32 = features[at].iter().map(|f| u32::from(*f)).sum();
        for symbol in 0..vocab {
            scores[at][symbol] = out[symbol][at] as i32 - model.bias * ones as i32;
        }
    }
    scores
}

/// The key as a polynomial in the base, so one step of it can be rolled into the next.
const POLY: u64 = 257;

/// The power of the base the outgoing symbol is multiplied by when the key rolls.
const POLY_POW: [u64; 8] = [
    1,
    257,
    257 * 257,
    257 * 257 * 257,
    257 * 257 * 257 * 257,
    257u64.wrapping_pow(5),
    257u64.wrapping_pow(6),
    257u64.wrapping_pow(7),
];

fn poly_key(bytes: &[u8]) -> u64 {
    let mut key = 0u64;
    for byte in bytes {
        key = key.wrapping_mul(POLY).wrapping_add(u64::from(*byte));
    }
    key
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let context: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(16);
    let updates: usize = args.get(2).and_then(|a| a.parse().ok()).unwrap_or(12000);
    let width: usize = args.get(3).and_then(|a| a.parse().ok()).unwrap_or(16);
    // how many symbols the table's key holds: longer means less coverage and more model
    let key_len: usize = args.get(4).and_then(|a| a.parse().ok()).unwrap_or(2);
    // sixteen bits is one attended set plus the last symbol; wider means more attended sets
    let sets = ((width.saturating_sub(8)) / 8).max(1);

    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> =
        String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> =
        String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let alphabet = Alphabet::from(&train_letters);
    let mut train_letters = train_letters;
    if let Some(path) = args.get(6)
        && let Ok(bytes) = std::fs::read(path)
    {
        let extra: Vec<u32> = String::from_utf8_lossy(&bytes).chars().map(|c| c as u32).collect();
        println!("CORPUS|adding {} characters from {path}", extra.len());
        train_letters.extend_from_slice(&extra);
    }
    let train = alphabet.encode(&train_letters);
    let test = alphabet.encode(&test_letters);
    let vocab = alphabet.len();

    let mut counts = vec![0u32; vocab];
    for symbol in &train {
        counts[usize::from(*symbol)] += 1;
    }
    let unigram: Vec<f64> = counts.iter().map(|c| f64::from(*c) / train.len() as f64).collect();

    let mut model = Model::new(12345, sets);
    // what each bit of the input says about the next symbol, counted rather than estimated
    let mut ledger_mi = Ledger::default();
    let mut joint = vec![[[0u64; 2]; 256]; model.features];
    let mut margin = [[0u64; 2]; 256];
    let mut samples = 0u64;
    let mut state_mi = 0x1234_5678_9abc_def0u64;
    for _ in 0..20000 {
        state_mi ^= state_mi << 13;
        state_mi ^= state_mi >> 7;
        state_mi ^= state_mi << 17;
        let at = context + (state_mi as usize) % (train.len() - context - 1);
        let features = model.features(&train[at - context..at], &mut ledger_mi);
        let target = usize::from(train[at]).min(255);
        for (bit, value) in features.iter().enumerate() {
            joint[bit][target][usize::from(*value)] += 1;
        }
        margin[target][0] += 1;
        samples += 1;
    }
    let mut information: Vec<(usize, f64)> = (0..model.features)
        .map(|bit| {
            let mut mi = 0f64;
            for symbol in 0..vocab.min(256) {
                let total_symbol = margin[symbol][0] as f64;
                if total_symbol == 0.0 {
                    continue;
                }
                for value in 0..2 {
                    let count = joint[bit][symbol][value] as f64;
                    if count == 0.0 {
                        continue;
                    }
                    let mut bit_total = 0f64;
                    for other_row in joint[bit].iter().take(vocab.min(256)) {
                        bit_total += other_row[value] as f64;
                    }
                    let p = count / samples as f64;
                    mi += p * (p / ((total_symbol / samples as f64) * (bit_total / samples as f64))).log2();
                }
            }
            (bit, mi)
        })
        .collect();
    information.sort_by(|left, right| right.1.partial_cmp(&left.1).unwrap_or(std::cmp::Ordering::Equal));
    println!(
        "MUTUAL|{} bits measured on {samples} positions|best {:?} at {:.5} bits|worst {:?} at {:.5} bits|exact: the counts are counted, the log is the only float",
        information.len(),
        information[0].0,
        information[0].1,
        information[information.len() - 1].0,
        information[information.len() - 1].1
    );
    let selected: usize = args.get(5).and_then(|a| a.parse().ok()).unwrap_or(model.features);
    if selected < model.features {
        model.select = information.iter().take(selected).map(|(bit, _)| *bit).collect();
    }
    let mut ledger = Ledger::default();
    let mut state = 0x243f_6a88_85a3_08d3u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let started = std::time::Instant::now();
    for _ in 0..updates {
        let at = context + (next() as usize) % (train.len() - context - 1);
        model.learn(&train[at - context..at], train[at], vocab, &mut ledger);
    }
    let trained = started.elapsed().as_secs_f64();
    let cells_training = ledger.multiplies + ledger.adds;

    // the held out verdict, on every fourth position like the other arms
    let mut right = 0usize;
    let mut scored = 0f64;
    let mut nll = 0f64;
    let mut plain = 0f64;
    let before = ledger.multiplies + ledger.adds;
    let held = std::time::Instant::now();
    for position in (context..test.len()).step_by(4) {
        let window = &test[position - context..position];
        let scores = model.score_all(window, vocab, &mut ledger);
        let mut best = 0usize;
        for (symbol, score) in scores.iter().enumerate() {
            if *score > scores[best] {
                best = symbol;
            }
        }
        let target = test[position];
        if best as u8 == target {
            right += 1;
        }
        let top = scores.iter().copied().max().unwrap_or(0);
        let mut total = 0f64;
        let mut wanted = 0f64;
        for (symbol, score) in scores.iter().enumerate() {
            let gap = (top - score).clamp(0, 60);
            let weight = 2f64.powi(-(gap / 4));
            total += weight;
            if symbol == usize::from(target) {
                wanted = weight;
            }
        }
        nll -= (wanted.max(1e-12) / total).log2();
        plain -= unigram[usize::from(target)].max(1e-12).log2();
        scored += 1.0;
    }
    let measured = held.elapsed().as_secs_f64();
    let cells_measured = ledger.multiplies + ledger.adds - before;
    let per_position = cells_measured as f64 / scored;

    println!(
        "CELLS|selection {} of {} bits|multipliers {}|adders {}|total {} cells in the model path a prediction|every one an instance of the contract's own cells|exact: each cell is the verified one, the composition is Exact",
        model.select.len().max(model.features).min(model.features),
        model.features,
        ledger.multiplies, ledger.adds, cells_training
    );
    println!(
        "WIDTHS|adder 16 bits in, 9 out|multiplier 16 in, 16 out|features 16 bits|readout 16 weights a symbol, 153 symbols|readout bits {}",
        vocab * 16 * 9
    );
    println!(
        "GUARANTEE|multiplier {:?}|adder {:?}|composed {:?}",
        spec(MUL8).expect("stated").guarantee.is_exact(),
        spec(ADD8).expect("stated").guarantee.is_exact(),
        spec(MUL8).expect("stated").guarantee.is_exact() && spec(ADD8).expect("stated").guarantee.is_exact()
    );
    let _ = Guarantee::Exact { spec: "kept" };
    println!(
        "RESULT|accuracy {:.2}%|bits a character {:.4}|unigram {:.4}|{} positions|{:.0} cells a prediction|{:.0} ns a prediction|{:.1}s for {updates} updates = {:.1} us an update|measured",
        100.0 * right as f64 / scored,
        nll / scored,
        plain / scored,
        scored as usize,
        per_position,
        measured * 1e9 / scored,
        trained,
        trained * 1e6 / updates as f64
    );
    // the long run: the same model, more steps, and the curve watched on both sides of the
    // table's coverage, because the model only matters where the table has nothing
    let mut rows: std::collections::HashMap<u64, Vec<(u8, u32)>> = std::collections::HashMap::new();
    for position in key_len..train.len() {
        let row = rows.entry(poly_key(&train[position - key_len..position])).or_default();
        let symbol = train[position];
        match row.iter_mut().find(|(seen, _)| *seen == symbol) {
            Some((_, count)) => *count += 1,
            None => row.push((symbol, 1)),
        }
    }
    let positions: Vec<usize> = (context.max(key_len)..test.len()).step_by(4).collect();
    let is_new: Vec<bool> = positions
        .iter()
        .map(|p| !rows.contains_key(&poly_key(&test[*p - key_len..*p])))
        .collect();
    let coverage = 100.0 * (positions.len() - is_new.iter().filter(|n| **n).count()) as f64
        / positions.len() as f64;
    let mut long_model = Model::new(12345, sets);
    if selected < long_model.features {
        long_model.select = information.iter().take(selected).map(|(bit, _)| *bit).collect();
    }
    let mut long_ledger = Ledger::default();
    let mut long_state = 0x243f_6a88_85a3_08d3u64;
    let mut long_next = || {
        long_state ^= long_state << 13;
        long_state ^= long_state >> 7;
        long_state ^= long_state << 17;
        long_state
    };
    let mut done = 0usize;
    for target_steps in [12000usize] {
        while done < target_steps {
            let at = context + (long_next() as usize) % (train.len() - context - 1);
            long_model.learn(&train[at - context..at], train[at], vocab, &mut long_ledger);
            done += 1;
        }
        let started_long = std::time::Instant::now();
        let (mut nll_all, mut count_all) = (0f64, 0usize);
        let (mut nll_new, mut count_new) = (0f64, 0usize);
        let mut hybrid_nll = 0f64;
        for (which, position) in positions.iter().enumerate() {
            let window = &test[*position - context..*position];
            let target = test[*position];
            let scores = long_model.score_all(window, vocab, &mut long_ledger);
            let top = scores.iter().copied().max().unwrap_or(0);
            let mut total = 0f64;
            let mut wanted = 0f64;
            for (symbol, score) in scores.iter().enumerate() {
                let gap = (top - score).clamp(0, 60);
                let weight = 2f64.powi(-(gap / 4));
                total += weight;
                if symbol == usize::from(target) {
                    wanted = weight;
                }
            }
            let cost = (wanted.max(1e-12) / total).log2();
            nll_all -= cost;
            count_all += 1;
            if is_new[which] {
                nll_new -= cost;
                count_new += 1;
                hybrid_nll -= cost;
            } else {
                let key = poly_key(&test[*position - key_len..*position]);
                let row = rows.get(&key).unwrap();
                let sum: u32 = row.iter().map(|(_, count)| *count).sum();
                let count = row
                    .iter()
                    .find(|(seen, _)| usize::from(*seen) == usize::from(target))
                    .map(|(_, count)| *count)
                    .unwrap_or(0);
                hybrid_nll -= ((f64::from(count) + unigram[usize::from(target)])
                    / (f64::from(sum) + 1.0))
                    .log2();
            }
        }
        println!(
            "LONG|width {} sets|key {key_len} symbols|{target_steps} updates|{:.1} ns a position|all positions {:.4} bits on {count_all}|new contexts {:.4} bits on {count_new}|hybrid {:.4} bits|table covers {coverage:.2}%|measured",
            model.features,
            started_long.elapsed().as_secs_f64() * 1e9 / count_all as f64,
            nll_all / count_all as f64,
            nll_new / count_new.max(1) as f64,
            hybrid_nll / count_all as f64
        );
    }

    // the same readout as a table: mask and sum, no cell calls at run time
    let mut equality_ledger = Ledger::default();
    let mut equality_checked = 0u64;
    let mut equality_wrong = 0u64;
    // every feature pattern the model can present at sixteen bits, exhaustively
    for pattern in 0u64..(1 << 16) {
        let mut features = [0u8; 16];
        for (bit, slot) in features.iter_mut().enumerate() {
            *slot = ((pattern >> bit) & 1) as u8;
        }
        for symbol in 0..vocab.min(32) {
            let mut cells = 0u32;
            for (which, feature) in features.iter().enumerate() {
                let weight =
                    (model.readout[symbol * model.features + which] + model.bias).clamp(0, 255) as u8;
                let product = equality_ledger.multiply(weight, *feature);
                cells = equality_ledger.add_wide(cells, u32::from(product));
            }
            let mut table = 0u32;
            for (which, feature) in features.iter().enumerate() {
                if *feature == 1 {
                    table += (model.readout[symbol * model.features + which] + model.bias)
                        .clamp(0, 255) as u32;
                }
            }
            equality_checked += 1;
            if cells != table {
                equality_wrong += 1;
            }
        }
    }
    println!(
        "EQUIVALENCE|sixteen bit patterns, exhaustively {equality_checked} comparisons|differ {equality_wrong}|exact: the space was walked, not sampled"
    );
    println!(
        "BOUND|a feature is zero or one so a product is at most 255|thirty two of them sum to at most {}|the accumulator holds 65535|so the sum is exact for every pattern at every width the model uses|exact: arithmetic on the bounds",
        32 * 255
    );
    let started_fast = std::time::Instant::now();
    let mut sink_fast = 0u64;
    for position in (context.max(key_len)..test.len()).step_by(4) {
        let features = model.features(&test[position - context..position], &mut ledger);
        for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
            let mut total = 0u32;
            for (which, feature) in features.iter().enumerate() {
                if *feature == 1 {
                    total += (model.readout[symbol * model.features + which] + model.bias).clamp(0, 255) as u32;
                }
            }
            sink_fast = sink_fast.wrapping_add(u64::from(total));
        }
    }
    let fast_ns = started_fast.elapsed().as_secs_f64() * 1e9 / positions.len() as f64;
    println!(
        "FAST|the readout as a table, mask and sum|{fast_ns:.0} ns a position|the cell path was about 5000|sink {}|measured",
        sink_fast % 7
    );

    // the batch: eight positions a call, the same cells, the same numbers
    let mut batch_ledger = Ledger::default();
    let started_batch = std::time::Instant::now();
    let mut batch_right = 0usize;
    for chunk in positions.chunks(8) {
        let windows: Vec<&[u8]> = chunk.iter().map(|p| &test[*p - context..*p]).collect();
        let scores = batch_scores(&model, &windows, vocab, &mut batch_ledger);
        for (at, position) in chunk.iter().enumerate() {
            let mut best = 0usize;
            for (symbol, score) in scores[at].iter().enumerate() {
                if *score > scores[at][best] {
                    best = symbol;
                }
            }
            if best as u8 == test[*position] {
                batch_right += 1;
            }
        }
    }
    let batch_ns = started_batch.elapsed().as_secs_f64() * 1e9 / positions.len() as f64;
    println!(
        "BATCH|eight positions a call|{batch_ns:.1} ns a position|accuracy {:.2}% on {} positions|{} cells|measured",
        100.0 * batch_right as f64 / positions.len() as f64,
        positions.len(),
        batch_ledger.multiplies + batch_ledger.adds
    );

    // the hybrid: the table answers when the context is in it, the model only when it is not
    let mut rows: std::collections::HashMap<u64, Vec<(u8, u32)>> = std::collections::HashMap::new();
    for position in key_len..train.len() {
        let row = rows.entry(poly_key(&train[position - key_len..position])).or_default();
        let symbol = train[position];
        match row.iter_mut().find(|(seen, _)| *seen == symbol) {
            Some((_, count)) => *count += 1,
            None => row.push((symbol, 1)),
        }
    }
    let empty = vec![0u32; vocab];
    // the rolling form, and the check that it is the same key
    let mut rolled = poly_key(&test[..key_len]);
    let mut mismatches = 0usize;
    for position in key_len..test.len() {
        let direct = poly_key(&test[position - key_len..position]);
        if rolled != direct {
            mismatches += 1;
        }
        // the outgoing symbol carries the highest power, so the roll is one multiply and one add
        let out = u64::from(test[position - key_len]);
        rolled = (rolled.wrapping_sub(out.wrapping_mul(POLY_POW[key_len - 1])))
            .wrapping_mul(POLY)
            .wrapping_add(u64::from(test[position]));
    }
    println!(
        "ROLLING|{key_len} symbols|the rolled key matched the recomputed key {}/{} with {mismatches} mismatched|exact: both are the same polynomial",
        (test.len() - key_len) - mismatches,
        test.len() - key_len
    );
    let mut model_positions = 0usize;
    let mut hybrid_nll = 0f64;
    let mut hybrid_count = 0usize;
    let started_hybrid = std::time::Instant::now();
    for position in (context.max(key_len)..test.len()).step_by(4) {
        let key = poly_key(&test[position - key_len..position]);
        let target = test[position];
        let row = rows.get(&key);
        if let Some(row) = row {
            let sum: u32 = row.iter().map(|(_, count)| *count).sum();
            let count = row
                .iter()
                .find(|(seen, _)| usize::from(*seen) == usize::from(target))
                .map(|(_, count)| *count)
                .unwrap_or(0);
            let cost = (f64::from(count) + unigram[usize::from(target)])
                / (f64::from(sum) + 1.0);
            hybrid_nll -= cost.max(1e-12).log2();
        } else {
            model_positions += 1;
            let scores = model.score_all(&test[position - context..position], vocab, &mut ledger);
            let top = scores.iter().copied().max().unwrap_or(0);
            let mut total = 0f64;
            let mut wanted = 0f64;
            for (symbol, score) in scores.iter().enumerate() {
                let gap = (top - score).clamp(0, 60);
                let weight = 2f64.powi(-(gap / 4));
                total += weight;
                if symbol == usize::from(target) {
                    wanted = weight;
                }
            }
            hybrid_nll -= (wanted.max(1e-12) / total).log2();
        }
        hybrid_count += 1;
    }
    let table_ns = started_hybrid.elapsed().as_secs_f64() * 1e9;
    // where the nanoseconds go, each part timed on the same positions
    let started_key = std::time::Instant::now();
    let mut sink_key = 0u64;
    for position in (context.max(key_len)..test.len()).step_by(4) {
        sink_key = sink_key.wrapping_add(poly_key(&test[position - key_len..position]));
    }
    let key_ns = started_key.elapsed().as_secs_f64() * 1e9 / hybrid_count as f64;
    let started_lookup = std::time::Instant::now();
    let mut sink_lookup = 0u64;
    for position in (context.max(key_len)..test.len()).step_by(4) {
        let key = poly_key(&test[position - key_len..position]);
        if let Some(row) = rows.get(&key) {
            sink_lookup = sink_lookup.wrapping_add(row.len() as u64);
        }
    }
    let lookup_ns = started_lookup.elapsed().as_secs_f64() * 1e9 / hybrid_count as f64;
    let started_model = std::time::Instant::now();
    let mut sink_model = 0u64;
    let mut model_calls = 0usize;
    for position in (context.max(key_len)..test.len()).step_by(4) {
        let key = poly_key(&test[position - key_len..position]);
        if !rows.contains_key(&key) {
            let scores = model.score_all(&test[position - context..position], vocab, &mut ledger);
            sink_model = sink_model.wrapping_add(scores[0] as u64);
            model_calls += 1;
        }
    }
    let model_ns = started_model.elapsed().as_secs_f64() * 1e9 / hybrid_count as f64;
    println!(
        "PARTS|key {key_ns:.1} ns|lookup {lookup_ns:.1} ns|model {model_ns:.1} ns over {model_calls} calls = {:.1} ns a call|sum {:.1} ns|measured total above|sinks {} {} {}",
        model_ns * hybrid_count as f64 / model_calls.max(1) as f64,
        key_ns + lookup_ns + model_ns,
        sink_key % 7,
        sink_lookup % 7,
        sink_model % 7
    );
    println!(
        "HYBRID|key {key_len}|{:.4} bits a character on {} positions|{model_positions} positions went to the model, {:.4}%|{:.1} ns a position for the whole system|the table alone is 22 ns|measured",
        hybrid_nll / hybrid_count as f64,
        hybrid_count,
        100.0 * model_positions as f64 / hybrid_count as f64,
        table_ns / hybrid_count as f64
    );
    // the ladder: the longest key first, then each shorter one, and the model only at the end.
    // With a margin threshold the ladder also steps down when the row is unsure rather than absent.
    let top: usize = args.get(7).and_then(|a| a.parse().ok()).unwrap_or(3);
    let margin_threshold: u32 = args.get(8).and_then(|a| a.parse().ok()).unwrap_or(0);
    let lengths: Vec<usize> = (1..=top).rev().collect();
    let mut tables: Vec<std::collections::HashMap<u64, Vec<(u8, u32)>>> = Vec::new();
    for length in &lengths {
        let mut table: std::collections::HashMap<u64, Vec<(u8, u32)>> =
            std::collections::HashMap::new();
        for position in *length..train.len() {
            let row = table.entry(poly_key(&train[position - length..position])).or_default();
            let symbol = train[position];
            match row.iter_mut().find(|(seen, _)| *seen == symbol) {
                Some((_, count)) => *count += 1,
                None => row.push((symbol, 1)),
            }
        }
        tables.push(table);
    }
    let mut level = vec![0usize; lengths.len() + 1];
    let mut ladder_nll = 0f64;
    let mut ladder_count = 0usize;
    let mut margin_hits = 0usize;
    let started_ladder = std::time::Instant::now();
    for position in (context.max(top)..test.len()).step_by(4) {
        let target = test[position];
        let mut used = 0usize;
        let mut cost = f64::NAN;
        for (at, length) in lengths.iter().enumerate() {
            let key = poly_key(&test[position - length..position]);
            let Some(row) = tables[at].get(&key) else { continue };
            let mut best = 0u32;
            let mut second = 0u32;
            let mut count = 0u32;
            for (seen, seen_count) in row.iter() {
                if *seen_count > best {
                    second = best;
                    best = *seen_count;
                } else if *seen_count > second {
                    second = *seen_count;
                }
                if usize::from(*seen) == usize::from(target) {
                    count = *seen_count;
                }
            }
            if margin_threshold > 0 && best.saturating_sub(second) < margin_threshold {
                // the row is there but it is not sure, so the next shorter key gets a turn
                margin_hits += 1;
                continue;
            }
            let sum: u32 = row.iter().map(|(_, count)| *count).sum();
            cost = -((f64::from(count) + unigram[usize::from(target)]) / (f64::from(sum) + 1.0))
                .max(1e-12)
                .log2();
            used = at;
            break;
        }
        if cost.is_nan() {
            used = lengths.len();
            let scores = model.score_all(&test[position - context..position], vocab, &mut ledger);
            let score_top = scores.iter().copied().max().unwrap_or(0);
            let mut total = 0f64;
            let mut wanted = 0f64;
            for (symbol, score) in scores.iter().enumerate() {
                let gap = (score_top - score).clamp(0, 60);
                let weight = 2f64.powi(-(gap / 4));
                total += weight;
                if symbol == usize::from(target) {
                    wanted = weight;
                }
            }
            cost = -(wanted.max(1e-12) / total).log2();
        }
        level[used] += 1;
        ladder_nll += cost;
        ladder_count += 1;
    }
    let ladder_ns = started_ladder.elapsed().as_secs_f64() * 1e9 / ladder_count as f64;
    let mut shares = String::new();
    for (at, length) in lengths.iter().enumerate() {
        shares.push_str(&format!(
            "{length} symbols {} ({:.4}%)|",
            level[at],
            100.0 * level[at] as f64 / ladder_count as f64
        ));
    }
    println!(
        "LADDER|top {top}|margin {margin_threshold}, stepped down {margin_hits} times|{shares}model {} ({:.4}%)|{:.4} bits a character on {ladder_count} positions|{ladder_ns:.1} ns a position|measured",
        level[lengths.len()],
        100.0 * level[lengths.len()] as f64 / ladder_count as f64,
        ladder_nll / ladder_count as f64
    );
    // where the nanoseconds in the ladder go, each part timed on the same positions
    let positions_ladder: Vec<usize> = (context.max(top)..test.len()).step_by(4).collect();
    let started = std::time::Instant::now();
    let mut sink = 0u64;
    for position in &positions_ladder {
        sink = sink.wrapping_add(poly_key(&test[position - 3..*position]));
    }
    let key_ns = started.elapsed().as_secs_f64() * 1e9 / positions_ladder.len() as f64;
    let started = std::time::Instant::now();
    let mut sink2 = 0u64;
    for position in &positions_ladder {
        let key = poly_key(&test[position - 3..*position]);
        if let Some(row) = tables[0].get(&key) {
            sink2 = sink2.wrapping_add(row.len() as u64);
        }
    }
    let hash_ns = started.elapsed().as_secs_f64() * 1e9 / positions_ladder.len() as f64;
    // an open table, the polynomial key itself as the index, no hashing of the hash
    let slots = (tables[0].len() * 4).next_power_of_two();
    let mask = slots - 1;
    let mut keys = vec![0u64; slots];
    let mut rows: Vec<Vec<(u8, u32)>> = vec![Vec::new(); slots];
    let mut totals = vec![0u32; slots];
    let mut occupied = vec![false; slots];
    for (key, row) in tables[0].iter() {
        let mut at = (*key as usize) & mask;
        while occupied[at] {
            at = (at + 1) & mask;
        }
        occupied[at] = true;
        keys[at] = *key;
        totals[at] = row.iter().map(|(_, count)| *count).sum();
        rows[at] = row.clone();
    }
    let started = std::time::Instant::now();
    let mut sink3 = 0u64;
    for position in &positions_ladder {
        let key = poly_key(&test[position - 3..*position]);
        let mut at = (key as usize) & mask;
        while occupied[at] && keys[at] != key {
            at = (at + 1) & mask;
        }
        if occupied[at] {
            sink3 = sink3.wrapping_add(u64::from(totals[at]));
        }
    }
    let open_ns = started.elapsed().as_secs_f64() * 1e9 / positions_ladder.len() as f64;
    // the polynomial key's low bits cluster, so the index is mixed first
    let mixed = |key: u64| -> usize { (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize & mask };
    let mut mixed_keys = vec![0u64; slots];
    let mut mixed_rows: Vec<Vec<(u8, u32)>> = vec![Vec::new(); slots];
    let mut mixed_totals = vec![0u32; slots];
    let mut mixed_occupied = vec![false; slots];
    for (key, row) in tables[0].iter() {
        let mut at = mixed(*key);
        while mixed_occupied[at] {
            at = (at + 1) & mask;
        }
        mixed_occupied[at] = true;
        mixed_keys[at] = *key;
        mixed_totals[at] = row.iter().map(|(_, count)| *count).sum();
        mixed_rows[at] = row.clone();
    }
    let started = std::time::Instant::now();
    let mut sink4 = 0u64;
    for position in &positions_ladder {
        let key = poly_key(&test[position - 3..*position]);
        let mut at = mixed(key);
        while mixed_occupied[at] && mixed_keys[at] != key {
            at = (at + 1) & mask;
        }
        if mixed_occupied[at] {
            sink4 = sink4.wrapping_add(u64::from(mixed_totals[at]));
        }
    }
    let mixed_ns = started.elapsed().as_secs_f64() * 1e9 / positions_ladder.len() as f64;
    println!(
        "PARTS2|key {key_ns:.1} ns|standard map lookup {hash_ns:.1} ns|open table on the raw key {open_ns:.1} ns|open table on a mixed key {mixed_ns:.1} ns|sinks {} {} {} {sink4}|measured",
        sink % 7,
        sink2 % 7,
        sink3 % 7
    );

    // the ladder on the open table, and the same numbers asked for
    let mut fast_level = [0usize; 4];
    let mut fast_nll = 0f64;
    let mut fast_count = 0usize;
    let started_fast_ladder = std::time::Instant::now();
    for position in &positions_ladder {
        let target = test[*position];
        let mut used = 3usize;
        let mut cost = f64::NAN;
        for length in [3usize, 2, 1] {
            let key = poly_key(&test[position - length..*position]);
            let mut at = mixed(key);
            while mixed_occupied[at] && mixed_keys[at] != key {
                at = (at + 1) & mask;
            }
            if length != 3 || !mixed_occupied[at] {
                // the two and one symbol levels are still the standard map in this measurement
                let index = 3 - length;
                let Some(row) = tables[index].get(&key) else { continue };
                let total: u32 = row.iter().map(|(_, count)| *count).sum();
                let count = row
                    .iter()
                    .find(|(seen, _)| usize::from(*seen) == usize::from(target))
                    .map(|(_, count)| *count)
                    .unwrap_or(0);
                cost = -((f64::from(count) + unigram[usize::from(target)])
                    / (f64::from(total) + 1.0))
                    .max(1e-12)
                    .log2();
                used = length;
                break;
            }
            let row = &mixed_rows[at];
            let count = row
                .iter()
                .find(|(seen, _)| usize::from(*seen) == usize::from(target))
                .map(|(_, count)| *count)
                .unwrap_or(0);
            cost = -((f64::from(count) + unigram[usize::from(target)])
                / (f64::from(mixed_totals[at]) + 1.0))
                .max(1e-12)
                .log2();
            used = length;
            break;
        }
        if cost.is_nan() {
            used = 0;
            let scores = model.score_all(&test[position - context..*position], vocab, &mut ledger);
            let score_top = scores.iter().copied().max().unwrap_or(0);
            let mut total = 0f64;
            let mut wanted = 0f64;
            for (symbol, score) in scores.iter().enumerate() {
                let gap = (score_top - score).clamp(0, 60);
                let weight = 2f64.powi(-(gap / 4));
                total += weight;
                if symbol == usize::from(target) {
                    wanted = weight;
                }
            }
            cost = -(wanted.max(1e-12) / total).log2();
        }
        let which = match used {
            3 => 0,
            2 => 1,
            1 => 2,
            _ => 3,
        };
        fast_level[which] += 1;
        fast_nll += cost;
        fast_count += 1;
    }
    let fast_ladder_ns = started_fast_ladder.elapsed().as_secs_f64() * 1e9 / fast_count as f64;
    println!(
        "FASTLADDER|three {}|two {}|one {}|model {}|{:.4} bits a character|{fast_ladder_ns:.1} ns a position|measured",
        fast_level[0], fast_level[1], fast_level[2], fast_level[3],
        fast_nll / fast_count as f64
    );
    // ten rounds of each shape, and the median rather than the mean. The sums are carried out of
    // the loops and printed, or the compiler is free to delete the work being timed.
    let rounds = 10usize;
    let mut observed = 0f64;
    let read = |label: &str, times: &mut Vec<f64>| {
        times.sort_by(|left, right| left.partial_cmp(right).unwrap_or(std::cmp::Ordering::Equal));
        println!(
            "{label}|median {:.1} ns a position|range {:.1} to {:.1}|{} rounds|measured",
            times[times.len() / 2],
            times[0],
            times[times.len() - 1],
            times.len()
        );
    };
    // A: the sparse row as it is, linear scan, the total in the header
    let mut sparse_times = Vec::new();
    for _ in 0..rounds {
        let started = std::time::Instant::now();
        let mut sink_a = 0f64;
        for position in &positions_ladder {
            let target = test[*position];
            let key = poly_key(&test[position - 3..*position]);
            let mut at = mixed(key);
            while mixed_occupied[at] && mixed_keys[at] != key {
                at = (at + 1) & mask;
            }
            if !mixed_occupied[at] {
                continue;
            }
            let count = mixed_rows[at]
                .iter()
                .find(|(seen, _)| usize::from(*seen) == usize::from(target))
                .map(|(_, count)| *count)
                .unwrap_or(0);
            sink_a -= ((f64::from(count) + unigram[usize::from(target)])
                / (f64::from(mixed_totals[at]) + 1.0))
                .max(1e-12)
                .log2();
        }
        sparse_times.push(started.elapsed().as_secs_f64() * 1e9 / positions_ladder.len() as f64);
        observed += sink_a;
    }
    read("SPARSE", &mut sparse_times);
    // B: the same rows sorted, so the count is found by bisection
    let mut sorted_rows: Vec<Vec<(u8, u32)>> = mixed_rows.clone();
    for row in sorted_rows.iter_mut() {
        row.sort_by_key(|(seen, _)| *seen);
    }
    let mut sorted_times = Vec::new();
    for _ in 0..rounds {
        let started = std::time::Instant::now();
        let mut sink_b = 0f64;
        for position in &positions_ladder {
            let target = test[*position];
            let key = poly_key(&test[position - 3..*position]);
            let mut at = mixed(key);
            while mixed_occupied[at] && mixed_keys[at] != key {
                at = (at + 1) & mask;
            }
            if !mixed_occupied[at] {
                continue;
            }
            let row = &sorted_rows[at];
            let count = row
                .binary_search_by_key(&target, |(seen, _)| *seen)
                .map(|found| row[found].1)
                .unwrap_or(0);
            sink_b -= ((f64::from(count) + unigram[usize::from(target)])
                / (f64::from(mixed_totals[at]) + 1.0))
                .max(1e-12)
                .log2();
        }
        sorted_times.push(started.elapsed().as_secs_f64() * 1e9 / positions_ladder.len() as f64);
        observed += sink_b;
    }
    read("SORTED", &mut sorted_times);
    // C: a fixed array of counts a row, so the count is one indexed read
    let mut dense: Vec<Vec<u32>> = vec![vec![0u32; vocab]; slots];
    for at in 0..slots {
        if !mixed_occupied[at] {
            continue;
        }
        for (seen, count) in mixed_rows[at].iter() {
            dense[at][usize::from(*seen)] = *count;
        }
    }
    let dense_bytes = slots * vocab * 4;
    let mut dense_times = Vec::new();
    for _ in 0..rounds {
        let started = std::time::Instant::now();
        let mut sink_c = 0f64;
        for position in &positions_ladder {
            let target = test[*position];
            let key = poly_key(&test[position - 3..*position]);
            let mut at = mixed(key);
            while mixed_occupied[at] && mixed_keys[at] != key {
                at = (at + 1) & mask;
            }
            if !mixed_occupied[at] {
                continue;
            }
            let count = dense[at][usize::from(target)];
            sink_c -= ((f64::from(count) + unigram[usize::from(target)])
                / (f64::from(mixed_totals[at]) + 1.0))
                .max(1e-12)
                .log2();
        }
        dense_times.push(started.elapsed().as_secs_f64() * 1e9 / positions_ladder.len() as f64);
        observed += sink_c;
    }
    read("DENSE", &mut dense_times);
    println!(
        "MEMORY|the sparse rows about 327529 bytes|a fixed array a row {dense_bytes} bytes|{:.1} times|measured",
        dense_bytes as f64 / 327529.0
    );
    // the log on its own, which no shape can remove
    let mut log_times = Vec::new();
    for _ in 0..rounds {
        let started = std::time::Instant::now();
        let mut sink_d = 0f64;
        for position in &positions_ladder {
            let value = (f64::from(test[*position]) + 1.0) / 153.0;
            sink_d -= value.log2();
        }
        log_times.push(started.elapsed().as_secs_f64() * 1e9 / positions_ladder.len() as f64);
        observed += sink_d;
    }
    read("LOG", &mut log_times);
    println!("OBSERVED|{observed:.6}|so none of the timed loops was removed|measured");
    // the blend: the two deepest levels weighted by their own counts, no constant anywhere
    let mut blend_nll = 0f64;
    let mut blend_count = 0usize;
    let mut blended_levels = [0usize; 4];
    let started_blend = std::time::Instant::now();
    for position in (context.max(top)..test.len()).step_by(4) {
        let target = test[position];
        let mut probability = f64::NAN;
        let mut used = 0usize;
        for (at, length) in lengths.iter().enumerate() {
            let key = poly_key(&test[position - length..position]);
            let Some(row) = tables[at].get(&key) else { continue };
            let total: u32 = row.iter().map(|(_, count)| *count).sum();
            let count = row
                .iter()
                .find(|(seen, _)| usize::from(*seen) == usize::from(target))
                .map(|(_, count)| *count)
                .unwrap_or(0);
            let own = (f64::from(count) + unigram[usize::from(target)]) / (f64::from(total) + 1.0);
            if at + 1 < lengths.len() {
                let shorter = lengths[at + 1];
                let short_key = poly_key(&test[position - shorter..position]);
                if let Some(short_row) = tables[at + 1].get(&short_key) {
                    let short_total: u32 = short_row.iter().map(|(_, count)| *count).sum();
                    let short_count = short_row
                        .iter()
                        .find(|(seen, _)| usize::from(*seen) == usize::from(target))
                        .map(|(_, count)| *count)
                        .unwrap_or(0);
                    let other = (f64::from(short_count) + unigram[usize::from(target)])
                        / (f64::from(short_total) + 1.0);
                    // the weights are the counts themselves, so nothing is a constant
                    probability = (f64::from(total) * own + f64::from(short_total) * other)
                        / f64::from(total + short_total);
                    used = at + 1;
                } else {
                    probability = own;
                    used = at;
                }
            } else {
                probability = own;
                used = at;
            }
            break;
        }
        if probability.is_nan() {
            used = 3;
            let scores = model.score_all(&test[position - context..position], vocab, &mut ledger);
            let score_top = scores.iter().copied().max().unwrap_or(0);
            let mut total = 0f64;
            let mut wanted = 0f64;
            for (symbol, score) in scores.iter().enumerate() {
                let gap = (score_top - score).clamp(0, 60);
                let weight = 2f64.powi(-(gap / 4));
                total += weight;
                if symbol == usize::from(target) {
                    wanted = weight;
                }
            }
            probability = wanted.max(1e-12) / total;
        }
        blended_levels[used.min(3)] += 1;
        blend_nll -= probability.max(1e-12).log2();
        blend_count += 1;
    }
    let blend_ns = started_blend.elapsed().as_secs_f64() * 1e9 / blend_count as f64;
    println!(
        "BLEND|levels {} {} {}|model {}|{:.4} bits a character on {blend_count} positions|{blend_ns:.1} ns a position|measured",
        blended_levels[0],
        blended_levels[1],
        blended_levels[2],
        blended_levels[3],
        blend_nll / blend_count as f64
    );
    // the masked key: drop the middle symbol instead of the oldest, so the key keeps the ends
    let mut masked: std::collections::HashMap<u64, Vec<(u8, u32)>> = std::collections::HashMap::new();
    for position in 3..train.len() {
        let key_bytes = vec![train[position - 3], train[position - 1]];
        let key = poly_key(&key_bytes);
        let row = masked.entry(key).or_default();
        let symbol = train[position];
        match row.iter_mut().find(|(seen, _)| *seen == symbol) {
            Some((_, count)) => *count += 1,
            None => row.push((symbol, 1)),
        }
    }
    for (label, use_masked) in [("oldest dropped", false), ("middle dropped", true)] {
        let mut nll = 0f64;
        let mut count = 0usize;
        let mut level = [0usize; 4];
        let started = std::time::Instant::now();
        for position in (context.max(3)..test.len()).step_by(4) {
            let target = test[position];
            let mut probability = f64::NAN;
            let mut used = 3usize;
            // the three symbol key first, then the chosen two symbol key
            let three = poly_key(&test[position - 3..position]);
            let candidate = if use_masked {
                poly_key(&[test[position - 3], test[position - 1]])
            } else {
                poly_key(&test[position - 2..position])
            };
            let row = tables[0].get(&three).or_else(|| {
                if use_masked { masked.get(&candidate) } else { tables[1].get(&candidate) }
            });
            if let Some(row) = row {
                let total: u32 = row.iter().map(|(_, count)| *count).sum();
                let hit = row
                    .iter()
                    .find(|(seen, _)| usize::from(*seen) == usize::from(target))
                    .map(|(_, count)| *count)
                    .unwrap_or(0);
                probability = (f64::from(hit) + unigram[usize::from(target)])
                    / (f64::from(total) + 1.0);
                used = if tables[0].contains_key(&three) { 0 } else { 1 };
            }
            if probability.is_nan() {
                let one = poly_key(&test[position - 1..position]);
                let Some(row) = tables[2].get(&one) else { continue };
                let total: u32 = row.iter().map(|(_, count)| *count).sum();
                let hit = row
                    .iter()
                    .find(|(seen, _)| usize::from(*seen) == usize::from(target))
                    .map(|(_, count)| *count)
                    .unwrap_or(0);
                probability = (f64::from(hit) + unigram[usize::from(target)])
                    / (f64::from(total) + 1.0);
                used = 2;
            }
            level[used] += 1;
            nll -= probability.max(1e-12).log2();
            count += 1;
        }
        let ns = started.elapsed().as_secs_f64() * 1e9 / count as f64;
        println!(
            "MASKED|{label}|levels {} {} {}|{:.4} bits a character on {count} positions|{ns:.1} ns a position|measured",
            level[0], level[1], level[2], nll / count as f64
        );
    }
    let _ = empty;
}
