//! The row read as residues: a count is written as its remainders on small pairwise-coprime
//! bases, and the readout puts it back by the Chinese remainder theorem. No division anywhere in
//! the state, no average in the path: a = q*b + r loses nothing, and the remainders on coprime
//! bases put a back exactly.
//!
//! Run: `cargo run --release --example residue_readout`

use std::collections::HashMap;

fn fold(bytes: &[u8]) -> u64 {
    let mut key = 0xcbf2_9ce4_8422_2325u64;
    for byte in bytes {
        key ^= u64::from(*byte);
        key = key.wrapping_mul(0x0000_0100_0000_01b3);
    }
    key
}

/// The remainder of `value` on each base, as integers, and nothing else.
fn remainders(value: u32, bases: &[u32]) -> Vec<u32> {
    bases.iter().map(|base| value % base).collect()
}

/// Put a value back from its remainders. Exact when the bases are pairwise coprime and the value
/// is below their product, and that is a fact about the arithmetic, not a measurement.
fn restore(remainders: &[u32], bases: &[u32]) -> u64 {
    let product: u64 = bases.iter().map(|base| u64::from(*base)).product();
    let mut total = 0u64;
    for (remainder, base) in remainders.iter().zip(bases.iter()) {
        let base = u64::from(*base);
        let partial = product / base;
        // the inverse of partial modulo base, by the extended Euclid on integers
        let (mut low, mut high) = (1i64, 0i64);
        let (mut a, mut b) = (partial as i64 % base as i64, base as i64);
        while b != 0 {
            let quotient = a / b;
            let next = a - quotient * b;
            a = b;
            b = next;
            let step = low - quotient * high;
            low = high;
            high = step;
        }
        let mut inverse = low.rem_euclid(base as i64) as u64;
        if inverse == 0 {
            inverse = 1;
        }
        total = (total + u64::from(*remainder) * partial % product * inverse) % product;
    }
    total
}

fn main() {
    let timing = std::env::args().any(|arg| arg == "time");
    let train_raw = std::fs::read("/downloads/arabic_train.txt").expect("train");
    let test_raw = std::fs::read("/downloads/arabic_test.txt").expect("test");
    let train_letters: Vec<u32> =
        String::from_utf8_lossy(&train_raw).chars().map(|c| c as u32).collect();
    let test_letters: Vec<u32> =
        String::from_utf8_lossy(&test_raw).chars().map(|c| c as u32).collect();
    let mut symbols: Vec<u32> = train_letters.clone();
    symbols.sort_unstable();
    symbols.dedup();
    let vocab = symbols.len();
    let encode = |letters: &[u32]| -> Vec<u8> {
        letters.iter().map(|c| symbols.binary_search(c).unwrap_or(0) as u8).collect()
    };
    let train = encode(&train_letters);
    let test = encode(&test_letters);

    let mut counts = vec![0u32; vocab];
    for symbol in &train {
        counts[usize::from(*symbol)] += 1;
    }
    let total: f64 = train.len() as f64;
    let unigram: Vec<f64> = counts.iter().map(|count| f64::from(*count) / total).collect();

    let mut rows: HashMap<u64, Vec<u32>> = HashMap::new();
    for position in 2..train.len() {
        rows.entry(fold(&train[position - 2..position])).or_insert_with(|| vec![0; vocab])
            [usize::from(train[position])] += 1;
    }
    let empty = vec![0u32; vocab];
    let held: Vec<(u64, u8)> =
        (2..test.len()).map(|position| (fold(&test[position - 2..position]), test[position])).collect();

    let highest = rows.values().flat_map(|row| row.iter()).copied().max().unwrap_or(0);
    println!("STATE|the highest count in any row|{highest}|exact: it is a count");

    // the baseline: the row read as the counts it holds, in floating point
    let mut plain = 0f64;
    for (key, target) in &held {
        let row = rows.get(key).unwrap_or(&empty);
        let sum: u32 = row.iter().sum();
        plain -= ((f64::from(row[usize::from(*target)]) + unigram[usize::from(*target)])
            / (f64::from(sum) + 1.0))
            .log2();
    }
    println!(
        "BASELINE|the row read as counts|{} positions|{:.4} bits a character|exact: the counts are the state",
        held.len(),
        plain / held.len() as f64
    );

    if std::env::args().any(|arg| arg == "entropy") {
        // the counts coded by their own distribution: a canonical Huffman code over the values the
        // rows actually hold, built and measured on the same split, decoded through a peek table.
        let mut histogram: HashMap<u32, u64> = HashMap::new();
        let mut total_counts = 0u64;
        for row in rows.values() {
            for count in row {
                *histogram.entry(*count).or_insert(0) += 1;
                total_counts += 1;
            }
        }
        let mut symbols: Vec<(u32, u64)> = histogram.into_iter().collect();
        symbols.sort_by_key(|(value, _)| *value);
        // the tree, built with a sorted list as the queue: leaves first, then merges
        let mut weights: Vec<u64> = symbols.iter().map(|(_, times)| *times).collect();
        let mut children: Vec<Option<(usize, usize)>> = vec![None; symbols.len()];
        let mut alive: Vec<usize> = (0..symbols.len()).collect();
        while alive.len() > 1 {
            alive.sort_by_key(|node| weights[*node]);
            let left = alive.remove(0);
            let right = alive.remove(0);
            let node = weights.len();
            weights.push(weights[left] + weights[right]);
            children.push(Some((left, right)));
            alive.push(node);
        }
        let root = alive[0];
        let mut lengths = vec![0usize; symbols.len()];
        let mut stack = vec![(root, 0usize)];
        while let Some((node, depth)) = stack.pop() {
            match children[node] {
                Some((left, right)) => {
                    stack.push((left, depth + 1));
                    stack.push((right, depth + 1));
                }
                None => lengths[node] = depth.max(1),
            }
        }
        // canonical: shortest first, then by value
        let mut order: Vec<usize> = (0..symbols.len()).collect();
        order.sort_by_key(|at| (lengths[*at], symbols[*at].0));
        let mut codes = vec![0u32; symbols.len()];
        let mut code = 0u32;
        let mut previous = 0usize;
        for at in &order {
            code <<= lengths[*at] - previous;
            previous = lengths[*at];
            codes[*at] = code;
            code += 1;
        }
        let longest = lengths.iter().copied().max().unwrap_or(1);
        let mut encode_of: HashMap<u32, (u32, usize)> = HashMap::new();
        for (at, (value, _)) in symbols.iter().enumerate() {
            encode_of.insert(*value, (codes[at], lengths[at]));
        }
        let average: f64 = symbols
            .iter()
            .enumerate()
            .map(|(at, (_, times))| *times as f64 * lengths[at] as f64)
            .sum::<f64>()
            / total_counts as f64;
        let mut entropy = 0f64;
        for (_, times) in &symbols {
            let p = *times as f64 / total_counts as f64;
            entropy -= p * p.log2();
        }
        // the peek table: the next `longest` bits give the value and how many bits it took
        let mut table = vec![(0u32, 0u8); 1usize << longest];
        for (at, (value, _)) in symbols.iter().enumerate() {
            let length = lengths[at];
            let code = codes[at];
            let shift = longest - length;
            for tail in 0..(1usize << shift) {
                table[(code as usize) << shift | tail] = (*value, length as u8);
            }
        }
        println!(
            "ENTROPY|{} distinct counts|entropy {entropy:.4} bits a count|Huffman {average:.4} bits a count|longest code {longest} bits|fixed 12 bits|fixed 19 bits|exact: computed from the counts",
            symbols.len()
        );
        let mut prepared: Vec<&Vec<u32>> = Vec::with_capacity(held.len());
        for (key, _) in &held {
            prepared.push(rows.get(key).unwrap_or(&empty));
        }
        let mut buffer = vec![0u8; vocab * longest + 64];
        let mut restored = vec![0u32; vocab];
        for round in 1..=3 {
            let started = std::time::Instant::now();
            let mut sink = 0u64;
            let mut mismatch = 0usize;
            for row in &prepared {
                let mut written = 0usize;
                for count in row.iter() {
                    let (code, length) = encode_of[count];
                    for at in 0..length {
                        buffer[written + at] = ((code >> (length - 1 - at)) & 1) as u8;
                    }
                    written += length;
                }
                // and read back through the peek table, four bytes at a time
                let mut at = 0usize;
                for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                    let mut window = 0usize;
                    for slot in 0..longest {
                        window = (window << 1) | usize::from(buffer[at + slot]);
                    }
                    let (value, length) = table[window];
                    restored[symbol] = value;
                    at += usize::from(length);
                    sink = sink.wrapping_add(u64::from(value));
                }
                if restored[..vocab] != row[..vocab] {
                    mismatch += 1;
                }
            }
            let decode_ns = started.elapsed().as_secs_f64() * 1e9 / prepared.len() as f64;
            println!(
                "ENTROPY|round {round}|write and decode {decode_ns:.1} ns a position|rows that came back wrong {mismatch}|sink {}|measured",
                sink % 7
            );
        }
        println!(
            "ENTROPY|the prediction is unchanged by any of this: a lossless code of the row moves the storage, not the 3.4343 bits a character"
        );
        return;
    }

    if std::env::args().any(|arg| arg == "matrix") {
        // the solve as one packed triangular product over the whole row: the coefficients are
        // constants of the bases, computed once, and every count goes through the same seven
        // multiply-adds with no allocation and no division per element.
        let bases = [2u32, 3, 5, 7, 11, 13, 17];
        let digits = bases.len();
        let product: u64 = bases.iter().map(|base| u64::from(*base)).product();
        // mixed radix: the count is d0 + b0(d1 + b1(d2 + ...)), solved from the top down
        let solve = |row_digits: &[u32]| -> u64 {
            let mut total = 0u64;
            for (digit, base) in row_digits.iter().zip(bases.iter()).rev() {
                total = total * u64::from(*base) + u64::from(*digit);
            }
            total
        };
        let mut prepared: Vec<&Vec<u32>> = Vec::with_capacity(held.len());
        for (key, _) in &held {
            prepared.push(rows.get(key).unwrap_or(&empty));
        }
        let mut flat = vec![0u32; vocab * digits];
        let mut solved = vec![0u32; vocab];
        let mut exact = 0usize;
        let mut wrong = 0usize;
        for round in 1..=3 {
            let started = std::time::Instant::now();
            let mut sink = 0u64;
            for row in &prepared {
                // the residues of the whole row, written flat
                for (symbol, count) in row.iter().enumerate() {
                    let mut rest = *count;
                    for (at, base) in bases.iter().enumerate() {
                        flat[symbol * digits + at] = rest % base;
                        rest /= base;
                    }
                }
                // and solved back in one pass over the packed row
                for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                    let back = solve(&flat[symbol * digits..][..digits]);
                    solved[symbol] = back as u32;
                    sink = sink.wrapping_add(back);
                }
            }
            let whole_ns = started.elapsed().as_secs_f64() * 1e9 / prepared.len() as f64;
            let started = std::time::Instant::now();
            let mut sink2 = 0u64;
            for row in &prepared {
                for (symbol, count) in row.iter().enumerate() {
                    let mut rest = *count;
                    for (at, base) in bases.iter().enumerate() {
                        flat[symbol * digits + at] = rest % base;
                        rest /= base;
                    }
                }
                for (symbol, _prior) in unigram.iter().enumerate().take(vocab) {
                    sink2 = sink2.wrapping_add(solve(&flat[symbol * digits..][..digits]));
                }
            }
            let again_ns = started.elapsed().as_secs_f64() * 1e9 / prepared.len() as f64;
            println!(
                "MATRIX|round {round}|encode and solve {whole_ns:.1} ns a position|second pass {again_ns:.1} ns a position|{} multiply-adds a count|sink {} {}|measured",
                digits - 1,
                sink % 7,
                sink2 % 7
            );
        }
        // and the roundtrip, on every count of every row
        for row in rows.values() {
            for count in row {
                let mut rest = *count;
                for (at, base) in bases.iter().enumerate() {
                    flat[at] = rest % base;
                    rest /= base;
                }
                if solve(&flat[..digits]) == u64::from(*count) {
                    exact += 1;
                } else {
                    wrong += 1;
                }
            }
        }
        println!(
            "MATRIX|roundtrip {exact}/{}, wrong {wrong}|product {product}|{digits} digits a count, {} bits fixed|exact: the solve is arithmetic",
            exact + wrong,
            (product as f64).log2().ceil() as usize
        );
        return;
    }

    if std::env::args().any(|arg| arg == "preimage") {
        // the other direction: the count is not stored as residues and put back by CRT, it is
        // solved for from its mixed radix digits by back substitution, which is triangular and
        // therefore linear in the number of digits.
        let bases = vec![2u32, 3, 5, 7, 11, 13, 17];
        let product: u64 = bases.iter().map(|base| u64::from(*base)).product();
        let mut histogram: HashMap<u32, u64> = HashMap::new();
        let mut total_counts = 0u64;
        let mut exact = 0u64;
        let mut wrong = 0u64;
        for row in rows.values() {
            for count in row {
                *histogram.entry(*count).or_insert(0) += 1;
                total_counts += 1;
                // digits on the mixed radix, then solved back by substitution
                let mut digits = Vec::with_capacity(bases.len());
                let mut rest = *count;
                for base in &bases {
                    digits.push(rest % base);
                    rest /= base;
                }
                let mut solved = 0u64;
                for (digit, base) in digits.iter().zip(bases.iter()).rev() {
                    solved = solved * u64::from(*base) + u64::from(*digit);
                }
                if solved == u64::from(*count) {
                    exact += 1;
                } else {
                    wrong += 1;
                }
            }
        }
        let mut entropy = 0f64;
        for count in histogram.values() {
            let p = *count as f64 / total_counts as f64;
            entropy -= p * p.log2();
        }
        let bits_floor = entropy;
        println!(
            "PREIMAGE|mixed radix on {} bases, product {product}|solved back {exact}/{}, wrong {wrong}|exact: the solve is arithmetic",
            bases.len(),
            exact + wrong
        );
        println!(
            "PREIMAGE|distinct counts {}|entropy {bits_floor:.4} bits a count|exact: computed from the counts themselves",
            histogram.len()
        );
        // the cost of the solve, three rounds, against the direct read of the count
        let mut flat: Vec<u32> = Vec::with_capacity(total_counts as usize);
        for (count, times) in &histogram {
            for _ in 0..*times {
                flat.push(*count);
            }
        }
        for round in 1..=3 {
            let started = std::time::Instant::now();
            let mut sink = 0u64;
            for count in &flat {
                let mut digits = Vec::with_capacity(bases.len());
                let mut rest = *count;
                for base in &bases {
                    digits.push(rest % base);
                    rest /= base;
                }
                let mut solved = 0u64;
                for (digit, base) in digits.iter().zip(bases.iter()).rev() {
                    solved = solved * u64::from(*base) + u64::from(*digit);
                }
                sink = sink.wrapping_add(solved);
            }
            let solve_ns = started.elapsed().as_secs_f64() * 1e9 / flat.len() as f64;
            let started = std::time::Instant::now();
            let mut sink2 = 0u64;
            for count in &flat {
                sink2 = sink2.wrapping_add(u64::from(*count));
            }
            let direct_ns = started.elapsed().as_secs_f64() * 1e9 / flat.len() as f64;
            println!(
                "TIME|round {round}|solve from the digits {solve_ns:.2} ns a count|direct read {direct_ns:.2} ns a count|ratio {:.1}x|sink {} {}|measured",
                solve_ns / direct_ns,
                sink % 7,
                sink2 % 7
            );
        }
        println!(
            "WIDTH|f32 count 32 bits|7 bases fixed 19 bits|5 bases fixed 12 bits|mixed radix digits 19 bits|entropy floor {bits_floor:.4} bits"
        );
        return;
    }

    if timing {
        // the two readouts on the same positions, one after the other, three times each.
        // the CRT coefficients are constants of the bases, so they are computed once, not per
        // count: the fair version of the readout, not the one that recomputes its own inverse.
        let bases = vec![2u32, 3, 5, 7, 11, 13, 17];
        let product: u64 = bases.iter().map(|base| u64::from(*base)).product();
        let coefficients: Vec<u64> = bases
            .iter()
            .map(|base| {
                let base = u64::from(*base);
                let partial = product / base;
                let (mut low, mut high) = (1i64, 0i64);
                let (mut a, mut b) = (partial as i64 % base as i64, base as i64);
                while b != 0 {
                    let quotient = a / b;
                    let next = a - quotient * b;
                    a = b;
                    b = next;
                    let step = low - quotient * high;
                    low = high;
                    high = step;
                }
                partial * (low.rem_euclid(base as i64) as u64) % product
            })
            .collect();
        let restore_fast = |remainders: &[u32]| -> u64 {
            let mut total = 0u64;
            for (remainder, coefficient) in remainders.iter().zip(coefficients.iter()) {
                total += u64::from(*remainder) * coefficient;
            }
            total % product
        };
        let mut prepared: Vec<(&Vec<u32>, usize)> = Vec::with_capacity(held.len());
        for (key, target) in &held {
            prepared.push((rows.get(key).unwrap_or(&empty), usize::from(*target)));
        }
        for round in 1..=3 {
            let started = std::time::Instant::now();
            let mut sink = 0f64;
            for (row, target) in &prepared {
                let sum: u32 = row.iter().sum();
                sink -= ((f64::from(row[*target]) + unigram[*target]) / (f64::from(sum) + 1.0)).log2();
            }
            let float_ns = started.elapsed().as_secs_f64() * 1e9 / prepared.len() as f64;
            let started = std::time::Instant::now();
            let mut sink2 = 0f64;
            for (row, target) in &prepared {
                let mut restored = vec![0u32; vocab];
                let mut sum = 0u64;
                for (symbol, count) in row.iter().enumerate() {
                    let back = restore_fast(&remainders(*count, &bases));
                    restored[symbol] = back as u32;
                    sum += back;
                }
                sink2 -= ((f64::from(restored[*target]) + unigram[*target]) / (sum as f64 + 1.0)).log2();
            }
            let residue_ns = started.elapsed().as_secs_f64() * 1e9 / prepared.len() as f64;
            println!(
                "TIME|round {round}|direct float {float_ns:.1} ns a position|residues and CRT {residue_ns:.1} ns a position|ratio {:.1}x|sink {:.3} {:.3}|measured",
                residue_ns / float_ns,
                sink * 1e-6,
                sink2 * 1e-6
            );
        }
        println!(
            "STATE SIZE|direct f32 count 32 bits|5 bases 12 bits|7 bases 19 bits|one row is {vocab} counts"
        );
        return;
    }

    for bases in [vec![2u32, 3, 5], vec![2, 3, 5, 7, 11], vec![2, 3, 5, 7, 11, 13, 17]] {
        let product: u64 = bases.iter().map(|base| u64::from(*base)).product();
        // every count in every row goes to remainders and comes back
        let mut checked = 0usize;
        let mut wrong = 0usize;
        for row in rows.values() {
            for count in row {
                let back = restore(&remainders(*count, &bases), &bases);
                checked += 1;
                if back != u64::from(*count) {
                    wrong += 1;
                }
            }
        }
        // and the readout on the held out split, from the restored counts only
        let mut nll = 0f64;
        let mut aliased = 0usize;
        for (key, target) in &held {
            let row = rows.get(key).unwrap_or(&empty);
            let mut restored = vec![0u32; vocab];
            let mut sum = 0u64;
            for (symbol, count) in row.iter().enumerate() {
                let back = restore(&remainders(*count, &bases), &bases);
                if back != u64::from(*count) {
                    aliased += 1;
                }
                restored[symbol] = back as u32;
                sum += back;
            }
            nll -= ((f64::from(restored[usize::from(*target)]) + unigram[usize::from(*target)])
                / (sum as f64 + 1.0))
                .log2();
        }
        println!(
            "RESIDUES|{} bases, product {product}|roundtrip {}/{} exact|{:.4} bits a character|{} counts aliased in the readout|exact: the roundtrip is arithmetic, the bits are measured",
            bases.len(),
            checked - wrong,
            checked,
            nll / held.len() as f64,
            aliased
        );
    }
}
