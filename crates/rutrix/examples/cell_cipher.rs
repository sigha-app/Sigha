//! Locking the cell file: a keyed permutation of the symbol table, and a keystream in counter mode
//! over the payload. Both are ours, no library, and both are checked by reading the figure back off
//! the unlocked bytes and comparing it with the figure before.
//!
//! This is obfuscation against a passing eye, not strong cryptography: a permutation plus an xor
//! keystream from a split mix generator is breakable by anyone who keeps the file and has time.
//!
//! Run: `cargo run --release --example cell_cipher -- <chars|words>`
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `arabic_test.txt`, `arabic_train.txt`, `hadith_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use std::collections::HashMap;

const POLY: u64 = 257;

fn pack(symbols: &[u32]) -> u64 {
    let mut key = 0u64;
    for symbol in symbols {
        key = key.wrapping_mul(POLY).wrapping_add(u64::from(*symbol));
    }
    key
}

fn bump(row: &mut Vec<(u32, u32)>, symbol: u32) {
    match row.iter_mut().find(|(seen, _)| *seen == symbol) {
        Some((_, count)) => *count += 1,
        None => row.push((symbol, 1)),
    }
}

fn mix(state: u64) -> u64 {
    let mut z = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn permutation(seed: u64, size: usize) -> Vec<u32> {
    let mut table: Vec<u32> = (0..size as u32).collect();
    let mut state = seed;
    for at in (1..size).rev() {
        state = mix(state);
        let pick = (state % (at as u64 + 1)) as usize;
        table.swap(at, pick);
    }
    table
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let which = args.get(1).cloned().unwrap_or("chars".to_string());
    let is_letter = |c: char| matches!(c, '\u{0621}'..='\u{064A}' | '\u{0671}'..='\u{06D3}');
    let (name, train, test, vocab) = if which == "words" {
        let whole = std::fs::read_to_string(std::env::var("RUTRIX_CORPUS").unwrap_or_else(|_| "/downloads/hadith_train.txt".to_string())).expect("corpus");
        let lines: Vec<&str> = whole.lines().filter(|line| !line.trim().is_empty()).collect();
        let cut = lines.len() * 9 / 10;
        let words = |text: &str| -> Vec<String> {
            let mut out = Vec::new();
            let mut current = String::new();
            for c in text.chars() {
                if is_letter(c) {
                    current.push(c);
                } else if !current.is_empty() {
                    out.push(std::mem::take(&mut current));
                }
            }
            if !current.is_empty() {
                out.push(current);
            }
            out
        };
        let train_words = words(&lines[..cut].join("\n"));
        let test_words = words(&lines[cut..].join("\n"));
        let mut index: HashMap<&str, u32> = HashMap::new();
        for word in &train_words {
            let next = index.len() as u32;
            index.entry(word.as_str()).or_insert(next);
        }
        let train: Vec<u32> = train_words.iter().map(|w| *index.get(w.as_str()).unwrap()).collect();
        let test: Vec<u32> = test_words.iter().filter_map(|w| index.get(w.as_str()).copied()).collect();
        (format!("hadith words, {} types", index.len()), train, test, index.len())
    } else {
        let train_raw = std::fs::read_to_string("/downloads/arabic_train.txt").expect("train");
        let test_raw = std::fs::read_to_string("/downloads/arabic_test.txt").expect("test");
        let letters = |text: &str| -> Vec<u32> { text.chars().map(|c| c as u32).collect() };
        let alphabet = rutrix::letters::Alphabet::from(&letters(&train_raw));
        let train: Vec<u32> =
            alphabet.encode(&letters(&train_raw)).iter().map(|s| u32::from(*s)).collect();
        let test: Vec<u32> =
            alphabet.encode(&letters(&test_raw)).iter().map(|s| u32::from(*s)).collect();
        ("arabic characters".to_string(), train, test, alphabet.len())
    };

    let depth = 3usize;
    let mut table: HashMap<u64, Vec<(u32, u32)>> = HashMap::new();
    for position in depth..train.len() {
        bump(table.entry(pack(&train[position - depth..position])).or_default(), train[position]);
    }
    let cells = table.len();
    let pairs: usize = table.values().map(|row| row.len()).sum();
    // the symbol needs a byte when the vocabulary fits one, four when it does not
    let symbol_bytes = if vocab <= 256 { 1 } else { 4 };
    let pair_bytes = symbol_bytes + 2;
    let payload = pair_bytes * pairs;
    println!(
        "SHAPE|{name}|{cells} cells|{pairs} pairs|{payload} bytes of payload at {pair_bytes} a pair|measured"
    );

    let mut counts = vec![0u64; vocab];
    for symbol in &train {
        counts[*symbol as usize] += 1;
    }
    let unigram: Vec<f64> = counts.iter().map(|c| *c as f64 / train.len() as f64).collect();
    let positions: Vec<usize> = (16.max(depth)..test.len()).step_by(4).collect();

    let write = |symbol: u32, count: u32, out: &mut Vec<u8>| {
        if symbol_bytes == 1 {
            out.push(symbol as u8);
        } else {
            out.extend_from_slice(&symbol.to_le_bytes());
        }
        out.extend_from_slice(&(count as u16).to_le_bytes());
    };
    let read_symbol = |bytes: &[u8], at: usize| -> u32 {
        if symbol_bytes == 1 {
            u32::from(bytes[at])
        } else {
            u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
        }
    };

    let mut written: Vec<Vec<u8>> = Vec::with_capacity(cells);
    let mut keys: Vec<u64> = Vec::with_capacity(cells);
    for (key, row) in table.iter() {
        let mut bytes = Vec::with_capacity(pair_bytes * row.len());
        for (symbol, count) in row {
            write(*symbol, *count, &mut bytes);
        }
        written.push(bytes);
        keys.push(*key);
    }

    // the figure before locking, read off the in memory table
    let score = |table: &HashMap<u64, Vec<(u32, u32)>>| -> (f64, f64) {
        let mut nll = 0f64;
        let mut hits = 0usize;
        let mut scored = 0usize;
        for position in &positions {
            let Some(row) = table.get(&pack(&test[position - depth..*position])) else { continue };
            let target = test[*position];
            let total: u64 = row.iter().map(|(_, c)| u64::from(*c)).sum();
            let count = row.iter().find(|(s, _)| *s == target).map(|(_, c)| u64::from(*c)).unwrap_or(0);
            nll -= ((count as f64 + unigram[target as usize]) / (total as f64 + 1.0))
                .max(1e-12)
                .log2();
            let mut best = 0f64;
            let mut pick = 0u32;
            for symbol in 0..vocab as u32 {
                let seen = row.iter().find(|(s, _)| *s == symbol).map(|(_, c)| *c).unwrap_or(0);
                let value = (f64::from(seen) + unigram[symbol as usize]) / (total as f64 + 1.0);
                if value > best {
                    best = value;
                    pick = symbol;
                }
            }
            if pick == target {
                hits += 1;
            }
            scored += 1;
        }
        (nll / scored as f64, 100.0 * hits as f64 / scored as f64)
    };
    let (before_bits, before_accuracy) = score(&table);
    println!(
        "BEFORE|{before_bits:.4} bits|{before_accuracy:.2}% accuracy|{} positions|measured",
        positions.len()
    );

    // one: a keyed permutation of the symbol table
    let seed = 0x5eed_1234_abcd_9876u64;
    let perm = permutation(seed, vocab);
    let mut inverse = vec![0u32; vocab];
    for (symbol, hidden) in perm.iter().enumerate() {
        inverse[*hidden as usize] = symbol as u32;
    }
    let started = std::time::Instant::now();
    let scrambled: Vec<Vec<u8>> = written
        .iter()
        .map(|bytes| {
            let mut out = Vec::with_capacity(bytes.len());
            let mut at = 0usize;
            while at < bytes.len() {
                let symbol = read_symbol(bytes, at);
                let count = u32::from(u16::from_le_bytes([bytes[at + symbol_bytes], bytes[at + symbol_bytes + 1]]));
                write(perm[symbol as usize], count, &mut out);
                at += pair_bytes;
            }
            out
        })
        .collect();
    let scramble_ns = started.elapsed().as_secs_f64() * 1e9 / cells as f64;
    let started = std::time::Instant::now();
    let mut back: HashMap<u64, Vec<(u32, u32)>> = HashMap::with_capacity(cells);
    for (at, bytes) in scrambled.iter().enumerate() {
        let mut row: Vec<(u32, u32)> = Vec::with_capacity(bytes.len() / pair_bytes);
        let mut place = 0usize;
        while place < bytes.len() {
            let symbol = read_symbol(bytes, place);
            let count = u32::from(u16::from_le_bytes([bytes[place + symbol_bytes], bytes[place + symbol_bytes + 1]]));
            row.push((inverse[symbol as usize], count));
            place += pair_bytes;
        }
        back.insert(keys[at], row);
    }
    let unscramble_ns = started.elapsed().as_secs_f64() * 1e9 / cells as f64;
    let (perm_bits, perm_accuracy) = score(&back);
    let identical = (perm_bits - before_bits).abs() < 1e-12 && (perm_accuracy - before_accuracy).abs() < 1e-12;
    println!(
        "PERMUTATION|{perm_bits:.4} bits|{perm_accuracy:.2}% accuracy|identical {identical}|scramble {scramble_ns:.1} ns a cell|unscramble {unscramble_ns:.1} ns a cell|extra eight bytes, the key, kept outside the file|measured"
    );

    // two: a keystream in counter mode, the counter being the cell's place in the file
    struct Stream {
        block: u64,
        left: u8,
        at: u64,
    }
    impl Stream {
        fn new(seed: u64, at: usize) -> Self {
            Stream { block: mix(seed ^ (at as u64 + 1)), left: 8, at: at as u64 }
        }
        fn next(&mut self) -> u8 {
            if self.left == 0 {
                self.block = mix(self.block ^ (self.at + 1));
                self.left = 8;
            }
            let byte = (self.block & 0xff) as u8;
            self.block >>= 8;
            self.left -= 1;
            byte
        }
    }
    let started = std::time::Instant::now();
    let locked: Vec<Vec<u8>> = written
        .iter()
        .enumerate()
        .map(|(at, bytes)| {
            let mut next = Stream::new(seed, at);
            bytes.iter().map(|byte| byte ^ next.next()).collect()
        })
        .collect();
    let lock_ns = started.elapsed().as_secs_f64() * 1e9 / cells as f64;
    let started = std::time::Instant::now();
    let mut opened: HashMap<u64, Vec<(u32, u32)>> = HashMap::with_capacity(cells);
    for (at, bytes) in locked.iter().enumerate() {
        let mut next = Stream::new(seed, at);
        let plain: Vec<u8> = bytes.iter().map(|byte| byte ^ next.next()).collect();
        let mut row: Vec<(u32, u32)> = Vec::with_capacity(plain.len() / pair_bytes);
        let mut place = 0usize;
        while place < plain.len() {
            let symbol = read_symbol(&plain, place);
            let count = u32::from(u16::from_le_bytes([plain[place + symbol_bytes], plain[place + symbol_bytes + 1]]));
            row.push((symbol, count));
            place += pair_bytes;
        }
        opened.insert(keys[at], row);
    }
    let open_ns = started.elapsed().as_secs_f64() * 1e9 / cells as f64;
    // the transform alone, in place, no allocation and no map: what unlocking a cell really costs
    let widest = written.iter().map(|bytes| bytes.len()).max().unwrap_or(0);
    let mut buffer: Vec<u8> = vec![0u8; widest];
    let started = std::time::Instant::now();
    // sink only keeps the loop from being optimised away. `written` is filled from a HashMap,
    // so its order changes between processes and this number is not comparable across runs:
    // never read it as a result, only the ns figures beside it.
    let mut sink = 0u8;
    for (at, bytes) in written.iter().enumerate() {
        buffer[..bytes.len()].copy_from_slice(bytes);
        let mut next = Stream::new(seed, at);
        for byte in buffer[..bytes.len()].iter_mut() {
            *byte ^= next.next();
            sink ^= *byte;
        }
    }
    let in_place_ns = started.elapsed().as_secs_f64() * 1e9 / cells as f64;
    println!(
        "INPLACE|keystream in place over a loaded cell {in_place_ns:.2} ns a cell|sink {sink}|measured"
    );
    let started = std::time::Instant::now();
    // same as sink: a map order artefact, not a number to compare.
    let mut sink2 = 0u32;
    for bytes in written.iter() {
        let mut at = 0usize;
        while at < bytes.len() {
            sink2 = sink2.wrapping_add(perm[read_symbol(bytes, at) as usize]);
            at += pair_bytes;
        }
    }
    let perm_in_place_ns = started.elapsed().as_secs_f64() * 1e9 / cells as f64;
    println!(
        "INPLACE-PERM|permutation applied over a loaded cell {perm_in_place_ns:.2} ns a cell|sink {sink2}|measured"
    );
    let (stream_bits, stream_accuracy) = score(&opened);
    let stream_identical =
        (stream_bits - before_bits).abs() < 1e-12 && (stream_accuracy - before_accuracy).abs() < 1e-12;
    println!(
        "KEYSTREAM|{stream_bits:.4} bits|{stream_accuracy:.2}% accuracy|identical {stream_identical}|lock {lock_ns:.1} ns a cell|unlock {open_ns:.1} ns a cell|extra eight bytes, the key, kept outside the file|measured"
    );
}
