//! The whole state in the key: seventy-two bits, against the four lanes mixed into forty-five.

use std::collections::HashMap;

use rutrix::pattern::{measure, Pass, Table};

const WIDTH: usize = 16;

fn argmax_old(cell: &[(u8, u16)]) -> u8 {
    let mut best = (0u16, 0u8);
    for (b, c) in cell {
        if *c > best.0 {
            best = (*c, *b);
        }
    }
    best.1
}

struct Score {
    cells: usize,
    counters: usize,
    bytes: usize,
    exact: usize,
    exact_right: usize,
    fallback: usize,
    fallback_right: usize,
}

fn score<F: Fn(u128) -> Option<u8>>(
    read: F,
    cells: usize,
    counters: usize,
    bytes: usize,
    test: &[(u128, u8)],
    common: u8,
) -> Score {
    let mut out = Score { cells, counters, bytes, exact: 0, exact_right: 0, fallback: 0, fallback_right: 0 };
    for (key, truth) in test {
        match read(*key) {
            Some(byte) => {
                out.exact += 1;
                if byte == *truth {
                    out.exact_right += 1;
                }
            }
            None => {
                out.fallback += 1;
                if *truth == common {
                    out.fallback_right += 1;
                }
            }
        }
    }
    out
}

fn per_window<F: Fn(&[u32]) -> u128>(f: F, windows: &[Vec<u32>], reps: usize) -> f64 {
    let mut best = f64::INFINITY;
    for _ in 0..reps {
        let started = std::time::Instant::now();
        let mut acc = 0u128;
        for window in windows {
            acc ^= f(window);
        }
        let cycles = started.elapsed().as_secs_f64() * 2.7e9 / windows.len() as f64;
        std::hint::black_box(acc);
        best = best.min(cycles);
    }
    best
}

fn per_read<F: Fn(u128) -> Option<u8>>(read: F, keys: &[u128], reps: usize) -> f64 {
    let mut best = f64::INFINITY;
    for _ in 0..reps {
        let started = std::time::Instant::now();
        let mut acc = 0usize;
        for key in keys {
            if let Some(byte) = read(*key) {
                acc = acc.wrapping_add(usize::from(byte));
            }
        }
        let cycles = started.elapsed().as_secs_f64() * 2.7e9 / keys.len() as f64;
        std::hint::black_box(acc);
        best = best.min(cycles);
    }
    best
}

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");

    let four = Pass::new(4);
    let three = Pass::new(3);
    let tokens = |data: &[u8], start: usize| -> Vec<u32> {
        data[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect()
    };
    let mixed = |data: &[u8], start: usize| -> u128 {
        let lanes = four.lanes(&tokens(data, start));
        let mut out = 0u64;
        for (i, p) in lanes.iter().enumerate() {
            out ^= p.rotate_left((i as u32 * 7) % 64);
        }
        u128::from(out)
    };
    let whole = |data: &[u8], start: usize| -> u128 { three.pattern(&tokens(data, start)) };

    let mut mixed_train: Vec<(u128, u8)> = Vec::with_capacity(train.len());
    let mut whole_train: Vec<(u128, u8)> = Vec::with_capacity(train.len());
    for start in 0..train.len().saturating_sub(WIDTH) {
        mixed_train.push((mixed(&train, start), train[start + WIDTH]));
        whole_train.push((whole(&train, start), train[start + WIDTH]));
    }
    let mut mixed_test: Vec<(u128, u8)> = Vec::with_capacity(test.len());
    let mut whole_test: Vec<(u128, u8)> = Vec::with_capacity(test.len());
    for start in 0..test.len().saturating_sub(WIDTH) {
        mixed_test.push((mixed(&test, start), test[start + WIDTH]));
        whole_test.push((whole(&test, start), test[start + WIDTH]));
    }

    let distinct_mixed: std::collections::HashSet<u128> = mixed_train.iter().map(|p| p.0).collect();
    let distinct_whole: std::collections::HashSet<u128> = whole_train.iter().map(|p| p.0).collect();
    println!("distinct mixed {}, distinct whole {}", distinct_mixed.len(), distinct_whole.len());

    let mut tally = [0usize; 256];
    for start in 0..train.len().saturating_sub(WIDTH) {
        tally[usize::from(train[start + WIDTH - 1])] += 1;
    }
    let common = tally
        .iter()
        .enumerate()
        .fold((0usize, 0usize), |acc, (i, &n)| if n > acc.1 { (i, n) } else { acc })
        .0 as u8;

    let mut mixed_old: HashMap<u128, Vec<(u8, u16)>> = HashMap::new();
    for (key, byte) in &mixed_train {
        let cell = mixed_old.entry(*key).or_default();
        match cell.iter_mut().find(|e| e.0 == *byte) {
            Some(e) => e.1 = e.1.saturating_add(1),
            None => cell.push((*byte, 1)),
        }
    }
    let mixed_old_bytes: usize = mixed_old.values().map(|v| v.capacity() * 4).sum::<usize>()
        + mixed_old.capacity() * 32
        + mixed_old.capacity() / 8;
    let mixed_old_counters: usize = mixed_old.values().map(Vec::len).sum();

    let mut mixed_table = Table::new();
    for (key, byte) in &mixed_train {
        mixed_table.add(*key, *byte);
    }
    mixed_table.compact();
    let clipped_three = three.clipped();
    let mut whole_table = Table::new();
    for (key, byte) in &whole_train {
        whole_table.add(*key, *byte);
    }
    whole_table.compact();

    let mixed_keys: Vec<u128> = mixed_test.iter().map(|p| p.0).collect();
    let whole_keys: Vec<u128> = whole_test.iter().map(|p| p.0).collect();

    let rows = [
        (
            "four lanes, mixed, a Vec a cell",
            score(
                |k| mixed_old.get(&k).map(|cell| argmax_old(cell)),
                mixed_old.len(),
                mixed_old_counters,
                mixed_old_bytes,
                &mixed_test,
                common,
            ),
            per_read(|k| mixed_old.get(&k).map(|cell| argmax_old(cell)), &mixed_keys, 5),
        ),
        (
            "four lanes, mixed, packed u16",
            score(
                |k| mixed_table.read(k),
                mixed_table.len(),
                mixed_table.entries(),
                mixed_table.bytes(),
                &mixed_test,
                common,
            ),
            per_read(|k| mixed_table.read(k), &mixed_keys, 5),
        ),
        (
            "the whole state, packed u16",
            score(
                |k| whole_table.read(k),
                whole_table.len(),
                whole_table.entries(),
                whole_table.bytes(),
                &whole_test,
                common,
            ),
            per_read(|k| whole_table.read(k), &whole_keys, 5),
        ),
    ];

    for (name, s, cycles) in rows {
        let total = s.exact + s.fallback;
        println!(
            "{name}: {} cells, {} counters, {} bytes; exact {} of {} = {:.2}%, of them right {:.2}%; total {}/{} = {:.2}%; {cycles:.0} cycles a read",
            s.cells,
            s.counters,
            s.bytes,
            s.exact,
            total,
            100.0 * s.exact as f64 / total as f64,
            100.0 * s.exact_right as f64 / s.exact.max(1) as f64,
            s.exact_right + s.fallback_right,
            total,
            100.0 * (s.exact_right + s.fallback_right) as f64 / total as f64
        );
    }

    let (clipped_numbers, clipped_windows) = clipped_three;
    println!("three coordinates: {clipped_numbers} numbers clipped, in {clipped_windows} windows");
    let (four_numbers, four_windows) = four.clipped();
    println!("four coordinates: {four_numbers} numbers clipped, in {four_windows} windows");

    let mut windows: Vec<Vec<u32>> = Vec::new();
    for start in 0..test.len().saturating_sub(WIDTH) {
        windows.push(tokens(&test, start));
    }
    let one = Pass::new(1);
    let folded = per_window(|w| three.pattern(w), &windows, 3);
    let separate = 3.0 * per_window(|w| one.pattern(w), &windows, 3);
    println!(
        "pass: {folded:.0} cycles a window in one fold, {separate:.0} as three separate folds ({:.1}x)",
        separate / folded
    );

    let report = measure(&train, &test, 3);
    println!(
        "real path: {} of {} ({:.2}%), exact {}/{} ({:.2}%), right {:.2}%, clipped {} in {}",
        report.right(),
        report.total(),
        100.0 * report.right() as f64 / report.total() as f64,
        report.exact,
        report.total(),
        100.0 * report.exact as f64 / report.total() as f64,
        100.0 * report.exact_right as f64 / report.exact.max(1) as f64,
        report.clipped_numbers,
        report.clipped_windows
    );
}
