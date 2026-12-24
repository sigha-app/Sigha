//! The packed u16 table against the old Vec-per-cell table: size, cycles, accuracy.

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

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    let pass = Pass::new(4);

    let mut train_pairs: Vec<(u64, u8)> = Vec::with_capacity(train.len());
    for start in 0..train.len().saturating_sub(WIDTH) {
        let tokens: Vec<u32> = train[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
        train_pairs.push((pass.pattern(&tokens), train[start + WIDTH]));
    }
    let mut test_pairs: Vec<(u64, u8)> = Vec::with_capacity(test.len());
    for start in 0..test.len().saturating_sub(WIDTH) {
        let tokens: Vec<u32> = test[start..start + WIDTH].iter().map(|b| u32::from(*b)).collect();
        test_pairs.push((pass.pattern(&tokens), test[start + WIDTH]));
    }

    let mut old: HashMap<u64, Vec<(u8, u16)>> = HashMap::new();
    let mut top_old = 0u16;
    for (p, b) in &train_pairs {
        let cell = old.entry(*p).or_default();
        match cell.iter_mut().find(|e| e.0 == *b) {
            Some(e) => {
                e.1 = e.1.saturating_add(1);
                top_old = top_old.max(e.1);
            }
            None => cell.push((*b, 1)),
        }
    }
    let old_bytes: usize = old.values().map(|v| v.capacity() * 4).sum::<usize>()
        + old.capacity() * 32
        + old.capacity() / 8;

    let mut table = Table::new();
    for (p, b) in &train_pairs {
        table.add(*p, *b);
    }
    let dead = table.dead();
    let dirty_bytes = table.bytes();
    table.compact();
    let flat: Vec<u64> = table.patterns().collect();

    let mut tally = [0usize; 256];
    for start in 0..train.len().saturating_sub(WIDTH) {
        tally[usize::from(train[start + WIDTH - 1])] += 1;
    }
    let common = tally
        .iter()
        .enumerate()
        .fold((0usize, 0usize), |acc, (i, &n)| if n > acc.1 { (i, n) } else { acc })
        .0 as u8;

    let probes: Vec<u64> = test_pairs.iter().map(|p| p.0).collect();
    let small: Vec<u64> = probes.iter().copied().take(1000).collect();
    let n = probes.len();

    let timed = |f: &mut dyn FnMut(&[u64]) -> usize, set: &[u64], reps: usize| -> (f64, f64) {
        let mut runs: Vec<f64> = Vec::new();
        for _ in 0..reps {
            let started = std::time::Instant::now();
            let out = f(set);
            runs.push(started.elapsed().as_secs_f64() * 2.7e9 / set.len() as f64);
            std::hint::black_box(out);
        }
        let best = runs.iter().copied().fold(f64::INFINITY, f64::min);
        (runs[0], best)
    };

    let rows = [
        ("old lookup", timed(&mut |s| s.iter().filter(|p| old.contains_key(p)).count(), &probes, 5)),
        ("new lookup", timed(&mut |s| s.iter().filter(|p| table.known(**p)).count(), &probes, 5)),
        (
            "old readout",
            timed(
                &mut |s| {
                    let mut acc = 0usize;
                    for p in s {
                        if let Some(cell) = old.get(p) {
                            acc = acc.wrapping_add(usize::from(argmax_old(cell)));
                        }
                    }
                    acc
                },
                &probes,
                5,
            ),
        ),
        (
            "new readout",
            timed(
                &mut |s| {
                    let mut acc = 0usize;
                    for p in s {
                        if let Some(byte) = table.read(*p) {
                            acc = acc.wrapping_add(usize::from(byte));
                        }
                    }
                    acc
                },
                &probes,
                5,
            ),
        ),
        ("u16 scan", timed(&mut |s| s.iter().filter(|p| flat.iter().any(|c| c == *p)).count(), &small, 3)),
    ];

    let mut old_right = 0usize;
    let mut new_right = 0usize;
    let mut old_exact = 0usize;
    let mut new_exact = 0usize;
    let mut disagree = 0usize;
    for (p, truth) in &test_pairs {
        let o = old.get(p).map(|cell| argmax_old(cell));
        let s = table.read(*p);
        if o != s {
            disagree += 1;
        }
        if o.unwrap_or(common) == *truth {
            old_right += 1;
        }
        if s.unwrap_or(common) == *truth {
            new_right += 1;
        }
        if o == Some(*truth) {
            old_exact += 1;
        }
        if s == Some(*truth) {
            new_exact += 1;
        }
    }

    println!(
        "cells {} counters {} (old counters {}) top old {top_old} saturated {}",
        old.len(),
        table.entries(),
        old.values().map(Vec::len).sum::<usize>(),
        table.saturated()
    );
    println!(
        "bytes old {old_bytes} new {} ({:.1}% of old); uncompacted {dirty_bytes} with {dead} dead slots",
        table.bytes(),
        100.0 * table.bytes() as f64 / old_bytes as f64
    );
    let top_key = flat.iter().copied().max().unwrap_or(0);
    let above = flat.iter().filter(|k| **k >> 45 != 0).count();
    println!("max key {top_key:#x}, keys with a bit above 44: {above}");
    println!("{} windows a pass", n);
    for (name, (first, best)) in rows {
        println!("{name}: first pass {first:.0}, best of the passes {best:.0} cycles a read");
    }
    println!(
        "accuracy old {old_right}/{} ({:.2}%) new {new_right}/{} ({:.2}%); exact-only old {old_exact} new {new_exact}; disagreements {disagree}",
        test_pairs.len(),
        100.0 * old_right as f64 / test_pairs.len() as f64,
        test_pairs.len(),
        100.0 * new_right as f64 / test_pairs.len() as f64
    );

    let report = measure(&train, &test, 4);
    println!("real path: {} of {} ({:.2}%)", report.right(), report.total(), 100.0 * report.right() as f64 / report.total() as f64);
    let small = measure(&train[..20_016], &test, 4);
    println!("real path, twenty thousand windows: {} of {} ({:.2}%)", small.right(), small.total(), 100.0 * small.right() as f64 / small.total() as f64);
}
