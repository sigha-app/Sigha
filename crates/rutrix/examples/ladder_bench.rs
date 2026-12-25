//! The ladder of window lengths: the longest table with enough evidence answers, and the
//! general majority answers when none does.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::pattern::{Ladder, Pass};

const LONG: usize = 32;

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    for ratio in [0.0f64, 0.75] {
        for min_top in [1u16, 2, 3] {
            let ladder = Ladder::build(&train, Pass::binary(3), &[32, 16, 8, 4])
                .with_ratio(ratio)
                .with_min_top(min_top);
            measure(&ladder, &test, ratio, min_top);
        }
    }
}

fn measure(ladder: &Ladder, test: &[u8], ratio: f64, min_top: u16) {

    let windows: Vec<(Vec<u32>, u8)> = (0..test.len().saturating_sub(LONG))
        .map(|start| {
            let tokens: Vec<u32> = test[start..start + LONG].iter().map(|b| u32::from(*b)).collect();
            (tokens, test[start + LONG])
        })
        .collect();

    let mut right = 0usize;
    let mut by_level: Vec<(usize, usize, usize)> = ladder.lengths().iter().map(|l| (*l, 0usize, 0usize)).collect();
    let mut majority = (0usize, 0usize);
    for (tokens, truth) in &windows {
        let (byte, level) = ladder.read(tokens);
        let hit = byte == *truth;
        if hit {
            right += 1;
        }
        if level.length == 0 {
            majority.0 += 1;
            if hit {
                majority.1 += 1;
            }
        } else if let Some(slot) = by_level.iter_mut().find(|(l, _, _)| *l == level.length) {
            slot.1 += 1;
            if hit {
                slot.2 += 1;
            }
        }
    }
    println!("ratio {ratio} min_top {min_top}: {right}/{} = {:.2}%", windows.len(), 100.0 * right as f64 / windows.len() as f64);
    for (length, seen, hits) in &by_level {
        println!(
            "  {length:>2}: {seen} windows ({:.2}%), right {hits} = {:.2}% of them",
            100.0 * *seen as f64 / windows.len() as f64,
            100.0 * *hits as f64 / (*seen).max(1) as f64
        );
    }
    println!(
        "  majority: {} windows ({:.2}%), right {} = {:.2}%",
        majority.0,
        100.0 * majority.0 as f64 / windows.len() as f64,
        majority.1,
        100.0 * majority.1 as f64 / majority.0.max(1) as f64
    );

    let mut best = f64::INFINITY;
    for _ in 0..3 {
        let started = std::time::Instant::now();
        let mut acc = 0u64;
        for (tokens, _) in &windows {
            acc = acc.wrapping_add(u64::from(ladder.read(tokens).0));
        }
        let cycles = started.elapsed().as_secs_f64() * 2.7e9 / windows.len() as f64;
        std::hint::black_box(acc);
        best = best.min(cycles);
    }
    let bytes: usize = ladder.tables().iter().map(|t| t.bytes()).sum();
    let cells: usize = ladder.tables().iter().map(|t| t.len()).sum();
    println!("  {best:.0} cycles a read; four tables {cells} cells, {bytes} bytes, {:.2} MB", bytes as f64 / 1e6);
}
