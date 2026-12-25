//! Does the ladder keep growing: thirty-two, sixty-four, a hundred and twenty-eight.
//!
//! Reference, not a check: nothing in CI runs this example, and it reads
//! `quran_test.txt`, `quran_train.txt` from `/downloads`, which is not in this repository.
//! Last change to this file: 2026-12-25.

use rutrix::pattern::{Ladder, Pass};

fn measure(ladder: &Ladder, test: &[u8], longest: usize, label: &str) {
    let windows: Vec<(Vec<u32>, u8)> = (0..test.len().saturating_sub(longest))
        .map(|start| {
            let tokens: Vec<u32> = test[start..start + longest].iter().map(|b| u32::from(*b)).collect();
            (tokens, test[start + longest])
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
    println!("{label}: {right}/{} = {:.2}%", windows.len(), 100.0 * right as f64 / windows.len() as f64);
    for (length, seen, hits) in &by_level {
        println!(
            "  {length:>3}: {seen} windows ({:.2}%), right {hits} = {:.2}% of them",
            100.0 * *seen as f64 / windows.len() as f64,
            100.0 * *hits as f64 / (*seen).max(1) as f64
        );
    }
    println!("  majority: {} ({:.2}%), right {:.2}%", majority.0, 100.0 * majority.0 as f64 / windows.len() as f64, 100.0 * majority.1 as f64 / majority.0.max(1) as f64);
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
    println!("  {best:.0} cycles a read; {cells} cells, {:.2} MB", bytes as f64 / 1e6);
}

fn main() {
    let train = std::fs::read("/downloads/quran_train.txt").expect("train");
    let test = std::fs::read("/downloads/quran_test.txt").expect("test");
    for lengths in [vec![32usize, 16, 8, 4], vec![64, 32, 16, 8, 4], vec![128, 64, 32, 16, 8, 4]] {
        let longest = lengths[0];
        let label = format!("{lengths:?}");
        let started = std::time::Instant::now();
        let ladder = Ladder::build(&train, Pass::wide(3, longest), &lengths).with_ratio(0.0);
        let built = started.elapsed().as_secs_f64();
        println!("built {label} in {built:.1} s");
        measure(&ladder, &test, longest, &label);
    }
}
