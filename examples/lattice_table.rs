//! The address table as a weight: what a step that can move it does to the readout.
//!
//! ```text
//! cargo run --release --features lattice --example lattice
//! ```
//!
//! The readout is a fixed inner product with 256 points, so a state that moves and a table
//! that stands still can only ever land on the addresses the table happens to point at. Here
//! the table is weights like the matrices, in the same six bits, and the same greedy hinge
//! step is allowed to move either.

use std::collections::HashSet;

use rutrix::lattice::{CTX, Lattice, corpus, greedy_step_table, score, windows};

fn leading(m: &Lattice, corpus: &[u8]) -> (usize, usize, i64) {
    let mut set = HashSet::new();
    let mut hits = 0usize;
    for (tokens, target) in windows(corpus) {
        let logits = m.forward(&tokens).expect("the run fits");
        let best = logits
            .iter()
            .enumerate()
            .fold((0usize, i64::MIN), |acc, (i, &v)| if v > acc.1 { (i, v) } else { acc })
            .0;
        if best == target {
            hits += 1;
        }
        set.insert(best);
    }
    (set.len(), hits, score(m, corpus).expect("the corpus runs").hinge)
}

fn main() {
    let corpus = corpus();
    let mut m = Lattice::seeded(7);
    let tokens: Vec<u32> = (0..CTX as u32).map(|i| (i * 7 + 3) % 64).collect();
    let runs = 100u64;
    for _ in 0..runs / 10 {
        std::hint::black_box(m.forward(&tokens).expect("the run fits"));
    }
    for _ in 0..3 {
        let started = std::time::Instant::now();
        for _ in 0..runs {
            std::hint::black_box(m.forward(&tokens).expect("the run fits"));
        }
        let pass = started.elapsed().as_secs_f64() / runs as f64;
        println!(
            "the pass        {:.4} ms at {CTX} tokens, {:.0} cycles, no clock in it",
            pass * 1e3,
            pass * 2.7e9
        );
    }

    // the scale the readout works at: the state's own size against the table's six bits
    let mut big = 0i64;
    let mut sum = 0i64;
    let mut spread = 0i64;
    let mut lanes = 0i64;
    for (tokens, _) in windows(&corpus) {
        let wide = m.wide(&tokens).expect("the run fits");
        for x in &wide {
            sum += x[0].abs() + x[1].abs();
            big = big.max(x[0].abs()).max(x[1].abs());
            lanes += 2;
        }
        let logits = m.forward(&tokens).expect("the run fits");
        let (low, high) = logits
            .iter()
            .fold((i64::MAX, i64::MIN), |acc, &v| (acc.0.min(v), acc.1.max(v)));
        spread = spread.max(high - low);
    }
    println!(
        "the scale       the state {:.0} a coordinate on average, {big} the largest, the table at most 31, the widest logit spread {spread}",
        sum as f64 / lanes as f64
    );

    let (n, hits, hinge) = leading(&m, &corpus);
    println!("   0 flips      {n} addresses lead, accuracy {hits}/26, hinge {hinge}");
    let mut moved = 0usize;
    let mut on_table = 0usize;
    let started = std::time::Instant::now();
    for mark in [64usize, 128, 256] {
        'outer: for step in [32i64, 16, 8, 4, 2, 1] {
            for _ in 0..11 {
                if moved >= mark {
                    break 'outer;
                }
                let (_, _, m1, which) =
                    greedy_step_table(&mut m, &corpus, 32, 8, moved * 37 + 1, step)
                        .expect("the corpus runs");
                if m1 == 0 {
                    break 'outer;
                }
                moved += 1;
                if which == 6 {
                    on_table += 1;
                }
            }
        }
        let (n, hits, hinge) = leading(&m, &corpus);
        let low = m.addr.iter().flat_map(|p| [p[0], p[1]]).min().unwrap_or(0);
        let high = m.addr.iter().flat_map(|p| [p[0], p[1]]).max().unwrap_or(0);
        println!(
            "{moved:4} flips      {n} addresses lead, accuracy {hits}/26, hinge {hinge}, the table {low}..{high}, {on_table} of the flips on the table   ({:.0} s)",
            started.elapsed().as_secs_f64()
        );
    }
}
