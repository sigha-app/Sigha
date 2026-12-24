//! The lattice model with a readout per window: does sharing the addresses alone stop it?
//!
//! ```text
//! cargo run --release --features bits --example lattice
//! ```

use std::time::Instant;

use rutrix::lattice::{CTX, Lattice, Point, corpus, windows};

/// The rank of a window's target against one table.
fn rank(m: &Lattice, tokens: &[u32], table: &[Point], target: usize) -> usize {
    let logits = m.forward_readout(tokens, table).expect("the window runs");
    let mine = logits[target];
    1 + logits.iter().filter(|&&v| v > mine).count()
}

fn main() {
    let corpus = corpus();
    let windows = windows(&corpus);
    let m = Lattice::seeded(7);

    let tokens: Vec<u32> = (0..CTX as u32).map(|i| (i * 7 + 3) % 64).collect();
    let runs = 200u64;
    for _ in 0..runs / 10 {
        std::hint::black_box(m.forward(&tokens).expect("the run fits"));
    }
    let started = Instant::now();
    for _ in 0..runs {
        std::hint::black_box(m.forward(&tokens).expect("the run fits"));
    }
    let pass = started.elapsed().as_secs_f64() / runs as f64;
    println!(
        "the pass         {:.4} ms at {CTX} tokens, {:.0} cycles a pass, no clock in it",
        pass * 1e3,
        pass * 2.7e9
    );

    // Each window reads from its own table of 256 addresses, and the walk moves only that
    // table: the six matrices stay shared, which is what makes this a test of the readout.
    let mut solved = 0usize;
    let mut total_flips = 0usize;
    let started = Instant::now();
    for (w, (tokens, target)) in windows.iter().enumerate() {
        let mut table = m.addr.clone();
        let mut at = rank(&m, tokens, &table, *target);
        let seed_rank = at;
        let mut flips = 0usize;
        for step in [32i64, 16, 8, 4, 2, 1] {
            while flips < 64 && at > 1 {
                let mut best: Option<(usize, usize, usize, i64)> = None;
                for r in 0..table.len() {
                    for coordinate in 0..2 {
                        for delta in [step, -step] {
                            let old = table[r][coordinate];
                            table[r][coordinate] = old + delta;
                            let now = rank(&m, tokens, &table, *target);
                            table[r][coordinate] = old;
                            if best.map(|(b, _, _, _)| now < b).unwrap_or(true) {
                                best = Some((now, r, coordinate, delta));
                            }
                        }
                    }
                }
                let Some((now, r, coordinate, delta)) = best else { break };
                if now >= at {
                    break;
                }
                table[r][coordinate] += delta;
                at = now;
                flips += 1;
            }
        }
        if at == 1 {
            solved += 1;
        }
        total_flips += flips;
        println!("{w:>6}  {seed_rank:>4} -> {at:>4}  {flips:>3} flips");
    }
    println!(
        "solved           {solved} of 26 windows reach rank one from their own table, {:.1} flips a window, {:.0} s",
        total_flips as f64 / 26.0,
        started.elapsed().as_secs_f64()
    );
}
