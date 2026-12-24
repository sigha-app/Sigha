//! Three coordinates, each a value and an epsilon: the ties on the value, and what the epsilon
//! does with them.

use std::collections::HashSet;

use rutrix::lattice_dual::{CTX, DualLattice, corpus, windows};

fn main() {
    let corpus = corpus();
    let m = DualLattice::seeded(7);
    let tokens: Vec<u32> = (0..CTX as u32).map(|i| (i * 7 + 3) % 64).collect();
    let runs = 100u64;
    for _ in 0..runs / 10 {
        std::hint::black_box(m.forward(&tokens).expect("the run fits"));
    }
    let mut times = Vec::new();
    for _ in 0..3 {
        let started = std::time::Instant::now();
        for _ in 0..runs {
            std::hint::black_box(m.forward(&tokens).expect("the run fits"));
        }
        times.push(started.elapsed().as_secs_f64() / runs as f64);
    }

    let mut value_ties = 0usize;
    let mut tied_windows = 0usize;
    let mut hits = 0usize;
    let mut set = HashSet::new();
    let mut eps_decided = 0usize;
    for (tokens, target) in windows(&corpus) {
        let logits = m.forward(&tokens).expect("the run fits");
        let top = logits.iter().fold(i64::MIN, |acc, d| acc.max(d.v));
        let tied = logits.iter().filter(|d| d.v == top).count();
        if tied > 1 {
            tied_windows += 1;
            value_ties += tied;
            eps_decided += 1;
        }
        let best = logits
            .iter()
            .enumerate()
            .fold((0usize, logits[0]), |acc, (i, &d)| if d.leads(acc.1) { (i, d) } else { acc })
            .0;
        if best == target {
            hits += 1;
        }
        set.insert(best);
    }
    println!(
        "value: {} addresses lead, accuracy {hits}/26, {} windows tie on the value ({} tied addresses), the epsilon decided {eps_decided} of them",
        set.len(),
        tied_windows,
        value_ties
    );
    println!(
        "the pass {:.4} {:.4} {:.4} ms at {CTX} tokens = {:.0} {:.0} {:.0} cycles, no clock in it",
        times[0] * 1e3,
        times[1] * 1e3,
        times[2] * 1e3,
        times[0] * 2.7e9,
        times[1] * 2.7e9,
        times[2] * 2.7e9
    );
}
