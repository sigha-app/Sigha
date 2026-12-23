//! Where a forward pass spends its time, on this tree: the pass itself, timed around the call.
//!
//! Run it in release: `cargo run --release --bin forward-bench`.
//!
//! # The rule this file is written to
//!
//! **A measurement calls the real path.** An earlier version of this bench timed a copy of
//! `Model::forward` - the stages written out again, each wrapped in `Instant::now` - and held
//! the copy against the real one before printing a number. The check passed and the numbers
//! were still wrong: the copy stopped moving when the model did, and by the time it was taken
//! out it read the products with the checked path where the model takes `i16` lanes, and read
//! the readout with a loop the model no longer runs. It measured **23.1 us** at six tokens
//! and **134 us** at thirty-two, where the model measures **14.3 - 15.1 us** and **81 - 84
//! us**: 1.6x behind, and nothing in the file said so.
//!
//! So this file calls `Model::forward` and times around the call. Nothing here is a second
//! implementation of anything: a copy measures the copy, and it goes stale without anyone
//! noticing.
//!
//! # The stage table, which is not in the tree
//!
//! A breakdown needs a clock inside the pass, and a clock inside the pass is code this tree
//! does not keep. It was added for these two measurements and taken out again: `Instant`
//! around each stage, one block, 100 runs, seed 7, vocabulary 256, the mean.
//!
//! Measured at n = 32, vocabulary 256, two runs inside 0.5%, in cycles per position:
//!
//! | stage | cycles/position | share |
//! |---|---|---|
//! | embed | 45 | 0.8% |
//! | qkv and the rotation | 727 | 13.3% |
//! | the mixer | 1,703 | 31.1% |
//! | the output product and its residual | 699 | 12.7% |
//! | the norm | 185 | 3.4% |
//! | `wu` | 788 | 14.4% |
//! | the activation | 239 | 4.4% |
//! | `wd` and its residual | 517 | 9.4% |
//! | the readout | 88 | 1.6% |
//! | the pass, with the clocks in it | 5,468 | |
//!
//! The clocks are not free: they cost about 480 cycles a position, 9% of the pass, so read
//! the shares and not the totals - the pass without them is 4,974 cycles a position, 159,180
//! a pass at n = 32.
//!
//! The same clock on the pass before the readout was grouped put the readout at **403 cycles
//! a position** against 88 now, and the pass at 5,289 against 4,974.
//!
//! The mixer is the largest stage at a third of the pass, and `wu` and the output product are
//! next at about a seventh each. That is where the next change has to go.

use std::hint::black_box;
use std::time::Instant;

use rutrix::model::{CTX, D, F, HEADS, HD, Model, Trace};

/// One length, timed around the call: the pass and nothing else.
fn time(m: &Model, tokens: &[u32], runs: usize) -> f64 {
    let mut trace = Trace::default();
    let mut sink = 0i64;
    let started = Instant::now();
    for _ in 0..runs {
        let logits = m.forward(tokens, &mut trace).expect("the bench run fits");
        sink = sink.wrapping_add(black_box(logits[0]));
    }
    black_box(sink);
    started.elapsed().as_secs_f64() * 1000.0 / runs as f64
}

fn main() {
    let vocab = 64usize;
    let m = Model::seeded(7, vocab, 1);
    let runs = 100usize;
    let tokens: Vec<u32> = vec![12, 5, 33, 5, 12, 60];

    let mut trace = Trace::default();
    let logits = m.forward(&tokens, &mut trace).expect("the run fits");
    let mean = time(&m, &tokens, runs);
    println!("tokens {tokens:?}, vocab {vocab}, blocks {}, {runs} runs", m.blocks.len());
    // The ceiling is a fact about this tree and not about the machine: `CTX` is the longest
    // run `Model::forward` accepts. A number that says "the model runs 32 tokens" has to say
    // it here, next to the timings.
    println!("CTX {CTX} (the longest run this tree accepts; D {D}, F {F}, HEADS {HEADS}, HD {HD})");
    println!("mean forward      {mean:.4} ms");
    println!("ns per token      {:.0}", mean * 1e6 / tokens.len() as f64);
    println!("(logit[0] = {})", logits[0]);
    println!();
    println!("{:<8} {:>12} {:>12} {:>14}", "tokens", "ms", "ns/token", "vs 6");
    // The six-token row is the baseline the rest of the table is read against, so it is timed
    // first and by the same call.
    let six_tokens: Vec<u32> = (0..6u32).map(|i| (i * 7 + 3) % 64).collect();
    let six = time(&m, &six_tokens, runs);
    for n in [6usize, 12, 24, 32] {
        let tokens: Vec<u32> = (0..n as u32).map(|i| (i * 7 + 3) % 64).collect();
        let ms = if n == 6 { six } else { time(&m, &tokens, runs) };
        println!("{n:<8} {ms:>12.4} {:>12.0} {:>13.2}x", ms * 1e6 / n as f64, ms / six);
    }
}
