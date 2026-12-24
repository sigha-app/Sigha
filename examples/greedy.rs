//! One flip a step, and the hinge measured again after every flip.
//!
//! ```text
//! cargo run --release --features bits --example greedy
//! ```
//!
//! A step that applies a set of flips and measures the set is measuring a sum of effects that
//! are not additive: eight flips that each lower the hinge by forty can raise it by a hundred
//! together. So the step here is one flip - the one that lowers the hinge most on its own -
//! and the deltas are taken again from the model the flip left, which is what makes the next
//! flip's sign a fact about the model and not about the one before it.

use std::collections::BTreeMap;
use std::time::Instant;

use rutrix::bits::{Bits, WEIGHTS, deltas, flip_bit, score};
use rutrix::train::scattered;

fn main() {
    let corpus = scattered();
    let margin = 1;
    let mut m = Bits::seeded(7, 256);
    let at = score(&m, &corpus, margin).expect("the corpus runs");
    println!("at the seed      accuracy {}/{}   hinge {}", at.hits, at.windows, at.hinge);

    let mut flips = 0usize;
    let mut passes = 0u64;
    let mut quiet = 0usize;
    let mut history: Vec<usize> = Vec::new();
    let started = Instant::now();
    let mut last = (at.hits, at.hinge);
    for step in 1..=100usize {
        let ranked = deltas(&mut m, &corpus).expect("the corpus runs");
        passes += (WEIGHTS * corpus_windows(&corpus)) as u64;
        let (delta, index) = *ranked.first().expect("a weight");
        if delta >= 0 {
            quiet += 1;
        } else {
            flip_bit(&mut m, index);
            flips += 1;
            history.push(index);
            quiet = 0;
        }
        if step % 10 == 0 || quiet >= 10 {
            let now = score(&m, &corpus, margin).expect("the corpus runs");
            println!(
                "step {step:3}      accuracy {}/{}   hinge {}   flips {flips}   quiet {quiet}",
                now.hits, now.windows, now.hinge
            );
            last = (now.hits, now.hinge);
        }
        if quiet >= 10 {
            println!("stopped: ten steps without a flip that lowers the hinge");
            break;
        }
    }
    let elapsed = started.elapsed().as_secs_f64();

    let mut times: BTreeMap<usize, usize> = BTreeMap::new();
    for index in &history {
        *times.entry(*index).or_default() += 1;
    }
    let repeated = times.values().filter(|c| **c > 1).count();
    let back: usize = times.values().filter(|c| **c % 2 == 0).count();
    println!(
        "the run          accuracy {}/26   hinge {}   flips {flips} in {elapsed:.2} s",
        last.0, last.1
    );
    println!("                 {passes} window-passes, {repeated} weights flipped twice or more, {back} of them back where they started");

    let first = &corpus[0..5];
    let mut one = Bits::seeded(7, 256);
    let mut taken = 0usize;
    while score(&one, first, margin).expect("the window runs").hits == 0 && taken < 200 {
        let ranked = deltas(&mut one, first).expect("the window runs");
        let (delta, index) = *ranked.first().expect("a weight");
        if delta >= 0 {
            break;
        }
        flip_bit(&mut one, index);
        taken += 1;
    }
    let solved = score(&one, first, margin).expect("the window runs").hits;
    println!("the first window  {taken} flips to satisfy it, satisfied {solved}");
}

fn corpus_windows(corpus: &[u8]) -> usize {
    corpus.len().saturating_sub(4)
}
