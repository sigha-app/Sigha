//! The model in bits, measured: accuracy, flips and the pass, in one command.
//!
//! ```text
//! cargo run --release --features bits --example bits
//! ```
//!
//! The three numbers this prints are the ones the decision is read on: how many of the
//! corpus's twenty-six windows the target leads, how many weight flips the run took to get
//! there, and what a pass costs. The hinge is printed beside them as the follow-along number
//! and not as the verdict - a hinge in this model's units is not comparable with the integer
//! model's, and the accuracy is.

use std::time::Instant;

use rutrix::bits::{Bits, CTX, Score, WEIGHTS, bounded_step, nonzero_deltas, score, windows};
use rutrix::train::scattered;

fn main() {
    let corpus = scattered();
    let margin = 1;
    let seed = 7;
    let m = Bits::seeded(seed, 256);

    let seed_score: Score = score(&m, &corpus, margin).expect("the corpus runs");
    println!(
        "at the seed      accuracy {}/{}   hinge {}",
        seed_score.hits, seed_score.windows, seed_score.hinge
    );
    let moved = nonzero_deltas(&mut Bits::seeded(seed, 256), &corpus).expect("the corpus runs");
    println!("the bit gradient  {moved} of {WEIGHTS} weights move the hinge when one bit flips");

    // The pass: the clock is off - there is none in this module - so this is the pass.
    let tokens: Vec<u32> = (0..CTX as u32).map(|i| (i * 7 + 3) % 64).collect();
    let runs = 2000u64;
    for _ in 0..runs / 10 {
        std::hint::black_box(m.forward(&tokens).expect("the run fits"));
    }
    let started = Instant::now();
    for _ in 0..runs {
        std::hint::black_box(m.forward(&tokens).expect("the run fits"));
    }
    let pass = started.elapsed().as_secs_f64() / runs as f64;
    println!(
        "the pass         {:.4} us at {CTX} tokens, {:.0} cycles a pass at 2.700 GHz",
        pass * 1e6,
        pass * 2.7e9
    );

    // The readout's spread: the 256 logits of a window, where the target sits among them, and
    // the gap between the best address and the second. A model that cannot separate its own
    // target from its own runner is a representation and not a training.
    let corpus_windows = windows(&corpus);
    let mut distinct_total = 0usize;
    let mut top_gap_total = 0i32;
    let mut target_gap_total = 0i32;
    let mut target_rank_total = 0usize;
    let mut zero_top_gap = 0usize;
    for (tokens, target) in &corpus_windows {
        let logits = m.forward(tokens).expect("the window runs");
        let mut seen = [0usize; 64];
        for &v in &logits {
            seen[(v + 32) as usize] += 1;
        }
        distinct_total += seen.iter().filter(|c| **c > 0).count();
        let mut sorted = logits.clone();
        sorted.sort_unstable_by(|a, b| b.cmp(a));
        let top_gap = sorted[0] - sorted[1];
        top_gap_total += top_gap;
        if top_gap == 0 {
            zero_top_gap += 1;
        }
        let target_logit = logits[*target];
        let best_other = logits
            .iter()
            .enumerate()
            .filter(|(r, _)| r != target)
            .map(|(_, &v)| v)
            .max()
            .expect("an address that is not the target");
        target_gap_total += best_other - target_logit;
        target_rank_total += logits.iter().filter(|&&v| v > target_logit).count();
    }
    let mut at_the_top = 0usize;
    let mut alone_at_the_top = 0usize;
    for (tokens, target) in &corpus_windows {
        let logits = m.forward(tokens).expect("the window runs");
        let best = logits.iter().copied().max().expect("256 addresses");
        if logits[*target] == best {
            at_the_top += 1;
            if logits.iter().filter(|&&v| v == best).count() == 1 {
                alone_at_the_top += 1;
            }
        }
    }
    println!(
        "the ceiling      the target is at the top in {at_the_top}/26 windows, alone in {alone_at_the_top}/26"
    );
    let n = corpus_windows.len() as i32;
    println!(
        "the readout      {:.1} distinct logits of 256, best-to-second gap {:.2}, target-to-best-other {:.2}, target beaten by {:.0} addresses, {zero_top_gap} windows with no gap at the top",
        distinct_total as f64 / f64::from(n),
        f64::from(top_gap_total) / f64::from(n),
        f64::from(target_gap_total) / f64::from(n),
        target_rank_total as f64 / f64::from(n),
    );
    // One window, whole: the 256 logits by value, and the target among them.
    let (tokens, target) = &corpus_windows[0];
    let logits = m.forward(tokens).expect("the window runs");
    let mut histogram = [0usize; 64];
    for &v in &logits {
        histogram[(v + 32) as usize] += 1;
    }
    let bars: Vec<String> = histogram
        .iter()
        .enumerate()
        .filter(|(_, c)| **c > 0)
        .map(|(v, c)| format!("{}:{}", v as i32 - 32, c))
        .collect();
    println!(
        "window 0         target {} scores {}, the 256 take {} values: {}",
        target,
        logits[*target],
        bars.len(),
        bars.join(" ")
    );

    // The step, with a bounded number of flips and the set measured before it is kept.
    for most in [1, 8, 64, 256] {
        let mut m = Bits::seeded(seed, 256);
        let mut flips = 0usize;
        let mut last = seed_score.hinge;
        for _ in 0..20 {
            let (kept, _, after) = bounded_step(&mut m, &corpus, most).expect("the corpus runs");
            flips += kept;
            last = after;
        }
        let now = score(&m, &corpus, margin).expect("the corpus runs");
        println!(
            "most {most:<4}      flips {flips:<6} hinge {} -> {last}   accuracy {}/{}",
            seed_score.hinge, now.hits, now.windows
        );
    }
}
