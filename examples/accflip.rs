//! The flip is chosen by how many windows it solves, and the gap decides the ties.
//!
//! ```text
//! cargo run --release --features bits --example accflip
//! ```
//!
//! The greedy that ranks on the sum of the ranks lowers the easy windows and leaves the ones
//! that are two logits away, because a window at rank five and a window at rank two both count
//! as one. This one counts what the corpus counts: the windows whose target leads. On a tie it
//! takes the flip that brings the closest unsolved window closest - the gap is the number the
//! wall is made of, and it is at most ten logits while a single flip moves it by sixteen.

use std::time::Instant;

use rutrix::bits::{Bits, WEIGHTS, flip_bit, score, windows};

/// What a model does to the corpus: the windows whose target leads, and the best gap among the
/// windows that do not - `logit_target - logit_runner`, so closer to zero is closer to solved.
fn objective(m: &Bits, windows: &[(Vec<u32>, usize)]) -> Option<(usize, i32)> {
    let mut hits = 0usize;
    let mut closest = i32::MIN;
    for (tokens, target) in windows {
        let logits = m.forward(tokens)?;
        let best = logits[*target];
        let mut runner = i32::MIN;
        for (r, &v) in logits.iter().enumerate() {
            if r != *target {
                runner = runner.max(v);
            }
        }
        let gap = best.checked_sub(runner)?;
        if gap > 0 {
            hits += 1;
        } else {
            closest = closest.max(gap);
        }
    }
    Some((hits, closest))
}

fn main() {
    let corpus = rutrix::train::scattered();
    let margin = 1;
    let windows = windows(&corpus);
    let mut m = Bits::seeded(7, 256);

    let at = score(&m, &corpus, margin).expect("the corpus runs");
    let (_, c0) = objective(&m, &windows).expect("the corpus runs");
    println!("at the seed      accuracy {}/{}   hinge {}   closest gap {c0}", at.hits, at.windows, at.hinge);

    let marks = [10usize, 25, 50, 64, 100];
    let mut flips = 0usize;
    let mut quiet = 0usize;
    let mut decided_by_gap = 0usize;
    let mut passes = 0u64;
    let started = Instant::now();
    for _ in 0..100usize {
        let base = objective(&m, &windows).expect("the corpus runs");
        let mut best = (base, usize::MAX);
        let mut ties = 0usize;
        for index in 0..WEIGHTS {
            flip_bit(&mut m, index);
            let after = objective(&m, &windows).expect("the corpus runs");
            flip_bit(&mut m, index);
            passes += 2 * windows.len() as u64;
            if after > best.0 {
                best = (after, index);
                ties = 0;
            } else if after == best.0 && best.1 != usize::MAX {
                ties += 1;
            }
        }
        if best.1 != usize::MAX && best.0 > base {
            if best.0 .0 == base.0 && ties > 0 {
                decided_by_gap += 1;
            }
            flip_bit(&mut m, best.1);
            flips += 1;
            quiet = 0;
        } else {
            quiet += 1;
        }
        if marks.contains(&flips) || quiet >= 10 {
            let now = score(&m, &corpus, margin).expect("the corpus runs");
            let (_, closest) = objective(&m, &windows).expect("the corpus runs");
            println!(
                "flips {flips:3}      accuracy {}/{}   hinge {:4}   closest gap {closest:4}   gap decided {decided_by_gap}   quiet {quiet}",
                now.hits, now.windows, now.hinge
            );
        }
        if quiet >= 10 {
            println!("stopped: ten flips that solved nothing and brought nothing closer");
            break;
        }
    }
    let elapsed = started.elapsed().as_secs_f64();
    let now = score(&m, &corpus, margin).expect("the corpus runs");
    let (_, closest) = objective(&m, &windows).expect("the corpus runs");
    println!(
        "the run          accuracy {}/26   hinge {}   flips {flips} in {elapsed:.2} s   closest gap {closest}   gap decided {decided_by_gap} times",
        now.hits, now.hinge
    );
    println!(
        "                 {passes} window-passes, {:.2} us a window-pass",
        elapsed * 1e6 / passes.max(1) as f64
    );
}
