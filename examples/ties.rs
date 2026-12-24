//! At the stop: how much of what is left is a tie and how much is a loss.
//!
//! ```text
//! cargo run --release --features bits --example ties
//! ```
//!
//! A window whose target has exactly the runner's logit is not behind it - it is level with it,
//! and the readout breaks the tie by the smaller index. So at the point the step stops every
//! unsolved window is counted twice: as the corpus counts it, and as it would count if the
//! target won its ties. The difference is the part of the wall that is the tie rule.

use rutrix::bits::{Bits, WEIGHTS, flip_bit, score, windows};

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

    let mut flips = 0usize;
    let mut quiet = 0usize;
    for _ in 0..100usize {
        let base = objective(&m, &windows).expect("the corpus runs");
        let mut best = (base, usize::MAX);
        for index in 0..WEIGHTS {
            flip_bit(&mut m, index);
            let after = objective(&m, &windows).expect("the corpus runs");
            flip_bit(&mut m, index);
            if after > best.0 {
                best = (after, index);
            }
        }
        if best.1 != usize::MAX && best.0 > base {
            flip_bit(&mut m, best.1);
            flips += 1;
            quiet = 0;
        } else {
            quiet += 1;
        }
        if quiet >= 10 {
            break;
        }
    }

    let now = score(&m, &corpus, margin).expect("the corpus runs");
    let mut level = 0usize;
    let mut behind = 0usize;
    let mut gaps: Vec<i32> = Vec::new();
    for (tokens, target) in &windows {
        let logits = m.forward(tokens).expect("the window runs");
        let best = logits[*target];
        let mut runner = i32::MIN;
        for (r, &v) in logits.iter().enumerate() {
            if r != *target {
                runner = runner.max(v);
            }
        }
        let gap = best - runner;
        if gap > 0 {
            continue;
        }
        if gap == 0 {
            level += 1;
        } else {
            behind += 1;
            gaps.push(gap);
        }
    }
    // the readout's own rule: the smaller index wins, so a tie is the target's only when its
    // index is the smaller of the two
    let mut won = 0usize;
    let mut won_if_target_takes_ties = 0usize;
    for (tokens, target) in &windows {
        let logits = m.forward(tokens).expect("the window runs");
        let best = logits[*target];
        let mut beaten = false;
        let mut strictly_beaten = false;
        for (r, &v) in logits.iter().enumerate() {
            if r == *target {
                continue;
            }
            if v > best || (v == best && r < *target) {
                beaten = true;
            }
            if v > best {
                strictly_beaten = true;
            }
        }
        if !beaten {
            won += 1;
        }
        if !strictly_beaten {
            won_if_target_takes_ties += 1;
        }
    }
    gaps.sort_unstable();
    println!("the stop         accuracy {won}/26   {won_if_target_takes_ties}/26 if the target takes its ties   hinge {}   flips {flips}", now.hinge);
    println!("                 {level} unsolved windows are level with their best, {behind} are behind");
    println!("                 the gaps of the ones behind: {gaps:?}");
}
