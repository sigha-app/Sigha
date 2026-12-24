//! Where the greedy stops, and what is standing in the way.
//!
//! ```text
//! cargo run --release --features bits --example wall
//! ```
//!
//! The rank of a target falls from a hundred and eleven to seven in ten flips and then stops,
//! so the wall is the last six places and not the descent. For every window this prints the
//! target's rank, the address directly above it, the gap between their logits in whole
//! numbers, and how many of the three thousand and seventy-two single flips move that gap at
//! all: a gap no flip can move is a window the step cannot take, whatever it ranks on.

use rutrix::bits::{Bits, WEIGHTS, flip_bit, score, windows};

/// The ranks of the corpus's targets, summed.
fn ranks(m: &Bits, windows: &[(Vec<u32>, usize)]) -> Option<usize> {
    let mut total = 0usize;
    for (tokens, target) in windows {
        total += rank_of(&m.forward(tokens)?, *target);
    }
    Some(total)
}

fn rank_of(logits: &[i32], target: usize) -> usize {
    let at = logits[target];
    let mut better = 0usize;
    for (r, &v) in logits.iter().enumerate() {
        if v > at || (v == at && r < target) {
            better += 1;
        }
    }
    better + 1
}

fn main() {
    let corpus = rutrix::train::scattered();
    let margin = 1;
    let windows = windows(&corpus);
    let mut m = Bits::seeded(7, 256);

    // The step ranks on the target's rank, which is the logits and not the 256 weights: the
    // mass is the tie-break and the expensive one, so it is read only where the rank ties.
    let mut flips = 0usize;
    let mut quiet = 0usize;
    for _ in 0..100usize {
        let base = ranks(&m, &windows).expect("the corpus runs");
        let mut best = (base, usize::MAX);
        for index in 0..WEIGHTS {
            flip_bit(&mut m, index);
            let after = ranks(&m, &windows).expect("the corpus runs");
            flip_bit(&mut m, index);
            if after < best.0 {
                best = (after, index);
            }
        }
        if best.1 != usize::MAX && best.0 < base {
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
    println!("the greedy       accuracy {}/{}   hinge {}   flips {flips}", now.hits, now.windows, now.hinge);
    println!();
    println!("window  rank  above  target   gap   flips that move the gap   widest move");

    let mut stuck = 0usize;
    let mut widest_gap = 0i64;
    for (w, (tokens, target)) in windows.iter().enumerate() {
        let logits = m.forward(tokens).expect("the window runs");
        let rank = rank_of(&logits, *target);
        if rank == 1 {
            println!("{w:6}  {rank:4}  -      -        -     -                        -");
            continue;
        }
        let mut above = usize::MAX;
        let mut best = i32::MAX;
        for (r, &v) in logits.iter().enumerate() {
            if (v > logits[*target] || (v == logits[*target] && r < *target)) && v < best {
                best = v;
                above = r;
            }
        }
        let gap = i64::from(logits[*target]) - i64::from(best);
        let mut moved = 0usize;
        let mut widest = 0i64;
        for index in 0..WEIGHTS {
            flip_bit(&mut m, index);
            let after = m.forward(tokens).expect("the window runs");
            let gap_after = i64::from(after[*target]) - i64::from(after[above]);
            flip_bit(&mut m, index);
            if gap_after != gap {
                moved += 1;
                widest = widest.max((gap_after - gap).abs());
            }
        }
        if moved == 0 {
            stuck += 1;
        }
        widest_gap = widest_gap.max(gap.abs());
        println!("{w:6}  {rank:4}  {above:5}  {target:6}  {gap:5}  {moved:5} of {WEIGHTS}          {widest}");
    }
    println!();
    println!("{stuck} windows have a gap no single flip moves, and the widest gap is {widest_gap}");
}
