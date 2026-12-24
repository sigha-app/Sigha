//! The flip is chosen by the target's rank, and the probability is the tie-break.
//!
//! ```text
//! cargo run --release --features bits --example rankflip
//! ```
//!
//! The rank of a window's target is one plus the addresses that beat it: 1 is a satisfied
//! window and 256 is the worst. The step takes the flip that lowers the sum of the ranks over
//! the corpus, and a flip that leaves that sum where it is is decided by the targets' mass -
//! `-ln p`, summed - so the ordering is the reason and the probability separates the flips the
//! ordering cannot.
//!
//! The logits are brought to a fixed span by the window's own span before the softmax, so the
//! distribution is scale free.

use std::time::Instant;

use rutrix::bits::{Bits, WEIGHTS, flip_bit, score, windows};

const ONE: i64 = 1 << 16;
const SPAN: i64 = 4;

/// The prime the weights are powers of: `q = 7`, and `7 = 1 mod 3`.
///
/// A weight is `q^(SPAN - d)` and not `e^-d`: the relative weight of two addresses is an
/// integer ratio of powers of seven, so it is a whole number, and the order of the weights is
/// the order of the differences. Nothing here is a float and nothing here divides.
const Q: i64 = 7;

/// `Q^k` for the `k` the normalized differences take.
fn q_pow(k: i64) -> i64 {
    let mut v = 1i64;
    let mut i = 0;
    while i < k {
        v = v.saturating_mul(Q);
        i += 1;
    }
    v
}

/// The normalized difference of one address: `s_max - s`, brought to `SPAN` by the window's
/// own span, which is the whole of the scale freedom.
fn diff_of(logits: &[i32], r: usize) -> i64 {
    let max = logits.iter().copied().max().unwrap_or(0);
    let min = logits.iter().copied().min().unwrap_or(0);
    let span = i64::from(max - min).max(1);
    (i64::from(max) - i64::from(logits[r])).saturating_mul(SPAN) / span
}

/// The weights of a window's addresses, in [`ONE`]ths: `q^(SPAN - d)`, normalized.
fn softmax(logits: &[i32]) -> Vec<i64> {
    let mut mass = Vec::with_capacity(logits.len());
    let mut total = 0i64;
    for r in 0..logits.len() {
        let w = q_pow(SPAN - diff_of(logits, r));
        total += w;
        mass.push(w);
    }
    if total == 0 {
        return mass;
    }
    for w in mass.iter_mut() {
        *w = w.saturating_mul(ONE) / total;
    }
    mass
}

/// One plus the addresses that beat the target: a smaller number is a better window.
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

/// The corpus by the two numbers the step ranks on: the ranks summed, and the targets' mass.
/// The mean normalized difference of the targets: `d_a`, the number the weights are powers of.
fn mean_diff(m: &Bits, windows: &[(Vec<u32>, usize)]) -> Option<i64> {
    let mut total = 0i64;
    for (tokens, target) in windows {
        let logits = m.forward(tokens)?;
        total += diff_of(&logits, *target);
    }
    Some(total / windows.len() as i64)
}

fn measure(m: &Bits, windows: &[(Vec<u32>, usize)]) -> Option<(usize, i64)> {
    let mut ranks = 0usize;
    let mut mass = 0i64;
    for (tokens, target) in windows {
        let logits = m.forward(tokens)?;
        ranks += rank_of(&logits, *target);
        mass += *softmax(&logits).get(*target)?;
    }
    Some((ranks, mass))
}

fn main() {
    let corpus = rutrix::train::scattered();
    let margin = 1;
    let windows = windows(&corpus);
    let mut m = Bits::seeded(7, 256);

    let at = score(&m, &corpus, margin).expect("the corpus runs");
    let (r0, m0) = measure(&m, &windows).expect("the corpus runs");
    let first = m.forward(&windows[0].0).expect("the window runs");
    println!(
        "at the seed      accuracy {}/{}   hinge {}   ranks {r0} (mean {})   first window's rank {}   mass {}/65536   mean d_a {}",
        at.hits,
        at.windows,
        at.hinge,
        r0 / 26,
        rank_of(&first, windows[0].1),
        m0 / 26,
        mean_diff(&m, &windows).expect("the corpus runs")
    );

    let marks = [10usize, 25, 50, 100, 150];
    let mut flips = 0usize;
    let mut quiet = 0usize;
    let mut passes = 0u64;
    let started = Instant::now();
    for _ in 0..150usize {
        let (base_ranks, base_mass) = measure(&m, &windows).expect("the corpus runs");
        let mut best = ((base_ranks, base_mass), usize::MAX);
        for index in 0..WEIGHTS {
            flip_bit(&mut m, index);
            let after = measure(&m, &windows).expect("the corpus runs");
            flip_bit(&mut m, index);
            passes += 2 * windows.len() as u64;
            // a lower rank sum wins; on the same rank sum, the higher mass does
            let better = after.0 < best.0 .0
                || (after.0 == best.0 .0 && after.1 > best.0 .1);
            if better {
                best = (after, index);
            }
        }
        if best.1 != usize::MAX
            && (best.0 .0 < base_ranks || (best.0 .0 == base_ranks && best.0 .1 > base_mass))
        {
            flip_bit(&mut m, best.1);
            flips += 1;
            quiet = 0;
        } else {
            quiet += 1;
        }
        if marks.contains(&flips) || quiet >= 10 {
            let now = score(&m, &corpus, margin).expect("the corpus runs");
            let (ranks, mass) = measure(&m, &windows).expect("the corpus runs");
            let first = m.forward(&windows[0].0).expect("the window runs");
            println!(
                "flips {flips:3}      accuracy {}/{}   hinge {:4}   ranks {ranks} (mean {})   first window's rank {:3}   mass {:5}/65536   mean d_a {}   quiet {quiet}",
                now.hits,
                now.windows,
                now.hinge,
                ranks / 26,
                rank_of(&first, windows[0].1),
                mass / 26,
                mean_diff(&m, &windows).expect("the corpus runs")
            );
        }
        if quiet >= 10 {
            println!("stopped: ten flips that moved neither the rank nor the mass");
            break;
        }
    }
    let elapsed = started.elapsed().as_secs_f64();
    let now = score(&m, &corpus, margin).expect("the corpus runs");
    let (ranks, mass) = measure(&m, &windows).expect("the corpus runs");
    let first = m.forward(&windows[0].0).expect("the window runs");
    println!(
        "the run          accuracy {}/26   hinge {}   flips {flips} in {elapsed:.2} s   ranks {ranks} (mean {})   first window's rank {}   mass {}/65536",
        now.hits,
        now.hinge,
        ranks / 26,
        rank_of(&first, windows[0].1),
        mass / 26
    );
    println!(
        "                 {passes} window-passes, {:.2} us a window-pass",
        elapsed * 1e6 / passes.max(1) as f64
    );
}
