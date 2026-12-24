//! The flip is chosen by the probability: the one that raises the target's mass most.
//!
//! ```text
//! cargo run --release --features bits --example probflip
//! ```
//!
//! The hinge is not consulted. Each candidate flip is applied, the corpus is read again, the
//! targets' mass is summed, and the flip that leaves that sum highest is the one taken - so the
//! number the step moves is the probability itself and not an estimate of its slope.
//!
//! The logits are brought to a fixed span by the window's own span before the softmax, so the
//! distribution is scale free and there is no temperature in the code.

use std::time::Instant;

use rutrix::bits::{Bits, WEIGHTS, flip_bit, score, windows};

const ONE: i64 = 1 << 16;
const SPAN: i64 = 4;

const FRACTION: [i64; 16] = [
    65536, 61148, 57069, 53256, 49699, 46379, 43279, 40391, 37697, 35182, 32835, 30642, 28595,
    26685, 24903, 23242,
];

fn exp2_neg(y: i64) -> i64 {
    if y < 0 {
        return ONE;
    }
    let whole = (y / 16) as u32;
    let part = (y % 16) as usize;
    if whole >= 24 {
        return 0;
    }
    FRACTION[part] >> whole
}

/// The softmax of one window's logits, in [`ONE`]ths, with the window's own span as the scale.
fn softmax(logits: &[i32]) -> Vec<i64> {
    let max = logits.iter().copied().max().unwrap_or(0);
    let min = logits.iter().copied().min().unwrap_or(0);
    let span = i64::from(max - min).max(1);
    let mut mass = Vec::with_capacity(logits.len());
    let mut total = 0i64;
    for &l in logits {
        let d = (i64::from(max) - i64::from(l)).saturating_mul(SPAN) / span;
        let m = exp2_neg(d.saturating_mul(23_083) / 1000);
        total += m;
        mass.push(m);
    }
    if total == 0 {
        return mass;
    }
    for m in mass.iter_mut() {
        *m = m.saturating_mul(ONE) / total;
    }
    mass
}

/// The targets' mass over every window, in [`ONE`]ths: the number a flip is chosen by.
fn target_mass(m: &Bits, windows: &[(Vec<u32>, usize)]) -> Option<i64> {
    let mut total = 0i64;
    for (tokens, target) in windows {
        let logits = m.forward(tokens)?;
        let p = softmax(&logits);
        total += *p.get(*target)?;
    }
    Some(total)
}

fn main() {
    let corpus = rutrix::train::scattered();
    let margin = 1;
    let windows = windows(&corpus);
    let mut m = Bits::seeded(7, 256);

    let at = score(&m, &corpus, margin).expect("the corpus runs");
    let mass0 = target_mass(&m, &windows).expect("the corpus runs");
    println!(
        "at the seed      accuracy {}/{}   hinge {}   target mass {}/65536",
        at.hits, at.windows, at.hinge, mass0 / 26
    );

    let marks = [10usize, 25, 50, 64, 100];
    let mut flips = 0usize;
    let mut quiet = 0usize;
    let mut passes = 0u64;
    let started = Instant::now();
    for _ in 0..100usize {
        let base = target_mass(&m, &windows).expect("the corpus runs");
        let mut best = (base, usize::MAX);
        for index in 0..WEIGHTS {
            flip_bit(&mut m, index);
            let after = target_mass(&m, &windows).expect("the corpus runs");
            flip_bit(&mut m, index);
            passes += 2 * windows.len() as u64;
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
        if marks.contains(&flips) || quiet >= 10 {
            let now = score(&m, &corpus, margin).expect("the corpus runs");
            let mass = target_mass(&m, &windows).expect("the corpus runs");
            let mut entropy = 0i64;
            let mut flat = 0usize;
            for (tokens, target) in &windows {
                let logits = m.forward(tokens).expect("the window runs");
                let p = softmax(&logits);
                let mut h = 0i64;
                for &q in &p {
                    if q > 0 {
                        let mut k = 0i64;
                        while k < 24 * 16 && exp2_neg(k) > q {
                            k += 1;
                        }
                        h += q * k / ONE;
                    }
                }
                entropy += h;
                if p.get(*target).copied().unwrap_or(0) <= ONE / 256 {
                    flat += 1;
                }
            }
            println!(
                "flips {flips:3}      accuracy {}/{}   hinge {:4}   target mass {:5}/65536   entropy {:4}/16   flat {flat}/26   quiet {quiet}",
                now.hits, now.windows, now.hinge, mass / 26, entropy / 26,
            );
        }
        if quiet >= 10 {
            println!("stopped: ten flips that no target mass wanted");
            break;
        }
    }
    let elapsed = started.elapsed().as_secs_f64();
    let now = score(&m, &corpus, margin).expect("the corpus runs");
    println!("the run          accuracy {}/26   hinge {}   flips {flips} in {elapsed:.2} s", now.hits, now.hinge);
    println!(
        "                 {passes} window-passes, {:.2} us a window-pass",
        elapsed * 1e6 / passes.max(1) as f64
    );

    // The first window alone, by the same rule: the flip that raises its target's mass most.
    let first = &corpus[0..5];
    let one = rutrix::bits::windows(first);
    let mut small = Bits::seeded(7, 256);
    let mut taken = 0usize;
    while score(&small, first, margin).expect("the window runs").hits == 0 && taken < 200 {
        let base = target_mass(&small, &one).expect("the window runs");
        let mut best = (base, usize::MAX);
        for index in 0..WEIGHTS {
            flip_bit(&mut small, index);
            let after = target_mass(&small, &one).expect("the window runs");
            flip_bit(&mut small, index);
            if after > best.0 {
                best = (after, index);
            }
        }
        if best.1 == usize::MAX || best.0 <= base {
            break;
        }
        flip_bit(&mut small, best.1);
        taken += 1;
    }
    println!(
        "the first window  {taken} flips by the target's mass, satisfied {}",
        score(&small, first, margin).expect("the window runs").hits
    );
}
