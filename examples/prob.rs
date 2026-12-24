//! K as a probability: the softmax is what moves the model, the hinge is what measures it.
//!
//! ```text
//! cargo run --release --features bits --example prob
//! ```
//!
//! The logits are read as a distribution - softmax over the 256 addresses, in sixteenths of a
//! bit of exponent and 2^16 of mass - and a flip is taken for the change it makes in the
//! cross-entropy of the target, which is the first-order form of that distribution:
//!
//! ```text
//! d(-log p_t) = sum_r (p_r - [r = t]) d(logit_r)
//! ```
//!
//! The hinge is not the reason for anything here; it is printed beside the accuracy because it
//! is the number the earlier runs were read on. The entropy is printed for the same reason: a
//! distribution that has gone flat has no signal in it.

use std::time::Instant;

use rutrix::bits::{Bits, WEIGHTS, flip_bit, score, windows};

/// The mass one is carried at.
const ONE: i64 = 1 << 16;

/// `2^(-k/16)`, in [`ONE`]ths, for the fraction of the exponent.
const FRACTION: [i64; 16] = [
    65536, 61148, 57069, 53256, 49699, 46379, 43279, 40391, 37697, 35182, 32835, 30642, 28595,
    26685, 24903, 23242,
];

/// `2^(-y/16)` in [`ONE`]ths, and zero past where the mass has run out.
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

/// The softmax in [`ONE`]ths: `e^(l - max)`, normalised.
/// The normalized logits span this many units, whatever their own span is: the distribution is
/// scale free, and the same shape comes out of a window whose logits span 42 and one whose
/// logits span 4,000.
const SPAN: i64 = 4;

/// The softmax of a window's logits brought to [`SPAN`] by the window's own span.
fn softmax_at(logits: &[i32], span: i64) -> Vec<i64> {
    let span = span.max(1);
    let max = logits.iter().copied().max().unwrap_or(0);
    let mut mass = Vec::with_capacity(logits.len());
    let mut total = 0i64;
    for &l in logits {
        let d = (i64::from(max) - i64::from(l)).saturating_mul(SPAN) / span;
        let y = d.saturating_mul(23_083) / 1000;
        let m = exp2_neg(y);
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

fn main() {
    let corpus = rutrix::train::scattered();
    let margin = 1;
    let windows = windows(&corpus);
    let mut m = Bits::seeded(7, 256);

    let at = score(&m, &corpus, margin).expect("the corpus runs");
    println!("at the seed      accuracy {}/{}   hinge {}", at.hits, at.windows, at.hinge);

    {
        let logits = m.forward(&windows[0].0).expect("the window runs");
        let hi = logits.iter().copied().max().unwrap_or(0);
        let lo = logits.iter().copied().min().unwrap_or(0);
        println!("the spread       {} logits across the first window, normalized to {SPAN}", hi - lo);
    }

    let mut flips = 0usize;
    let mut quiet = 0usize;
    let mut passes = 0u64;
    let started = Instant::now();
    for step in 1..=100usize {
        let base: Vec<Vec<i32>> =
            windows.iter().map(|(tokens, _)| m.forward(tokens).expect("the window runs")).collect();
        let spans: Vec<i64> = base
            .iter()
            .map(|l| {
                let hi = l.iter().copied().max().unwrap_or(0);
                let lo = l.iter().copied().min().unwrap_or(0);
                i64::from(hi - lo).max(1)
            })
            .collect();
        let mass: Vec<Vec<i64>> = base.iter().zip(&spans).map(|(l, s)| softmax_at(l, *s)).collect();

        let mut best = (i64::MAX, usize::MAX);
        for index in 0..WEIGHTS {
            flip_bit(&mut m, index);
            let mut change = 0i64;
            for (w, (tokens, target)) in windows.iter().enumerate() {
                let after = m.forward(tokens).expect("the window runs");
                let before = &base[w];
                let p = &mass[w];
                let span = spans[w];
                for r in 0..after.len() {
                    let raw = i64::from(after[r]) - i64::from(before[r]);
                    if raw == 0 {
                        continue;
                    }
                    let d = raw.saturating_mul(SPAN) / span;
                    let g = if r == *target { p[r] - ONE } else { p[r] };
                    change += g.saturating_mul(d);
                }
            }
            flip_bit(&mut m, index);
            passes += windows.len() as u64;
            if change < best.0 {
                best = (change, index);
            }
        }
        if best.0 < 0 {
            flip_bit(&mut m, best.1);
            flips += 1;
            quiet = 0;
        } else {
            quiet += 1;
        }
        if step % 10 == 0 || quiet >= 10 {
            let now = score(&m, &corpus, margin).expect("the corpus runs");
            let mut entropy = 0i64;
            let mut target_mass = 0i64;
            let mut flat = 0usize;
            for (tokens, target) in &windows {
                let logits = m.forward(tokens).expect("the window runs");
                let span = {
                    let hi = logits.iter().copied().max().unwrap_or(0);
                    let lo = logits.iter().copied().min().unwrap_or(0);
                    i64::from(hi - lo).max(1)
                };
                let p = softmax_at(&logits, span);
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
                let t = p.get(*target).copied().unwrap_or(0);
                target_mass += t;
                if t <= ONE / 256 {
                    flat += 1;
                }
            }
            println!(
                "step {step:3}      accuracy {}/{}   hinge {:4}   flips {flips}   entropy {:4}/16   target mass {:5}/65536   flat {flat}/26   quiet {quiet}",
                now.hits, now.windows, now.hinge, entropy / 26, target_mass / 26,
            );
        }
        if quiet >= 10 {
            println!("stopped: ten steps with no flip the distribution likes");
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
}
