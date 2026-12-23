//! The brain measured on a real trajectory: multiply-adds for the full path against the
//! incremental path, and how far apart their outputs land.
//!
//! This is an example and not a feature: the incremental path costs MORE than the full one on
//! this state (five of 128 features change almost every decision), so the shape is recorded as a
//! measurement and not offered as a speed-up. The property worth protecting - the two paths
//! compute the same thing - is `crates/rutrix/tests/brain.rs`, which runs under `cargo test`.

use rutrix::train::brain::{state_features, Brain, FEATURES, HIDDEN};

fn main() {
    let mut brain = Brain::new(9);
    // A real trajectory: the twelve losses and learning rates from the policy run.
    let losses = [3.597241, 3.725234, 3.786445, 3.847890, 3.876931, 3.939293, 4.003483, 4.115826, 4.206115, 4.189696, 4.201502, 4.174481];
    let lrs = [3e-4, 3e-4, 1.5e-4, 1.5e-4, 1.5e-4, 1.5e-4, 1.5e-4, 1.5e-4, 1.5e-4, 7.5e-5, 3.8e-5, 3.8e-5];

    let mut prev_state: Option<Vec<usize>> = None;
    let (mut full_ops, mut inc_ops) = (0usize, 0usize);
    let (mut changed, mut total) = (0usize, 0usize);
    let mut max_diff = 0.0f32;
    for i in 0..losses.len() {
        let slope = if i == 0 { 0.0 } else { losses[i] - losses[i - 1] };
        let st = state_features(losses[i], slope, 4, i as f64 / 12.0, lrs[i]);
        let (o_full, ops_full) = brain.full(&st);
        full_ops += ops_full;
        let (o_inc, ops_inc) = match &prev_state {
            Some(prev) => {
                let removed: Vec<usize> = prev.iter().copied().filter(|f| !st.contains(f)).collect();
                let added: Vec<usize> = st.iter().copied().filter(|f| !prev.contains(f)).collect();
                changed += removed.len() + added.len();
                total += st.len();
                brain.incremental(&removed, &added)
            }
            None => brain.incremental(&[], &st),
        };
        inc_ops += ops_inc;
        for (a, b) in o_full.iter().zip(o_inc.iter()) {
            let d = (a - b).abs();
            if d > max_diff {
                max_diff = d;
            }
        }
        prev_state = Some(st);
    }
    println!(
        "features: {} active of {}, hidden {}",
        prev_state.as_ref().map(|s| s.len()).unwrap_or(0),
        FEATURES,
        HIDDEN
    );
    println!(
        "multiply-adds: full path {}, incremental path {} => {:.0}% saved",
        full_ops,
        inc_ops,
        100.0 * (full_ops - inc_ops) as f64 / full_ops as f64
    );
    println!(
        "features changed {} of {} active over the trajectory ({:.1}%)",
        changed,
        total,
        100.0 * changed as f64 / total.max(1) as f64
    );
    // Not bit for bit: subtracting a row and adding another is a different order of the same
    // sums, so the result differs in the last bits. The question is whether the difference is
    // float accumulation or a wrong update, and 1e-6 sorts them.
    println!(
        "the two paths agree to {:.3e} ({})",
        max_diff,
        if max_diff < 1e-6 { "float accumulation, not a logic error" } else { "they differ: the update is wrong" }
    );
    println!(
        "incremental against full: {} vs {} multiply-adds => {:.1}% {}",
        inc_ops,
        full_ops,
        100.0 * (inc_ops as f64 - full_ops as f64) / full_ops as f64,
        if inc_ops >= full_ops { "more work, not less" } else { "saved" }
    );
}
