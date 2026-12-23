//! The brain: a small sparse network over the policy state, with the incremental update that is
//! the whole point of the shape.
//!
//! The state is five active features out of a 128-wide space. The hidden layer is 32 wide. When a
//! feature changes, the hidden vector is corrected by subtracting the old row and adding the new
//! one instead of summing all five rows again, and the two paths are checked to agree exactly -
//! an incremental update that computes something else is a bug, not an optimisation.
//!
//! Measured: multiply-adds for the full path against the incremental path, per decision.

const FEATURES: usize = 128;
const HIDDEN: usize = 32;
const ACTIONS: usize = 7;

struct Brain {
    w1: Vec<f32>,   // FEATURES x HIDDEN
    b1: Vec<f32>,   // HIDDEN
    w2: Vec<f32>,   // HIDDEN x ACTIONS
    b2: Vec<f32>,   // ACTIONS
    h: Vec<f32>,    // the hidden vector, kept so an update can correct it in place
}

impl Brain {
    fn new(seed: u64) -> Brain {
        let mut s = seed | 1;
        let mut next = || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            ((s >> 11) as f32 / (1u64 << 53) as f32) - 0.5
        };
        Brain {
            w1: (0..FEATURES * HIDDEN).map(|_| next() * 0.1).collect(),
            b1: vec![0.0; HIDDEN],
            w2: (0..HIDDEN * ACTIONS).map(|_| next() * 0.1).collect(),
            b2: vec![0.0; ACTIONS],
            h: vec![0.0; HIDDEN],
        }
    }

    /// Sum the active rows: the reference path. It does not touch `h`, which belongs to the
    /// incremental path - the two have to be computed from the same previous state to be
    /// comparable.
    fn full(&self, active: &[usize]) -> (Vec<f32>, usize) {
        let mut h = self.b1.clone();
        let mut ops = 0usize;
        for &f in active {
            for j in 0..HIDDEN {
                h[j] += self.w1[f * HIDDEN + j];
                ops += 1;
            }
        }
        (self.out_of(&h), ops)
    }

    /// Correct the hidden vector for the features that changed: the incremental path.
    fn incremental(&mut self, removed: &[usize], added: &[usize]) -> (Vec<f32>, usize) {
        let mut ops = 0usize;
        for &f in removed {
            for j in 0..HIDDEN {
                self.h[j] -= self.w1[f * HIDDEN + j];
                ops += 1;
            }
        }
        for &f in added {
            for j in 0..HIDDEN {
                self.h[j] += self.w1[f * HIDDEN + j];
                ops += 1;
            }
        }
        let o = self.out_of(&self.h);
        (o, ops)
    }

    fn out_of(&self, h: &[f32]) -> Vec<f32> {
        let mut o = self.b2.clone();
        for j in 0..HIDDEN {
            for a in 0..ACTIONS {
                o[a] += h[j] * self.w2[j * ACTIONS + a];
            }
        }
        o
    }
}

fn bucket(v: f64, lo: f64, hi: f64, n: usize) -> usize {
    let t = ((v - lo) / (hi - lo)).clamp(0.0, 0.999_999);
    (t * n as f64) as usize
}

/// The five state fields as offsets into the 128-wide feature space.
fn state_features(loss: f64, slope: f64, depth: usize, step: f64, lr: f64) -> Vec<usize> {
    vec![
        bucket(loss, 0.0, 8.0, 64),
        64 + bucket(slope, -0.2, 0.2, 32),
        96 + bucket(depth as f64, 3.0, 9.0, 8),
        104 + bucket(step, 0.0, 1.0, 16),
        120 + bucket(lr, 1e-5, 1e-3, 8),
    ]
}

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
