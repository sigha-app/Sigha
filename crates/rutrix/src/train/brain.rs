//! The brain: a small sparse network over the policy state, with the incremental update the
//! shape exists for.
//!
//! The state is five active features out of a 128-wide space. The hidden layer is 32 wide. When a
//! feature changes, the hidden vector is corrected by subtracting the old row and adding the new
//! one instead of summing all five rows again. The two paths have to agree: an incremental update
//! that computes something else is a bug, not an optimisation.
//!
//! Measured on the policy run this was written against: the incremental path costs MORE than the
//! full one (1,952 against 1,920 multiply-adds over twelve decisions), because five features of a
//! 128-wide space change almost every step. The shape is kept as a measurement, not as a speed-up.

pub const FEATURES: usize = 128;
pub const HIDDEN: usize = 32;
pub const ACTIONS: usize = 7;

pub struct Brain {
    w1: Vec<f32>,   // FEATURES x HIDDEN
    b1: Vec<f32>,   // HIDDEN
    w2: Vec<f32>,   // HIDDEN x ACTIONS
    b2: Vec<f32>,   // ACTIONS
    h: Vec<f32>,    // the hidden vector, kept so an update can correct it in place
}

impl Brain {
    pub fn new(seed: u64) -> Brain {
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
    pub fn full(&self, active: &[usize]) -> (Vec<f32>, usize) {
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
    pub fn incremental(&mut self, removed: &[usize], added: &[usize]) -> (Vec<f32>, usize) {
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

    pub fn out_of(&self, h: &[f32]) -> Vec<f32> {
        let mut o = self.b2.clone();
        for j in 0..HIDDEN {
            for a in 0..ACTIONS {
                o[a] += h[j] * self.w2[j * ACTIONS + a];
            }
        }
        o
    }
}

pub fn bucket(v: f64, lo: f64, hi: f64, n: usize) -> usize {
    let t = ((v - lo) / (hi - lo)).clamp(0.0, 0.999_999);
    (t * n as f64) as usize
}

/// The five state fields as offsets into the 128-wide feature space.
pub fn state_features(loss: f64, slope: f64, depth: usize, step: f64, lr: f64) -> Vec<usize> {
    vec![
        bucket(loss, 0.0, 8.0, 64),
        64 + bucket(slope, -0.2, 0.2, 32),
        96 + bucket(depth as f64, 3.0, 9.0, 8),
        104 + bucket(step, 0.0, 1.0, 16),
        120 + bucket(lr, 1e-5, 1e-3, 8),
    ]
}

