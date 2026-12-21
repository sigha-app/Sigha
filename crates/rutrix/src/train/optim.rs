//! Adam.

pub struct Adam {
    pub lr: f32,
    pub b1: f32,
    pub b2: f32,
    pub eps: f32,
    /// Update count. u64, and the bias correction is computed in f64: as u32 cast
    /// to i32 it went negative after 2^31 steps (flipping the correction) and
    /// wrapped to 0 at u32::MAX (dividing by zero).
    t: u64,
}

impl Adam {
    pub fn new(lr: f32) -> Self {
        Adam { lr, b1: 0.9, b2: 0.999, eps: 1e-8, t: 0 }
    }

    /// The update count, and a way to put it back: a run resumed from a checkpoint
    /// must continue the same bias correction it stopped on, or the first updates
    /// after the resume are corrected for a schedule that did not happen.
    pub fn t(&self) -> u64 {
        self.t
    }

    /// The learning rate this step uses. Constant unless a schedule was asked for, and
    /// the schedule is the caller's: Adam owns the moments, not the plan.
    pub fn lr(&self) -> f32 {
        self.lr
    }

    pub fn set_lr(&mut self, lr: f32) {
        self.lr = lr;
    }

    pub fn set_t(&mut self, t: u64) {
        self.t = t;
    }

    /// Advance the time step (call once per parameter update round).
    pub fn step(&mut self) {
        self.t = self.t.saturating_add(1);
    }

    /// `(1 - b1^t, 1 - b2^t)`, the bias-correction denominators.
    ///
    /// f32 `powi` for every t an i32 can hold, so existing runs keep their exact
    /// numbers; f64 `powf` past that, where the old `t as i32` went negative.
    pub fn bias_correction(&self) -> (f32, f32) {
        if self.t <= i32::MAX as u64 {
            let t = self.t as i32;
            (1.0 - self.b1.powi(t), 1.0 - self.b2.powi(t))
        } else {
            let t = self.t as f64;
            (
                (1.0 - (self.b1 as f64).powf(t)) as f32,
                (1.0 - (self.b2 as f64).powf(t)) as f32,
            )
        }
    }

    pub fn update(&self, p: &mut [f32], g: &[f32], m: &mut [f32], v: &mut [f32]) {
        assert!(self.t >= 1, "call step() before update()");
        assert_eq!(p.len(), g.len(), "update: p and g lengths differ");
        assert_eq!(p.len(), m.len(), "update: p and m lengths differ");
        assert_eq!(p.len(), v.len(), "update: p and v lengths differ");
        let (bc1, bc2) = self.bias_correction();
        // bc1/bc2 are 0 only for a b of exactly 1.0; keep the update finite then.
        let (bc1, bc2) = (bc1.max(f32::MIN_POSITIVE), bc2.max(f32::MIN_POSITIVE));
        for i in 0..p.len() {
            m[i] = self.b1 * m[i] + (1.0 - self.b1) * g[i];
            v[i] = self.b2 * v[i] + (1.0 - self.b2) * g[i] * g[i];
            let mh = m[i] / bc1;
            let vh = v[i] / bc2;
            p[i] -= self.lr * mh / (vh.sqrt() + self.eps);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bias_correction_stays_sane_past_the_u32_horizon() {
        let mut a = Adam::new(1e-3);
        for _ in 0..5 {
            a.step();
        }
        let (c1, c2) = a.bias_correction();
        assert!((c1 - (1.0 - 0.9f32.powi(5))).abs() < 1e-6);
        assert!((c2 - (1.0 - 0.999f32.powi(5))).abs() < 1e-6);
        // 2^31 + 7 steps: `t as i32` used to go negative here.
        a.t = (1u64 << 31) + 7;
        let (c1, c2) = a.bias_correction();
        assert!(c1 > 0.99 && c1 <= 1.0, "bc1 = {c1}");
        assert!(c2 > 0.99 && c2 <= 1.0, "bc2 = {c2}");
        // and the update itself stays a normal Adam step, not a division by ~0.
        let mut p = [1.0f32];
        let mut m = [0.0f32];
        let mut v = [0.0f32];
        a.update(&mut p, &[0.5], &mut m, &mut v);
        assert!(p[0].is_finite() && (p[0] - 1.0).abs() < 1e-2, "p = {}", p[0]);
    }

    #[test]
    fn step_counter_does_not_wrap() {
        let mut a = Adam::new(1e-3);
        a.t = u64::MAX - 1;
        a.step();
        a.step();
        assert_eq!(a.t, u64::MAX);
        let (c1, _) = a.bias_correction();
        assert_eq!(c1, 1.0);
    }
}
