//! The model as the policy: a bucketed state in, one of seven actions out.
//!
//! No new head and no new network. The five state numbers become five token ids, the seven
//! actions are seven token ids at the bottom of the vocabulary, and the choice is the argmax
//! over those seven logits at the last position of the state prompt. The mapping from a state to
//! its tokens and from logits to an action is pure and deterministic, which is why it lives here
//! and not inside the example that drives a run: a property nobody can call is a property nobody
//! can check.

/// The seven verbs, in the order their ids are laid out.
pub const ACTIONS: [&str; 7] = ["grow", "stop", "continue", "lr*2", "lr/2", "revert", "slice"];

/// The state prompt is five tokens; the action ids are the first seven of the vocabulary and the
/// state ids start at seven, so the two ranges never collide.
pub const STATE_TOKENS: usize = 5;
pub const ACTION_IDS: usize = ACTIONS.len();
pub const STATE_BASE: u32 = 7;

/// Which bucket `v` falls in, out of `n`, clamped to the ends.
pub fn bucket(v: f64, lo: f64, hi: f64, n: usize) -> u32 {
    let t = ((v - lo) / (hi - lo)).clamp(0.0, 0.999_999);
    (t * n as f64) as u32
}

/// The five token ids that spell one state: loss, slope, blocks, progress and learning rate.
///
/// Each number gets its own band of ids, so two states differ exactly where their numbers do and
/// the same state is the same five ids every time.
pub fn state_tokens(loss: f64, slope: f64, blocks: usize, progress: f64, lr: f64) -> [u32; STATE_TOKENS] {
    [
        STATE_BASE + bucket(loss, 0.0, 8.0, 64),
        STATE_BASE + 64 + bucket(slope, -0.2, 0.2, 32),
        STATE_BASE + 96 + bucket(blocks as f64, 3.0, 9.0, 8),
        STATE_BASE + 104 + bucket(progress, 0.0, 1.0, 16),
        STATE_BASE + 120 + bucket(lr, 1e-5, 1e-3, 8),
    ]
}

/// The action with the highest logit among the seven action ids.
pub fn choose(logits: &[f32]) -> usize {
    let mut best = 0usize;
    for i in 1..ACTION_IDS {
        if logits[i] > logits[best] {
            best = i;
        }
    }
    best
}

/// The guard: growth is refused past two blocks, and the verb it falls back to is `continue`.
pub fn guard(action: usize, grown: usize) -> usize {
    if action == 0 && grown >= 2 { 2 } else { action }
}
