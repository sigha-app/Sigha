//! The policy property that does not need a run: the state turns into five token ids
//! deterministically, and the action is the largest of the seven logits on the same head.
//!
//! `examples/policy.rs` drives twelve decisions over a real checkpoint and a real corpus; that is
//! a measurement and it takes minutes. This is the part that can be checked in milliseconds, and
//! it is the part a change to the engine would break.

use rutrix::train::lm::Lm;
use rutrix::train::policy::{choose, guard, state_tokens, ACTION_IDS, STATE_BASE, STATE_TOKENS};
use rutrix::train::rng::Rng;

fn seeded() -> Lm {
    let mut rng = Rng::new(7);
    // The vocabulary has to reach past the last state band: the state ids end at 7 + 128.
    Lm::new(&mut rng, 256, 32, 4, 16, 1)
}

/// The same five numbers are the same five ids, and a different number is a different id.
#[test]
fn the_state_is_five_ids_and_the_same_state_is_the_same_five_ids() {
    let a = state_tokens(3.5, -0.05, 4, 0.25, 3e-4);
    let b = state_tokens(3.5, -0.05, 4, 0.25, 3e-4);
    assert_eq!(a.len(), STATE_TOKENS);
    assert_eq!(a, b, "one state has one spelling");
    for id in a {
        assert!(id >= STATE_BASE, "a state id {id} is inside the action range");
    }
    let moved = state_tokens(4.5, -0.05, 4, 0.25, 3e-4);
    assert_ne!(a, moved, "a different loss is a different state");
}

/// The action is the argmax over the seven action logits, and nothing else.
#[test]
fn the_action_is_the_largest_of_the_seven() {
    let mut logits = vec![0.0f32; 64];
    for (i, v) in logits.iter_mut().take(ACTION_IDS).enumerate() {
        *v = i as f32;
    }
    logits[3] = 9.0;
    assert_eq!(choose(&logits), 3, "the largest action logit is the action");
    logits[3] = -9.0;
    assert_eq!(choose(&logits), 6, "and it is read from the seven, not from the whole vocab");
}

/// The guard refuses growth past two blocks and falls back to `continue`.
#[test]
fn growth_is_refused_past_two_blocks() {
    assert_eq!(guard(0, 0), 0);
    assert_eq!(guard(0, 1), 0);
    assert_eq!(guard(0, 2), 2, "a third growth is refused");
    assert_eq!(guard(3, 2), 3, "and nothing else is touched");
}

/// End to end on a seeded model: the same state picks the same action, byte for byte.
#[test]
fn the_same_state_picks_the_same_action() {
    let mut a = seeded();
    let mut b = seeded();
    let state = state_tokens(2.0, -0.01, 4, 0.5, 3e-4);
    let first = choose(&a.logits_at(&state, state.len() - 1));
    let second = choose(&b.logits_at(&state, state.len() - 1));
    assert_eq!(first, second, "one state has one action on the same weights");
    println!("seeded action: {first}");
}
