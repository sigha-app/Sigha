//! `CLIP=<norm>` is a handle that is off, and off has to mean the old path.
//!
//! The model fell over at LR 1e-3 and there was no clipping anywhere in the step: a
//! gradient with a large norm went into Adam whole. The option exists so that a run can
//! be given a ceiling, and it is worth nothing if turning it on is the only way to train:
//! the two properties here are that an unset clip leaves the step exactly as it was, and
//! that a set clip moves the weights by less than it would have without one.

use rutrix::train::lm::{Lm, Step};
use rutrix::train::optim::Adam;
use rutrix::train::rng::Rng;

/// Adam's `(m, v)` per parameter: the state `model` hands back beside the model.
type State = Vec<(Vec<f32>, Vec<f32>)>;

fn model() -> (Lm, State) {
    let mut rng = Rng::new(7);
    let m = Lm::with_position(&mut rng, 8, 4, 2, 8, 1, false);
    let state = m
        .params()
        .iter()
        .map(|p| (vec![0.0f32; p.len()], vec![0.0f32; p.len()]))
        .collect();
    (m, state)
}

/// How far the weights moved: the L2 of the difference from where they started.
fn moved(before: &[f32], after: &[&Vec<f32>]) -> f64 {
    let flat: Vec<f32> = after.iter().flat_map(|p| p.iter().copied()).collect();
    before
        .iter()
        .zip(&flat)
        .map(|(b, a)| ((a - b) as f64) * ((a - b) as f64))
        .sum::<f64>()
        .sqrt()
}

fn snapshot(m: &Lm) -> Vec<f32> {
    m.params().iter().flat_map(|p| p.iter().copied()).collect()
}

/// A digest of the weights: FNV-1a over the bits of every parameter, in order.
///
/// A digest and not a comparison against a second call: `step` delegates to
/// `step_clipped(..., None)`, so two calls of the same code agree however wrong the code
/// is. The reference has to be frozen - a number written down when the step was measured -
/// or the test moves with the branch it is meant to be holding still.
fn digest(m: &Lm) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for value in snapshot(m) {
        for byte in value.to_bits().to_le_bytes() {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    hash
}

/// The weights after one step of the model `model()` builds, on the batch below, at
/// LR 0.01, with no clip. Measured on `77bb9ad`'s `train/lm.rs` and frozen here: a change
/// to the unset path has to change this number and say so.
const ONE_STEP: u64 = 0x9f34_d1c5_0411_f94d;

#[test]
fn an_unset_clip_is_the_step_that_was_there() {
    let batch = || {
        let x: Vec<u32> = (0..8).map(|i| (i % 8) as u32).collect();
        let y: Vec<u32> = (0..8).map(|i| ((i + 1) % 8) as u32).collect();
        (x, y)
    };

    let (mut plain, mut plain_state) = model();
    let (x, y) = batch();
    let mut adam = Adam::new(0.01);
    plain.step(&mut adam, &mut plain_state, &x, &y, 1, 1);

    let (mut unset, mut unset_state) = model();
    let mut adam = Adam::new(0.01);
    unset.step_clipped(
        &mut adam,
        &mut unset_state,
        Step { x: &x, y: &y, batch: 1, threads: 1, clip: None },
    );

    let (measured, measured_unset) = (digest(&plain), digest(&unset));
    // Two ways this fails, and the message says both: the clip path changed the step it was
    // supposed to leave alone, or the model's initialisation moved under the frozen number.
    assert_eq!(
        measured, ONE_STEP,
        "one step with no clip hashed to {measured:#018x} and the frozen reference is {ONE_STEP:#018x}. \
         Either the unset path is no longer the step it was, or the initialisation `model()` builds \
         changed - the digest covers the weights after the step, so it cannot tell those two apart \
         and the number above is what a re-measurement has to explain"
    );
    assert_eq!(
        measured_unset, ONE_STEP,
        "one step with an unset clip hashed to {measured_unset:#018x} and the frozen reference is {ONE_STEP:#018x}"
    );
}

#[test]
fn a_clip_smaller_than_the_norm_moves_the_weights_less() {
    let (mut a, mut sa) = model();
    let (mut b, mut sb) = model();
    let x: Vec<u32> = (0..8).map(|i| (i % 8) as u32).collect();
    let y: Vec<u32> = (0..8).map(|i| ((i + 1) % 8) as u32).collect();
    let mut adam_a = Adam::new(0.01);
    let mut adam_b = Adam::new(0.01);
    let before = snapshot(&a);

    a.step(&mut adam_a, &mut sa, &x, &y, 1, 1);
    // A ceiling far below the norm of a fresh model's gradients: the update has to shrink.
    let (_, norm) = b.step_clipped(
        &mut adam_b,
        &mut sb,
        Step { x: &x, y: &y, batch: 1, threads: 1, clip: Some(1e-6) },
    );

    assert!(norm > 1e-6, "the norm the step reports is the one before clipping, and it read {norm}");
    let unclipped = moved(&before, &a.params());
    let clipped = moved(&before, &b.params());
    assert!(
        clipped < unclipped,
        "a clip of 1e-6 against a norm of {norm} moved the weights {clipped}, not less than {unclipped}"
    );
}
