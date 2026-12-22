//! `CLIP=<norm>` is a handle that is off, and off has to mean the old path.
//!
//! The model fell over at LR 1e-3 and there was no clipping anywhere in the step: a
//! gradient with a large norm went into Adam whole. The option exists so that a run can
//! be given a ceiling, and it is worth nothing if turning it on is the only way to train:
//! the two properties here are that an unset clip leaves the step exactly as it was, and
//! that a set clip moves the weights by less than it would have without one.

use rutrix::train::lm::Lm;
use rutrix::train::optim::Adam;
use rutrix::train::rng::Rng;

fn model() -> (Lm, Vec<(Vec<f32>, Vec<f32>)>) {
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

#[test]
fn an_unset_clip_is_the_step_that_was_there() {
    let (mut a, mut sa) = model();
    let (mut b, mut sb) = model();
    let x: Vec<u32> = (0..8).map(|i| (i % 8) as u32).collect();
    let y: Vec<u32> = (0..8).map(|i| ((i + 1) % 8) as u32).collect();
    let mut adam_a = Adam::new(0.01);
    let mut adam_b = Adam::new(0.01);

    let plain = a.step(&mut adam_a, &mut sa, &x, &y, 1, 1);
    let (clipped, _) = b.step_clipped(&mut adam_b, &mut sb, &x, &y, 1, 1, None);

    assert_eq!(
        plain, clipped,
        "the step with no clip is the step that was there, and it returned {plain} against {clipped}"
    );
    assert_eq!(snapshot(&a), snapshot(&b), "an unset clip moved the weights differently");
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
    let (_, norm) = b.step_clipped(&mut adam_b, &mut sb, &x, &y, 1, 1, Some(1e-6));

    assert!(norm > 1e-6, "the norm the step reports is the one before clipping, and it read {norm}");
    let unclipped = moved(&before, &a.params());
    let clipped = moved(&before, &b.params());
    assert!(
        clipped < unclipped,
        "a clip of 1e-6 against a norm of {norm} moved the weights {clipped}, not less than {unclipped}"
    );
}
