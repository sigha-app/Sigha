//! Carrying a window's state into the next one, and carrying a folded copy of it instead.
//!
//! The state is what makes the second window different from the first; these tests fix that a
//! zero carry is the same run as no carry, that a carry reaches the window, and that the folded
//! copy is smaller and deterministic.

use rutrix::model::{summarize, Model, Shape, D};

fn shape() -> Shape {
    Shape { lookup: true, pair: true, shift: true, state: true }
}

#[test]
fn a_zero_carry_is_the_plain_run() {
    let model = Model::new(7, shape());
    let tokens: Vec<u8> = (0..40u32).map(|at| (at * 7 % 251) as u8).collect();
    let plain = model.state_run(&tokens);
    let carried = model.state_run_carry(&tokens, &vec![0f32; D]);
    assert_eq!(plain, carried);
}

#[test]
fn a_carry_reaches_the_first_position_of_the_window() {
    let model = Model::new(7, shape());
    let tokens: Vec<u8> = (0..40u32).map(|at| (at * 3 % 251) as u8).collect();
    let mut carry = vec![0f32; D];
    carry[3] = 2.5;
    let plain = model.state_run(&tokens);
    let carried = model.state_run_carry(&tokens, &carry);
    assert!(carried[3] > plain[3]);
    // and it is gone by the end of a window long enough to forget it
    let tail = (tokens.len() - 1) * D + 3;
    assert!((carried[tail] - plain[tail]).abs() < 1e-6);
}

#[test]
fn the_summary_is_smaller_and_keeps_the_block_means() {
    let state: Vec<f32> = (0..D).map(|at| at as f32).collect();
    let small = summarize(&state, 32);
    assert_eq!(small.len(), 32);
    assert!(small.len() < state.len());
    // the first block of eight columns, averaged
    let want: f32 = (0..8).map(|at| at as f32).sum::<f32>() / 8.0;
    assert!((small[0] - want).abs() < 1e-6);
    // the same input gives the same summary, and the width is honoured at the edges
    assert_eq!(summarize(&state, 32), small);
    assert_eq!(summarize(&state, 0).len(), 0);
    assert_eq!(summarize(&state, D * 2).len(), D);
}

#[test]
fn a_folded_carry_moves_the_window_and_stays_reproducible() {
    let model = Model::new(7, shape());
    let tokens: Vec<u8> = (0..40u32).map(|at| (at * 11 % 251) as u8).collect();
    let last = model.state_run(&tokens);
    let tail = &last[(tokens.len() - 1) * D..];
    let summary = summarize(tail, 64);
    assert_eq!(summary.len(), 64);
    let a = model.state_run_carry(&tokens, &summary);
    let b = model.state_run_carry(&tokens, &summary);
    assert_eq!(a, b);
    let plain = model.state_run(&tokens);
    assert_ne!(a[0], plain[0]);
}
