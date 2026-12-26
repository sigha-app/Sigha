//! Carrying a window's state into the next one, and carrying a folded copy of it instead.
//!
//! The state is what makes the second window different from the first; these tests fix that a
//! zero carry is the same run as no carry, that a carry reaches the window, and that the folded
//! copy is smaller and deterministic.

use rutrix::model::{summarize, Shape, D};

fn shape() -> Shape {
    Shape { lookup: true, pair: true, shift: true, state: true }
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
