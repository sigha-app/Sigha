//! Carrying a window's state into the next one, and carrying a folded copy of it instead.
//!
//! The state is what makes the second window different from the first. What is left here is the
//! folded copy: it is smaller than the state it replaces and keeps the block means. The other two
//! tests this file carried - a zero carry is the same run as no carry, and a carry reaches the
//! window - went with the test cut.

use rutrix::model::{summarize, D};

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
