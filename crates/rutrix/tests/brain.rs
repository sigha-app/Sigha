//! The one property the brain's incremental path has to keep: it computes the same thing as the
//! full path.
//!
//! Subtracting a row and adding another is a different order of the same sums, so the two results
//! differ in the last bits. That difference is float accumulation; a wrong update would be a
//! difference orders of magnitude larger. The test measures which one it is and fails on the
//! second.

use rutrix::train::brain::{state_features, Brain, ACTIONS};

/// The largest absolute difference between the two paths over a trajectory that changes state.
fn disagreement() -> f32 {
    let mut brain = Brain::new(9);
    let losses = [3.597241f64, 3.725234, 3.786445, 3.847890, 3.876931, 3.939293];
    let lrs = [3e-4f64, 3e-4, 1.5e-4, 1.5e-4, 1.5e-4, 1.5e-4];
    let mut prev: Option<Vec<usize>> = None;
    let mut max_diff = 0.0f32;
    for (i, &loss) in losses.iter().enumerate() {
        let slope = if i == 0 { 0.0 } else { loss - losses[i - 1] };
        let st = state_features(loss, slope, 4, i as f64 / 12.0, lrs[i]);
        let (full, _) = brain.full(&st);
        let (inc, _) = match &prev {
            Some(p) => {
                let removed: Vec<usize> = p.iter().copied().filter(|f| !st.contains(f)).collect();
                let added: Vec<usize> = st.iter().copied().filter(|f| !p.contains(f)).collect();
                brain.incremental(&removed, &added)
            }
            None => brain.incremental(&[], &st),
        };
        assert_eq!(full.len(), ACTIONS);
        for (a, b) in full.iter().zip(inc.iter()) {
            let d = (a - b).abs();
            if d > max_diff {
                max_diff = d;
            }
        }
        prev = Some(st);
    }
    max_diff
}

/// The two paths agree to float accumulation, not to "roughly".
#[test]
fn the_incremental_path_computes_what_the_full_path_computes() {
    let d = disagreement();
    println!("incremental against full: max |difference| = {d:.3e}");
    assert!(
        d < 1e-6,
        "the incremental update disagrees with the full one by {d:e}: that is a wrong update, not \
         a different summation order"
    );
}

/// The state has to have five features, and a feature that moves has to move the output.
#[test]
fn a_feature_that_changes_moves_the_output() {
    let brain = Brain::new(9);
    let a = state_features(2.0, 0.0, 4, 0.25, 3e-4);
    let b = state_features(6.0, 0.0, 4, 0.25, 3e-4);
    assert_eq!(a.len(), 5);
    assert_ne!(a, b, "a different loss has to be a different feature set");
    let (oa, _) = brain.full(&a);
    let (ob, _) = brain.full(&b);
    assert_ne!(oa, ob, "two different states cannot have the same output");
}
