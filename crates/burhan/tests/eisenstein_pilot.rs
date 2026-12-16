//! The Eisenstein module's smallest theorems, written in the surface language.
//!
//! The module's list, smallest first, starts `merge` and `rewrite_in` at one
//! record each, then `sharp_bound_attained` and `succ_le_of_le` at seven. This
//! file states the four in `proofs/eisenstein_pilot.burhan` and records what the
//! surface can and cannot do with them.
//!
//! Two prove and cost more than the hand-built routes, because a script has to
//! say `intros` before the goal is the equation: 3 records against 1.
//!
//! One used to be refused, and it was the interesting one: `sharp_bound_attained`
//! is `3 * ((1*1) + (2*1)) = 3 * 3`, and the hand-built proof is `eval_lit` - it
//! computes the numerals, which no tactic could do. `eval` is that step now: the
//! theorem proves, at 12 records against the hand-built 7. The gap is the shape
//! of the step and not a defect: `eval` computes both sides all the way to their
//! value, and the hand-built proof stops as soon as the two sides meet at
//! `3 * 3`, never computing the outer product.
//!
//! `succ_le_of_le` proves but at 87 records against the hand-built 7, so the
//! search is far from the hand-built route on the `<=` layer too.

use burhan::prove::scripted;

fn run(name: &str) -> Result<(usize, usize), String> {
    let text = std::fs::read_to_string("proofs/eisenstein_pilot.burhan").expect("the pilot file");
    scripted(&text, name)
        .map(|t| (t.steps(), t.occurrences()))
        .map_err(|d| d.message)
}

#[test]
fn the_one_record_theorems_prove_by_script() {
    for name in ["merge_script", "rewrite_in_script"] {
        let (steps, occurrences) = run(name).expect("the one-record theorem proves");
        println!("{name}: {steps} records / {occurrences} occurrences");
        assert_eq!(steps, 3, "{name}: the hand-built proof is 1 record, the script says intros first");
    }
}

/// The one that was refused before `eval` existed. Its hand-built proof is seven
/// records of numeral computation; the step computes the same numerals, so the
/// script is at or near seven and not refused.
#[test]
fn the_norm_bound_proves_by_eval() {
    let (steps, occurrences) = run("sharp_bound_attained_script").expect("`eval` proves it");
    println!("sharp_bound_attained: {steps} records / {occurrences} occurrences (hand-built: 7 / 7)");
    assert_eq!(
        steps, 12,
        "`eval` computes both sides to their value, which is 12 records here; the hand-built 7 \
         stops as soon as the two sides meet at `3 * 3` instead of computing the outer product"
    );
}

#[test]
fn the_le_layer_proves_but_far_from_the_hand_built_route() {
    let (steps, occurrences) = run("succ_le_of_le_script").expect("the le theorem proves");
    println!("succ_le_of_le: {steps} records / {occurrences} occurrences (hand-built: 7 / 7)");
    assert!(steps > 7, "the script is not the hand-built route: {steps}");
}
