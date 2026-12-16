//! The Eisenstein module's smallest theorems, written in the surface language.
//!
//! The module's list, smallest first, starts `merge` and `rewrite_in` at one
//! record each, then `sharp_bound_attained` and `succ_le_of_le` at seven. This
//! file states the four in `proofs/eisenstein_pilot.burhan` and records what the
//! surface can and cannot do with them.
//!
//! Two prove at 3 records against the hand-built 1, and the difference is the
//! object and not the step: `eisenstein::merge` and `eisenstein::rewrite_in` are
//! open proofs over free variables, one record each, while a theorem in the
//! surface closes its binders and every binder closed is an `all_intro` record.
//! Two binders plus the one-record body is the floor, so 3 is the cheapest a
//! script can be here.
//!
//! One used to be refused, and it was the interesting one: `sharp_bound_attained`
//! is `3 * ((1*1) + (2*1)) = 3 * 3`, and the hand-built proof is `eval_lit` - it
//! computes the numerals, which no tactic could do. `eval` is that step now, and
//! it proves the theorem at exactly the hand-built 7: it stops at the first node
//! where the two sides already agree and computes only the halves that differ.
//!
//! `succ_le_of_le` proves but at 87 records against the hand-built 7, so the
//! search is far from the hand-built route on the `<=` layer too.

use burhan::prove::scripted;

/// The theorem `name` in the pilot file, proved by script.
///
/// Each test prints `t.measure_line()` before anything else: `test-measurements`
/// reads a measurement off the line the cargo harness opens (`test <name> ... `,
/// no newline), so the first `println!` in a test is what completes it. A test
/// that says something else first reads as a target that printed no measurement
/// at all, which is what this file did until the gate named it.
fn run(name: &str) -> Result<burhan::kernel::Thm, String> {
    let text = std::fs::read_to_string("proofs/eisenstein_pilot.burhan").expect("the pilot file");
    scripted(&text, name).map_err(|d| d.message)
}

#[test]
fn the_one_record_theorems_prove_by_script() {
    for name in ["merge_script", "rewrite_in_script"] {
        let t = run(name).expect("the one-record theorem proves");
        println!("{}", t.measure_line());
        let (steps, occurrences) = (t.steps(), t.occurrences());
        println!("{name}: {steps} records / {occurrences} occurrences");
        assert_eq!(steps, 3, "{name}: the hand-built proof is 1 record, the script says intros first");
    }
}

/// The one that was refused before `eval` existed. Its hand-built proof is seven
/// records of numeral computation; the step computes the same numerals, so the
/// script is at or near seven and not refused.
#[test]
fn the_norm_bound_proves_by_eval() {
    let t = run("sharp_bound_attained_script").expect("`eval` proves it");
    println!("{}", t.measure_line());
    let (steps, occurrences) = (t.steps(), t.occurrences());
    println!("sharp_bound_attained: {steps} records / {occurrences} occurrences (hand-built: 7 / 7)");
    assert_eq!(
        steps, 7,
        "`eval` stops at the first node where the two sides agree, which is the hand-built route"
    );
}

/// The case the early stop does not cover: the two sides never share a spine, so
/// `eval` computes both of them to their value. That is the behaviour it had
/// before the stop existed, and it still has it.
#[test]
fn eval_still_computes_both_sides_when_they_never_meet() {
    let t = run("eval_computes_where_the_sides_never_meet")
        .expect("`eval` computes a closed expression");
    println!("{}", t.measure_line());
    let (steps, occurrences) = (t.steps(), t.occurrences());
    println!("(1 + 1) * (2 + 2) = 8: {steps} records / {occurrences} occurrences");
    assert!(steps > 0 && steps < 12, "a full computation of four numerals: {steps}");
}

#[test]
fn the_le_layer_proves_but_far_from_the_hand_built_route() {
    let t = run("succ_le_of_le_script").expect("the le theorem proves");
    println!("{}", t.measure_line());
    let (steps, occurrences) = (t.steps(), t.occurrences());
    println!("succ_le_of_le: {steps} records / {occurrences} occurrences (hand-built: 7 / 7)");
    assert!(steps > 7, "the script is not the hand-built route: {steps}");
}
