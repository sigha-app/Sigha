//! One table, and the face a name has in it.
//!
//! The environment keeps every definition in one table and tells them apart by the
//! face each name carries: a function the reducer reads, a relation the surface may
//! name, and two kinds of symbol with no body. These two tests hold the line the
//! opaque faces are supposed to hold: an atom is not a theorem, and a contradiction
//! costs both of its sides.

use burhan::kernel::{run_script, Env};

fn run(goal: &str, steps: &str) -> Result<(), String> {
    let env = Env::nat();
    let text = format!("script 1\ngoal: {goal}\nsteps:\n{steps}");
    run_script(&env, &text).map(|_| ())
}

/// `R` is a predicate with no body, so nothing produces it: `R(0)` is not a theorem.
///
/// The same name is usable when it is a hypothesis, which is the difference between
/// an atom and an axiom - the kernel assumes it, and no rule makes it.
#[test]
fn r_of_zero_is_not_proved_without_a_hypothesis() {
    assert!(
        run("R(0)", "  identity\n").is_err(),
        "`R(0)` closed on its own, and nothing in the kernel produces an uninterpreted predicate"
    );
    assert!(
        run("R(0)", "  assumption\n").is_err(),
        "`assumption` found `R(0)` in an empty frame"
    );
    assert!(
        run("R(0) -> R(0)", "  intros\n  assumption\n").is_ok(),
        "the same atom is a hypothesis the frame holds"
    );
}

/// A contradiction costs both sides, and neither one is free.
///
/// `R(0) -> (R(0) -> False) -> False` is logic on two hypotheses and closes. Each
/// half alone does not: `R(0) -> False` would be a claim that the atom is false, and
/// `False` is not reachable from it.
#[test]
fn a_contradiction_needs_both_of_its_sides() {
    assert!(
        run("R(0) -> (R(0) -> False) -> False", "  intros\n  imp_elim\n").is_ok(),
        "two hypotheses that contradict each other close `False`"
    );
    assert!(
        run("R(0) -> False", "  intros\n  assumption\n").is_err(),
        "`R(0) -> False` closed, and an atom is neither true nor false"
    );
    assert!(
        run("False", "  assumption\n").is_err(),
        "`False` closed on its own"
    );
}
