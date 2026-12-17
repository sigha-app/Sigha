//! The two branches of the division step, as the critic wrote them.
//!
//! Each states its two induction equations as hypotheses and closes them with
//! `rewrite <a> = <b>`; the second equation bites a sub-polynomial, not a subterm:
//! `1 + k0*q + q + r` contains `r + 1` and does not contain it as a term. The
//! measures are pinned because a step that costs more is a step that changed.

use burhan::kernel::*;

const BRANCH_A: &str = "script 1\ngoal: forall k0. forall n. forall q. forall r. (n = q*(k0 + 1) + r) -> (r + 1 + 0 = k0 + 1) -> exists q2. exists r2. exists w2. ((n + 1 = q2*(k0 + 1) + r2) /\\ (r2 + 1 + w2 = k0 + 1))\nsteps:\n  intros\n  exists q + 1\n  exists 0\n  exists k0\n  and_intro\n  rewrite n = q*(k0 + 1) + r\n  rewrite r + 1 + 0 = k0 + 1\n  identity\n  identity\n";

const BRANCH_B: &str = "script 1\ngoal: forall k0. forall n. forall q. forall r. forall w. (n = q*(k0 + 1) + r) -> (r + 1 + (w + 1) = k0 + 1) -> exists q2. exists r2. exists w2. ((n + 1 = q2*(k0 + 1) + r2) /\\ (r2 + 1 + w2 = k0 + 1))\nsteps:\n  intros\n  exists q\n  exists r + 1\n  exists w\n  and_intro\n  rewrite n = q*(k0 + 1) + r\n  identity\n  rewrite r + 1 + (w + 1) = k0 + 1\n  identity\n";

#[test]
fn the_division_step_branch_a_closes() {
    let env = Env::nat();
    let proved = run_script(&env, BRANCH_A).expect("branch A closes");
    println!("branch A {}", proved.measure_line());
    assert_eq!(
        proved.measure_line(),
        "assumptions=0 goal_size=61 kernel_steps=40 reductions=0 aux_vars=4",
        "branch A's cost"
    );
}

#[test]
fn the_division_step_branch_b_closes() {
    let env = Env::nat();
    let proved = run_script(&env, BRANCH_B).expect("branch B closes");
    println!("branch B {}", proved.measure_line());
    assert_eq!(
        proved.measure_line(),
        "assumptions=0 goal_size=65 kernel_steps=41 reductions=0 aux_vars=5",
        "branch B's cost"
    );
}

/// The refusal, so the matcher says what it looked for and where.
#[test]
fn an_equation_that_is_not_a_sub_polynomial_is_refused() {
    let env = Env::nat();
    let script = "script 1\ngoal: forall k. (k + 1 = k + 1) -> k = k\nsteps:\n  intros\n  rewrite k + 1 = k + 2\n  identity\n";
    let refused = run_script(&env, script).expect_err("no hypothesis states that equation");
    assert!(
        refused.contains("no hypothesis states that equation"),
        "the refusal names the equation: {refused}"
    );
    let not_sub = "script 1\ngoal: forall k. forall j. (k + 1 = j) -> k = j\nsteps:\n  intros\n  rewrite j = k + 2\n  identity\n";
    let refused = run_script(&env, not_sub).expect_err("that equation is not in the frame");
    assert!(
        refused.contains("no hypothesis states that equation"),
        "and so is this one: {refused}"
    );
}
