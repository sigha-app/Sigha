//! `imp_elim` does not chain, and that is the contract rather than a defect: the step
//! refuses a hypothesis whose consequent is another arrow and names the step that spends
//! the pair. `elim` spends it, and `intros` splits the same formula when it is the goal.
//!
//! The shape is the smallest one with it: two hypotheses behind the conclusion, and `cases`
//! on the variable, so the successor goal carries the whole implication as one hypothesis.
//! `Le` stands in for a proposition because the fragment has no other one.

use burhan::kernel::{run_script, Env};

const GOAL: &str = "forall n. Le(0, 0) -> Le(1, 1) -> Le(2, 2)";

/// The same formula as a goal: one `intros` splits both arrows, and the chain never
/// becomes a single hypothesis. This is why the defect cannot be read off the formula.
#[test]
fn intros_splits_the_chain_when_it_is_the_goal() {
    let env = Env::nat();
    let script = "script 1\n\
                  goal: Le(0, 0) -> Le(1, 1) -> Le(2, 2)\n\
                  steps:\n\
                  \x20 intros\n\
                  \x20 exists 0\n\
                  \x20 identity\n";
    run_script(&env, script).expect("one intros splits the two arrows and leaves `Le(2, 2)`");
}

/// `imp_elim` refuses the pair, and the refusal names the step that spends it.
#[test]
fn imp_elim_refuses_to_chain_and_says_which_step_does() {
    let env = Env::nat();
    let script = format!(
        "script 1\n\
         goal: {GOAL}\n\
         steps:\n\
         \x20 cases n\n\
         \x20 intros\n\
         \x20 exists 0\n\
         \x20 identity\n\
         \x20 intros\n\
         \x20 imp_elim\n"
    );
    let err = run_script(&env, &script).expect_err("imp_elim does not chain two premises");
    assert!(
        err.contains("will not chain it"),
        "the refusal says why it stops: {err}"
    );
    assert!(err.contains("`elim` spends the pair"), "the refusal names the repair: {err}");
}

/// `elim` spends the pair in one step, which is what the refusal points at.
///
/// THE CONDITION, and the one a reader gets wrong first: `elim` needs the hypothesis's
/// premises in the frame at the same variable the hypothesis is stated at, not at a
/// variable above it. After `intros` in the successor goal the frame holds the premises at
/// `S n`, and the hypothesis is stated at `n`, so a script with a premise that only exists
/// at `S n` cannot spend the pair - and that is a missing premise, not a step that cannot
/// chain. A real script raises the implication it needs (`Lt(i, n) -> Lt(i, S n)`) to bring
/// the three premises to `n` first, and then `elim` closes in one step. Here the premises
/// are stated at no variable at all, so they are already at `n` and `elim` fires.
#[test]
fn elim_spends_the_pair_that_cases_built() {
    let env = Env::nat();
    let script = format!(
        "script 1\n\
         goal: {GOAL}\n\
         steps:\n\
         \x20 cases n\n\
         \x20 intros\n\
         \x20 exists 0\n\
         \x20 identity\n\
         \x20 intros\n\
         \x20 elim\n"
    );
    run_script(&env, &script).expect("elim spends the pair the induction hypothesis holds");
}
