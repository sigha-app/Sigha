//! The linear bound, as one script: `2*R1 + k1 = D` and `2*R2 + k2 = D` give
//! `2*(R1 + R2) + k = 2*D` with `k = k1 + k2`.
//!
//! The second `rewrite` is the one the bridge used to get wrong: its part is not a
//! term of the side the first one produced (`D + (R2 + R2 + k2)` spells the same
//! polynomial as `D + (2*R2 + k2)`), so a substitution that searches the side for a
//! term it can name finds nothing, and a substitution that replaces every `D` puts
//! the part in the wrong place. The step has to bite the occurrence the match was
//! found at. The measure is pinned because a step that costs more changed.

use burhan::kernel::*;

const LINEAR_BOUND: &str = "script 1\ngoal: forall R1. forall R2. forall D. forall k1. forall k2. (2*R1 + k1 = D) -> (2*R2 + k2 = D) -> exists k. (2*(R1 + R2) + k = 2*D)\nsteps:\n  intros\n  exists k1 + k2\n  rewrite 2*R1 + k1 = D\n  rewrite 2*R2 + k2 = D\n  identity\n";

#[test]
fn the_linear_bound_closes() {
    let env = Env::nat();
    let proved = run_script(&env, LINEAR_BOUND).expect("the linear bound closes");
    println!("linear bound {}", proved.measure_line());
    assert_eq!(
        proved.measure_line(),
        "assumptions=0 goal_size=41 kernel_steps=35 reductions=0 aux_vars=5",
        "the linear bound's cost"
    );
}
