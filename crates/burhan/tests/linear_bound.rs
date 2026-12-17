//! The linear bound, run as the library entry it is: `2*R1 + k1 = D` and
//! `2*R2 + k2 = D` give `2*(R1 + R2) + k = 2*D` with `k = k1 + k2`.
//!
//! The second `rewrite` is the one the bridge used to get wrong: its part is not a
//! term of the side the first one produced (`D + (R2 + R2 + k2)` spells the same
//! polynomial as `D + (2*R2 + k2)`), so a substitution that searches the side for a
//! term it can name finds nothing, and a substitution that replaces every `D` puts
//! the part in the wrong place. The step has to bite the occurrence the match was
//! found at.
//!
//! The proof text is the `linear_bound` entry; this test pins the cost of running it.

use burhan::kernel::*;

#[test]
fn the_linear_bound_closes() {
    let env = Env::nat();
    let text = burhan::library::script("linear_bound").expect("the library has a `linear_bound` entry");
    let proved = run_script(&env, &text).expect("the linear bound closes");
    println!("linear bound {}", proved.measure_line());
    assert_eq!(
        proved.measure_line(),
        "assumptions=0 goal_size=41 kernel_steps=35 reductions=0 aux_vars=5",
        "the linear bound's cost"
    );
}
