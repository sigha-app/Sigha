//! Route C: the division of a natural by `k0 + 1`, as one script.
//!
//! The claim is the one the owner's division needs: for every `a` there is a
//! quotient, a remainder and a slack with `a = q*(k0+1) + r` and `r + 1 + w = k0 + 1`.
//! The script splits on `k0` at the primitive and then on the slack's variable, so
//! the two branches are the two ways `a + 1` divides.
//!
//! Two steps are the writer's and not the kernel's: the step branch of `cases w` has
//! to be taken apart with `intros` before its witnesses can be named, and the
//! hypothesis that branch carries is `r + 1 + S(w) = k0 + 1` - the split substitutes
//! `S w`, not `w + 1`.

use burhan::kernel::*;

const ROUTE_C: &str = "script 1\ngoal: forall k0. forall a. exists q. exists r. exists w. ((a = q*(k0 + 1) + r) /\\ (r + 1 + w = k0 + 1))\nsteps:\n  intro k0\n  cases\n  exists 0\n  exists 0\n  exists k0\n  and_intro\n  identity\n  identity\n  intros\n  obtain q\n  obtain r\n  obtain w\n  cases\n  cases w\n  exists q + 1\n  exists 0\n  exists k0\n  and_intro\n  rewrite r + 1 + 0 = k0 + 1\n  rewrite a = q*(k0 + 1) + r\n  identity\n  identity\n  intros\n  exists q\n  exists r + 1\n  exists w\n  and_intro\n  rewrite a = q*(k0 + 1) + r\n  identity\n  rewrite r + 1 + S(w) = k0 + 1\n  identity\n";

#[test]
fn the_division_route_c_closes() {
    let env = Env::nat();
    let proved = run_script(&env, ROUTE_C).expect("route C closes");
    println!("route C {}", proved.measure_line());
    assert_eq!(
        proved.measure_line(),
        "assumptions=0 goal_size=30 kernel_steps=104 reductions=0 aux_vars=5",
        "route C's cost"
    );
}
