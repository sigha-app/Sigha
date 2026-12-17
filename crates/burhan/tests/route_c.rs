//! Route C: the division of a natural by `k0 + 1`, run as the library entry it is.
//!
//! The claim is the one the owner's division needs: for every `a` there is a
//! quotient, a remainder and a slack with `a = q*(k0+1) + r` and `r + 1 + w = k0 + 1`.
//! The script splits on `k0` at the primitive and then on the slack's variable, so
//! the two branches are the two ways `a + 1` divides.
//!
//! The proof text is the `route_c` entry in `library.proofs`; this is the runner, and
//! what it adds to the entry is the measure: the entry's `state:` line says what it
//! cost, and this test fails if running the entry costs something else.

use burhan::kernel::*;

#[test]
fn the_division_route_c_closes() {
    let env = Env::nat();
    let text = burhan::library::script("route_c").expect("the library has a `route_c` entry");
    let proved = run_script(&env, &text).expect("route C closes");
    println!("route C {}", proved.measure_line());
    assert_eq!(
        proved.measure_line(),
        "assumptions=0 goal_size=30 kernel_steps=104 reductions=0 aux_vars=5",
        "route C's cost"
    );
}
