//! A rewrite whose part is a factor, not a summand, run as the library entry it is.
//!
//! `a + b = c` in the goal `a*(a + b) = a*c`: the part is a factor of a product, so
//! a matcher that looks for an additive sub-polynomial finds nothing and the step
//! used to be refused. The substitution bites the occurrence the match was found
//! at, so every other term on the side keeps its spelling.
//!
//! The proof text is the `rewrite_inside_a_product` entry; this test pins its cost.

use burhan::kernel::*;

#[test]
fn a_rewrite_inside_a_product_closes() {
    let env = Env::nat();
    let text = burhan::library::script("rewrite_inside_a_product")
        .expect("the library has a `rewrite_inside_a_product` entry");
    let proved = run_script(&env, &text).expect("the step closes");
    println!("inside a product {}", proved.measure_line());
    assert_eq!(
        proved.measure_line(),
        "assumptions=0 goal_size=22 kernel_steps=19 reductions=0 aux_vars=3",
        "the step's cost"
    );
}
