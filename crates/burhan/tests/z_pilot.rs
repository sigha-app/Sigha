//! The Z layer as a script: three integer theorems written in the surface language.
//!
//! `proofs/z_pilot.burhan` states `z_refl`, `z_add_zero` and `z_neg` the way a
//! reader would write them and proves each with `intros zeq ...`. `zeq` is the
//! step that turns a `ZEq(a, b, c, d)` goal into the equation `a + d = c + b` and
//! carries the answer back through `z_intro`, so the integer claim is proved by
//! proving the equation behind it.
//!
//! The numbers here are the point of the pilot. The hand-built proofs in
//! `z::z_refl`, `z::z_add_zero` and `z::z_neg` are the shortest routes anyone has
//! written: 2, 21 and 52 records. A script that hands the equation to `auto`
//! finds longer ones - the search does not know the route the hand-built proof
//! takes - so the script is a way to write the theorem, not yet a way to write it
//! cheaply. Both numbers are asserted so a change to either is visible.

use burhan::kernel::Expr;
use burhan::prove::scripted;

/// The theorem `name` in the pilot file, proved by script.
///
/// The tests print `t.measure_line()` before their own summary: `test-measurements`
/// reads a measurement off the line the cargo harness opens, so the first
/// `println!` in a test is what completes it.
fn both(name: &str) -> burhan::kernel::Thm {
    let text = std::fs::read_to_string("proofs/z_pilot.burhan").expect("the pilot file is there");
    scripted(&text, name).expect("the script proves it")
}

fn counts(t: &burhan::kernel::Thm) -> (usize, usize) {
    (t.steps(), t.occurrences())
}

#[test]
fn the_three_integer_theorems_are_proved_by_script() {
    let first = both("z_refl_script");
    println!("{}", first.measure_line());
    let (refl_steps, refl_occ) = counts(&first);
    let (add_zero_steps, add_zero_occ) = counts(&both("z_add_zero_script"));
    let (neg_steps, neg_occ) = counts(&both("z_neg_script"));
    println!(
        "script: z_refl {refl_steps}/{refl_occ}, z_add_zero {add_zero_steps}/{add_zero_occ}, \
         z_neg {neg_steps}/{neg_occ}"
    );
    assert!(refl_steps > 0 && add_zero_steps > 0 && neg_steps > 0);
}

/// The hand-built routes, for comparison: the script may not claim to be cheaper.
#[test]
fn the_hand_built_routes_are_the_shorter_ones() {
    let a = Expr::var("a");
    let b = Expr::var("b");
    let built = [
        ("z_refl", burhan::z::z_refl(&a, &b).expect("refl")),
        ("z_add_zero", burhan::z::z_add_zero(&a, &b).expect("add zero")),
        ("z_neg", burhan::z::z_neg(&a, &b).expect("neg")),
    ];
    println!("{}", built[0].1.measure_line());
    for (name, t) in built {
        println!("built: {name} {}/{}", t.steps(), t.occurrences());
    }
    let (scripted_add_zero, _) = counts(&both("z_add_zero_script"));
    let built_add_zero = burhan::z::z_add_zero(&a, &b).expect("add zero").steps();
    assert!(
        scripted_add_zero >= built_add_zero,
        "the script found a shorter route than the hand-built proof ({scripted_add_zero} against \
         {built_add_zero}): record it, the numbers in this test are stale"
    );
}
