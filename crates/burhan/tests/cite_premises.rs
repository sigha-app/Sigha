//! `exact_law` reads the substitution off the premises, not only off the conclusion.
//!
//! A law's conclusion can leave a binder out: `divmod_remainder_unique` concludes
//! `r = rp` and its divisor `k` is nowhere in that, so a citation at `k = 7` used to
//! bind `r` and `rp` from the goal and then refuse `k`, `q`, `qp`, `w` and `wp` as
//! binders the goal never fixed. They are fixed by the premises, which are in the
//! frame, and reading them there is the whole change.
//!
//! WHAT DOES NOT CHANGE: the conclusion still has to BE the goal at the substitution.
//! A goal the law does not entail is refused exactly as before, and a premise that
//! disagrees with the substitution another premise made is refused too.

use burhan::kernel::{run_script, Env};

fn steps(goal: &str, steps: &str) -> Result<usize, String> {
    let text = format!("script 1\ngoal: {goal}\nsteps:\n{steps}");
    run_script(&Env::nat(), &text).map(|t| t.steps())
}

fn gf(d: u8) -> String {
    format!(
        "forall a. forall q. forall r. forall w. forall qp. forall rp. forall wp. \
         ((a = q*{d} + r) /\\ (S(r) + w = {d})) -> ((a = qp*{d} + rp) /\\ (S(rp) + wp = {d})) \
         -> (r = rp)"
    )
}

#[test]
fn the_seven_case_cites() {
    let n = steps(&gf(7), "  intros\n  exact_law divmod_remainder_unique\n").expect("gf7 cites");
    assert!(n < 419, "the citation costs {n} steps, and the hand proof it replaces costs 419");
}
