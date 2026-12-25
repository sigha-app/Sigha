//! `peel`: the injection half of `no_confusion`, as a word that keeps what it derives.
//!
//! `no_confusion` reads an equation between constructor terms and makes a `False`. The
//! same rule reads `S(a) = S(b)` and concludes `a = b`; the step found that equation
//! and had no way to name it, so it refused and said what it had. `peel` is the name:
//! the equation it reaches joins the frame and the steps after it can spend it.

use burhan::kernel::{run_script, Env};

fn closes(goal: &str, steps: &str) -> Result<(), String> {
    let text = format!("script 1\ngoal: {goal}\nsteps:\n{steps}");
    run_script(&Env::nat(), &text).map(|_| ())
}

#[test]
fn the_injection_lands_in_the_frame() {
    assert!(
        closes("forall a. forall b. (S(a) = S(b)) -> a = b", "  intros\n  peel\n  assumption\n").is_ok()
    );
}

#[test]
fn it_peels_every_level() {
    // One `peel` and not two: the sides are peeled until they are not both constructors.
    assert!(
        closes(
            "forall a. forall b. (S(S(a)) = S(S(b))) -> a = b",
            "  intros\n  peel\n  assumption\n"
        )
        .is_ok()
    );
}

#[test]
fn a_true_equation_that_is_not_two_constructors_is_refused() {
    // `a + b = b + a` is true and its sides are not constructor terms. A word that read
    // the shapes would conclude a falsehood from it, so this refuses instead.
    let err = closes("forall a. forall b. (a + b = b + a) -> a = b", "  intros\n  peel\n").unwrap_err();
    assert!(err.contains("not both constructor terms"), "{err}");
}

#[test]
fn a_contradiction_is_not_an_injection() {
    // `S(a) = 0` is not an injection: the rule reads it as `False`, and `no_confusion`
    // is the word for that. Saying "peeled to nothing" here would hide the difference.
    let err = closes("forall a. (S(a) = 0) -> False", "  intros\n  peel\n").unwrap_err();
    assert!(err.contains("contradiction and not an injection"), "{err}");
}
