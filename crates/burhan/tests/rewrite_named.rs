//! `rewrite <a> = <b>`: the hypothesis named by the equation it states.
//!
//! A frame's hypotheses carry no names in this interpreter, so a step that needs a
//! particular one had no way to say which: bare `rewrite` spends the last
//! hypothesis, and the induction step needs an equation that is not the last one.
//! Naming the equation is what the tree's rule asks for - a script says what it does
//! - and an index would count from the newest and break when a hypothesis is added
//! in front of it.

use burhan::kernel::*;

#[test]
fn a_named_equation_is_the_hypothesis_it_states() {
    let env = Env::nat();
    let script = "script 1\ngoal: forall n. forall q. forall r. (n = q + r) -> n = r + q\nsteps:\n  intros\n  rewrite n = q + r\n  identity\n";
    let proved = run_script(&env, script).expect("the named equation is in the frame");
    assert_eq!(
        proved.concl(),
        &Prop::All(
            "n".to_string(),
            Box::new(Prop::All(
                "q".to_string(),
                Box::new(Prop::All(
                    "r".to_string(),
                    Box::new(Prop::Imp(
                        Box::new(Prop::Eq(
                            Term::var("n"),
                            Term::add(Term::var("q"), Term::var("r"))
                        )),
                        Box::new(Prop::Eq(
                            Term::var("n"),
                            Term::add(Term::var("r"), Term::var("q"))
                        ))
                    ))
                ))
            ))
        ),
        "the theorem is the goal the script states"
    );
    println!("rewrite named {}", proved.measure_line());
}

#[test]
fn a_named_equation_the_frame_does_not_hold_is_refused() {
    let env = Env::nat();
    let script = "script 1\ngoal: forall n. forall q. (n = q) -> n = q\nsteps:\n  intros\n  rewrite n = q + 1\n  identity\n";
    let refused = run_script(&env, script).expect_err("the frame holds n = q, not n = q + 1");
    assert!(
        refused.contains("no hypothesis states that equation"),
        "the refusal says which equation is missing: {refused}"
    );
    assert!(
        refused.contains("add(n, 0) = n") || refused.contains("n = q"),
        "and lists the equations the frame does hold: {refused}"
    );
}
