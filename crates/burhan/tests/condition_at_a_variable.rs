//! An undecided condition stops the call. It does not fall through.
//!
//! A conditional clause is the only way a table can say `if a < b`. Before this,
//! `cond_holds` answered `false` for a condition it could not decide, so the call
//! fell through to the unconditional clause - and that clause is the one the
//! condition was written to exclude. `f(k) = if k = 0 then 1 else 2` answered `2` at
//! a variable, and the kernel proved `forall k. f(k) = 2`, which is false at zero.

use burhan::kernel::{run_script, Clause, Cond, Env, FnDef, Pat, Term};

/// `f(k)` is one at zero and two everywhere else.
fn env_with_f() -> Env {
    let mut env = Env::nat();
    env.fns.insert(
        "f".to_string(),
        FnDef {
            params: vec!["k".into()],
            rec: 0,
            clauses: vec![
                Clause { pats: vec![Pat::Bind("k".into())], body: Term::lit(1) },
                Clause { pats: vec![Pat::Bind("k".into())], body: Term::lit(2) },
            ],
        },
    );
    env.conds.insert(("f".to_string(), 0), Cond::Eq(Term::var("k"), Term::zero()));
    env.check_clause_conditions("f").expect("clause 1 is unconditional");
    env
}

fn run(env: &Env, goal: &str, steps: &str) -> Result<(), String> {
    let text = format!("script 1\ngoal: {goal}\nsteps:\n{steps}");
    run_script(env, &text).map(|_| ())
}

#[test]
fn a_decided_condition_is_answered() {
    let env = env_with_f();
    assert!(run(&env, "f(0) = 1", "  identity\n").is_ok(), "f(0) is one");
    assert!(run(&env, "f(1) = 2", "  identity\n").is_ok(), "f(1) is two");
}

#[test]
fn an_undecided_condition_is_not_answered_with_the_fallback() {
    let env = env_with_f();
    // False at k = 0, and it used to close in two steps.
    assert!(
        run(&env, "forall k. f(k) = 2", "  intros\n  identity\n").is_err(),
        "the fallback answered at a variable and the kernel proved a false statement"
    );
    assert!(
        run(&env, "forall k. f(k) = 1", "  intros\n  identity\n").is_err(),
        "neither clause answers at a variable"
    );
}

#[test]
fn mod_is_a_term_and_a_partial_function() {
    let env = Env::nat();
    // Decided: the numeral answers.
    assert!(run(&env, "mod(7, 3) = 1", "  identity\n").is_ok());
    assert!(run(&env, "mod(4, 3) = 1", "  identity\n").is_ok());
    assert!(run(&env, "mod(0, 3) = 0", "  identity\n").is_ok());
    // Undecided: a variable divisor is stuck, so nothing about it can be proved by
    // reduction alone.
    assert!(
        run(&env, "forall a. mod(a, 3) = 0", "  intros\n  identity\n").is_err(),
        "mod(a, 3) is not zero for every a"
    );
}
