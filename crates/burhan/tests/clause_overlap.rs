use burhan::confluence::{disagreements, open_pairs, summary, Meeting};
use burhan::kernel::{Clause, Env, FnDef, Pat, Term};

/// Every table in both environments is a definition: where two clauses can both
/// answer, they answer the same thing.
#[test]
fn every_table_is_a_definition() {
    for (label, env) in [("nat", Env::nat()), ("nat_with_layer", Env::nat_with_layer())] {
        let bad = disagreements(&env);
        for p in &bad {
            println!(
                "REFUSE {} clauses {}/{} {:?} left={:?} right={:?}",
                p.function, p.left_clause, p.right_clause, p.meeting, p.left, p.right
            );
        }
        println!("== {label}: {} pairs, {} refused", burhan::confluence::critical_pairs(&env).len(), bad.len());
        for (name, (join, disagree, open)) in summary(&env) {
            println!("   {name}: join={join} refuse={disagree} open={open}");
        }
        assert!(bad.is_empty(), "{label}: {} tables let a false answer hide behind order", bad.len());
    }
}

/// The check has to catch the shape it was written for, or it is a test that passes
/// because it looks at nothing. `mod2`'s second clause was `S(k) -> 1`, which
/// matched every successor and answered `1` where the first clause answered
/// `mod2(k)`: the table proved `forall x. mod2(S(x)) = 1`, false at `x = 1`.
#[test]
fn the_old_mod2_is_refused() {
    let mut env = Env::nat();
    env.fns.insert(
        "mod2".to_string(),
        FnDef {
            params: vec!["n".into()],
            rec: 0,
            clauses: vec![
                Clause {
                    pats: vec![Pat::SuccN(2, "k".into())],
                    body: Term::call("mod2", vec![Term::var("k")]),
                },
                Clause { pats: vec![Pat::SuccN(1, "k".into())], body: Term::lit(1) },
                Clause { pats: vec![Pat::Zero], body: Term::zero() },
            ],
        },
    );
    let bad = disagreements(&env);
    assert!(
        bad.iter().any(|p| p.function == "mod2" && p.meeting == Meeting::Disagree),
        "the check missed the table that proved mod2(S(x)) = 1"
    );
}

/// `add` overlaps on purpose and must keep passing: `add(0, S j)` is answered by two
/// clauses and both answers are `S j`.
#[test]
fn add_and_mul_are_not_refused() {
    let env = Env::nat();
    let bad = disagreements(&env);
    assert!(bad.iter().all(|p| p.function != "add"), "add is a definition and must not be refused");
    assert!(bad.iter().all(|p| p.function != "mul"), "mul is a definition and must not be refused");
    let open = open_pairs(&env);
    assert!(open.iter().any(|p| p.function == "mul"), "mul's open pair is the one this classification exists for");
}

/// A script in the shape the surface writes: a goal and the two steps that used to
/// close it.
fn two_step(goal: &str) -> String {
    format!("script 1\ngoal: {goal}\nsteps:\n  intros\n  identity\n")
}

/// A closed goal: no binder to introduce, so one step.
fn one_step(goal: &str) -> String {
    format!("script 1\ngoal: {goal}\nsteps:\n  identity\n")
}

/// The six statements the kernel proved before `S(0)` was a pattern. Each of them was
/// one `intros; identity`, and each of them is false at one numeral. They are here as
/// a refusal test and not as a count, because the refusal is the property: a table
/// that matches every successor answers `1` where the number is not one.
#[test]
fn the_six_statements_that_matched_every_successor_are_refused() {
    let env = Env::nat();
    for goal in [
        "forall x. mod2(S(x)) = 1",
        "forall x. mod4(S(x)) = 1",
        "forall x. quarter(S(x)) = 0",
        "forall x. dbl7(S(x)) = 2",
        "forall x. tail8(S(x)) = 3",
        "forall x. tail9(S(x)) = 0",
    ] {
        assert!(
            burhan::kernel::run_script(&env, &two_step(goal)).is_err(),
            "{goal} is false and the kernel proved it"
        );
    }
}

/// The other half of the same test: the numerals are still what they were, so the
/// refusals above are the tables and not a reducer that stopped working.
#[test]
fn the_numerals_are_still_what_they_were() {
    let env = Env::nat();
    for goal in ["mod2(2) = 0", "mod4(2) = 2", "quarter(4) = 1", "dbl7(7) = 0", "tail8(8) = 0", "tail9(5) = 0"] {
        assert!(
            burhan::kernel::run_script(&env, &one_step(goal)).is_ok(),
            "{goal} is a numeral computation and has to close"
        );
    }
}
