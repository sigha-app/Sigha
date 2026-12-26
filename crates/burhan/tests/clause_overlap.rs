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
