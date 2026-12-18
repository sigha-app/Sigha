// Trace a script step by step: the goal before each step, then the verdict.
// Untracked probe: it measures, it does not prove.
fn main() {
    for path in std::env::args().skip(1) {
        let text = std::fs::read_to_string(&path).expect("the script file reads");
        println!("== {path}");
        let env = burhan::kernel::Env::nat();
        let mut on_after = |index: usize, goal: &burhan::kernel::Prop, hyps: &[burhan::kernel::Prop], closed: bool| {
            println!(
                "  after step {index}{}: {}",
                if closed { " (closed)" } else { "" },
                burhan::show::show(goal)
            );
            println!("  frame after step {index}: {} hypothesis(es)", hyps.len());
            for (i, hyp) in hyps.iter().enumerate() {
                println!("    [{i}] {}", burhan::show::show(hyp));
            }
        };
        let result = burhan::kernel::run_script_traced(
            &env,
            &text,
            &mut |index, goal, _: &[burhan::kernel::Prop]| {
                println!("  before step {index}: {}", burhan::show::show(goal));
            },
            &mut on_after,
        );
        match result {
            Ok(thm) => println!("  CLOSED: {}", burhan::show::show(thm.concl())),
            Err(e) => println!("  REFUSED: {e}"),
        }
    }
}
