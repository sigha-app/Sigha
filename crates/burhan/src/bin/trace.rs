// Trace a script step by step: the goal before each step, then the verdict.
// Untracked probe: it measures, it does not prove.
fn main() {
    for path in std::env::args().skip(1) {
        let text = std::fs::read_to_string(&path).expect("the script file reads");
        println!("== {path}");
        let env = burhan::kernel::Env::nat();
        let result = burhan::kernel::run_script_traced(&env, &text, &mut |index, goal| {
            println!("  before step {index}: {}", burhan::peano::show(goal));
        });
        match result {
            Ok(thm) => println!("  CLOSED: {}", burhan::peano::show(thm.concl())),
            Err(e) => println!("  REFUSED: {e}"),
        }
    }
}
