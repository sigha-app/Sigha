//! Run one script through the kernel.
//!
//! `burhan-script <file>` reads a script in the surface `script::parse_text` accepts,
//! hands it to `kernel::run_script`, and prints the step count the theorem carries.
//! Exit 0 when the script closed its goal, 1 when the kernel refused it or a step was
//! left over, 2 when there is no file to read.
//!
//! It prints `Thm::steps` and not `distinct_steps`: `run_script` calls the kernel
//! directly and records no `Step`, and the recorder that counted distinct records is
//! gone with the trace. The number here is the weaker of the two and is labelled as
//! what it is.

use std::process::ExitCode;

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    let Some(path) = args.next() else {
        eprintln!("usage: burhan-script <file>");
        return ExitCode::from(2);
    };
    let text = match std::fs::read_to_string(&path) {
        Ok(text) => text,
        Err(error) => {
            eprintln!("burhan-script: {path}: {error}");
            return ExitCode::from(2);
        }
    };
    let env = burhan::kernel::Env::nat();
    match burhan::kernel::run_script(&env, &text) {
        Ok(theorem) => {
            println!("{path}\tsteps={}", theorem.steps());
            ExitCode::SUCCESS
        }
        Err(why) => {
            eprintln!("{path}\t{why}");
            ExitCode::from(1)
        }
    }
}
