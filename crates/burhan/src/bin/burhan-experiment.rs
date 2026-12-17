//! burhan-experiment: try relations between the library's objects, keep the ones
//! that lower the variable count, and write the registry.
//!
//! `burhan-experiment` prints what it kept and what it tried and discarded.
//! `--write` also writes `crates/burhan/relations.proofs`, which is the registry:
//! one entry per kept relation, each carrying the proof that closed it.
//!
//! The exit code is the verdict: 0 when every kept relation closed, 1 when a run
//! produced no relation at all, 2 when the registry could not be written.
use std::process::ExitCode;

use burhan::experiment;

fn main() -> ExitCode {
    let mut write = false;
    let mut quiet = false;
    for arg in std::env::args().skip(1) {
        match arg.as_str() {
            "--write" => write = true,
            "--quiet" => quiet = true,
            other => {
                eprintln!("usage: burhan-experiment [--write] [--quiet]");
                eprintln!("  {other} is not a flag this command knows");
                return ExitCode::from(2);
            }
        }
    }
    let outcome = experiment::run();
    if !quiet {
        print!("{}", outcome.report());
    }
    if write {
        let text = outcome.registry();
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("relations.proofs");
        if let Err(why) = std::fs::write(&path, text) {
            eprintln!("cannot write {}: {why}", path.display());
            return ExitCode::from(2);
        }
        if !quiet {
            println!("wrote {}", path.display());
        }
    }
    if outcome.kept.is_empty() {
        return ExitCode::from(1);
    }
    ExitCode::SUCCESS
}
