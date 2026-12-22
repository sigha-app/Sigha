//! `cargo xtask search-gaps --print|--check`: what the tactic search closes.
//!
//! `docs/SEARCH-GAPS.md` carried two numbers typed by hand - how many of the
//! library's goals the search closes and how many it leaves open - and a number
//! typed by hand goes stale the next time the library grows. It did. The page is
//! the explanation; the count is a measurement, and the measurement belongs in a
//! block the tool prints and the gate compares.
//!
//! `--print` writes the block to stdout, `--check` refuses a page whose block
//! disagrees with the tree. The block says nothing about a commit: the check runs
//! on the tree it is given, so the numbers are true of whatever tree it ran on
//! rather than of the one where somebody last looked.

use burhan::attempt::{prove_with_depth, Attempt};
use burhan::calc::statement;
use burhan::tactics::{goal_tactics, Goal};

const PAGE: &str = "docs/SEARCH-GAPS.md";
const LIBRARY: &str = "crates/burhan/library.proofs";
const BEGIN: &str = "<!-- search-gaps:begin -->";
const END: &str = "<!-- search-gaps:end -->";

const USAGE: &str = "usage: cargo xtask search-gaps --print|--check";

/// What one sweep found.
struct Sweep {
    goals: usize,
    closed: usize,
    open: usize,
    capped: usize,
    errored: usize,
}

/// Every `goal:` line in the library, handed to the search on its own.
///
/// This is the goal and not the entry: the entry's own `steps:` are the proof it
/// carries, and the question here is what the search does when nobody has written
/// one. A goal the parser refuses is counted rather than dropped, because a sweep
/// that skips what it cannot read reports a total it did not measure.
fn sweep() -> Result<Sweep, String> {
    let text = std::fs::read_to_string(LIBRARY)
        .map_err(|error| format!("cannot read {LIBRARY}: {error}"))?;
    let mut sweep = Sweep { goals: 0, closed: 0, open: 0, capped: 0, errored: 0 };
    for line in text.lines() {
        let Some(rest) = line.strip_prefix("goal: ") else { continue };
        sweep.goals += 1;
        let Ok(prop) = statement(rest) else {
            sweep.errored += 1;
            continue;
        };
        let goal = Goal::new(prop);
        match prove_with_depth(goal_tactics(), &goal, "none", 0) {
            Ok((Attempt::Proved { .. }, _)) => sweep.closed += 1,
            Ok((Attempt::Stopped { .. }, depth)) => {
                sweep.open += 1;
                if depth.stopped {
                    sweep.capped += 1;
                }
            }
            Ok((Attempt::Refused { .. }, _)) | Err(_) => sweep.errored += 1,
        }
    }
    Ok(sweep)
}

/// The block the page carries, between its two markers.
fn block_text(sweep: &Sweep) -> String {
    format!(
        "{BEGIN}\n\
         | what | number |\n\
         | --- | --- |\n\
         | goals read from `{LIBRARY}` | {} |\n\
         | closed by the tactic search, from the goal alone | {} |\n\
         | left open | {} |\n\
         | goals that stopped on the depth cap | {} |\n\
         | goals the parser refused | {} |\n\
         {END}",
        sweep.goals, sweep.closed, sweep.open, sweep.capped, sweep.errored
    )
}

pub fn run(args: &[String]) -> i32 {
    let mut do_print = false;
    let mut check = false;
    for arg in args {
        match arg.as_str() {
            "--print" => do_print = true,
            "--check" => check = true,
            "--help" | "-h" => {
                eprintln!("{USAGE}");
                return 2;
            }
            other => {
                eprintln!("search-gaps: unknown argument `{other}`");
                eprintln!("{USAGE}");
                return 2;
            }
        }
    }
    if do_print == check {
        eprintln!("search-gaps: one of --print and --check; {USAGE}");
        return 2;
    }
    let sweep = match sweep() {
        Ok(sweep) => sweep,
        Err(error) => {
            eprintln!("search-gaps: {error}");
            return 1;
        }
    };
    let block = block_text(&sweep);
    if do_print {
        println!("{block}");
        return 0;
    }
    let page = match std::fs::read_to_string(PAGE) {
        Ok(page) => page,
        Err(error) => {
            eprintln!("search-gaps: cannot read {PAGE}: {error}");
            return 1;
        }
    };
    let Some(start) = page.find(BEGIN) else {
        eprintln!("search-gaps: {PAGE} has no {BEGIN} marker, so it carries no measured block");
        return 1;
    };
    let Some(end) = page[start..].find(END) else {
        eprintln!("search-gaps: {PAGE} has no {END} marker after its begin marker");
        return 1;
    };
    let carried = &page[start..start + end + END.len()];
    if carried == block {
        println!(
            "search-gaps: the page's block agrees with the tree - {} of {} goals closed, {} left open, {} stopped on the depth cap, {} the parser refused",
            sweep.closed, sweep.goals, sweep.open, sweep.capped, sweep.errored
        );
        return 0;
    }
    eprintln!("search-gaps: {PAGE} carries a block this tree does not produce.");
    eprintln!("--- the page carries:");
    for line in carried.lines() {
        eprintln!("{line}");
    }
    eprintln!("--- the tree produces:");
    for line in block.lines() {
        eprintln!("{line}");
    }
    eprintln!("search-gaps: `cargo xtask search-gaps --print` writes the block the tree produces.");
    1
}
