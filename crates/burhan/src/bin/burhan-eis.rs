//! burhan-eis: the Z[omega] measurements.
//!
//! The classification and the greedy m(N) run with no argument; the other two
//! measurements have a word each, and a single m(N) row takes a bound:
//!
//!   burhan-eis                the prime kinds, the Omega table, the lattice
//!                             cross-check, and m(N) to 1e8
//!   burhan-eis hex            the hexagonal covering radius, measured against
//!                             1/sqrt(3)
//!   burhan-eis div            the division sample: pairs, failures, worst |r|/|alpha|
//!   burhan-eis greedy <N>     one m(N) row
//!
//! Every number printed is measured by the run and nothing is cited: the exit code is
//! 0 when the measurement ran, and 2 when the arguments are not a mode this knows.
use std::process::ExitCode;

fn usage() {
    eprintln!("usage: burhan-eis                    the classification, the lattice cross-check, m(N)");
    eprintln!("       burhan-eis hex                the hexagonal covering radius");
    eprintln!("       burhan-eis div                the division sample");
    eprintln!("       burhan-eis greedy <N>         one m(N) row");
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a == "--help" || a == "-h") {
        usage();
        return ExitCode::SUCCESS;
    }
    match args.first().map(String::as_str) {
        None => {
            burhan::eis::report();
            ExitCode::SUCCESS
        }
        Some("hex") => {
            burhan::eis::hex();
            ExitCode::SUCCESS
        }
        Some("div") => {
            burhan::eis::div();
            ExitCode::SUCCESS
        }
        Some("greedy") => {
            let Some(n) = args.get(1).and_then(|a| a.parse::<i64>().ok()) else {
                eprintln!("burhan-eis greedy takes a bound: burhan-eis greedy 1000");
                return ExitCode::from(2);
            };
            burhan::eis::greedy_row(n);
            ExitCode::SUCCESS
        }
        Some(other) => {
            eprintln!("burhan-eis: `{other}` is not a mode this has");
            usage();
            ExitCode::from(2)
        }
    }
}
