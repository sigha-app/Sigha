//! The improvement loop on two corpora: one with a language in it, and one with nothing in it.
//!
//! The same loop, the same budget, the same width, and two texts. On [`train::prose`] the next
//! letter inside a word is close to fixed by the ones before it, so refinements of the context are
//! proved and the held-out cost falls. On [`train::generated`] there is nothing to find, so the
//! refinements the counts alone justify are refuted one by one and the cost stays where it was.
//! The second half is the point: a loop with one number takes those refinements, and this one has
//! a position that says why it did not.
//!
//! Every number printed is the loop's own, in fixed point: `base` and `final` are bits a position,
//! and the counts are claims, so the run is a measurement and not a claim about one.
//!
//! Run: `cargo run --release --example learn_loop`

use rutrix::learn::{Loop, Report, UNIT, Verdict};
use rutrix::train;

const WIDTH: usize = 3;
const BASE: u16 = 6;
const BUDGET: usize = 400;

/// One run's line: the costs, the verdicts, the state, and whether the library replays.
fn show(name: &str, report: &Report) {
    println!(
        "LEARN|{name}|{} positions|base {:.4} bits|final {:.4} bits|claims {}|proved {}|held {}|refuted {}|unknown {}|refused {}|repeats {}|rounds {}|leaves {}|state {} bytes|replay {}",
        report.positions,
        report.base_bits(),
        report.final_bits(),
        report.claims,
        report.proved,
        report.held,
        report.refuted,
        report.unknown,
        report.refused,
        report.repeats,
        report.rounds,
        report.leaves,
        report.bytes,
        if report.replay { "yes" } else { "NO" },
    );
}

/// The first claim the counts justify on this corpus, and what the measurement said about it.
///
/// A refutation is printed as a position and two prices, because that is what it is: the loop's
/// answer to "is this wrong" is a place in the held-out text where it got worse, not an average.
fn first_verdict(name: &str, train: &[u8], test: &[u8]) {
    let mut runner = Loop::new(train, test, WIDTH, BASE, 8);
    let Some(claim) = runner.proposals().first().cloned() else {
        println!("FIRST|{name}|no claim: the counts justify nothing");
        return;
    };
    match runner.consider(&claim) {
        Verdict::Refuted { witness } => println!(
            "FIRST|{name}|refuted at position {}|depth {}|symbol {}|{:.4} bits before|{:.4} after",
            witness.position,
            witness.key.depth,
            witness.symbol,
            witness.before as f64 / UNIT as f64,
            witness.after as f64 / UNIT as f64,
        ),
        Verdict::Proved { gain } => println!(
            "FIRST|{name}|proved|{:.4} bits over the text",
            gain as f64 / UNIT as f64
        ),
        Verdict::Unknown { reason } => println!("FIRST|{name}|unknown|{reason}"),
        Verdict::Refused { why } => println!("FIRST|{name}|refused|{why}"),
    }
}

fn main() {
    // the language: the same words, two texts
    let train = train::prose(1, 20_000);
    let test = train::prose(7, 4_000);
    let mut runner = Loop::new(&train, &test, WIDTH, BASE, BUDGET);
    let report = runner.run();
    show("prose", &report);
    first_verdict("prose", &train, &test);

    // nothing to find: the next letter is uniform and no context says anything about it
    let train = train::generated(3, 20_000);
    let test = train::generated(11, 4_000);
    let mut runner = Loop::new(&train, &test, WIDTH, BASE, BUDGET);
    let report = runner.run();
    show("noise", &report);
    first_verdict("noise", &train, &test);
}
