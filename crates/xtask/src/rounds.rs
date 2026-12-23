//! The permanent loop's memory: a log of rounds, read before the next round.
//!
//! A round is one attempt at a better state representation. Every line records the attempt,
//! its number, the metric, the value, **what could be wrong with that metric**, and the
//! fingerprint of the corpus it was measured on. A round whose name and corpus are already in
//! the log is a repeat: it is counted and refused, because a loop that re-runs what it already
//! ran is not a loop, it is a spinner.
//!
//! The log lives outside the tree (`/workspace/ckpt/loop.log`, `ROUNDS_LOG` overrides it): the
//! user's rule is that no data sits in the repository, and a log is data. This module is the
//! code that reads and writes it, so the numbers come from a command in the tree.

use std::fs::{self, OpenOptions};
use std::io::Write;

fn log_path() -> String {
    std::env::var("ROUNDS_LOG").unwrap_or_else(|_| String::from("/workspace/ckpt/loop.log"))
}

fn field<'a>(args: &'a [String], name: &str) -> Option<&'a str> {
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).map(|s| s.as_str())
}

pub fn run(args: &[String]) -> i32 {
    match args.first().map(|s| s.as_str()) {
        Some("record") => record(&args[1..]),
        Some("list") | None => list(),
        Some(other) => {
            eprintln!("xtask loop: unknown subcommand {other}; use `list` or `record`");
            2
        }
    }
}

/// One recorded round, as read back from a line of the log.
struct Round {
    number: usize,
    name: String,
    metric: String,
    value: String,
    corpus: String,
    verdict: String,
}

/// A line the reader could not turn into a round, named with its line number and why.
///
/// It is not skipped quietly. A line that cannot be read used to vanish, so a log with two
/// attempts and one unreadable line printed `attempts 1 · accepted 1` - a number that is short
/// and looks right, which is the worst shape a number can have.
struct Unreadable {
    line: usize,
    why: String,
}

fn read() -> (Vec<Round>, Vec<Unreadable>) {
    let path = log_path();
    let mut out = Vec::new();
    let mut bad = Vec::new();
    let Ok(text) = fs::read_to_string(&path) else {
        return (out, bad);
    };
    for (i, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        // number | name | metric | value | corpus | verdict | can be wrong
        let parts: Vec<&str> = line.split(" | ").collect();
        if parts.len() < 7 {
            bad.push(Unreadable {
                line: i + 1,
                why: format!("{} field(s), a round has 7", parts.len()),
            });
            continue;
        }
        let number = match parts[0].trim().parse::<usize>() {
            Ok(n) => n,
            Err(_) => {
                bad.push(Unreadable {
                    line: i + 1,
                    why: format!("`{}` is not a round number", parts[0].trim()),
                });
                continue;
            }
        };
        out.push(Round {
            number,
            // copy at the boundary: a round outlives the log line it was read from
            name: String::from(parts[1]),
            metric: String::from(parts[2]),
            value: String::from(parts[3]),
            corpus: String::from(parts[4]),
            verdict: String::from(parts[5]),
        });
    }
    (out, bad)
}

/// The verdicts a round can carry. The first word is the verdict; anything after it is the
/// qualifier a rejection needs. Case is not a distinction: `Accepted` is `accepted`.
const VERDICTS: [&str; 3] = ["accepted", "rejected", "planned"];

/// The verdict's first word, lowercased, or `None` when it is not one of the three.
fn verdict_of(verdict: &str) -> Option<&'static str> {
    let word = verdict.split_whitespace().next().unwrap_or("").to_lowercase();
    VERDICTS.iter().find(|v| **v == word).copied()
}

fn list() -> i32 {
    let (rounds, bad) = read();
    // Verdicts carry a qualifier ("rejected - tautology"), so the counters read the first word.
    let accepted = rounds.iter().filter(|r| verdict_of(&r.verdict) == Some("accepted")).count();
    let rejected = rounds.iter().filter(|r| verdict_of(&r.verdict) == Some("rejected")).count();
    let planned = rounds.iter().filter(|r| verdict_of(&r.verdict) == Some("planned")).count();
    let unclassified = rounds.len() - accepted - rejected - planned;
    let mut names: Vec<(&str, &str)> = rounds.iter().map(|r| (r.name.as_str(), r.corpus.as_str())).collect();
    let before = names.len();
    names.sort_unstable();
    names.dedup();
    let repeats = before - names.len();
    println!("rounds: {} in {}", rounds.len(), log_path());
    println!(
        "attempts {} · accepted {} · rejected {} · planned {} · unreadable {} · repeats {} ({:.0}%)",
        rounds.len(),
        accepted,
        rejected,
        planned,
        bad.len(),
        repeats,
        if rounds.is_empty() { 0.0 } else { 100.0 * repeats as f64 / rounds.len() as f64 }
    );
    for b in &bad {
        eprintln!("rounds: line {} cannot be read as a round: {} - it is not counted as an attempt", b.line, b.why);
    }
    // The counters have to account for every attempt. A verdict nobody classified used to be
    // counted in `attempts` and in no column, so the line read as a total that was the sum of
    // nothing.
    if unclassified > 0 {
        eprintln!(
            "rounds: {unclassified} attempt(s) carry a verdict that is not one of {}; the counters do not add up to {}",
            VERDICTS.join(", "),
            rounds.len()
        );
        return 1;
    }
    for r in rounds.iter().rev().take(5) {
        println!("  #{} {} {} = {} on {} [{}]", r.number, r.name, r.metric, r.value, r.corpus, r.verdict);
    }
    if repeats > 0 {
        println!("xtask loop: the log holds a repeated attempt; the log is not being read before the round");
    }
    // A changed corpus between rounds makes the numbers incomparable, and that is a line in the
    // log, not a warning in somebody's head.
    let mut corpora: Vec<&str> = rounds
        .iter()
        .map(|r| r.corpus.as_str())
        .filter(|c| !c.starts_with("unrecorded"))
        .collect();
    corpora.sort_unstable();
    corpora.dedup();
    if corpora.len() > 1 {
        println!("data changed across rounds: {} different corpus fingerprints; the numbers are not comparable", corpora.len());
    }
    0
}

fn record(args: &[String]) -> i32 {
    let name = match field(args, "--name") {
        Some(v) => v,
        None => {
            eprintln!("xtask loop record: --name is required");
            return 2;
        }
    };
    let metric = field(args, "--metric").unwrap_or("agreement");
    let value = field(args, "--value").unwrap_or("?");
    let corpus = field(args, "--corpus-sha").unwrap_or("unrecorded");
    let verdict = field(args, "--verdict").unwrap_or("rejected");
    let can_be_wrong = match field(args, "--can-be-wrong") {
        Some(v) => v,
        None => {
            eprintln!("xtask loop record: --can-be-wrong is required: a metric that cannot say what could be wrong with it is not a measurement");
            return 2;
        }
    };
    let verdict_word = match verdict_of(verdict) {
        Some(v) => v,
        None => {
            eprintln!(
                "xtask loop record: --verdict `{verdict}` is not one of {}; a verdict outside the list is a round the counters cannot count",
                VERDICTS.join(", ")
            );
            return 2;
        }
    };
    let (rounds, bad) = read();
    if !bad.is_empty() {
        println!(
            "xtask loop: the log has {} line(s) this reader cannot parse; they are not attempts and a new round would be numbered past them",
            bad.len()
        );
    }
    if rounds.iter().any(|r| r.name == name && r.corpus == corpus) {
        println!("xtask loop: {name} on {corpus} is already recorded; a repeat is refused, start from its number");
        return 0;
    }
    let number = rounds.iter().map(|r| r.number).max().unwrap_or(0) + 1;
    let path = log_path();
    if let Some(dir) = std::path::Path::new(&path).parent() {
        let _ = fs::create_dir_all(dir);
    }
    let line = format!(
        "{number} | {name} | {metric} | {value} | {corpus} | {verdict_word} | {can_be_wrong}\n"
    );
    let mut f = match OpenOptions::new().create(true).append(true).open(&path) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("xtask loop record: cannot open {path}: {e}");
            return 1;
        }
    };
    if let Err(e) = f.write_all(line.as_bytes()) {
        eprintln!("xtask loop record: cannot write {path}: {e}");
        return 1;
    }
    println!("xtask loop: recorded round #{number} {name} {metric}={value} [{verdict_word}] on {corpus}");
    0
}
