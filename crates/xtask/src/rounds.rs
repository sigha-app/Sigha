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
    std::env::var("ROUNDS_LOG").unwrap_or_else(|_| "/workspace/ckpt/loop.log".to_string())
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

fn read() -> Vec<Round> {
    let path = log_path();
    let mut out = Vec::new();
    let Ok(text) = fs::read_to_string(&path) else {
        return out;
    };
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        // number | name | metric | value | corpus | verdict | can be wrong
        let parts: Vec<&str> = line.split(" | ").collect();
        if parts.len() < 7 {
            continue;
        }
        out.push(Round {
            number: parts[0].trim().parse().unwrap_or(0),
            name: parts[1].to_string(),
            metric: parts[2].to_string(),
            value: parts[3].to_string(),
            corpus: parts[4].to_string(),
            verdict: parts[5].to_string(),
        });
    }
    out
}

fn list() -> i32 {
    let rounds = read();
    // Verdicts carry a qualifier ("rejected - tautology"), so the counters read the first word.
    let accepted = rounds.iter().filter(|r| r.verdict.starts_with("accepted")).count();
    let rejected = rounds.iter().filter(|r| r.verdict.starts_with("rejected")).count();
    let planned = rounds.iter().filter(|r| r.verdict.starts_with("planned")).count();
    let mut names: Vec<(&str, &str)> = rounds.iter().map(|r| (r.name.as_str(), r.corpus.as_str())).collect();
    let before = names.len();
    names.sort_unstable();
    names.dedup();
    let repeats = before - names.len();
    println!("rounds: {} in {}", rounds.len(), log_path());
    println!(
        "attempts {} · accepted {} · rejected {} · planned {} · repeats {} ({:.0}%)",
        rounds.len(),
        accepted,
        rejected,
        planned,
        repeats,
        if rounds.is_empty() { 0.0 } else { 100.0 * repeats as f64 / rounds.len() as f64 }
    );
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
    let rounds = read();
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
        "{number} | {name} | {metric} | {value} | {corpus} | {verdict} | {can_be_wrong}\n"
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
    println!("xtask loop: recorded round #{number} {name} {metric}={value} [{verdict}] on {corpus}");
    0
}
