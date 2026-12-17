//! The relation registry, re-run.
//!
//! `relations.proofs` is what the experimenter kept. This file holds it to three
//! things: the file is what a fresh run writes, every entry's script still closes
//! and costs what its own `state:` line says, and every entry obeys the decisions
//! the registry was built on - it saves at least one variable, it is stored once,
//! and it is not a statement the library already holds.

use burhan::experiment;
use burhan::kernel::{self, Env};

/// The registry as the tree carries it.
const STORED: &str = include_str!("../relations.proofs");

#[test]
fn the_file_is_what_a_fresh_run_writes() {
    let outcome = experiment::run();
    assert_eq!(
        outcome.registry(),
        STORED,
        "relations.proofs is not what the experimenter writes: run `cargo run -p burhan --bin burhan-experiment -- --write`"
    );
}

#[test]
fn every_stored_relation_closes_and_costs_what_it_says() {
    let entries = experiment::entries_in(STORED);
    assert!(!entries.is_empty(), "the registry is empty");
    let env = Env::nat();
    for entry in &entries {
        assert!(entry.closed(), "`{}`: the registry holds a relation that does not close", entry.name);
        let block = entry_text(&entry.name);
        let text: String = block
            .lines()
            .skip_while(|l| l.trim() != "script 1")
            .collect::<Vec<_>>()
            .join("\n");
        assert!(text.starts_with("script 1"), "`{}`: the entry carries no script", entry.name);
        let thm = kernel::run_script(&env, &text)
            .unwrap_or_else(|why| panic!("`{}`: the script does not close: {why}", entry.name));
        let stated = entry.state.clone();
        let steps = format!("steps={}", thm.steps());
        let aux = format!("aux_vars={}", thm.aux_vars());
        assert!(
            stated.contains(&steps) && stated.contains(&aux),
            "`{}`: the entry says `{stated}` and the kernel measures {steps} {aux}",
            entry.name
        );
    }
}

#[test]
fn every_stored_relation_saves_a_variable() {
    for entry in experiment::entries_in(STORED) {
        // The counts are on the entry's own `measure:` line, which the parser does
        // not keep, so the check reads the file's text.
        let block = entry_text(&entry.name);
        let measure = block
            .lines()
            .find(|l| l.starts_with("measure: "))
            .unwrap_or_else(|| panic!("`{}`: no `measure:` line", entry.name));
        let mut before = 0usize;
        let mut after = 0usize;
        for field in measure.trim_start_matches("measure: ").split(' ') {
            if let Some(n) = field.strip_prefix("before=") {
                before = n.parse().expect("a count");
            }
            if let Some(n) = field.strip_prefix("after=") {
                after = n.parse().expect("a count");
            }
        }
        assert!(
            after < before,
            "`{}`: before {before}, after {after}, and a relation that lowers nothing is not stored",
            entry.name
        );
    }
}

#[test]
fn the_registry_holds_one_direction_of_each_bridge() {
    let outcome = experiment::run();
    let mut pairs: Vec<(String, String)> = Vec::new();
    for relation in &outcome.kept {
        let pair = if relation.source <= relation.host {
            (relation.source.clone(), relation.host.clone())
        } else {
            (relation.host.clone(), relation.source.clone())
        };
        assert!(
            !pairs.contains(&pair),
            "`{}` and another entry are the same pair of objects in two directions",
            relation.name
        );
        pairs.push(pair);
    }
}

#[test]
fn a_renaming_never_lowers_the_count() {
    // The reason the class exists is that a bijection on the variables cannot change
    // how many there are. If a row labelled `renaming` ever carries two different
    // counts, the label is on the wrong candidate and the measure is being read
    // through something other than the statement.
    let outcome = experiment::run();
    let mut rows = 0usize;
    for tried in &outcome.tried {
        if tried.reason.word() == "renaming" {
            rows += 1;
            assert_eq!(
                tried.before, tried.after,
                "{} -> {} [{}] is called a renaming and its counts differ",
                tried.source, tried.host, tried.bind
            );
        }
    }
    assert!(rows > 0, "the run labelled nothing a renaming");
}

#[test]
fn a_capture_is_not_a_relation() {
    // `even_or_odd` is `forall n. (exists k. n = k + k) \/ ...`. Substituting
    // `n := k` there gives a statement whose `k` is the bound one, and before this
    // class existed the run measured that as a fall of one variable.
    let outcome = experiment::run();
    let captures: Vec<&experiment::Tried> = outcome
        .tried
        .iter()
        .filter(|t| t.reason.word() == "captures")
        .collect();
    assert!(!captures.is_empty(), "the run found no capture, and the library has one");
    for capture in captures {
        assert!(
            !outcome.kept.iter().any(|k| k.source == capture.source && k.host == capture.host),
            "`{}` captured a variable and a relation was kept from the same pair",
            capture.source
        );
    }
}

#[test]
fn the_run_tries_relations_it_cannot_keep() {
    let outcome = experiment::run();
    assert!(outcome.objects > 30, "the run read {} objects", outcome.objects);
    assert!(!outcome.tried.is_empty(), "nothing was tried and discarded, which cannot be a real run");
    let words: Vec<&str> = outcome.tried.iter().map(|t| t.reason.word()).collect();
    for word in ["renaming", "no-gain", "narrowed", "captures", "not-provable", "vacuous"] {
        assert!(words.contains(&word), "no candidate was discarded as `{word}`");
    }
}

/// One entry's text, from its `===` line to the next one.
fn entry_text(name: &str) -> String {
    let mut out = String::new();
    let mut inside = false;
    for line in STORED.lines() {
        if let Some(rest) = line.strip_prefix("=== ") {
            if inside {
                break;
            }
            inside = rest.trim() == name;
            continue;
        }
        if inside {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}
