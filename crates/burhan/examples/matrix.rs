//! The trust counter as a matrix: one row per library entry, one column per measure.
//!
//! `cargo run --release --example matrix` prints TSV to stdout. Nothing is written
//! into the tree: the point is that two runs, before and after a change, are the
//! same shape and can be put side by side, so a column shows where a regression
//! lands instead of one pinned total hiding it.
//!
//! The columns are the ones the counter already pins plus the one it does not.
//! `steps` is what `trust` pins, and `identity` closes a goal in one step whatever
//! the polynomial costs, so a step count on its own reads the most expensive proof
//! in the library as the cheapest. `reductions` is the work behind the steps, and
//! `operations` is the two together: a rule call is a step, and every reduction is
//! a rewrite the kernel performed to make that call possible.
//!
//! `goal_size` and `assumptions` are there because a statement that grows is a
//! cost the proof does not show: a goal with more nodes is a goal the next reader
//! pays for.
//!
//! THE LAST LINE IS ONE NUMBER: the sum of `aux_vars` and `operations` over every
//! entry. That is the number a change is judged by, and the rule is that a change
//! has to lower it. A change that lowers one column and raises another by the same
//! amount has not improved anything, and the one number says so by staying put.

use burhan::kernel::{run_script, Env};

const LIBRARY: &str = include_str!("../library.proofs");

struct Entry {
    name: String,
    script: String,
    layer: bool,
}

fn entries() -> Vec<Entry> {
    let mut out = Vec::new();
    let mut name: Option<String> = None;
    let mut body = String::new();
    for line in LIBRARY.lines() {
        if let Some(rest) = line.strip_prefix("=== ") {
            if let Some(n) = name.take() {
                out.push(finish(n, &body));
            }
            name = Some(rest.trim().to_string());
            body.clear();
        } else {
            body.push_str(line);
            body.push('\n');
        }
    }
    if let Some(n) = name {
        out.push(finish(n, &body));
    }
    out
}

/// The block's script: everything from `script 1`, cut at a trailing `source:`
/// paragraph, which is a justification and not a step.
fn finish(name: String, body: &str) -> Entry {
    let layer = body.lines().any(|l| l.trim() == "layer: on");
    let script = match body.find("script 1") {
        Some(i) => {
            let rest = &body[i..];
            match rest.find("\nsource:") {
                Some(j) => format!("{}\n", &rest[..j]),
                None => rest.to_string(),
            }
        }
        None => String::new(),
    };
    Entry { name, script, layer }
}

fn main() {
    println!("entry\tproved\tsteps\treductions\toperations\taux_vars\tgoal_size\tassumptions");
    let (mut proved, mut steps, mut reductions, mut aux) = (0usize, 0usize, 0usize, 0usize);
    for entry in entries() {
        let env = if entry.layer { Env::nat_with_layer() } else { Env::nat() };
        match run_script(&env, &entry.script) {
            Ok(t) => {
                proved += 1;
                steps += t.steps();
                reductions += t.reductions();
                aux += t.aux_vars();
                println!(
                    "{}\t1\t{}\t{}\t{}\t{}\t{}\t{}",
                    entry.name,
                    t.steps(),
                    t.reductions(),
                    t.steps() + t.reductions(),
                    t.aux_vars(),
                    t.goal_size(),
                    t.hyps().len()
                );
            }
            Err(e) => {
                println!("{}\t0\t0\t0\t0\t0\t0\t0", entry.name);
                eprintln!("matrix: {} refused: {}", entry.name, e);
            }
        }
    }
    eprintln!(
        "matrix: {proved} entries proved, steps {steps}, reductions {reductions}, \
         operations {}, aux_vars {aux}",
        steps + reductions
    );
    // One number, and it is the last line: variables plus operations.
    println!("{}", aux + steps + reductions);
}
