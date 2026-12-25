//! Seven thousand two hundred calls of the flat reader, timed.
//!
//! The library's equations are lowered once, and then the reader is called on them the way the
//! search calls it: one call per point, no reuse between calls. The checksum is the sum of
//! every value read, so that a run before a change and a run after it can be compared and not
//! only timed.

use burhan::kernel::{Prop, Term};
use burhan::ops::{lower, run};

fn names_of(term: &Term, out: &mut Vec<String>) {
    match term {
        Term::Var(name) => {
            if !out.iter().any(|n| n == name.as_str()) {
                out.push(name.to_string());
            }
        }
        Term::Succ(inner) | Term::Neg(inner) => names_of(inner, out),
        Term::Sub(a, b) => {
            names_of(a, out);
            names_of(b, out);
        }
        Term::App(head, args) => {
            names_of(head, out);
            for arg in args {
                names_of(arg, out);
            }
        }
        Term::Lit(_) | Term::Name(_) | Term::Lam(..) => {}
    }
}

fn main() {
    let text = include_str!("../library.proofs");
    let mut cases: Vec<(Vec<burhan::ops::Op>, Vec<i128>)> = Vec::new();
    for entry in text.split("=== ").skip(1) {
        let Some(goal_line) = entry.lines().find(|l| l.starts_with("goal: ")) else {
            continue;
        };
        let script = format!("script 1\n{}\nsteps:\n  intros\n", goal_line);
        let Ok(script) = burhan::script::parse_text(&script) else {
            continue;
        };
        let mut sides: Vec<&Term> = Vec::new();
        let mut goal = &script.goal;
        loop {
            match goal {
                Prop::All(_, body) => goal = body,
                Prop::Imp(a, b) => {
                    if let Prop::Eq(x, _) = &**a {
                        sides.push(x);
                    }
                    goal = b;
                }
                _ => break,
            }
        }
        if let Prop::Eq(x, _) = goal {
            sides.push(x);
        }
        for side in sides {
            let mut names: Vec<String> = Vec::new();
            names_of(side, &mut names);
            let borrowed: Vec<&str> = names.iter().map(|n| n.as_str()).collect();
            let Some(ops) = lower(side, &borrowed) else {
                continue;
            };
            for seed in 0..8i128 {
                let point: Vec<i128> =
                    (0..names.len()).map(|at| (seed * 5 + at as i128) % 4).collect();
                cases.push((ops.clone(), point));
            }
        }
    }
    println!("cases {}", cases.len());
    let mut checksum: i128 = 0;
    let mut read = 0usize;
    let started = std::time::Instant::now();
    for call in 0..7_200usize {
        let (ops, point) = &cases[call % cases.len()];
        if let Some(value) = run(ops, point) {
            checksum = checksum.wrapping_add(value);
            read += 1;
        }
    }
    let elapsed = started.elapsed();
    println!(
        "7200 calls {} read {} checksum {} in {:.3} ms ({:.1} ns a call)",
        cases.len(),
        read,
        checksum,
        elapsed.as_secs_f64() * 1000.0,
        elapsed.as_secs_f64() * 1e9 / 7_200.0
    );
}
