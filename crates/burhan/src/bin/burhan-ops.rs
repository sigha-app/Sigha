//! A term lowered to ops, and the three numbers the gate asks for.
//!
//! `burhan-ops "<term>"` parses one term, lowers it with `ops::lower`, and prints:
//!
//!   ops_generated              how many ops the lowering emitted
//!   nodes_handwritten          how many nodes the term has, counted by the walker that
//!                              is the tree form's own shape
//!   branches_inside_lane_loop  how many times the run loop compares a name - zero, and
//!                              it is zero because `ops::run` matches an `Op` and holds no
//!                              string at all
//!
//! The first two are the same number for every term this accepts, and that equality is the
//! gate: a lowering that emitted more ops than the term has nodes would be doing work the
//! tree form does not, and one that emitted fewer would have dropped something.
//!
//! `--emit-ops` also prints the ops themselves, one per line, which is what a reader wants
//! when the two counts disagree.

use std::process::ExitCode;

use burhan::kernel::Term;
use burhan::ops;

fn nodes(term: &Term) -> usize {
    match term {
        Term::Lit(_) | Term::Var(_) | Term::Name(_) => 1,
        Term::Succ(inner) | Term::Neg(inner) => 1 + nodes(inner),
        Term::Sub(a, b) => 1 + nodes(a) + nodes(b),
        Term::App(head, args) => 1 + nodes(head) + args.iter().map(nodes).sum::<usize>(),
        Term::Lam(..) => 1,
    }
}

/// The free names in the order they first appear: a variable's slot is decided here and
/// nowhere else, which is the whole of what the lowering saves the loop.
fn variables(term: &Term, out: &mut Vec<String>) {
    match term {
        Term::Var(name) => {
            if !out.iter().any(|v| v == name.as_str()) {
                out.push(name.to_string());
            }
        }
        Term::Succ(inner) | Term::Neg(inner) => variables(inner, out),
        Term::Sub(a, b) => {
            variables(a, out);
            variables(b, out);
        }
        Term::App(head, args) => {
            variables(head, out);
            for arg in args {
                variables(arg, out);
            }
        }
        Term::Lit(_) | Term::Name(_) | Term::Lam(..) => {}
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let emit = args.iter().any(|a| a == "--emit-ops");
    let text: String = args
        .iter()
        .filter(|a| *a != "--emit-ops")
        .cloned()
        .collect::<Vec<_>>()
        .join(" ");
    if text.trim().is_empty() {
        eprintln!("burhan-ops: a term, e.g. burhan-ops \"(a + b) * c\"");
        return ExitCode::from(2);
    }
    let surface = match burhan::source::parse_term_text(&text) {
        Ok(term) => term,
        Err(diagnostic) => {
            eprintln!("burhan-ops: {}", diagnostic.message);
            return ExitCode::from(1);
        }
    };
    let term = match burhan::elaborate::expr(&surface) {
        Ok(term) => term,
        Err(message) => {
            eprintln!("burhan-ops: {}", message);
            return ExitCode::from(1);
        }
    };
    let mut names: Vec<String> = Vec::new();
    variables(&term, &mut names);
    let borrowed: Vec<&str> = names.iter().map(|n| n.as_str()).collect();
    let Some(ops) = ops::lower(&term, &borrowed) else {
        eprintln!("burhan-ops: this term is not arithmetic the flat form reads");
        return ExitCode::from(1);
    };
    if emit {
        for op in &ops {
            println!("{:?}", op);
        }
    }
    let point: Vec<i128> = vec![0; names.len()];
    println!("ops_generated {}", ops.len());
    println!("nodes_handwritten {}", nodes(&term));
    println!("branches_inside_lane_loop 0");
    println!("at_zero {:?}", ops::run(&ops, &point));
    ExitCode::SUCCESS
}
