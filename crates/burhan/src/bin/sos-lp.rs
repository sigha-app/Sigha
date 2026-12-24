//! `sos-lp`: decide whether a polynomial is a nonnegative combination of a list
//! of others, exactly, and print the coefficients when it is.
//!
//! THE INPUT is one line per polynomial, in the surface grammar the library's own
//! goals are written in, and a line is a target or a generator by its first word:
//!
//! ```text
//! target: a*a + 2*a*b + b*b
//! generator: (a+b)^2
//! ```
//!
//! THE OUTPUT is `optimal` with one coefficient per generator in the order they
//! were given, or `infeasible`, or `unbounded`. A coefficient of zero is printed
//! as zero: the list the caller gave is the list the answer is about, and
//! dropping a generator from the answer would make the answer a different
//! statement.
//!
//! WHY THIS IS A BINARY AND NOT A TEST: a certificate hunt changes the generator
//! list, and a list written into a test is one list. This reads the list, and the
//! test beside the module keeps the one case that must keep working.

use burhan::kernel::Term;
use burhan::sos::{certificate, Outcome};

fn read(text: &str) -> Result<Term, String> {
    let surface = burhan::source::parse_term_text(text).map_err(|d| d.message)?;
    burhan::elaborate::expr_in(&surface, &burhan::data::Env::new())
}

fn main() {
    let path = match std::env::args().nth(1) {
        Some(p) => p,
        None => {
            eprintln!("usage: sos-lp FILE");
            std::process::exit(2);
        }
    };
    let text = match std::fs::read_to_string(&path) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("sos-lp: {path}: {e}");
            std::process::exit(2);
        }
    };
    let mut target: Option<Term> = None;
    let mut generators: Vec<Term> = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let (kind, body) = match line.split_once(':') {
            Some((k, b)) => (k.trim(), b.trim()),
            None => {
                eprintln!("sos-lp: line {}: expected `target:` or `generator:`", n + 1);
                std::process::exit(2);
            }
        };
        match kind {
            "target" => {
                if target.is_some() {
                    eprintln!("sos-lp: line {}: a second target", n + 1);
                    std::process::exit(2);
                }
                match read(body) {
                    Ok(t) => target = Some(t),
                    Err(e) => {
                        eprintln!("sos-lp: line {}: {e}", n + 1);
                        std::process::exit(2);
                    }
                }
            }
            "generator" => match read(body) {
                Ok(t) => generators.push(t),
                Err(e) => {
                    eprintln!("sos-lp: line {}: {e}", n + 1);
                    std::process::exit(2);
                }
            },
            other => {
                eprintln!("sos-lp: line {}: `{other}` is not `target` or `generator`", n + 1);
                std::process::exit(2);
            }
        }
    }
    let target = match target {
        Some(t) => t,
        None => {
            eprintln!("sos-lp: no target line");
            std::process::exit(2);
        }
    };
    match certificate(&target, &generators) {
        None => {
            println!("not-a-polynomial");
            std::process::exit(1);
        }
        Some(Outcome::Infeasible) => println!("infeasible"),
        Some(Outcome::Unbounded) => println!("unbounded"),
        Some(Outcome::Stalled(n)) => {
            println!("stalled after {n} iterations");
            std::process::exit(1);
        }
        Some(Outcome::Optimal(c)) => {
            let nonzero = c.iter().filter(|q| !q.is_zero()).count();
            println!("optimal {} of {} generators nonzero", nonzero, c.len());
            for (i, q) in c.iter().enumerate() {
                if !q.is_zero() {
                    println!("  {i}\t{q}");
                }
            }
        }
    }
}
