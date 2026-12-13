//! How much of the tree's library the source language can already write.
//!
//! Run: cargo run -p burhan --example source-census
//!
//! The roadmap's third stage closes on a number: the census grows by theorems
//! that are written in a `.burhan` file instead of as a Rust function. This is
//! the measurement behind that number, taken on the library as it stands.
//!
//! It is a ceiling and not a plan. A theorem counts here when its statement can
//! be written in the source grammar at all - an equation between natural-number
//! terms, under `Nat` binders - and when `by auto` closes it. A theorem about a
//! quotient, a division with its remainder, or a list is out of the grammar
//! before the prover is asked, and the count says so in its own column rather
//! than hiding it in a failure.
use burhan::kernel::{Expr, Prop};
use burhan::prove::{check_module, Limits};

/// A kernel term in the source syntax, or nothing when the term has a shape the
/// source grammar does not write.
fn term(e: &Expr) -> Option<String> {
    match e {
        Expr::Var(v) => Some(v.clone()),
        Expr::Lit(n) => Some(n.to_string()),
        Expr::Add(a, b) => Some(format!("({} + {})", term(a)?, term(b)?)),
        Expr::Mul(a, b) => Some(format!("({} * {})", term(a)?, term(b)?)),
        Expr::Succ(a) => Some(format!("S({})", term(a)?)),
        Expr::App(_, _) | Expr::Apply(_, _) | Expr::Sym(_, _) => None,
    }
}

/// A kernel proposition as a source statement, with the binders it needs.
fn statement(p: &Prop) -> Option<(Vec<String>, String)> {
    match p {
        Prop::All(name, body) => {
            let (mut binders, text) = statement(body)?;
            binders.insert(0, name.clone());
            Some((binders, text))
        }
        Prop::Eq(a, b) => Some((Vec::new(), format!("{} = {}", term(a)?, term(b)?))),
        _ => {
            sigha_base::law!(catchall);
            None
        }
    }
}

fn main() {
    let mut written = 0usize;
    let mut solved = 0usize;
    let mut closed: Vec<String> = Vec::new();
    let mut unsolved: Vec<String> = Vec::new();
    let mut outside: Vec<String> = Vec::new();
    for (module, list) in burhan::catalogue::MODULES {
        let theorems = list().unwrap_or_else(|e| panic!("the {module} list builds: {e:?}"));
        for (name, theorem) in theorems {
            written += 1;
            let Some((binders, text)) = statement(theorem.concl()) else {
                outside.push(name.to_string());
                continue;
            };
            let mut free = burhan::peano::free_vars(theorem.concl());
            free.retain(|v| !binders.contains(v));
            let mut all = binders.clone();
            all.extend(free);
            let binder = if all.is_empty() {
                String::new()
            } else {
                format!("({} : Nat) ", all.join(" "))
            };
            let source = format!("burhan 1\ntheorem {name} {binder}: {text} := by auto");
            match check_module(&source, Limits::default()) {
                Ok(checked) if checked.outcomes.first().is_some_and(|o| o.solved()) => {
                    solved += 1;
                    closed.push(name.to_string());
                }
                Ok(_) => unsolved.push(name.to_string()),
                Err(error) => unsolved.push(format!("{name} ({})", error.message)),
            }
        }
    }
    println!("registered theorems: {written}");
    println!("outside the source grammar: {} {:?}", outside.len(), outside);
    println!("in the grammar, closed by `by auto`: {solved} {closed:?}");
    println!("in the grammar, not closed: {} {:?}", unsolved.len(), unsolved);
}
