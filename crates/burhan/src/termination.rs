//! The two properties a clause table has to have before a normal form is a fact.
//!
//! `identity` concludes `a = b` when both sides reduce to the same term. That is sound
//! for a reason that does not need either check below: every clause is a definitional
//! equation, so every rewrite step replaces a term by an equal one, and whatever the
//! normaliser returns is equal to what it went in as. What the checks buy is the other
//! direction and the right to stop bounding the work:
//!
//! - **Descent** is why the reduction stops. Today a fuel bound stops it, and a bound
//!   that runs out is a refusal, which is a false negative: a deep proof is refused for
//!   being deep. A table whose every recursive call is on a strictly smaller argument
//!   does not need the bound.
//! - **Confluence** is why "same normal form" means "equal" and not "took the same
//!   route". Without it, two equal terms can stop at different normal forms and
//!   `identity` refuses a statement that is true, with a message that says the two
//!   sides are not one polynomial. That is not unsound; it is confidently wrong, which
//!   is the failure this tree has spent a day digging out.
//!
//! Nothing here checks the descent today - `FnDef::rec` names the primary parameter and
//! `matches` and `whnf` read the pattern list and nothing else - so a table that
//! descends on neither argument is refused by nothing in the kernel. These two
//! functions are that refusal, and they live outside `kernel.rs` because they only read
//! `Env::fns`, which is public.

use crate::kernel::{Env, Pat, Term};
use std::collections::BTreeMap;

/// The pattern vector of a clause, as terms: `Bind(v)` is the variable `v`, `Zero` is
/// `0`, and `Succ(k)` is `S(k)`. The two sides of a critical pair are unified in this
/// language, which is the whole of what a clause matches on.
fn pattern_terms(pats: &[Pat]) -> Vec<Term> {
    pats.iter()
        .map(|p| match p {
            Pat::Bind(v) => Term::var(v),
            Pat::Zero => Term::lit(0),
            Pat::Succ(k) => Term::succ(Term::var(k)),
        })
        .collect()
}

/// What a clause binds, as a substitution: a name matched by `Bind` stands for itself,
/// and a name under a `Succ` stands for itself too - the substitution that matters is
/// the one unification adds on top.
fn clause_bindings(pats: &[Pat]) -> BTreeMap<String, Term> {
    let mut out = BTreeMap::new();
    for p in pats {
        match p {
            Pat::Bind(v) => {
                out.insert(v.clone(), Term::var(v));
            }
            Pat::Succ(k) => {
                out.insert(k.clone(), Term::var(k));
            }
            Pat::Zero => {}
        }
    }
    out
}

/// First-order unification over the pattern language. `true` when the two terms have a
/// common instance, with `sub` extended by what it took.
fn unify(a: &Term, b: &Term, sub: &mut BTreeMap<String, Term>) -> bool {
    let a = resolve(a, sub);
    let b = resolve(b, sub);
    match (&a, &b) {
        (Term::Var(x), Term::Var(y)) if x == y => true,
        (Term::Var(x), other) | (other, Term::Var(x)) => {
            if occurs(x, other) {
                return false;
            }
            sub.insert(x.clone(), other.clone());
            true
        }
        (Term::Lit(x), Term::Lit(y)) => x == y,
        (Term::Name(x), Term::Name(y)) => x == y,
        (Term::Succ(x), Term::Succ(y)) => unify(x, y, sub),
        (Term::App(f, xs), Term::App(g, ys)) => {
            f == g && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| unify(x, y, sub))
        }
        _ => false,
    }
}

/// A term with the substitution applied as far as it goes.
fn resolve(t: &Term, sub: &BTreeMap<String, Term>) -> Term {
    match t {
        Term::Var(n) => match sub.get(n) {
            Some(bound) => resolve(bound, sub),
            None => t.clone(),
        },
        Term::Succ(x) => Term::succ(resolve(x, sub)),
        Term::App(f, xs) => {
            let head = resolve(f, sub);
            let args: Vec<Term> = xs.iter().map(|a| resolve(a, sub)).collect();
            Term::App(Box::new(head), args)
        }
        _ => t.clone(),
    }
}

fn occurs(name: &str, t: &Term) -> bool {
    match t {
        Term::Var(n) => n == name,
        Term::Succ(x) => occurs(name, x),
        Term::App(f, xs) => occurs(name, f) || xs.iter().any(|a| occurs(name, a)),
        _ => false,
    }
}

/// Every recursive call in every table descends: at least one argument is a strict
/// subterm of the pattern in that position, and none is larger.
///
/// "Strict subterm" is the only thing a clause can promise: a name bound under a `Succ`
/// is one constructor smaller than the pattern it was matched against, and a name bound
/// by `Bind` is the pattern itself. A recursive call that passes anything else - a
/// rebuilt term, a call to another function - is not a descent this check can see, and
/// it refuses rather than guessing.
pub fn descends(env: &Env) -> Result<(), String> {
    for (name, def) in &env.fns {
        for (index, clause) in def.clauses.iter().enumerate() {
            let smaller = smaller_positions(&clause.pats);
            let mut calls = 0usize;
            let mut bad: Vec<String> = Vec::new();
            walk_calls(&clause.body, name, &mut |args: &[Term]| {
                calls += 1;
                let mut one_strictly = false;
                for (position, arg) in args.iter().enumerate() {
                    let pattern = clause.pats.get(position);
                    let bound_smaller = match (arg, pattern) {
                        (Term::Var(v), Some(Pat::Succ(k))) if v == k => true,
                        (Term::Var(v), Some(Pat::Bind(w))) if v == w => false,
                        _ => false,
                    };
                    if bound_smaller && smaller.contains(&position) {
                        one_strictly = true;
                    } else if !matches!((arg, pattern), (Term::Var(v), Some(Pat::Bind(w))) if v == w)
                        && !bound_smaller
                    {
                        bad.push(format!(
                            "argument {} is {} and the pattern there is {:?}",
                            position + 1,
                            crate::artifact::show_term(arg),
                            pattern
                        ));
                    }
                }
                if !one_strictly && bad.is_empty() {
                    bad.push("no argument is strictly smaller than the pattern".to_string());
                }
            });
            if calls > 0 && !bad.is_empty() {
                return Err(format!(
                    "{name}: clause {} does not descend: {}",
                    index + 1,
                    bad.join("; ")
                ));
            }
        }
    }
    Ok(())
}

/// The positions where a clause matches on a `Succ`, which are the positions a recursive
/// call can be strictly smaller at.
fn smaller_positions(pats: &[Pat]) -> Vec<usize> {
    pats.iter()
        .enumerate()
        .filter(|(_, p)| matches!(p, Pat::Succ(_)))
        .map(|(i, _)| i)
        .collect()
}

fn walk_calls(body: &Term, name: &str, f: &mut impl FnMut(&[Term])) {
    match body {
        Term::App(head, args) => {
            if matches!(head.as_ref(), Term::Name(n) if n == name) {
                f(args);
            }
            walk_calls(head, name, f);
            for a in args {
                walk_calls(a, name, f);
            }
        }
        Term::Succ(x) => walk_calls(x, name, f),
        _ => {}
    }
}

/// Every critical pair joins.
///
/// Two clauses of one function are a critical pair when their patterns unify: there is
/// an argument vector both can match, and then the table rewrites that term two ways.
/// The table is confluent when the two results have a common reduct, which for this
/// clause language is checked by reducing both to normal form and comparing.
pub fn confluent(env: &Env) -> Result<(), String> {
    for (name, def) in &env.fns {
        let patterns: Vec<Vec<Term>> = def
            .clauses
            .iter()
            .map(|c| pattern_terms(&c.pats))
            .collect();
        for i in 0..def.clauses.len() {
            for j in (i + 1)..def.clauses.len() {
                if patterns[i].len() != patterns[j].len() {
                    continue;
                }
                let mut sub: BTreeMap<String, Term> = BTreeMap::new();
                if !patterns[i]
                    .iter()
                    .zip(&patterns[j])
                    .all(|(a, b)| unify(a, b, &mut sub))
                {
                    continue;
                }
                let left = instantiate(&def.clauses[i].pats, &def.clauses[i].body, &sub);
                let right = instantiate(&def.clauses[j].pats, &def.clauses[j].body, &sub);
                let ln = env.normal(&left).map_err(|e| format!("{name}: {e:?}"))?.0;
                let rn = env.normal(&right).map_err(|e| format!("{name}: {e:?}"))?.0;
                if ln != rn {
                    return Err(format!(
                        "{name}: clauses {} and {} do not join at {}: {} against {}",
                        i + 1,
                        j + 1,
                        sub.iter()
                            .map(|(k, v)| format!("{k} = {}", crate::artifact::show_term(v)))
                            .collect::<Vec<_>>()
                            .join(", "),
                        crate::artifact::show_term(&ln),
                        crate::artifact::show_term(&rn)
                    ));
                }
            }
        }
    }
    Ok(())
}

/// A clause body at the overlap the unifier found.
fn instantiate(pats: &[Pat], body: &Term, sub: &BTreeMap<String, Term>) -> Term {
    let mut bindings = clause_bindings(pats);
    for (_k, v) in &mut bindings {
        *v = resolve(v, sub);
    }
    crate::kernel::subst_term(body, &bindings)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{Clause, Env, FnDef};

    /// The table the descent check refuses: a recursive call on the argument it was
    /// given, so nothing is smaller than the pattern and the reduction would not stop.
    fn no_descent() -> Env {
        let mut env = Env::default();
        env.fns.insert(
            "loop".to_string(),
            FnDef {
                params: vec!["n".into()],
                rec: 0,
                clauses: vec![Clause {
                    pats: vec![Pat::Bind("n".into())],
                    body: Term::call("loop", vec![Term::var("n")]),
                }],
            },
        );
        env
    }

    /// The table the confluence check refuses: terminating, and the two clauses
    /// disagree at the vector both match. `f(m, 0)` and `f(0, n)` overlap at
    /// `f(0, 0)`, which rewrites to `0` one way and `1` the other.
    fn terminating_not_confluent() -> Env {
        let mut env = Env::default();
        env.fns.insert(
            "f".to_string(),
            FnDef {
                params: vec!["m".into(), "n".into()],
                rec: 0,
                clauses: vec![
                    Clause {
                        pats: vec![Pat::Bind("m".into()), Pat::Zero],
                        body: Term::lit(0),
                    },
                    Clause {
                        pats: vec![Pat::Zero, Pat::Bind("n".into())],
                        body: Term::lit(1),
                    },
                ],
            },
        );
        env
    }

    #[test]
    fn the_natural_tables_descend() {
        assert_eq!(descends(&Env::nat()), Ok(()));
    }

    #[test]
    fn a_recursive_call_on_the_same_argument_is_refused() {
        let error = descends(&no_descent()).expect_err("nothing is smaller");
        assert!(error.contains("does not descend"), "{error}");
    }

    #[test]
    fn the_natural_tables_are_confluent() {
        assert_eq!(confluent(&Env::nat()), Ok(()));
    }

    #[test]
    fn a_terminating_table_that_does_not_join_is_refused() {
        assert!(descends(&terminating_not_confluent()).is_ok(), "it terminates");
        let error = confluent(&terminating_not_confluent()).expect_err("the overlap disagrees");
        assert!(error.contains("do not join"), "{error}");
    }
}
