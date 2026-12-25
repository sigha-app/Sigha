//! Critical pairs: the check that keeps a clause table a definition.
//!
//! A table answers a term with the first clause whose patterns match. That is only
//! a definition if every clause that could answer gives the same answer: two
//! clauses that both match and disagree make the ORDER the definition, and the one
//! that is not first is dead weight that reads as if it were a rule.
//!
//! `mod2` was that shape. Its second clause was `S(k) -> 1`, which matches every
//! successor and not only `S(0)`, so `mod2(S(S(j)))` had two answers - `mod2(j)` by
//! the first clause and `1` by the second - and the first one won by position. The
//! table then proved `forall x. mod2(S(x)) = 1`, which is false at `x = 1`.
//!
//! THE TEST IS A CRITICAL PAIR AND NOT A DISJOINTNESS RULE. `add` overlaps on
//! purpose: `add(0, S j)` matches the clause that recurses on the second argument
//! and the clause that answers `0 + n = n`, and it is still addition because both
//! answers reduce to `S j`. Refusing the overlap would refuse `add`. What matters is
//! that the two answers MEET, which is what this module computes: unify the two
//! pattern lists, take each body at the unifier, reduce both, compare.
//!
//! A pair that disagrees is a table whose order decides a value. A pair that runs
//! past the reduction budget is a table that does not terminate at its own overlap.

use std::collections::BTreeMap;

use crate::kernel::{subst_term, Env, FnDef, Pat, Term};

/// What the two paths of a critical pair do.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Meeting {
    /// Both bodies reduce to the same term: the two clauses agree wherever they
    /// both apply, and the order of the table decides nothing.
    Join,
    /// Both bodies reduce, and one of them is a value while the other is not: the
    /// two paths cannot both be right, because one of them has stopped short.
    Disagree,
    /// Both bodies are stuck on the same variable and they are not the same term.
    /// Neither path has stopped short of a value, so nothing here says a table is
    /// wrong; it says the overlap is not decidable at the open term, and the
    /// numeral is where it is decided.
    Open,
    /// A side ran past the reduction budget.
    Loops,
}

/// Two clauses of one definition that can both answer one term, and what each of
/// them answers there.
#[derive(Clone, Debug)]
pub struct CriticalPair {
    pub function: String,
    pub left_clause: usize,
    pub right_clause: usize,
    pub left: Term,
    pub right: Term,
    pub meeting: Meeting,
}

/// Every critical pair in the environment, in definition order.
pub fn critical_pairs(env: &Env) -> Vec<CriticalPair> {
    let mut out = Vec::new();
    for (name, def) in env.fns() {
        for i in 0..def.clauses.len() {
            for j in (i + 1)..def.clauses.len() {
                if let Some(pair) = one(env, name, def, i, j) {
                    out.push(pair);
                }
            }
        }
    }
    out
}

/// The pairs that refuse a definition: one path reached a value and the other
/// contradicts it, or a path did not terminate.
///
/// `Open` is not here. Two bodies stuck on a variable in two shapes are two true
/// equations whose order decides which one is used, which is a loss of determinism
/// and not a false statement - `mul(S k, S j)` is that shape, and `mul` is correct at
/// every numeral. Those are counted by `open_pairs`.
pub fn disagreements(env: &Env) -> Vec<CriticalPair> {
    critical_pairs(env)
        .into_iter()
        .filter(|p| matches!(p.meeting, Meeting::Disagree | Meeting::Loops))
        .collect()
}

/// The pairs whose two paths are both stuck and do not have the same shape: the
/// definitions whose behaviour at an open term depends on clause order.
pub fn open_pairs(env: &Env) -> Vec<CriticalPair> {
    critical_pairs(env)
        .into_iter()
        .filter(|p| p.meeting == Meeting::Open)
        .collect()
}

/// Per definition: how many of its critical pairs join, how many disagree, and how
/// many are open. Definitions with no critical pair at all are not listed.
pub fn summary(env: &Env) -> BTreeMap<String, (usize, usize, usize)> {
    let mut out = BTreeMap::new();
    for p in critical_pairs(env) {
        let row = out.entry(p.function.clone()).or_insert((0, 0, 0));
        match p.meeting {
            Meeting::Join => row.0 += 1,
            Meeting::Disagree | Meeting::Loops => row.1 += 1,
            Meeting::Open => row.2 += 1,
        }
    }
    out
}

fn one(env: &Env, name: &str, def: &FnDef, i: usize, j: usize) -> Option<CriticalPair> {
    let (ci, cj) = (&def.clauses[i], &def.clauses[j]);
    if ci.pats.len() != cj.pats.len() {
        return None;
    }
    let mut sub = BTreeMap::new();
    for (pa, pb) in ci.pats.iter().zip(&cj.pats) {
        let ta = rename(&pat_term(pa), i);
        let tb = rename(&pat_term(pb), j);
        if !unify(&ta, &tb, &mut sub) {
            return None;
        }
    }
    let left = subst_term(&rename(&ci.body, i), &sub);
    let right = subst_term(&rename(&cj.body, j), &sub);
    let meeting = match (env.normal(&left), env.normal(&right)) {
        (Ok((a, _)), Ok((b, _))) => {
            if a == b {
                Meeting::Join
            } else if is_value(&a) || is_value(&b) {
                Meeting::Disagree
            } else {
                Meeting::Open
            }
        }
        _ => Meeting::Loops,
    };
    Some(CriticalPair {
        function: name.to_string(),
        left_clause: i,
        right_clause: j,
        left,
        right,
        meeting,
    })
}

/// Whether a term is a numeral: the shape a table has to reach.
fn is_value(t: &Term) -> bool {
    match t {
        Term::Lit(_) => true,
        Term::Succ(x) => is_value(x),
        _ => false,
    }
}

/// A pattern as a term: `Bind(n)` is the variable `n`, `Zero` is zero, and the two
/// successor patterns are the successors they stand for.
fn pat_term(p: &Pat) -> Term {
    match p {
        Pat::Bind(n) => Term::var(n),
        Pat::Zero => Term::zero(),
        Pat::Succ(inner) => Term::succ(pat_term(inner)),
        Pat::SuccN(n, k) => {
            let mut t = Term::var(k);
            for _ in 0..*n {
                t = Term::succ(t);
            }
            t
        }
    }
}

/// The clause's own variables, moved out of the way so two clauses of one definition
/// that both spell a variable `k` do not meet by accident.
fn rename(t: &Term, tag: usize) -> Term {
    match t {
        Term::Var(n) => Term::var(&format!("c{tag}_{}", n.as_str())),
        Term::Lit(v) => Term::Lit(*v),
        Term::Name(n) => Term::Name(*n),
        Term::App(h, a) => Term::App(
            Box::new(rename(h, tag)),
            a.iter().map(|x| rename(x, tag)).collect(),
        ),
        Term::Succ(x) => Term::succ(rename(x, tag)),
        Term::Neg(x) => Term::Neg(Box::new(rename(x, tag))),
        Term::Sub(x, y) => Term::Sub(Box::new(rename(x, tag)), Box::new(rename(y, tag))),
        Term::Lam(n, x) => Term::Lam(*n, Box::new(rename(x, tag))),
    }
}

fn resolve(t: &Term, sub: &BTreeMap<String, Term>) -> Term {
    match t {
        Term::Var(n) => match sub.get(n.as_str()) {
            Some(bound) => resolve(bound, sub),
            None => t.clone(),
        },
        _ => t.clone(),
    }
}

fn occurs(name: &str, t: &Term) -> bool {
    match t {
        Term::Var(n) => n.as_str() == name,
        Term::Lit(_) | Term::Name(_) => false,
        Term::App(h, a) => occurs(name, h) || a.iter().any(|x| occurs(name, x)),
        Term::Succ(x) | Term::Neg(x) => occurs(name, x),
        Term::Sub(x, y) => occurs(name, x) || occurs(name, y),
        Term::Lam(_, x) => occurs(name, x),
    }
}

fn unify(a: &Term, b: &Term, sub: &mut BTreeMap<String, Term>) -> bool {
    let a = resolve(a, sub);
    let b = resolve(b, sub);
    match (&a, &b) {
        (Term::Var(x), Term::Var(y)) if x == y => true,
        (Term::Var(x), t) => {
            if occurs(x.as_str(), t) {
                return false;
            }
            sub.insert(x.as_str().to_string(), t.clone());
            true
        }
        (t, Term::Var(y)) => {
            if occurs(y.as_str(), t) {
                return false;
            }
            sub.insert(y.as_str().to_string(), t.clone());
            true
        }
        (Term::Lit(x), Term::Lit(y)) => x == y,
        (Term::Name(x), Term::Name(y)) => x == y,
        (Term::Succ(x), Term::Succ(y)) => unify(x, y, sub),
        (Term::Neg(x), Term::Neg(y)) => unify(x, y, sub),
        (Term::Sub(x, y), Term::Sub(p, q)) => unify(x, p, sub) && unify(y, q, sub),
        (Term::App(h, a), Term::App(h2, a2)) => {
            a.len() == a2.len()
                && unify(h, h2, sub)
                && a.iter().zip(a2).all(|(x, y)| unify(x, y, sub))
        }
        _ => false,
    }
}
