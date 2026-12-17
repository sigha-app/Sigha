//! Closing an `Le` goal from the registered rules, the context, and the tensor.
//!
//! The rules are the registered theorems whose statement, once its hypotheses are
//! discharged by `imp_intro` and its free names bound by `all_intro`, has an `Le`
//! head. A rule is applied by matching its head against the goal's two endpoints,
//! then fixing whatever the head leaves free: a name that the premises carry is
//! fixed by the hypothesis the premise matches, and only then by the goal's own
//! subterms. Depth is bounded, the number of bindings tried is bounded, and a
//! kernel `Mismatch` rejects that binding and moves on; it never ends the search.
//!
//! **The witness is decided by value, and the statement is rebuilt literally.** Two
//! witnesses that are one polynomial (`0 + c` and `c`) are the same inequality, and
//! `t2::identity` is what says so. A proof found that way states the rule's witness,
//! not the goal's, so it is carried to the goal through `le_elim`, `add_congr`,
//! `trans` and `le_intro`: what comes back states the goal's witness exactly, or
//! nothing comes back.
//!
//! **A hypothesis is a premise, not a fact.** A goal whose statement has hypotheses
//! is closed with those hypotheses in the context: a subgoal that matches one of them
//! is that hypothesis, and the hypotheses a proof leans on are discharged by
//! `imp_intro` on the way out. A hypothesis the proof does not lean on cannot be
//! discharged, and such a proof is refused rather than counted.
//!
//! **Rewriting is bounded.** When the tensor does not see the two witnesses as one
//! polynomial, a context equation is applied to one place in the witness and the
//! search is tried again, at most `budget` times per goal.
#![allow(dead_code)]

use crate::kernel::{self, Error, Term, Prop, Thm};
use crate::recorder::{all_elim, all_intro, imp_elim, imp_intro};
use crate::t2;
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts};
use std::collections::HashMap;
use std::sync::OnceLock;

/// How far the search may go: the depth of rule nesting, the rewrites per goal, and
/// the number of bindings tried before the search gives up.
#[derive(Debug, Clone, Copy)]
pub struct Limits {
    pub depth: usize,
    pub budget: usize,
    pub ceiling: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Limits { depth: 3, budget: 2, ceiling: 20_000 }
    }
}

/// What one close cost.
#[derive(Debug, Clone, Copy, Default)]
pub struct Cost {
    pub tries: usize,
    pub rejects: usize,
    pub rewrites: usize,
    pub premise_bound: usize,
}




struct Ctx<'a> {
    hyps: &'a [Prop],
    /// The part of the context the search may read for terms, for premise matching and
    /// for rewriting. It grows one item at a time.
    consulted: &'a [Prop],
    facts: &'a [Thm],
    limits: Limits,
    cost: Cost,
    path: Vec<String>,
}





pub(crate) fn head(p: &Prop) -> (Vec<String>, Vec<Prop>, Prop) {
    let mut vars = Vec::new();
    let mut body = p.clone();
    while let Prop::All(n, inner) = body {
        vars.push(n);
        body = *inner;
    }
    let mut ants = Vec::new();
    while let Prop::Imp(a, b) = body {
        ants.push(*a);
        body = *b;
    }
    (vars, ants, body)
}

pub(crate) fn peel(p: &Prop) -> (Vec<String>, Vec<Prop>, Prop) {
    let mut vars = Vec::new();
    let mut body = p.clone();
    while let Prop::All(n, inner) = body {
        vars.push(n);
        body = *inner;
    }
    let mut hyps = Vec::new();
    while let Prop::Imp(a, b) = body {
        hyps.push(*a);
        body = *b;
    }
    (vars, hyps, body)
}

pub(crate) fn unify(p: &Term, s: &Term, b: &mut HashMap<String, Term>) -> bool {
    match p {
        Term::Var(name) => match b.get(name) {
            Some(bound) => bound == s,
            None => {
                b.insert(name.clone(), s.clone());
                true
            }
        },
        Term::Lit(c) => matches!(s, Term::Lit(d) if c == d),
        _ if add_parts(p).is_some() => {
            let (x, y) = add_parts(p).unwrap();
            add_parts(s).map(|(u, v)| unify(x, u, b) && unify(y, v, b)).unwrap_or(false)
        }
        _ if mul_parts(p).is_some() => {
            let (x, y) = mul_parts(p).unwrap();
            mul_parts(s).map(|(u, v)| unify(x, u, b) && unify(y, v, b)).unwrap_or(false)
        }
        Term::Succ(x) => matches!(s, Term::Succ(u) if unify(x, u, b)),
        _ => p == s,
    }
}

pub(crate) fn unify_prop(pat: &Prop, hyp: &Prop, b: &mut HashMap<String, Term>) -> bool {
    match (pat, hyp) {
        (Prop::Le(a, c, k), Prop::Le(d, e, l)) => unify(a, d, b) && unify(c, e, b) && unify(k, l, b),
        (Prop::Eq(a, c), Prop::Eq(d, e)) => unify(a, d, b) && unify(c, e, b),
        (Prop::And(a, c), Prop::And(d, e)) => unify_prop(a, d, b) && unify_prop(c, e, b),
        _ => false,
    }
}

/// One simultaneous substitution. Applying `kernel::subst` once per name is not the
/// same function: the order a map is walked then decides whether a name that appears
/// inside another name's binding is replaced once or twice, so the same map gave
/// different subgoals in different runs. This walks the term once.
fn subst_expr(e: &Term, m: &HashMap<String, Term>) -> Term {
    match e {
        Term::Var(n) => m.get(n).cloned().unwrap_or_else(|| e.clone()),
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); Term::add(subst_expr(a, m), subst_expr(b, m)) },
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); Term::mul(subst_expr(a, m), subst_expr(b, m)) },
        Term::Succ(a) => Term::Succ(Box::new(subst_expr(a, m))),
        other => other.clone(),
    }
}

#[cfg(test)]
pub(crate) fn parse_public(s: &str) -> Prop { tests::parse(s) }

pub(crate) fn subst_expr_public(e: &Term, m: &HashMap<String, Term>) -> Term { subst_expr(e, m) }

pub(crate) fn subst_prop(p: &Prop, m: &HashMap<String, Term>) -> Prop {
    match p {
        Prop::Le(a, b, k) => Prop::Le(subst_expr(a, m), subst_expr(b, m), subst_expr(k, m)),
        Prop::Eq(a, b) => Prop::Eq(subst_expr(a, m), subst_expr(b, m)),
        Prop::Imp(a, b) => Prop::Imp(Box::new(subst_prop(a, m)), Box::new(subst_prop(b, m))),
        Prop::And(a, b) => Prop::And(Box::new(subst_prop(a, m)), Box::new(subst_prop(b, m))),
        Prop::All(n, b) => {
            let mut m2 = m.clone();
            m2.remove(n);
            Prop::All(n.clone(), Box::new(subst_prop(b, &m2)))
        }
        other => other.clone(),
    }
}

pub(crate) fn terms(p: &Prop, out: &mut Vec<Term>) {
    fn one(e: &Term, out: &mut Vec<Term>) {
        if !out.contains(e) {
            out.push(e.clone());
        }
        match e {
            _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, b) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); one(a, out);
                one(b, out);
            }
            Term::Succ(a) => one(a, out),
            _ => {}
        }
    }
    match p {
        Prop::Le(u, v, w) => {
            one(u, out);
            one(v, out);
            one(w, out);
        }
        Prop::Eq(u, v) => {
            one(u, out);
            one(v, out);
        }
        Prop::Imp(a, b) => {
            terms(a, out);
            terms(b, out);
        }
        Prop::All(_, b) => terms(b, out),
        Prop::And(a, b) => {
            terms(a, out);
            terms(b, out);
        }
        _ => {}
    }
}

/// Every place a rewrite can go, with the path that names it, so the rewrite is proved
/// rather than asserted.
fn places(
    e: &Term,
    from: &Term,
    to: &Term,
    path: &mut Vec<crate::tactics::Side>,
    out: &mut Vec<(Vec<crate::tactics::Side>, Term)>,
) {
    use crate::tactics::Side;
    if e == from {
        out.push((path.clone(), to.clone()));
        return;
    }
    match e {
        _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, b) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); path.push(Side::L);
            places(a, from, to, path, out);
            path.pop();
            path.push(Side::R);
            places(b, from, to, path, out);
            path.pop();
        }
        Term::Succ(a) => {
            path.push(Side::L);
            places(a, from, to, path, out);
            path.pop();
        }
        _ => {}
    }
}

/// The term a path names, replaced.
fn replace_at(e: &Term, path: &[crate::tactics::Side], to: &Term) -> Term {
    use crate::tactics::Side;
    let Some(first) = path.first() else { return to.clone() };
    let rest = &path[1..];
    match (e, first) {
        (Term::add(a, b), Side::L) => Term::add(replace_at(a, rest, to), b.clone()),
        (Term::add(a, b), Side::R) => Term::add(a.clone(), replace_at(b, rest, to)),
        (Term::mul(a, b), Side::L) => Term::mul(replace_at(a, rest, to), b.clone()),
        (Term::mul(a, b), Side::R) => Term::mul(a.clone(), replace_at(b, rest, to)),
        (Term::Succ(a), _) => Term::Succ(Box::new(replace_at(a, rest, to))),
        _ => e.clone(),
    }
}

/// Every term obtained by replacing one occurrence of `from` with `to`.
fn positions(e: &Term, from: &Term, to: &Term, out: &mut Vec<Term>) {
    if e == from {
        out.push(to.clone());
        return;
    }
    match e {
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); 
            let mut l = Vec::new();
            positions(a, from, to, &mut l);
            for x in l {
                out.push(Term::add(x, b.clone()));
            }
            let mut r = Vec::new();
            positions(b, from, to, &mut r);
            for y in r {
                out.push(Term::add(a.clone(), y));
            }
        }
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); 
            let mut l = Vec::new();
            positions(a, from, to, &mut l);
            for x in l {
                out.push(Term::mul(x, b.clone()));
            }
            let mut r = Vec::new();
            positions(b, from, to, &mut r);
            for y in r {
                out.push(Term::mul(a.clone(), y));
            }
        }
        Term::Succ(a) => {
            let mut l = Vec::new();
            positions(a, from, to, &mut l);
            for x in l {
                out.push(Term::Succ(Box::new(x)));
            }
        }
        _ => {}
    }
}



#[cfg(test)]
mod tests {
    use super::*;

    /// The eighteen `no_rule` goals the composer produced, as it printed them.
    pub(super) const GOALS: &[(&str, &str, Option<usize>, &str)] = &[
        ("le_add_right", "add_le_left", None, r#"forall c. forall x. forall k. forall y. (c <= y (witness k) -> x <= (x + y) (witness (c + k)))"#),
        ("le_refl", "le_add_right", Some(33), r#"forall x. forall c. x <= (x + c) (witness (0 + c))"#),
        ("le_refl", "aligned16_stride", Some(43), r#"forall x. forall A. forall u. forall d. ((x <= (A * 16) (witness u) and (A * 16) <= (x + 15) (witness d)) -> x <= (A * 16) (witness (0 + u)))"#),
        ("le_refl", "ceil_two_covers", Some(43), r#"forall x. forall c. forall u2. forall d2. ((x <= (c * 2) (witness u2) and (c * 2) <= (x + 1) (witness d2)) -> x <= (c * 2) (witness (0 + u2)))"#),
        ("zero_le", "le_add_right", Some(6), r#"forall y. forall c. 0 <= (y + c) (witness (y + c))"#),
        ("zero_le", "aligned16_stride", None, r#"forall y. forall A. forall u. forall d. ((y <= (A * 16) (witness u) and (A * 16) <= (y + 15) (witness d)) -> 0 <= (A * 16) (witness (y + u)))"#),
        ("zero_le", "ceil_two_covers", None, r#"forall y. forall c. forall u2. forall d2. ((y <= (c * 2) (witness u2) and (c * 2) <= (y + 1) (witness d2)) -> 0 <= (c * 2) (witness (y + u2)))"#),
        ("le_add_right", "z_le_refl", Some(39), r#"forall c. forall x. x <= (x + c) (witness (c + 0))"#),
        ("z_le_refl", "add_le_left", Some(76), r#"forall a. forall k. forall b. forall y. (b <= y (witness k) -> (a + b) <= (a + y) (witness (0 + k)))"#),
        ("le_refl", "le_of_eq", Some(35), r#"forall x. forall b. (x = b -> x <= b (witness (0 + 0)))"#),
        ("le_refl", "le_congr_left", Some(52), r#"forall x. forall ky. forall y. forall a. (x = a -> (a <= y (witness ky) -> x <= y (witness (0 + ky))))"#),
        ("le_refl", "le_congr_right", Some(50), r#"forall x. forall c. forall ky. forall b. (x <= b (witness ky) -> (b = c -> x <= c (witness (0 + ky))))"#),
        ("le_refl", "le_trans", Some(213), r#"forall x. forall k1. forall k2. forall z. forall y. (x <= y (witness k1) -> (y <= z (witness k2) -> x <= z (witness (0 + (k1 + k2)))))"#),
        ("zero_le", "le_refl", Some(36), r#"forall y. 0 <= y (witness (y + 0))"#),
        ("zero_le", "le_of_eq", Some(56), r#"forall y. forall b. (y = b -> 0 <= b (witness (y + 0)))"#),
        ("zero_le", "le_congr_left", Some(248), r#"forall y. forall ky. forall a. (y = a -> (a <= y (witness ky) -> 0 <= y (witness (y + ky))))"#),
        ("zero_le", "le_congr_right", None, r#"forall y. forall c. forall ky. forall b. (y <= b (witness ky) -> (b = c -> 0 <= c (witness (y + ky))))"#),
        ("zero_le", "le_trans", None, r#"forall y. forall k1. forall k2. forall z. (y <= y (witness k1) -> (y <= z (witness k2) -> 0 <= z (witness (y + (k1 + k2)))))"#),
    ];

    #[derive(Debug, Clone, PartialEq)]
    enum T { Id(String), Num(u128), Lp, Rp, Dot, Arrow, And, Le, Eq, Witness }

    fn lex(s: &str) -> Vec<T> {
        let b: Vec<char> = s.chars().collect();
        let mut i = 0;
        let mut out = Vec::new();
        while i < b.len() {
            let c = b[i];
            if c.is_whitespace() { i += 1; continue; }
            match c {
                '(' => { out.push(T::Lp); i += 1; }
                ')' => { out.push(T::Rp); i += 1; }
                '.' => { out.push(T::Dot); i += 1; }
                '+' => { out.push(T::Id("+".into())); i += 1; }
                '*' => { out.push(T::Id("*".into())); i += 1; }
                '=' => { out.push(T::Eq); i += 1; }
                '<' => { out.push(T::Le); i += 2; }
                '-' => { out.push(T::Arrow); i += 2; }
                d if d.is_ascii_digit() => {
                    let mut n = String::new();
                    while i < b.len() && b[i].is_ascii_digit() { n.push(b[i]); i += 1; }
                    out.push(T::Num(n.parse().unwrap_or(0)));
                }
                d if d.is_alphanumeric() || d == '_' => {
                    let mut n = String::new();
                    while i < b.len() && (b[i].is_alphanumeric() || b[i] == '_') { n.push(b[i]); i += 1; }
                    if n == "forall" { out.push(T::Id("forall".into())); }
                    else if n == "and" { out.push(T::And); }
                    else if n == "witness" { out.push(T::Witness); }
                    else { out.push(T::Id(n)); }
                }
                _ => { i += 1; }
            }
        }
        out
    }

    struct P { t: Vec<T>, i: usize }

    impl P {
        fn peek(&self) -> Option<&T> { self.t.get(self.i) }
        fn eat(&mut self, want: T) -> bool { if self.peek() == Some(&want) { self.i += 1; true } else { false } }
        fn prop(&mut self) -> Option<Prop> {
            if self.peek() == Some(&T::Id("forall".into())) {
                self.i += 1;
                let name = match self.peek() { Some(T::Id(n)) => n.clone(), _ => return None };
                self.i += 1;
                if !self.eat(T::Dot) { return None }
                return Some(Prop::All(name, Box::new(self.prop()?)));
            }
            let lhs = self.conj()?;
            if self.peek() == Some(&T::Arrow) { self.i += 1; return Some(Prop::Imp(Box::new(lhs), Box::new(self.prop()?))); }
            Some(lhs)
        }
        fn conj(&mut self) -> Option<Prop> {
            let mut left = self.atom()?;
            while self.peek() == Some(&T::And) { self.i += 1; let right = self.atom()?; left = Prop::And(Box::new(left), Box::new(right)); }
            Some(left)
        }
        fn atom(&mut self) -> Option<Prop> {
            if self.peek() == Some(&T::Lp) {
                let save = self.i;
                self.i += 1;
                if let Some(p) = self.prop() { if self.eat(T::Rp) { return Some(p); } }
                self.i = save;
            }
            let a = self.sum()?;
            if self.eat(T::Le) {
                let b = self.sum()?;
                let w = if self.eat(T::Lp) { let _ = self.eat(T::Witness); let w = self.sum()?; if !self.eat(T::Rp) { return None } w } else { Term::Lit(0) };
                return Some(Prop::Le(a, b, w));
            }
            if self.eat(T::Eq) { return Some(Prop::Eq(a, self.sum()?)); }
            None
        }
        fn sum(&mut self) -> Option<Term> {
            let mut left = self.factor()?;
            loop {
                match self.peek() {
                    Some(T::Id(o)) if o == "+" => { self.i += 1; left = Term::add(left, self.factor()?); }
                    Some(T::Id(o)) if o == "*" => { self.i += 1; left = Term::mul(left, self.factor()?); }
                    _ => return Some(left),
                }
            }
        }
        fn factor(&mut self) -> Option<Term> {
            match self.peek().cloned() {
                Some(T::Lp) => { self.i += 1; let e = self.sum()?; if !self.eat(T::Rp) { return None } Some(e) }
                Some(T::Num(n)) => { self.i += 1; Some(Term::Lit(n)) }
                Some(T::Id(n)) => { self.i += 1; Some(Term::Var(n)) }
                _ => None,
            }
        }
    }

    pub(super) fn parse(s: &str) -> Prop {
        let mut p = P { t: lex(s), i: 0 };
        let out = p.prop().expect("a goal the composer printed must parse");
        assert_eq!(p.i, p.t.len(), "trailing tokens in `{s}`");
        out
    }

    fn on_a_big_stack<F: FnOnce() + Send + 'static>(f: F) {
        std::thread::Builder::new()
            .stack_size(1024 * 1024 * 1024)
            .spawn(f)
            .expect("thread")
            .join()
            .expect("run");
    }

    /// The thirteen that close, at the step counts measured on this tree, each one
    /// stating its goal literally.
    #[test]
    fn the_thirteen_that_close() {
        on_a_big_stack(|| {
            let mut closed = 0;
            for (first, second, want, statement) in GOALS {
                let Some(want) = want else { continue };
                let goal = parse(statement);
                let (thm, _) = close(&goal, &[], Limits::default())
                    .expect("no kernel error")
                    .unwrap_or_else(|| panic!("{first} -> {second} closed and now does not"));
                assert_eq!(*thm.concl(), goal, "{first} -> {second}: the statement must be the goal, literally");
                assert!(thm.hyps().is_empty(), "{first} -> {second}: a proof must not carry a hanging hypothesis");
                assert_eq!(thm.steps(), *want, "{first} -> {second}: steps moved");
                closed += 1;
            }
            assert_eq!(closed, 13);
        });
    }

    /// The five that do not. They are pinned open so that a later change that closes
    /// one of them shows up as a failure here, with the number to update.
    #[test]
    fn the_five_that_stay_open() {
        on_a_big_stack(|| {
            let mut open = 0;
            for (first, second, want, statement) in GOALS {
                if want.is_some() {
                    continue;
                }
                let goal = parse(statement);
                let got = close(&goal, &[], Limits::default()).expect("no kernel error");
                assert!(got.is_none(), "{first} -> {second} closed: the count moved, update this table");
                open += 1;
            }
            assert_eq!(open, 5);
        });
    }

    /// A false inequality is not closed, and nothing comes back that states it.
    #[test]
    fn a_false_inequality_is_refused() {
        on_a_big_stack(|| {
            let x = Term::var("x");
            let k = Term::var("k");
            let false_ones = [
                Prop::All("k".into(), Box::new(Prop::Le(Term::Lit(1), Term::Lit(0), k.clone()))),
                Prop::All("x".into(), Box::new(Prop::Le(x.clone(), Term::Lit(0), Term::Lit(0)))),
                Prop::All("x".into(), Box::new(Prop::Le(Term::Lit(0), x.clone(), x.clone() + Term::Lit(1)))),
            ];
            for goal in false_ones {
                let got = close(&goal, &[], Limits::default()).expect("no kernel error");
                assert!(got.is_none(), "a false inequality closed: {}", crate::peano::show(&goal));
            }
        });
    }

    /// The context is a premise, not a fact: a hypothesis the goal states is
    /// discharged, and one that does not carry the goal leaves it open.
    #[test]
    fn a_hypothesis_is_discharged_and_not_left_hanging() {
        on_a_big_stack(|| {
            let (x, y, z) = (Term::var("x"), Term::var("y"), Term::var("z"));
            let around = |p: Prop| {
                Prop::All("x".into(), Box::new(Prop::All("y".into(), Box::new(Prop::All("z".into(), Box::new(p))))))
            };
            let same = Prop::Le(x.clone(), y.clone(), z.clone());
            let goal = around(Prop::Imp(Box::new(same.clone()), Box::new(same.clone())));
            let (thm, _) = close(&goal, &[], Limits::default())
                .expect("no kernel error")
                .expect("a goal that states its own hypothesis closes");
            assert!(thm.hyps().is_empty(), "the hypothesis must be discharged");
            assert_eq!(*thm.concl(), goal, "the statement must be the goal, literally");

            // A hypothesis that is not the goal does not carry it: `x <= y` with one
            // witness does not give `x <= y` with another.
            let other = around(Prop::Imp(
                Box::new(Prop::Le(x.clone(), y.clone(), Term::Lit(0))),
                Box::new(Prop::Le(x.clone(), y.clone(), Term::Lit(1))),
            ));
            assert!(
                close(&other, &[], Limits::default()).expect("no kernel error").is_none(),
                "a hypothesis with the wrong witness carried the goal"
            );
        });
    }
}
