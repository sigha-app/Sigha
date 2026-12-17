//! Reading a chain: every step is recomputed by the kernel.
//!
//! This module depends on `kernel` and on the derived theorems (`peano`,
//! `order`), and on nothing that builds a proof for a program. A derived rule is
//! not trusted here either: calling it rebuilds its proof through the kernel.
//!
//! A chain may carry a `defs:` section. Every term and proposition it states is
//! then unfolded with `defs::Defs::expand` before the kernel sees it, so a name
//! in a chain is notation the reader rewrites away, never something the kernel
//! was asked to believe.
#![allow(dead_code)]

use crate::numeral::Op;
use crate::defs::Defs;
use crate::kernel::*;
use crate::{kernel, order, peano};
use crate::term_ops::{add_parts, mul_parts, apply_parts};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, PartialEq)]
enum Tok {
    Id(String),
    Num(u128),
    Lp,
    Rp,
    Plus,
    Star,
    Le,
    Eq,
    Comma,
}

fn lex(s: &str) -> Result<Vec<Tok>, String> {
    let b: Vec<char> = s.chars().collect();
    let mut i = 0;
    let mut out = Vec::new();
    while i < b.len() {
        let c = b[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        match c {
            '(' => { out.push(Tok::Lp); i += 1; continue }
            ')' => { out.push(Tok::Rp); i += 1; continue }
            '+' => { out.push(Tok::Plus); i += 1; continue }
            ',' => { out.push(Tok::Comma); i += 1; continue }
            '*' => { out.push(Tok::Star); i += 1; continue }
            '=' => { out.push(Tok::Eq); i += 1; continue }
            '<' => {
                if i + 1 < b.len() && b[i + 1] == '=' { out.push(Tok::Le); i += 2; continue }
                return Err("unexpected '<'".into());
            }
            _ => {}
        }
        if c.is_ascii_digit() {
            let st = i;
            while i < b.len() && b[i].is_ascii_digit() { i += 1 }
            let n: u128 = b[st..i].iter().collect::<String>().parse()
                .map_err(|_| "a numeral does not fit u128".to_string())?;
            out.push(Tok::Num(n));
            continue;
        }
        if c == '_' { out.push(Tok::Id("_".into())); i += 1; continue }
        if c.is_alphabetic() || c == '_' {
            let st = i;
            while i < b.len() && (b[i].is_alphanumeric() || b[i] == '_') { i += 1 }
            out.push(Tok::Id(b[st..i].iter().collect()));
            continue;
        }
        return Err(format!("unexpected character '{}'", c));
    }
    Ok(out)
}

fn atom(t: &[Tok], i: &mut usize) -> Result<Term, String> {
    match t.get(*i) {
        Some(Tok::Num(n)) => { *i += 1; Ok(Term::lit(*n)) }
        // `name(a, b)`: a definition applied to its arguments. The reader does
        // not know what the name means; `defs::Defs::expand` does, and the
        // kernel refuses a term that still carries one.
        Some(Tok::Id(f)) if t.get(*i + 1) == Some(&Tok::Lp) => {
            let f = f.clone();
            *i += 2;
            let mut args = Vec::new();
            if t.get(*i) == Some(&Tok::Rp) {
                *i += 1;
                return Ok(Term::App(Box::new(Term::Name(f)), args));
            }
            loop {
                args.push(sum(t, i)?);
                match t.get(*i) {
                    Some(Tok::Comma) => { *i += 1 }
                    Some(Tok::Rp) => { *i += 1; break }
                    other => return Err(format!(
                        "expected ',' or ')' in the arguments of `{}`, found {:?}", f, other
                    )),
                }
            }
            Ok(Term::App(Box::new(Term::Name(f)), args))
        }
        Some(Tok::Id(v)) => { *i += 1; Ok(Term::var(v)) }
        Some(Tok::Lp) => {
            *i += 1;
            let e = sum(t, i)?;
            match t.get(*i) {
                Some(Tok::Rp) => { *i += 1; Ok(e) }
                _ => Err("missing ')'".into()),
            }
        }
        other => Err(format!("expected a term, found {:?}", other)),
    }
}

fn prod(t: &[Tok], i: &mut usize) -> Result<Term, String> {
    let mut e = atom(t, i)?;
    while t.get(*i) == Some(&Tok::Star) {
        *i += 1;
        e = e * atom(t, i)?;
    }
    Ok(e)
}

fn sum(t: &[Tok], i: &mut usize) -> Result<Term, String> {
    let mut e = prod(t, i)?;
    while t.get(*i) == Some(&Tok::Plus) {
        *i += 1;
        e = e + prod(t, i)?;
    }
    Ok(e)
}

pub(crate) fn term_of(s: &str) -> Result<Term, String> {
    let t = lex(s)?;
    let mut i = 0;
    let e = sum(&t, &mut i)?;
    if i != t.len() {
        return Err(format!("trailing tokens in term `{}`", s));
    }
    Ok(e)
}

pub(crate) fn prop_of(s: &str) -> Result<Prop, String> {
    let t = lex(s)?;
    let mut i = 0;
    let a = sum(&t, &mut i)?;
    match t.get(i) {
        Some(Tok::Le) => {
            i += 1;
            let b = sum(&t, &mut i)?;
            let w = if t.get(i) == Some(&Tok::Lp) {
                i += 1;
                let w = sum(&t, &mut i)?;
                if t.get(i) != Some(&Tok::Rp) { return Err("missing ')' after the witness".into()) }
                i += 1;
                w
            } else {
                Term::lit(0)
            };
            if i != t.len() { return Err(format!("trailing tokens in proposition `{}`", s)) }
            // `a <= b (witness k)` is the existential `exists k. a + k = b`. The
            // witness has to be a variable for the binder to name it, which is
            // what the surface syntax means by a witness.
            let Term::Var(k) = w else {
                return Err(format!(
                    "the witness in `{s}` is not a variable, and an inequality is the existential \
                     `exists k. a + k = b`"
                ));
            };
            Ok(Prop::Exists(
                k.clone(),
                Box::new(Prop::Eq(a + Term::var(&k), b)),
            ))
        }
        Some(Tok::Eq) => {
            i += 1;
            let b = sum(&t, &mut i)?;
            if i != t.len() { return Err(format!("trailing tokens in proposition `{}`", s)) }
            Ok(Prop::Eq(a, b))
        }
        _ => Err(format!("`{}` is not a proposition (needs <= or =)", s)),
    }
}

fn num(s: &str) -> Result<u128, String> {
    s.parse().map_err(|_| format!("`{}` is not a numeral", s))
}


/// One rule the reader can apply: its name, how many arguments it takes, and
/// which of those arguments are premises - step ids the kernel already holds -
/// rather than terms.
///
/// The table is the whole of what the arms below may assume: an arm that asks for
/// a premise that is not declared does not compile, because the premises arrive
/// as a slice the caller built from this table, and the count in the table is the
/// count the arm reads. Before this, every arm repeated `need(args, 2, rule)?`
/// and fetched its premises out of the environment by name, so the argument count
/// was written down sixteen times and a wrong one was a runtime error.
struct Rule {
    name: &'static str,
    args: usize,
    premises: &'static [usize],
}

const RULES: &[Rule] = &[
    Rule { name: "mul_comm", args: 2, premises: &[] },
    Rule { name: "add_comm", args: 2, premises: &[] },
    Rule { name: "mul_le_left", args: 2, premises: &[0] },
    Rule { name: "add_le_right", args: 2, premises: &[0] },
    Rule { name: "le_congr_left", args: 2, premises: &[0, 1] },
    Rule { name: "le_congr_right", args: 2, premises: &[0, 1] },
    Rule { name: "le_trans", args: 2, premises: &[0, 1] },
    Rule { name: "le_of_eq", args: 1, premises: &[0] },
    Rule { name: "lit_le", args: 2, premises: &[] },
    Rule { name: "eval_lit", args: 3, premises: &[] },
];

/// The rule with this name, if the reader knows it.
fn rule_named(rule: &str) -> Option<&'static Rule> {
    RULES.iter().find(|r| r.name == rule)
}



/// The chain states the inequality; the witness is the rule's business, so a
/// stated witness of `_` is a wildcard and the checker takes the one the rule
/// computed. An input's witness is never a wildcard: it is a hypothesis.
fn same(got: &Prop, stated: &Prop) -> bool {
    match (got, stated) {
        _ => got == stated,
    }
}

fn se(e: &Term) -> String { peano::show_term(e) }

fn walk_nodes(e: &Term, f: &mut dyn FnMut(&Term)) {
    match e {
        Term::Var(_) | Term::Lit(_) | Term::Name(_) => {}
        Term::Succ(a) => { walk_nodes(a, f); f(e) }
        // The head is walked as well: a head that is a variable is a node.
        Term::App(head, args) => { walk_nodes(head, f); for a in args { walk_nodes(a, f) } f(e) }
        _ if apply_parts(e).is_some() => { let (head, args) = apply_parts(e).unwrap();  walk_nodes(head, f); for a in args { walk_nodes(a, f) } f(e) }
        _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, c) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); walk_nodes(a, f); walk_nodes(c, f); f(e) }
    }
}

/// Read a chain from a file and check it.
/// The rules the reader can apply, as `(name, argument count)`, for the test that
/// holds this table to what the arms do.
pub fn rule_table() -> Vec<(&'static str, usize)> {
    RULES.iter().map(|r| (r.name, r.args)).collect()
}



/// The term the chain claims about.
///
/// Public so a test can bind it to the function the key names: a chain whose
/// term is not the function's term proves something, just not about the code.
pub fn claim_term(text: &str) -> Result<Term, String> {
    let mut after = false;
    for raw in text.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') { continue }
        if let Some(rest) = line.strip_prefix("term:") {
            let t = rest.trim();
            if !t.is_empty() { return term_of(t) }
            after = true;
            continue;
        }
        if after { return term_of(line) }
    }
    Err("the chain has no `term:` line".into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn accepts_minimal_versionless_chain() {
        let report = check_text("key:\nsmoke-test\nterm:\n1").expect("chain checks");
        assert!(report.contains("chain: smoke-test"));
        assert!(report.contains("OK:"));
    }

    #[test]
    fn rejects_unknown_and_repeated_sections() {
        let unknown = check_text("metadata:\nanything").expect_err("unknown section refused");
        assert!(unknown.contains("unknown chain section"));

        let repeated = check_text("key:\none\nterm:\n1\nterm:\n2")
            .expect_err("duplicate section refused");
        assert!(repeated.contains("duplicate chain section `term`"));
    }

    #[test]
    fn rejects_duplicate_ids_across_inputs_and_steps() {
        let error = check_text(
            "key:\ncollision\nterm:\n1\ninputs:\nsame | 1 = 1 | premise\nsteps:\nsame | eval_lit | Add 1 1 | 2 = 2",
        )
        .expect_err("step may not replace an input");
        assert!(error.contains("duplicate input or step id `same`"));
    }

    /// `*` binds tighter than `+`: `2+3*4` is `2+(3*4)` and not `(2+3)*4`.
    ///
    /// `sum` (`chain.rs:122`) takes every operand from `prod` (`chain.rs:113`),
    /// so the multiplication is the inner node. If the two loops were ever
    /// swapped, or one of them started reading the other's operator, this fails.
    #[test]
    fn multiplication_binds_tighter_than_addition() {
        let two = Term::Lit(2);
        let three = Term::Lit(3);
        let four = Term::Lit(4);
        assert_eq!(
            term_of("2+3*4").expect("the term parses"),
            two.clone() + (three.clone() * four.clone())
        );
        assert_eq!(
            term_of("2*3+4").expect("the term parses"),
            (two.clone() * three.clone()) + four.clone()
        );
    }

    /// A bracket overrides the precedence: `(2+3)*4` is the sum inside the product.
    ///
    /// `atom` reads `(` and `)` (`chain.rs:101`) and hands back what it found
    /// inside, so the outer loop sees one operand where it would otherwise see
    /// two.
    #[test]
    fn brackets_override_the_precedence() {
        assert_eq!(
            term_of("(2+3)*4").expect("the term parses"),
            (Term::Lit(2) + Term::Lit(3)) * Term::Lit(4)
        );
    }

    /// A run of the same operator nests to the left: `6*5*4*3*2*1` is
    /// `((((6*5)*4)*3)*2)*1`, checked by shape and not by value.
    ///
    /// Both loops reassociate as they go (`e = e * atom(...)`), so the leftmost
    /// product is the deepest node. A right-nested tree is a different term even
    /// though it names the same number, and every rearrangement in this tree is
    /// about the shape.
    #[test]
    fn a_chain_of_products_nests_to_the_left() {
        let expected = ((((Term::Lit(6) * Term::Lit(5)) * Term::Lit(4)) * Term::Lit(3))
            * Term::Lit(2))
            * Term::Lit(1);
        assert_eq!(term_of("6*5*4*3*2*1").expect("the term parses"), expected);
    }

    #[test]
    fn rejects_duplicate_node_declarations() {
        let error = check_text(
            "key:\nduplicate-node\nterm:\n1\nnodes:\n1 -> a\n1 -> b",
        )
        .expect_err("node entries must be unique");
        assert!(error.contains("duplicate node declaration `1`"));
    }
}
