//! `+` and `*` on terms, as sugar.
//!
//! A term does not carry arithmetic. `add` and `mul` are names the environment
//! defines, and a term that says `a + b` says `add(a, b)`: the same application
//! `Term::call` builds, and the same one `Env::nat()` gives clauses to. These
//! impls change no semantics - they only let the proofs that were written when
//! `+` was a constructor keep their shape while the terms underneath became
//! applications.
//!
//! The kernel does not hold them. A rule reads a term, and the term is an
//! application either way.

use std::ops::{Add, Mul};

use crate::kernel::Term;

fn add_term(a: Term, b: Term) -> Term {
    Term::call("add", vec![a, b])
}

fn mul_term(a: Term, b: Term) -> Term {
    Term::call("mul", vec![a, b])
}

impl Add for Term {
    type Output = Term;
    fn add(self, rhs: Term) -> Term {
        add_term(self, rhs)
    }
}

impl Add<&Term> for Term {
    type Output = Term;
    fn add(self, rhs: &Term) -> Term {
        add_term(self, rhs.clone())
    }
}

impl Add<Term> for &Term {
    type Output = Term;
    fn add(self, rhs: Term) -> Term {
        add_term(self.clone(), rhs)
    }
}

impl Add<&Term> for &Term {
    type Output = Term;
    fn add(self, rhs: &Term) -> Term {
        add_term(self.clone(), rhs.clone())
    }
}

impl Mul for Term {
    type Output = Term;
    fn mul(self, rhs: Term) -> Term {
        mul_term(self, rhs)
    }
}

impl Mul<&Term> for Term {
    type Output = Term;
    fn mul(self, rhs: &Term) -> Term {
        mul_term(self, rhs.clone())
    }
}

impl Mul<Term> for &Term {
    type Output = Term;
    fn mul(self, rhs: Term) -> Term {
        mul_term(self.clone(), rhs)
    }
}

impl Mul<&Term> for &Term {
    type Output = Term;
    fn mul(self, rhs: &Term) -> Term {
        mul_term(self.clone(), rhs.clone())
    }
}

/// The two operands of `add(a, b)`, when the term is one.
///
/// A sum is an application of the name the environment defines, so a reader that
/// wants its halves matches the application and the head, and this is that match
/// written once. It is the term-side twin of `order::le_parts`.
pub fn add_parts(t: &Term) -> Option<(&Term, &Term)> {
    call_parts(t, "add")
}

/// The two operands of `mul(a, b)`, when the term is one.
pub fn mul_parts(t: &Term) -> Option<(&Term, &Term)> {
    call_parts(t, "mul")
}

fn call_parts<'a>(t: &'a Term, name: &str) -> Option<(&'a Term, &'a Term)> {
    let Term::App(head, args) = t else {
        return None;
    };
    match (head.as_ref(), args.as_slice()) {
        (Term::Name(n), [a, b]) if n == name => Some((a, b)),
        _ => { rutrix_base::law!(catchall); None }
    }
}

impl Term {
    /// `name(a, b)`: a constructor or a definition applied to its arguments.
    ///
    /// The old term language had two applied shapes, `App` for a definition and
    /// `Sym` for a constructor, and a proof written against either one says the
    /// same thing here: an application whose head is the name. The two
    /// constructors stay as sugar so a call site keeps its shape.
    pub fn sym(name: impl Into<String>, args: Vec<Term>) -> Term {
        let name: String = name.into();
        Term::call(&name, args)
    }

    /// `f(a, b)` with a term in head position, which is how a variable of
    /// function type applies.
    pub fn apply(head: Term, args: Vec<Term>) -> Term {
        Term::App(Box::new(head), args)
    }
}

/// The name and the arguments of `name(a, b)`, when the head is a name.
///
/// The term-side twin of `add_parts`, for a reader that wants the two halves of
/// an applied constructor or definition.
pub fn sym_parts(t: &Term) -> Option<(&str, &[Term])> {
    let Term::App(head, args) = t else {
        return None;
    };
    match head.as_ref() {
        Term::Name(n) => Some((n.as_str(), args.as_slice())),
        _ => { rutrix_base::law!(catchall); None }
    }
}

/// The head and the arguments of an application whose head is not a name.
pub fn apply_parts(t: &Term) -> Option<(&Term, &[Term])> {
    let Term::App(head, args) = t else {
        return None;
    };
    match head.as_ref() {
        Term::Name(_) => None,
        h => { rutrix_base::law!(catchall); Some((h, args.as_slice())) }
    }
}
