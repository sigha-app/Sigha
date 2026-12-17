//! One term's canonical form, printed.
//!
//! `kernel::identity` decides an equation by reducing both sides with the
//! environment's definitions and comparing them as polynomials in `add` and
//! `mul` (`kernel::poly_of`). This module prints that same polynomial, so the
//! form the rule compares and the form a reader sees are one computation and
//! not two that agree today.
//!
//! What it is not: a normal form for the language. `add` and `mul` are the only
//! two functions it sorts under; every other function is an atom, and so is
//! `S(t)` with `t` not a numeral. Two terms that differ only under a function
//! this does not read stay different here, and the `scope:` line of the output
//! says so rather than leaving a reader to infer it from a missing case.

use crate::data::Env;
use crate::elaborate;
use crate::kernel::{self, Term};
use crate::peano;
use crate::source;

/// One term, as it was written and as the kernel's polynomial reads it.
pub struct Canonical {
    /// The term the caller wrote, lowered and printed back.
    pub input: String,
    /// What the environment's definitions made of it, when that changed it.
    pub reduced: Option<String>,
    /// The polynomial: `2*a*b + b*b`, `0`, or one atom when the term is not
    /// built from `add` and `mul` at all.
    pub form: String,
}

impl Canonical {
    /// The three lines, in the order a reader needs them: what was read, what it
    /// became, and what that form is allowed to mean.
    pub fn render(&self) -> String {
        let mut out = format!("input: {}\n", self.input);
        if let Some(reduced) = &self.reduced {
            out.push_str(&format!("reduced: {reduced}\n"));
        }
        out.push_str(&format!("canonical: {}\n", self.form));
        out.push_str(
            "scope: canonical in add and mul only; every other function is an atom, and so is S(t)\n",
        );
        out
    }
}

/// A polynomial as text.
///
/// The order is `poly_of`'s own - it sorts the monomials before it returns - so
/// this prints the form the rule compared instead of re-sorting it into one that
/// looks tidier and would then be a second canonical form.
fn show(poly: &[(u128, Vec<Term>)]) -> String {
    if poly.is_empty() {
        return "0".to_string();
    }
    let mut parts = Vec::new();
    for (coefficient, monomial) in poly {
        let body = monomial
            .iter()
            .map(peano::show_term)
            .collect::<Vec<_>>()
            .join("*");
        parts.push(match (coefficient, body.is_empty()) {
            (1, false) => body,
            (_, true) => coefficient.to_string(),
            (_, false) => format!("{coefficient}*{body}"),
        });
    }
    parts.join(" + ")
}

/// Read one term, reduce it, and print the polynomial it is.
pub fn canonical(text: &str) -> Result<Canonical, String> {
    let flat = text.split_whitespace().collect::<Vec<_>>().join(" ");
    if flat.is_empty() {
        return Err("a term is empty".to_string());
    }
    let parsed = source::parse_term_text(&flat)
        .map_err(|diagnostic| format!("the term does not read: {diagnostic}"))?;
    let env = Env::new();
    let term = elaborate::expr_in(&parsed, &env).map_err(|error| {
        if flat.contains('=') {
            format!("the term does not lower: {error} (--simplify takes one term, not an equation: simplify each side)")
        } else {
            format!("the term does not lower: {error}")
        }
    })?;
    let reduced = kernel::Env::nat()
        .normal(&term)
        .map_err(|error| format!("the environment's definitions do not reduce the term: {error:?}"))?
        .0;
    let poly = kernel::poly_of("add", "mul", &reduced).ok_or_else(|| {
        "a coefficient of this polynomial does not fit in a u128, so it has no canonical form here"
            .to_string()
    })?;
    let input = peano::show_term(&term);
    let after = peano::show_term(&reduced);
    Ok(Canonical {
        reduced: (after != input).then_some(after),
        input,
        form: show(&poly),
    })
}

