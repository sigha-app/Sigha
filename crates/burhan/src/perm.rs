//! The permutations a proof of an arithmetic identity needs, each one a named
//! chain of `add_assoc_at` and `add_comm_at`.
//!
//! Nothing here is a search and nothing here is a normal form: every lemma states
//! one permutation and its proof is the sequence of two rules that performs it, in
//! the order the terms need. A caller that has to move summands reaches for the
//! lemma whose statement is the move it wants, instead of handing the goal to
//! `prove` and reading a number afterwards.

use crate::kernel::{Error, Term, Thm};
use crate::recorder::{add_congr, all_intro, refl, sym};
use crate::peano;

/// `(a + b) + c = (a + c) + b`: the last two summands of three swap.
pub fn add_swap_last(a: &Term, b: &Term, c: &Term) -> Result<Thm, Error> {
    peano::chain(&[
        peano::add_assoc_at(a, b, c)?,                           // (a+b)+c = a+(b+c)
        add_congr(
            &refl(a)?,
            &peano::add_comm_at(b, c)?,
        )?,                                                       // = a+(c+b)
        sym(&peano::add_assoc_at(a, c, b)?)?,             // = (a+c)+b
    ])
}

/// `(a + b) + c = (b + c) + a`: three summands rotate by one.
pub fn add3_rotate(a: &Term, b: &Term, c: &Term) -> Result<Thm, Error> {
    let bc = b.clone() + c.clone();
    peano::chain(&[
        peano::add_assoc_at(a, b, c)?,                // (a+b)+c = a+(b+c)
        peano::add_comm_at(a, &bc)?,                  // = (b+c)+a
    ])
}

/// `(a + b) + (c + d) = (a + c) + (b + d)`: the middle two of four swap.
///
/// `peano::add4_at` is the same statement; this names it where the permutation
/// library is read, so a caller looking for the move does not have to know which
/// module owns it.
pub fn add4_swap(a: &Term, b: &Term, c: &Term, d: &Term) -> Result<Thm, Error> {
    peano::add4_at(a, b, c, d)
}

/// `((a+b)+(c+d)) + ((e+f)+(g+h)) = ((a+e)+(b+f)) + ((c+g)+(d+h))`: the eight
/// summands of two products of two sums, transposed.
///
/// Each half is `add4_swap`; the join is the associativity that puts the two
/// halves back in the shape the statement names.
/// The eight summands the permutation law is stated over, in the order the
/// statement names them. The names are the law's, so the struct is the law's
/// shape rather than a bag of arguments.
#[derive(Clone, Copy)]
pub struct Summands<'a> {
    pub a: &'a Term,
    pub b: &'a Term,
    pub c: &'a Term,
    pub d: &'a Term,
    pub e: &'a Term,
    pub f: &'a Term,
    pub g: &'a Term,
    pub h: &'a Term,
}

pub fn sum8_perm(terms: &Summands<'_>) -> Result<Thm, Error> {
    let Summands { a, b, c, d, e, f, g, h } = *terms;
    let (ab, cd) = (a.clone() + b.clone(), c.clone() + d.clone());
    let (ef, gh) = (e.clone() + f.clone(), g.clone() + h.clone());
    peano::chain(&[
        peano::add4_at(&ab, &cd, &ef, &gh)?, // ((a+b)+(c+d))+((e+f)+(g+h)) = ((a+b)+(e+f))+((c+d)+(g+h))
        add_congr(
            &peano::add4_at(a, b, e, f)?, // (a+b)+(e+f) = (a+e)+(b+f)
            &peano::add4_at(c, d, g, h)?, // (c+d)+(g+h) = (c+g)+(d+h)
        )?,
    ])
}


/// `t` closed under `a`, `b`, `c`, innermost binder last.
fn close3(t: Thm) -> Result<Thm, Error> {
    let t = all_intro("c", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// The same with `d` outermost.
fn close4(t: Thm) -> Result<Thm, Error> {
    let t = all_intro("d", &t)?;
    close3(t)
}

/// The same with `e`..`h` outside `a`..`d`.
fn close8(t: Thm) -> Result<Thm, Error> {
    let t = all_intro("h", &t)?;
    let t = all_intro("g", &t)?;
    let t = all_intro("f", &t)?;
    let t = all_intro("e", &t)?;
    close4(t)
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the permutations of a sum";

/// The list this module registers.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    let (a, b, c) = (Term::var("a"), Term::var("b"), Term::var("c"));
    let d = Term::var("d");
    let (e, f, g, h) = (
        Term::var("e"),
        Term::var("f"),
        Term::var("g"),
        Term::var("h"),
    );
    Ok(vec![
        ("add_swap_last", close3(add_swap_last(&a, &b, &c)?)?),
        ("add3_rotate", close3(add3_rotate(&a, &b, &c)?)?),
        ("add4_swap", close4(add4_swap(&a, &b, &c, &d)?)?),
        (
            "sum8_perm",
            close8(sum8_perm(&Summands { a: &a, b: &b, c: &c, d: &d, e: &e, f: &f, g: &g, h: &h })?)?,
        ),
    ])
}
