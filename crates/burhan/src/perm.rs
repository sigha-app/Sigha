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
use crate::recorder::nat_env;

/// `(a + b) + c = (a + c) + b`: the last two summands of three swap.
pub const ADD_SWAP_LAST: &str =
    "script 1\ngoal: forall a. forall b. forall c. (a + b) + c = a + (c + b)\nsteps:\n  intros\n  identity\n";

pub fn add_swap_last(a: &Term, b: &Term, c: &Term) -> Result<Thm, Error> {
    let env = crate::kernel::Env::nat();
    let mut t = crate::kernel::run_script(&env, ADD_SWAP_LAST).map_err(Error::Refused)?;
    t = crate::kernel::all_elim(&env, &t, a)?;
    t = crate::kernel::all_elim(&env, &t, b)?;
    t = crate::kernel::all_elim(&env, &t, c)?;
    Ok(t)
}

/// `(a + b) + c = (b + c) + a`: three summands rotate by one.
pub const ADD3_ROTATE: &str =
    "script 1\ngoal: forall a. forall b. forall c. (a + b) + c = (b + c) + a\nsteps:\n  intros\n  identity\n";

pub fn add3_rotate(a: &Term, b: &Term, c: &Term) -> Result<Thm, Error> {
    let env = crate::kernel::Env::nat();
    let mut t = crate::kernel::run_script(&env, ADD3_ROTATE).map_err(Error::Refused)?;
    t = crate::kernel::all_elim(&env, &t, a)?;
    t = crate::kernel::all_elim(&env, &t, b)?;
    t = crate::kernel::all_elim(&env, &t, c)?;
    Ok(t)
}

/// `(a + b) + (c + d) = (a + c) + (b + d)`: the middle two of four swap.
///
/// `peano::add4_at` is the same statement; this names it where the permutation
/// library is read, so a caller looking for the move does not have to know which
/// module owns it.
pub const ADD4_SWAP: &str =
    "script 1\ngoal: forall a. forall b. forall c. forall d. (a + b) + (c + d) = (a + c) + (b + d)\nsteps:\n  intros\n  identity\n";

pub fn add4_swap(a: &Term, b: &Term, c: &Term, d: &Term) -> Result<Thm, Error> {
    let env = crate::kernel::Env::nat();
    let mut t = crate::kernel::run_script(&env, ADD4_SWAP).map_err(Error::Refused)?;
    t = crate::kernel::all_elim(&env, &t, a)?;
    t = crate::kernel::all_elim(&env, &t, b)?;
    t = crate::kernel::all_elim(&env, &t, c)?;
    t = crate::kernel::all_elim(&env, &t, d)?;
    Ok(t)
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

pub const SUM8_PERM: &str =
    "script 1\ngoal: forall a. forall b. forall c. forall d. forall e. forall f. forall g. forall h. ((a + b) + (c + d)) + ((e + f) + (g + h)) = ((a + e) + (b + f)) + ((c + g) + (d + h))\nsteps:\n  intros\n  identity\n";

pub fn sum8_perm(terms: &Summands<'_>) -> Result<Thm, Error> {
    let Summands { a, b, c, d, e, f, g, h } = *terms;
    let env = crate::kernel::Env::nat();
    let mut t = crate::kernel::run_script(&env, SUM8_PERM).map_err(Error::Refused)?;
    for term in [a, b, c, d, e, f, g, h] {
        t = crate::kernel::all_elim(&env, &t, term)?;
    }
    Ok(t)
}


/// `t` closed under `a`, `b`, `c`, innermost binder last.
fn close3(t: Thm) -> Result<Thm, Error> {
    let t = all_intro(nat_env(), "c", &t)?;
    let t = all_intro(nat_env(), "b", &t)?;
    all_intro(nat_env(), "a", &t)
}

/// The same with `d` outermost.
fn close4(t: Thm) -> Result<Thm, Error> {
    let t = all_intro(nat_env(), "d", &t)?;
    close3(t)
}

/// The same with `e`..`h` outside `a`..`d`.
fn close8(t: Thm) -> Result<Thm, Error> {
    let t = all_intro(nat_env(), "h", &t)?;
    let t = all_intro(nat_env(), "g", &t)?;
    let t = all_intro(nat_env(), "f", &t)?;
    let t = all_intro(nat_env(), "e", &t)?;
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
