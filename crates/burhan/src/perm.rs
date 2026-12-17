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
use crate::show;
use crate::recorder::nat_env;

/// `(a + b) + c = (a + c) + b`: the last two summands of three swap.
pub const ADD_SWAP_LAST: &str =
    "script 1\ngoal: forall a. forall b. forall c. (a + b) + c = a + (c + b)\nsteps:\n  intros\n  identity\n";


/// `(a + b) + c = (b + c) + a`: three summands rotate by one.
pub const ADD3_ROTATE: &str =
    "script 1\ngoal: forall a. forall b. forall c. (a + b) + c = (b + c) + a\nsteps:\n  intros\n  identity\n";


/// `(a + b) + (c + d) = (a + c) + (b + d)`: the middle two of four swap.
///
/// the same statement is the same statement; this names it where the permutation
/// library is read, so a caller looking for the move does not have to know which
/// module owns it.
pub const ADD4_SWAP: &str =
    "script 1\ngoal: forall a. forall b. forall c. forall d. (a + b) + (c + d) = (a + c) + (b + d)\nsteps:\n  intros\n  identity\n";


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






/// The heading `show::report` prints this module under.
pub const LABEL: &str = "derived about the permutations of a sum";


