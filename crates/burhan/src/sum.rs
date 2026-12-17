//! A sum, in one order, with the proof that it got there.
//!
//! `+` on the naturals is commutative and associative, and two sums of the same atoms
//! in different orders are the same number. Proving that needs a proof, not a
//! comparison: every reordering is a `add_comm_at` and every renesting is an
//! `add_assoc_at`, and the derivation has to hold all of them.
//!
//! The canonical form is the atoms in the order their printed forms sort, rebuilt
//! right-nested: `a + (b + c)`. Two terms reach the same canonical form exactly when
//! they are the same atoms in some order, and the proof is the composition of the two
//! journeys.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::peano::{};
use crate::recorder::{add_congr, refl, sym, trans};
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts};

/// The atoms of a sum, left to right.
fn atoms(t: &Term) -> Vec<Term> {
    match t {
        _ if add_parts(t).is_some() => { let (a, b) = add_parts(t).unwrap(); 
            let mut out = atoms(a);
            out.extend(atoms(b));
            out
        }
        _ => vec![t.clone()],
    }
}

/// A right-nested sum of the atoms, or the atom itself when there is one.
fn nest(atoms: &[Term]) -> Term {
    match atoms {
        [] => Term::lit(0),
        [only] => only.clone(),
        [first, rest @ ..] => first.clone() + nest(rest),
    }
}








/// Whether the term is the literal `n`.
fn is_lit(t: &Term, n: u128) -> bool {
    matches!(t, Term::Lit(k) if *k == n)
}




