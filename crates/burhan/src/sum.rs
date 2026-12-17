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



#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::Prop;

    fn v(name: &str) -> Term {
        Term::var(name)
    }

    #[test]
    fn a_sum_sorts_and_the_proof_holds() {
        let t = (v("c") + v("a")) + v("b");
        let (canon, proof) = canonical(&t).unwrap();
        assert_eq!(
            crate::artifact::show_term(&canon),
            crate::artifact::show_term(&(v("a") + (v("b") + v("c")))),
            "the canonical form is the atoms in sorted order, right-nested"
        );
        assert_eq!(proof.concl(), &Prop::Eq(t.clone(), canon));
        assert_eq!(proof.derivation_state(), "emittable");
        assert!(proof.hyps().is_empty());
    }

    #[test]
    fn a_sum_already_in_order_is_its_own_canonical_form() {
        let t = v("a") + (v("b") + v("c"));
        let (canon, proof) = canonical(&t).unwrap();
        assert_eq!(canon, t);
        assert!(crate::recorder::emit(&proof).is_ok());
    }

    #[test]
    fn a_numeral_evaluates_and_the_derivation_replays() {
        // `1 + 0 = 1`, and the step has to be a step the checker can run again. This test
        // failed the first time because `eval_numeral` called `kernel::eval_lit` instead of
        // `recorder::eval_lit`: the arithmetic was right and the derivation was a hole, and
        // the layer's own check refused the theorem it built. A numeral step that the
        // checker cannot replay is not a step, whatever it computes.
        let t = Term::lit(1) + Term::lit(0);
        let (n, proof) = eval_numeral(&t).unwrap();
        assert_eq!(n, 1);
        assert_eq!(proof.concl(), &Prop::Eq(t, Term::lit(1)));
        assert_eq!(
            proof.derivation_state(),
            "emittable",
            "the numeral step has to be replayable, not only correct"
        );
    }

    #[test]
    fn two_orders_of_the_same_atoms_meet() {
        let left = (v("b") + v("a")) + v("c");
        let right = v("a") + (v("c") + v("b"));
        let (cl, pl) = canonical(&left).unwrap();
        let (cr, pr) = canonical(&right).unwrap();
        assert_eq!(cl, cr, "same atoms, same canonical form");
        let proof = trans(nat_env(), &pl, &sym(nat_env(), &pr).unwrap()).unwrap();
        assert_eq!(proof.concl(), &Prop::Eq(left, right));
        assert_eq!(proof.derivation_state(), "emittable");
    }
}
