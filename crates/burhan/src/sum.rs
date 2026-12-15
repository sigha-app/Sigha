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

use crate::kernel::{Error, Expr, Prop, Thm};
use crate::peano::{add_assoc_at, add_comm_at};
use crate::recorder::{add_congr, refl, sym, trans};

/// The atoms of a sum, left to right.
fn atoms(t: &Expr) -> Vec<Expr> {
    match t {
        Expr::Add(a, b) => {
            let mut out = atoms(a);
            out.extend(atoms(b));
            out
        }
        _ => vec![t.clone()],
    }
}

/// A right-nested sum of the atoms, or the atom itself when there is one.
fn nest(atoms: &[Expr]) -> Expr {
    match atoms {
        [] => Expr::lit(0),
        [only] => only.clone(),
        [first, rest @ ..] => first.clone() + nest(rest),
    }
}

/// `nest(v) + y = nest(v with y's atoms appended)`, by associativity.
fn append(v: &[Expr], y: &Expr) -> Result<Thm, Error> {
    match v {
        [] => Err(Error::Shape("sum: no atoms to append to")),
        [_] => refl(&(nest(v) + y.clone())),
        [first, rest @ ..] => {
            // `(first + nest(rest)) + y = first + (nest(rest) + y)`, then the
            // recursion inside the second argument.
            let assoc = add_assoc_at(first, &nest(rest), y)?;
            let inner = append(rest, y)?;
            let congr = add_congr(&refl(first)?, &inner)?;
            trans(&assoc, &congr)
        }
    }
}

/// `t = nest(atoms(t))`.
fn to_nest(t: &Expr) -> Result<Thm, Error> {
    match t {
        Expr::Add(a, b) => {
            let left = to_nest(a)?;
            let right = to_nest(b)?;
            let congr = add_congr(&left, &right)?;
            // `nest(atoms(a)) + nest(atoms(b))` is what `congr` concludes; the target
            // is `nest(atoms(a) ++ atoms(b))`, and `append` is the bridge.
            let va = atoms(a);
            let bridge = append(&va, &nest(&atoms(b)))?;
            trans(&congr, &bridge)
        }
        _ => refl(t),
    }
}

/// `x + (y + rest) = y + (x + rest)`.
fn swap(x: &Expr, y: &Expr, rest: &Expr) -> Result<Thm, Error> {
    let here = x.clone() + (y.clone() + rest.clone());
    let grouped = (x.clone() + y.clone()) + rest.clone();
    let swapped = (y.clone() + x.clone()) + rest.clone();
    let there = y.clone() + (x.clone() + rest.clone());
    let ungroup = sym(&add_assoc_at(x, y, rest)?)?;
    let commute = add_congr(&add_comm_at(x, y)?, &refl(rest)?)?;
    let regroup = add_assoc_at(y, x, rest)?;
    let _ = &here;
    let _ = &grouped;
    let _ = &swapped;
    trans(&trans(&ungroup, &commute)?, &regroup).map(|t| {
        let _ = &there;
        t
    })
}

/// `nest(v) = nest(v with the atom at `k` moved to the front)`, for `k` in range.
fn bubble(v: &[Expr], k: usize) -> Result<Thm, Error> {
    if k == 0 {
        return refl(&nest(v));
    }
    // The swap at the innermost position, then the prefix put back around it. At the
    // last atom there is no rest to carry, so the step is commutativity itself rather
    // than the swap lemma, which needs a third argument.
    let mut inner = if k == v.len() - 1 {
        add_comm_at(&v[k - 1], &v[k])?
    } else {
        swap(&v[k - 1], &v[k], &nest(&v[k + 1..]))?
    };
    for i in (0..k - 1).rev() {
        inner = add_congr(&refl(&v[i])?, &inner)?;
    }
    Ok(inner)
}

/// `nest(v) = nest(sorted v)`, by insertion: the smallest atom goes to the front,
/// then the rest sorts itself.
fn sort_proof(v: &[Expr]) -> Result<Thm, Error> {
    if v.len() <= 1 {
        return refl(&nest(v));
    }
    let key = |e: &Expr| crate::artifact::show_term(e);
    let mut smallest = 0;
    for (i, e) in v.iter().enumerate() {
        if key(e) < key(&v[smallest]) {
            smallest = i;
        }
    }
    let mut moved = v.to_vec();
    let head = moved.remove(smallest);
    moved.insert(0, head);
    let front = bubble(v, smallest)?;
    let rest = sort_proof(&moved[1..])?;
    let congr = add_congr(&refl(&moved[0])?, &rest)?;
    trans(&front, &congr)
}

/// `t = canonical(t)`, with the canonical form returned beside the proof.
pub fn canonical(t: &Expr) -> Result<(Expr, Thm), Error> {
    let v = atoms(t);
    let flat = to_nest(t)?;
    let ordered = sort_proof(&v)?;
    let proof = trans(&flat, &ordered)?;
    // The canonical form is read off the proof, not computed beside it. A second
    // computation is a second sort, and two sorts that disagree by one swap would
    // hand back a term the proof does not end at - which is what the first version of
    // this function did, and `trans` refused it in the measurement.
    let Prop::Eq(_, canonical) = proof.concl() else {
        return Err(Error::Shape("sum: the normalisation did not end at an equation"));
    };
    Ok((canonical.clone(), proof))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::Prop;

    fn v(name: &str) -> Expr {
        Expr::var(name)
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
    fn two_orders_of_the_same_atoms_meet() {
        let left = (v("b") + v("a")) + v("c");
        let right = v("a") + (v("c") + v("b"));
        let (cl, pl) = canonical(&left).unwrap();
        let (cr, pr) = canonical(&right).unwrap();
        assert_eq!(cl, cr, "same atoms, same canonical form");
        let proof = trans(&pl, &sym(&pr).unwrap()).unwrap();
        assert_eq!(proof.concl(), &Prop::Eq(left, right));
        assert_eq!(proof.derivation_state(), "emittable");
    }
}
