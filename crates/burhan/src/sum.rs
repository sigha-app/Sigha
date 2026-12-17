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
use crate::peano::{add_assoc_at, add_comm_at, mul_comm_at, mul_zero_at, one_mul_at};
use crate::recorder::{add_congr, mul_congr, refl, sym, trans};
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

/// `nest(v) + y = nest(v with y's atoms appended)`, by associativity.
fn append(v: &[Term], y: &Term) -> Result<Thm, Error> {
    match v {
        [] => Err(Error::Shape("sum: no atoms to append to")),
        [_] => refl(nat_env(), &(nest(v) + y.clone())),
        [first, rest @ ..] => {
            // `(first + nest(rest)) + y = first + (nest(rest) + y)`, then the
            // recursion inside the second argument.
            let assoc = add_assoc_at(first, &nest(rest), y)?;
            let inner = append(rest, y)?;
            let congr = add_congr(nat_env(), &refl(nat_env(), first)?, &inner)?;
            trans(nat_env(), &assoc, &congr)
        }
    }
}

/// `t = nest(atoms(t))`.
fn to_nest(t: &Term) -> Result<Thm, Error> {
    match t {
        _ if add_parts(t).is_some() => { let (a, b) = add_parts(t).unwrap(); 
            let left = to_nest(a)?;
            let right = to_nest(b)?;
            let congr = add_congr(nat_env(), &left, &right)?;
            // `nest(atoms(a)) + nest(atoms(b))` is what `congr` concludes; the target
            // is `nest(atoms(a) ++ atoms(b))`, and `append` is the bridge.
            let va = atoms(a);
            let bridge = append(&va, &nest(&atoms(b)))?;
            trans(nat_env(), &congr, &bridge)
        }
        _ => refl(nat_env(), t),
    }
}

/// `x + (y + rest) = y + (x + rest)`.
fn swap(x: &Term, y: &Term, rest: &Term) -> Result<Thm, Error> {
    let here = x.clone() + (y.clone() + rest.clone());
    let grouped = (x.clone() + y.clone()) + rest.clone();
    let swapped = (y.clone() + x.clone()) + rest.clone();
    let there = y.clone() + (x.clone() + rest.clone());
    let ungroup = sym(nat_env(), &add_assoc_at(x, y, rest)?)?;
    let commute = add_congr(nat_env(), &add_comm_at(x, y)?, &refl(nat_env(), rest)?)?;
    let regroup = add_assoc_at(y, x, rest)?;
    let _ = &here;
    let _ = &grouped;
    let _ = &swapped;
    trans(nat_env(), &trans(nat_env(), &ungroup, &commute)?, &regroup).map(|t| {
        let _ = &there;
        t
    })
}

/// `nest(v) = nest(v with the atom at `k` moved to the front)`, for `k` in range.
///
/// Moving it one place left is `swap`; moving it `k` places is that, `k` times, and the
/// recursion is what makes the second step possible. The first version of this function
/// swapped once at the innermost position and then wrapped the result in `add_congr`
/// with `refl`, which changes nothing: for `k >= 2` it proved
/// `a + (b + 0) = a + (0 + b)` and called it `0 + (a + b)`, and `trans` refused it with
/// `Mismatch("trans: the middle terms differ")`. That refusal is why seven goals whose
/// two sides hold the same atoms stopped anyway.
fn bubble(v: &[Term], k: usize) -> Result<Thm, Error> {
    if k == 0 || v.len() <= 1 {
        return refl(nat_env(), &nest(v));
    }
    // The atom first reaches the front of the tail, then swaps past the head.
    let inner = bubble(&v[1..], k - 1)?;
    let congr = add_congr(nat_env(), &refl(nat_env(), &v[0])?, &inner)?;
    let mut tail = v[1..].to_vec();
    tail.remove(k - 1);
    // With nothing after the pair there is no `rest` to carry, and `swap` would prove
    // `x + (y + 0)` instead of `x + y`: the last move is commutativity itself.
    let step = if tail.is_empty() {
        add_comm_at(&v[0], &v[k])?
    } else {
        swap(&v[0], &v[k], &nest(&tail))?
    };
    trans(nat_env(), &congr, &step)
}

/// `nest(v) = nest(sorted v)`, by insertion: the smallest atom goes to the front,
/// then the rest sorts itself.
fn sort_proof(v: &[Term]) -> Result<Thm, Error> {
    if v.len() <= 1 {
        return refl(nat_env(), &nest(v));
    }
    let key = |e: &Term| crate::artifact::show_term(e);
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
    let congr = add_congr(nat_env(), &refl(nat_env(), &moved[0])?, &rest)?;
    trans(nat_env(), &front, &congr)
}

/// `t = t with every product's two factors in the printed order`.
///
/// A product of two atoms is one atom to the sum sort, so `a * b` and `b * a` would sort
/// as different atoms and two equal sums would stop with different canonical forms. The
/// step is `mul_comm_at`, which is a two-factor swap and nothing more: no goal in the
/// library needs a product of three factors rearranged, so associativity of `*` is not
/// part of this and the sort stays a sort over atoms.
///
/// A subtree already in order comes back as `refl`, and `canonical` uses the identity when
/// the whole term is unchanged, so a proof that closed before this step existed keeps its
/// derivation and its step count.
fn sort_factors(t: &Term) -> Result<(Term, Thm), Error> {
    match t {
        _ if add_parts(t).is_some() => { let (a, b) = add_parts(t).unwrap(); 
            let (a2, pa) = sort_factors(a)?;
            let (b2, pb) = sort_factors(b)?;
            if &a2 == a.as_ref() && &b2 == b.as_ref() {
                return Ok((t.clone(), refl(nat_env(), t)?));
            }
            let congr = add_congr(nat_env(), &pa, &pb)?;
            Ok((a2 + b2, congr))
        }
        _ if mul_parts(t).is_some() => { let (a, b) = mul_parts(t).unwrap(); 
            let (a2, pa) = sort_factors(a)?;
            let (b2, pb) = sort_factors(b)?;
            let key = |e: &Term| crate::artifact::show_term(e);
            let flip = key(&b2) < key(&a2);
            // A unit or a zero factor collapses the product before the order matters:
            // `1 * x`, `x * 1`, `0 * x` and `x * 0` are four shapes the library states,
            // and after the collapse there is no product of two atoms left.
            let unit = is_lit(&a2, 1) || is_lit(&b2, 1);
            let zero = is_lit(&a2, 0) || is_lit(&b2, 0);
            if &a2 == a.as_ref() && &b2 == b.as_ref() && !flip && !unit && !zero {
                return Ok((t.clone(), refl(nat_env(), t)?));
            }
            let congr = mul_congr(nat_env(), &pa, &pb)?;
            if is_lit(&a2, 1) {
                let step = one_mul_at(&b2)?;
                return Ok((b2.clone(), trans(nat_env(), &congr, &step)?));
            }
            if is_lit(&b2, 1) {
                let comm = mul_comm_at(&a2, &b2)?;
                let step = one_mul_at(&a2)?;
                return Ok((a2.clone(), trans(nat_env(), &trans(nat_env(), &congr, &comm)?, &step)?));
            }
            if is_lit(&a2, 0) {
                let comm = mul_comm_at(&a2, &b2)?;
                let step = mul_zero_at(&b2)?;
                return Ok((Term::lit(0), trans(nat_env(), &trans(nat_env(), &congr, &comm)?, &step)?));
            }
            if is_lit(&b2, 0) {
                let step = mul_zero_at(&a2)?;
                return Ok((Term::lit(0), trans(nat_env(), &congr, &step)?));
            }
            if flip {
                let swap = mul_comm_at(&a2, &b2)?;
                let proof = trans(nat_env(), &congr, &swap)?;
                Ok((b2.clone() * a2.clone(), proof))
            } else {
                Ok((a2 * b2, congr))
            }
        }
        // A term that is neither a sum nor a product is its own factor form, and the
        // arm says so where the law can read it.
        _ => {
            sigha_base::law!(catchall);
            Ok((t.clone(), refl(nat_env(), t)?))
        }
    }
}

/// `t = Lit n` when `t` is built only from numerals with `+` and `*`.
pub fn eval_numeral(t: &Term) -> Result<(u128, Thm), Error> {
    match t {
        Term::Lit(n) => Ok((*n, refl(nat_env(), t)?)),
        _ if add_parts(t).is_some() => { let (a, b) = add_parts(t).unwrap(); 
            let (x, pa) = eval_numeral(a)?;
            let (y, pb) = eval_numeral(b)?;
            let congr = add_congr(nat_env(), &pa, &pb)?;
            let step = crate::recorder::eval_lit(crate::numeral::Op::Add, x, y)?;
            Ok((x + y, trans(nat_env(), &congr, &step)?))
        }
        _ if mul_parts(t).is_some() => { let (a, b) = mul_parts(t).unwrap(); 
            let (x, pa) = eval_numeral(a)?;
            let (y, pb) = eval_numeral(b)?;
            let congr = mul_congr(nat_env(), &pa, &pb)?;
            let step = crate::recorder::eval_lit(crate::numeral::Op::Mul, x, y)?;
            Ok((x * y, trans(nat_env(), &congr, &step)?))
        }
        _ => Err(Error::Shape("eval_numeral: the term has something that is not a numeral")),
    }
}

/// Whether the term is the literal `n`.
fn is_lit(t: &Term, n: u128) -> bool {
    matches!(t, Term::Lit(k) if *k == n)
}

/// `t = canonical(t)`, with the canonical form returned beside the proof.
pub fn canonical(t: &Term) -> Result<(Term, Thm), Error> {
    let (sorted, by_factors) = sort_factors(t)?;
    if &sorted == t {
        return sum_canonical(t);
    }
    let (canon, by_order) = sum_canonical(&sorted)?;
    let proof = trans(nat_env(), &by_factors, &by_order)?;
    Ok((canon, proof))
}

/// The sum sort on its own: `t = canonical(t)` with the atoms ordered.
fn sum_canonical(t: &Term) -> Result<(Term, Thm), Error> {
    let v = atoms(t);
    let flat = to_nest(t)?;
    let ordered = sort_proof(&v)?;
    let proof = trans(nat_env(), &flat, &ordered)?;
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
