//! A product of any number of factors, put into one shape.
//!
//! `same_terms` in `eisenstein_nt` permutes the summands of a sum and orders the
//! two factors of each product. It does not relate `(a*b)*(c*d)` to `(a*c)*(b*d)`:
//! those are products of four factors written two ways and two different terms.
//! This module does that one thing - the factors flattened, ordered by printed
//! shape, nested to the right - with one `mul_comm` or `mul_assoc` per move. It is
//! a permutation and not a computation: a factor that is not on the other side is
//! an error, never something to work out.
//!
//! The reason it is here and not in `peano`: the tensor argument needs
//! `(lam*u0*v0)*(lam*u1*v1) = (lam*u0*v1)*(lam*u1*v0)`, which is the statement
//! that a rank-one two-by-two matrix has determinant zero. That is six factors
//! per side, and it is the same normal form the rational congruence needed.

use crate::kernel::{Error, Term, Thm};
use crate::recorder::{add_congr, eval_lit, mul_congr, refl, succ_congr, succ_lit, succ_mul_ax, sym, z_intro, zero_add_ax, zero_mul_ax};
use crate::peano;
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts};

/// The printed shape of a term, which is the order the factors are put in.
fn shape(e: &Term) -> String {
    format!("{e:?}")
}

/// A summand split into its numeral coefficient and its monomial.
///
/// The product normal form puts the numeral factors at the front, so a summand is
/// `Lit(c) * M` with `M` a product of variables, or `M` itself when there is no
/// numeral at all, which is the coefficient one.
fn coefficient(e: &Term) -> (u128, Term) {
    match e {
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); match a.as_ref() {
            Term::Lit(c) => (*c, b.as_ref().clone()),
            _ => (1, e.clone()),
        } },
        _ => (1, e.clone()),
    }
}

/// The key a summand is sorted by: its monomial, not its coefficient.
///
/// Two summands with the same monomial are the same term up to their coefficients,
/// and they have to be adjacent before they can be collected, so the numeral must
/// not be part of the key.
fn monomial_key(e: &Term) -> String {
    shape(&coefficient(e).1)
}

/// The factors of a product, flattened, left to right.
fn factors(e: &Term, out: &mut Vec<Term>) {
    match e {
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); 
            factors(a, out);
            factors(b, out);
        }
        _ => out.push(e.clone()),
    }
}

/// A list of factors as one product, nested to the right.
fn rebuild(list: &[Term]) -> Term {
    match list.len() {
        1 => list[0].clone(),
        _ => list[0].clone() * rebuild(&list[1..]),
    }
}

/// `x * ys = result`, with `ys` a sorted product already nested to the right.
///
/// `x` goes in at the first place its shape is at most the next factor's, and the
/// proof is one `mul_assoc` and one `mul_comm` per level it passes. The result is
/// sorted again, so the caller can insert the next factor into it.
fn insert(x: &Term, ys: &Term) -> Result<(Term, Thm), Error> {
    match ys {
        _ if mul_parts(ys).is_some() => { let (y, rest) = mul_parts(ys).unwrap(); 
            let y = y.as_ref().clone();
            let rest = rest.as_ref().clone();
            if shape(x) <= shape(&y) {
                let term = x.clone() * ys.clone();
                Ok((term.clone(), refl(nat_env(), &term)?))
            } else {
                let (inside, proof) = insert(x, &rest)?;
                let chained = peano::chain(&[
                    sym(nat_env(), &peano::mul_assoc_at(x, &y, &rest)?)?, // x*(y*rest) = (x*y)*rest
                    mul_congr(nat_env(), &peano::mul_comm_at(x, &y)?, &refl(nat_env(), &rest)?)?, // = (y*x)*rest
                    peano::mul_assoc_at(&y, x, &rest)?,                // = y*(x*rest)
                    mul_congr(nat_env(), &refl(nat_env(), &y)?, &proof)?,    // = y*(inserted)
                ])?;
                Ok((y.clone() * inside, chained))
            }
        }
        _ => {
            if shape(x) <= shape(ys) {
                let term = x.clone() * ys.clone();
                Ok((term.clone(), refl(nat_env(), &term)?))
            } else {
                let term = ys.clone() * x.clone();
                Ok((term.clone(), sym(nat_env(), &peano::mul_comm_at(ys, x)?)?))
            }
        }
    }
}

/// `rebuild(xs)*b2 = x1*(x2*(...*(xn*b2)))`: the left spine carried onto the
/// right, one `mul_assoc` per factor.
fn right_spine(xs: &[Term], b2: &Term) -> Result<(Term, Thm), Error> {
    if xs.is_empty() {
        return Ok((b2.clone(), refl(nat_env(), b2)?));
    }
    if xs.len() == 1 {
        let term = xs[0].clone() * b2.clone();
        return Ok((term.clone(), refl(nat_env(), &term)?));
    }
    let head = xs[0].clone();
    let tail = rebuild(&xs[1..]);
    let (inside, proof) = right_spine(&xs[1..], b2)?;
    let step = peano::mul_assoc_at(&head, &tail, b2)?; // (head*tail)*b2 = head*(tail*b2)
    let rest = mul_congr(nat_env(), &refl(nat_env(), &head)?, &proof)?; // = head*inside
    let chained = peano::chain(&[step, rest])?;
    Ok((head.clone() * inside, chained))
}

/// `prefix * inner = prefix * next`, given `inner = next`.
fn lift(prefix: &[Term], proof: &Thm) -> Result<Thm, Error> {
    if prefix.is_empty() {
        return Ok(proof.clone());
    }
    let inner = lift(&prefix[1..], proof)?;
    mul_congr(nat_env(), &refl(nat_env(), &prefix[0])?, &inner)
}

/// Is this term the numeral zero?
fn is_zero(e: &Term) -> bool {
    matches!(e, Term::Lit(0))
}

/// Is this term the numeral one?
fn is_one(e: &Term) -> bool {
    matches!(e, Term::Lit(1))
}

/// `1 * x = x`.
///
/// `1` is `S(0)`, `S(0)*x` is `0*x + x`, `0*x` is `0`, and `0 + x` is `x`. The
/// numeral is read as a successor first because every rule about multiplication
/// is stated at a successor, not at a literal.
fn one_mul(x: &Term) -> Result<Thm, Error> {
    // `1 * x` is `Lit(1) * x`, and the rule about multiplication is stated at
    // `S(0)`, so the literal is turned into a successor first and back into the
    // numeral only where `add_zero` closes the sum.
    peano::chain(&[
        mul_congr(nat_env(), &sym(nat_env(), &succ_lit(nat_env(), 0)?)?, &refl(nat_env(), x)?)?,
        succ_mul_ax(&Term::lit(0), x)?,
        add_congr(nat_env(), &refl(nat_env(), x)?, &zero_mul_ax(x)?)?,
        peano::add_zero_at(x)?,
    ])
}

/// `x * 1 = x`.
fn mul_one(x: &Term) -> Result<Thm, Error> {
    peano::chain(&[
        mul_congr(nat_env(), &refl(nat_env(), x)?, &sym(nat_env(), &succ_lit(nat_env(), 0)?)?)?,
        peano::mul_succ_at(x, &Term::lit(0))?,
        add_congr(nat_env(), &peano::mul_zero_at(x)?, &refl(nat_env(), x)?)?,
        zero_add_ax(x)?,
    ])
}

/// Does this sum carry a zero summand?
fn has_zero_summand(e: &Term) -> bool {
    match e {
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); has_zero_summand(a) || has_zero_summand(b) },
        other => is_zero(other),
    }
}

/// A sum with its zero summands dropped, and the proof.
fn fold_sum(e: &Term) -> Result<(Term, Thm), Error> {
    match e {
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); 
            let (a2, pa) = fold_sum(a)?;
            let (b2, pb) = fold_sum(b)?;
            let joined = add_congr(nat_env(), &pa, &pb)?;
            if is_zero(&a2) {
                Ok((b2.clone(), peano::chain(&[joined, zero_add_ax(&b2)?])?))
            } else if is_zero(&b2) {
                Ok((a2.clone(), peano::chain(&[joined, peano::add_zero_at(&a2)?])?))
            } else {
                Ok((a2 + b2, joined))
            }
        }
        _ => { sigha_base::law!(catchall); Ok((e.clone(), refl(nat_env(), e)?)) }
    }
}

/// `e = rebuild(sorted factors of e)`, and the canonical form.
pub fn normal(e: &Term) -> Result<(Term, Thm), Error> {
    match e {
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); 
            let (a2, left) = normal(a)?;
            let (b2, right) = normal(b)?;
            let joined = mul_congr(nat_env(), &left, &right)?; // a*b = a2*b2
            // A numeral is folded before the factors are sorted: a product with a
            // zero is zero, and a product with a one is the other factor. Without
            // this every identity written with numerals carries them as factors.
            if is_zero(&a2) || is_zero(&b2) {
                let fold = if is_zero(&a2) {
                    zero_mul_ax(&b2)?
                } else {
                    peano::mul_zero_at(&a2)?
                };
                return Ok((Term::lit(0), peano::chain(&[joined, fold])?));
            }
            if is_one(&a2) {
                return Ok((b2.clone(), peano::chain(&[joined, one_mul(&b2)?])?));
            }
            if is_one(&b2) {
                return Ok((a2.clone(), peano::chain(&[joined, mul_one(&a2)?])?));
            }
            let mut xs = Vec::new();
            factors(&a2, &mut xs);
            // a2*b2 is a2's spine times b2, so the factors of a2 come out of the
            // left of the product one at a time. The spine is already right-nested
            // because `normal` rebuilt it that way, so no associativity is needed
            // to see a2 as x1*(x2*(...*(xn*b2))).
            let (spine_term, spine) = right_spine(&xs, &b2)?;
            let _ = &spine_term;
            let mut cur = b2.clone();
            let mut steps: Vec<Thm> = vec![joined, spine];
            for idx in (0..xs.len()).rev() {
                let (next, proof) = insert(&xs[idx], &cur)?;
                // the term at this point is prefix*(xs[idx]*cur)
                let wrapped = lift(&xs[..idx], &proof)?;
                steps.push(wrapped);
                cur = next;
            }
            let canonical = peano::chain(&steps)?;
            // the numeral factors at the front of the canonical product are
            // multiplied together, so `2*2` and `4` are one term
            let (folded, literals) = fold_product_literals(&cur)?;
            Ok((folded, peano::chain(&[canonical, literals])?))
        }
        _ => { sigha_base::law!(catchall); Ok((e.clone(), refl(nat_env(), e)?)) }
    }
}

/// `(lam*u0*v0)*(lam*u1*v1) = (lam*u0*v1)*(lam*u1*v0)`: the determinant of the
/// rank-one matrix `lam * u v^T` is zero.
///
/// The two sides are the same six factors - `lam` twice, `u0`, `u1`, `v0`, `v1` -
/// and `normal` carries both to one shape, so the proof is the two normalisations
/// joined at the middle. Nothing is computed and nothing is distributed.
pub fn rank_one_determinant(
    lam: &Term,
    u0: &Term,
    u1: &Term,
    v0: &Term,
    v1: &Term,
) -> Result<Thm, Error> {
    let p = |x: &Term, y: &Term| x.clone() * y.clone();
    let lhs = p(&p(&p(lam, u0), v0), &p(&p(lam, u1), v1));
    let rhs = p(&p(&p(lam, u0), v1), &p(&p(lam, u1), v0));
    let (n1, first) = normal(&lhs)?;
    let (n2, second) = normal(&rhs)?;
    if n1 != n2 {
        return Err(Error::Mismatch(
            "rank_one_determinant: the two sides are not the same product",
        ));
    }
    peano::chain(&[first, sym(nat_env(), &second)?])
}


/// The summands of a sum, flattened, left to right.
fn summands(e: &Term, out: &mut Vec<Term>) {
    match e {
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); 
            summands(a, out);
            summands(b, out);
        }
        _ => out.push(e.clone()),
    }
}

/// A list of summands as one sum, nested to the right.
fn rebuild_sum(list: &[Term]) -> Term {
    match list.len() {
        1 => list[0].clone(),
        _ => list[0].clone() + rebuild_sum(&list[1..]),
    }
}


/// `prefix + inner = prefix + next`, given `inner = next`.
/// Every product of a sum opened out, and the proof.
///
/// `x*(y+z)` becomes `x*y + x*z` and `(y+z)*x` becomes `y*x + z*x`, recursively,
/// until no product has a sum as a factor. This is the step `ring` did inside its
/// normal form; here it is written out with `distrib_at` and `mul_distrib_right`.
pub fn distributed(e: &Term) -> Result<(Term, Thm), Error> {
    match e {
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); 
            let (a2, pa) = distributed(a)?;
            let (b2, pb) = distributed(b)?;
            Ok((a2 + b2, add_congr(nat_env(), &pa, &pb)?))
        }
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); 
            let (a2, pa) = distributed(a)?;
            let (b2, pb) = distributed(b)?;
            let joined = mul_congr(nat_env(), &pa, &pb)?;
            match &b2 {
                _ if add_parts(&b2).is_some() => { let (p, q) = add_parts(&b2).unwrap(); 
                    let split = peano::distrib_at(&a2, p, q)?;
                    let opened = a2.clone() * p.as_ref().clone() + a2.clone() * q.as_ref().clone();
                    let (value, tail) = distributed(&opened)?;
                    Ok((value, peano::chain(&[joined, split, tail])?))
                }
                _ => match &a2 {
                    _ if add_parts(&a2).is_some() => { let (p, q) = add_parts(&a2).unwrap(); 
                        let split = peano::mul_distrib_right(&b2, p, q)?;
                        let opened =
                            p.as_ref().clone() * b2.clone() + q.as_ref().clone() * b2.clone();
                        let (value, tail) = distributed(&opened)?;
                        Ok((value, peano::chain(&[joined, split, tail])?))
                    }
                    _ => { sigha_base::law!(catchall); Ok((a2 * b2, joined)) }
                },
            }
        }
        Term::Succ(a) => {
            let (a2, pa) = distributed(a)?;
            Ok((Term::Succ(Box::new(a2)), succ_congr(nat_env(), &pa)?))
        }
        _ => { sigha_base::law!(catchall); Ok((e.clone(), refl(nat_env(), e)?)) }
    }
}

/// Every summand in the product normal form, keeping the sum's shape.
fn products_normal(e: &Term) -> Result<(Term, Thm), Error> {
    match e {
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); 
            let (a2, pa) = products_normal(a)?;
            let (b2, pb) = products_normal(b)?;
            Ok((a2 + b2, add_congr(nat_env(), &pa, &pb)?))
        }
        _ => normal(e),
    }
}

/// A right-nested sum, and the proof.
fn right_nest_sum(e: &Term) -> Result<(Term, Thm), Error> {
    match e {
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); 
            let (a2, pa) = right_nest_sum(a)?;
            let (b2, pb) = right_nest_sum(b)?;
            let joined = add_congr(nat_env(), &pa, &pb)?;
            match &a2 {
                _ if add_parts(&a2).is_some() => { let (head, rest) = add_parts(&a2).unwrap(); 
                    let head = head.as_ref().clone();
                    let rest = rest.as_ref().clone();
                    let step = peano::add_assoc_at(&head, &rest, &b2)?;
                    let (inside, tail) = right_nest_sum(&(rest + b2.clone()))?;
                    let chained =
                        peano::chain(&[joined, step, add_congr(nat_env(), &refl(nat_env(), &head)?, &tail)?])?;
                    Ok((head.clone() + inside, chained))
                }
                _ => { sigha_base::law!(catchall); Ok((a2 + b2, joined)) }
            }
        }
        _ => { sigha_base::law!(catchall); Ok((e.clone(), refl(nat_env(), e)?)) }
    }
}

/// `rebuild(list) = rebuild(list[..mid]) + rebuild(list[mid..])`.
///
/// The right-nested sum split at one place: one `add_assoc` per factor left of the
/// split, and the recursion carries the tail.
fn split_right(list: &[Term], mid: usize) -> Result<Thm, Error> {
    let head = list[0].clone();
    let right = rebuild_sum(&list[mid..]);
    if mid == 1 {
        let want = head.clone() + rebuild_sum(&list[1..]);
        return Ok(refl(nat_env(), &want)?);
    }
    let inside = split_right(&list[1..], mid - 1)?;
    let tail_left = rebuild_sum(&list[1..mid]);
    peano::chain(&[
        add_congr(nat_env(), &refl(nat_env(), &head)?, &inside)?,
        sym(nat_env(), &peano::add_assoc_at(&head, &tail_left, &right)?)?,
    ])
}

/// The two sorted lists merged, and `rebuild(xs) + rebuild(ys) = rebuild(merged)`.
///
/// One element is taken off the front of one of the two and the rest is the same
/// problem, so each element moves once per level of the sort instead of once per
/// element of the accumulated sum.
fn merge_sorted(xs: &[Term], ys: &[Term]) -> Result<(Vec<Term>, Thm), Error> {
    if xs.is_empty() || ys.is_empty() {
        let nonempty = if xs.is_empty() { ys } else { xs };
        let term = rebuild_sum(nonempty);
        return Ok((nonempty.to_vec(), refl(nat_env(), &term)?));
    }
    let (x, y) = (xs[0].clone(), ys[0].clone());
    let ys_sum = rebuild_sum(ys);
    if monomial_key(&x) <= monomial_key(&y) {
        let (rest, proof) = merge_sorted(&xs[1..], ys)?;
        let mut merged = vec![x.clone()];
        merged.extend(rest);
        let chained = if xs.len() == 1 {
            // `rebuild(xs)` is `x` itself and the recursive call is the identity
            let term = x.clone() + ys_sum;
            refl(nat_env(), &term)?
        } else {
            peano::chain(&[
                peano::add_assoc_at(&x, &rebuild_sum(&xs[1..]), &ys_sum)?,
                add_congr(nat_env(), &refl(nat_env(), &x)?, &proof)?,
            ])?
        };
        Ok((merged, chained))
    } else {
        if ys.len() == 1 {
            // `y` is smaller than every element of `xs`, so it goes in front and
            // the rest of the sum does not move.
            let xs_sum = rebuild_sum(xs);
            let mut merged = vec![y.clone()];
            merged.extend(xs.to_vec());
            return Ok((merged, peano::add_comm_at(&xs_sum, &y)?));
        }
        let (rest, proof) = merge_sorted(xs, &ys[1..])?;
        let mut merged = vec![y.clone()];
        merged.extend(rest);
        let xs_sum = rebuild_sum(xs);
        let yr_sum = rebuild_sum(&ys[1..]);
        let chained = peano::chain(&[
            sym(nat_env(), &peano::add_assoc_at(&xs_sum, &y, &yr_sum)?)?, // s+(y+yr) = (s+y)+yr
            add_congr(nat_env(), &peano::add_comm_at(&xs_sum, &y)?, &refl(nat_env(), &yr_sum)?)?, // = (y+s)+yr
            peano::add_assoc_at(&y, &xs_sum, &yr_sum)?,                // = y+(s+yr)
            add_congr(nat_env(), &refl(nat_env(), &y)?, &proof)?,            // = y+rebuild(rest)
        ])?;
        Ok((merged, chained))
    }
}

/// A right-nested sum of distinct terms, sorted by printed shape.
///
/// A merge sort and not an insertion: an insertion moves one element through the
/// whole accumulated sum, and a move through a right-nested sum costs steps that
/// grow with the depth it passes, so inserting `k` elements is quadratic in the
/// moves and worse than quadratic in the steps. Merging two sorted halves moves
/// each element once per level instead.
fn sort_sum(list: &[Term]) -> Result<(Term, Thm), Error> {
    fn go(list: &[Term]) -> Result<(Vec<Term>, Thm), Error> {
        if list.len() <= 1 {
            let term = rebuild_sum(list);
            return Ok((list.to_vec(), refl(nat_env(), &term)?));
        }
        let mid = list.len() / 2;
        let (l, pl) = go(&list[..mid])?;
        let (r, pr) = go(&list[mid..])?;
        let split = split_right(list, mid)?;
        let joined = add_congr(nat_env(), &pl, &pr)?;
        let (merged, pm) = merge_sorted(&l, &r)?;
        Ok((merged, peano::chain(&[split, joined, pm])?))
    }
    let (sorted, proof) = go(list)?;
    let term = rebuild_sum(&sorted);
    let (folded, literals) = fold_sum_literals(&term)?;
    Ok((folded, peano::chain(&[proof, literals])?))
}

/// Every summand written as `Lit(c) * M`, and the proof.
///
/// A summand with no numeral is `M`, and the coefficient is one, so it is written
/// `1 * M` here. That is what makes the form stable: the two sides of an identity
/// reach the same term whether the coefficient was written or not, and the
/// collection below has one shape to add.
fn coefficient_form(e: &Term) -> Result<(Term, Thm), Error> {
    match e {
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); 
            let (a2, pa) = coefficient_form(a)?;
            let (b2, pb) = coefficient_form(b)?;
            Ok((a2 + b2, add_congr(nat_env(), &pa, &pb)?))
        }
        _ => {
            let (c, m) = coefficient(e);
            if c == 1 {
                let term = Term::lit(1) * m.clone();
                Ok((term, sym(nat_env(), &one_mul(&m)?)?)) // `1 * M = M`, reversed
            } else {
                Ok((e.clone(), refl(nat_env(), e)?))
            }
        }
    }
}

/// The sorted summands with the ones that match added together, and the proof.
///
/// The sort key is the monomial, so every run of equal monomials is adjacent, and a
/// run `c1*M + (c2*M + ...)` is `(c1+c2+...)*M` by `mul_distrib_right` read
/// backwards. Without this the form cannot tell `2*x + 2*x` from `4*x`, which is
/// what `docs/burhan-routes-measured.md` records as the reason the partitions route
/// "does not collect like terms".
fn merge_two(a: &Term, b: &Term) -> Result<(Term, Thm), Error> {
    let (ca, ma) = coefficient(a);
    let (cb, mb) = coefficient(b);
    if ma != mb {
        return Err(Error::Shape("merge_two: two different monomials"));
    }
    let total = {
        sigha_base::law!(limits, unclassified);
        ca.checked_add(cb)
            .ok_or(Error::Numeral("the coefficient sum overflows u128"))?
    };
    let term = Term::Lit(total) * ma.clone();
    let added = sym(nat_env(), &peano::mul_distrib_right(
        &ma,
        &Term::Lit(ca),
        &Term::Lit(cb),
    )?)?; // c*M + c'*M = (c+c')*M, with the sum still written as a sum
    let sum_is_lit = mul_congr(nat_env(), 
        &eval_lit(nat_env(), crate::numeral::Op::Add, ca, cb)?,
        &refl(nat_env(), &ma)?,
    )?; // (c+c')*M = Lit(c+c')*M
    Ok((term, peano::chain(&[added, sum_is_lit])?))
}

/// The sorted summands with the ones that match added together, and the proof.
///
/// The sort key is the monomial, so every run of equal monomials is adjacent. The
/// run is folded from the left: the head of the list is merged into the leading
/// group of the already-collected tail, which keeps the result right-nested.
/// Without this the form cannot tell `2*x + 2*x` from `4*x`, which is what
/// `docs/burhan-routes-measured.md` records as the reason the partitions route
/// "does not collect like terms".
fn collect_sorted(list: &[Term]) -> Result<(Term, Thm), Error> {
    if list.is_empty() {
        return Err(Error::Shape("collect_sorted: an empty sum"));
    }
    let head = &list[0];
    if list.len() == 1 {
        return Ok((head.clone(), refl(nat_env(), head)?));
    }
    let (rest_term, rest_proof) = collect_sorted(&list[1..])?;
    let joined = add_congr(nat_env(), &refl(nat_env(), head)?, &rest_proof)?;
    let (_, mh) = coefficient(head);
    let (_, ms) = coefficient(&list[1]);
    if mh != ms {
        return Ok((head.clone() + rest_term, joined));
    }
    match &rest_term {
        _ if add_parts(&rest_term).is_some() => { let (s1, tail) = add_parts(&rest_term).unwrap(); 
            let (s1, tail) = (s1.as_ref().clone(), tail.as_ref().clone());
            let (group, merge) = merge_two(head, &s1)?;
            let assoc = sym(nat_env(), &peano::add_assoc_at(head, &s1, &tail)?)?; // head+(s1+tail) = (head+s1)+tail
            let cong = add_congr(nat_env(), &merge, &refl(nat_env(), &tail)?)?;
            Ok((
                group.clone() + tail,
                peano::chain(&[joined, assoc, cong])?,
            ))
        }
        _ => {
            let (group, merge) = merge_two(head, &rest_term)?;
            Ok((group, peano::chain(&[joined, merge])?))
        }
    }
}

/// A sum of products as one sorted sum of sorted products, and the proof.
///
/// This is a low-degree tool, and the price is steep enough that the degree is
/// worth checking before the call. Measured on the two identities this tree
/// actually tried:
///
/// - degree two in two variables: 12,393 + 8,087 steps, one side each.
/// - degree four in six variables: 308,092 + 213,848.
///
/// That is a factor of twenty-five for one step of degree. Anything that can be
/// written as the distribution laws instead should be: the product of two
/// three-term sums costs 17,395 here and 4,305 as `eisenstein::product_of_three_sums`.
///
/// `distributed` first, so every summand is a product of atoms; then each
/// summand is put in the product normal form, the sum is nested to the right, and
/// the summands are sorted by printed shape. Two spellings of one polynomial
/// arrive at the same term, so a proof about one is a proof about both.
pub fn polynomial(e: &Term) -> Result<(Term, Thm), Error> {
    let (open, step) = distributed(e)?;
    let (products, second) = products_normal(&open)?;
    // The fold is only walked when there is a zero to drop: on a sum with none it
    // would rebuild the whole sum with one `add_congr` per node and cost steps for
    // nothing.
    let (kept, folded) = if has_zero_summand(&products) {
        fold_sum(&products)?
    } else {
        (products.clone(), refl(nat_env(), &products)?)
    };
    if !matches!(kept, Term::add(..)) {
        let steps = vec![step, second, folded];
        return Ok((kept, peano::chain(&steps)?));
    }
    let (nested, third) = right_nest_sum(&kept)?;
    let (written, fourth) = coefficient_form(&nested)?;
    let mut list = Vec::new();
    summands(&written, &mut list);
    let (sorted, fifth) = sort_sum(&list)?;
    let mut sorted_list = Vec::new();
    summands(&sorted, &mut sorted_list);
    let (collected, sixth) = collect_sorted(&sorted_list)?;
    let steps = vec![step, second, folded, third, fourth, fifth, sixth];
    Ok((collected, peano::chain(&steps)?))
}

/// The value of a term built from numerals only, and the proof that it is that
/// numeral.
///
/// This is the coefficient tensor at the one monomial the empty product names: the
/// coefficient is computed here, in Rust, and the kernel carries one `eval_lit` per
/// operation and nothing else. The count is the shape of the term and not the size
/// of the numerals, because `eval_lit` is one kernel application whatever the two
/// literals are.
fn numeral_value(e: &Term) -> Result<Option<(u128, Thm)>, Error> {
    match e {
        Term::Lit(c) => Ok(Some((*c, refl(nat_env(), e)?))),
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); match (numeral_value(a)?, numeral_value(b)?) {
            (Some((x, pa)), Some((y, pb))) => {
                let sum = {
                    sigha_base::law!(limits, unclassified);
                    x.checked_add(y)
                        .ok_or(Error::Numeral("the numeral sum overflows u128"))?
                };
                let cong = add_congr(nat_env(), &pa, &pb)?; // a + b = L(x) + L(y)
                let lit = eval_lit(nat_env(), crate::numeral::Op::Add, x, y)?; // = L(x + y)
                Ok(Some((sum, peano::chain(&[cong, lit])?)))
            }
            _ => Ok(None),
        } },
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); match (numeral_value(a)?, numeral_value(b)?) {
            (Some((x, pa)), Some((y, pb))) => {
                let product = {
                    sigha_base::law!(limits, unclassified);
                    x.checked_mul(y)
                        .ok_or(Error::Numeral("the numeral product overflows u128"))?
                };
                let cong = mul_congr(nat_env(), &pa, &pb)?;
                let lit = eval_lit(nat_env(), crate::numeral::Op::Mul, x, y)?;
                Ok(Some((product, peano::chain(&[cong, lit])?)))
            }
            _ => Ok(None),
        } },
        _ => { sigha_base::law!(catchall); Ok(None) },
    }
}

/// `a = b` when both sides are numerals and the two values agree: one number, one
/// proof, no canonical term and no shape to compare.
fn numeral_identity(a: &Term, b: &Term) -> Result<Option<Thm>, Error> {
    match (numeral_value(a)?, numeral_value(b)?) {
        (Some((x, pa)), Some((y, pb))) if x == y => Ok(Some(peano::chain(&[pa, sym(nat_env(), &pb)?])?)),
        _ => Ok(None),
    }
}

/// `a = b` when the two sides are one polynomial written two ways.
///
/// Each side is carried to the canonical sum of sorted products; the two have to
/// be the same term, and a summand that is not on the other side is an error
/// rather than something to compute away.
pub fn identity(a: &Term, b: &Term) -> Result<Thm, Error> {
    if let Some(t) = numeral_identity(a, b)? {
        return Ok(t);
    }
    let (left, first) = polynomial(a)?;
    let (right, second) = polynomial(b)?;
    if left != right {
        return Err(Error::Mismatch("identity: the two sides are not one polynomial"));
    }
    peano::chain(&[first, sym(nat_env(), &second)?])
}

/// `ZEq(x1, x2, y1, y2)` when `x1 + y2 = y1 + x2` is one polynomial.
///
/// The integer equality `x1 - x2 = y1 - y2` is the natural equality
/// `x1 + y2 = y1 + x2`, which is what `z_intro` reads, so the integer version of
/// the normal form is this one bridge and nothing else: `identity` proves the sum
/// and the kernel reads it back as an equality of pairs.
pub fn z_eq_by_identity(x1: &Term, x2: &Term, y1: &Term, y2: &Term) -> Result<Thm, Error> {
    let left = x1.clone() + y2.clone();
    let right = y1.clone() + x2.clone();
    let proof = identity(&left, &right)?;
    z_intro(x1, x2, y1, y2, &proof)
}

/// `s * u v^T` has determinant zero, for `s` an integer `(sp, sn)` and `u`, `v`
/// naturals.
///
/// The two coordinates of the first product of the determinant are
/// `sp*sp*P + sn*sn*P` and `sp*sn*P + sn*sp*P` with `P = (u0*v0)*(u1*v1)`, and the
/// second product is the same with `Q = (u0*v1)*(u1*v0)`. The determinant is zero
/// exactly when `P = Q`, which is the natural rank-one lemma at four factors; with
/// that substituted the two sides of the integer equation are the same sum in two
/// orders, so one `add_comm` closes it. The pair encoding costs nothing here: the
/// price is the number of factors in `P`, not the number of coordinates.
pub fn rank_one_determinant_z(
    sp: &Term,
    sn: &Term,
    u0: &Term,
    u1: &Term,
    v0: &Term,
    v1: &Term,
) -> Result<Thm, Error> {
    let p = |x: &Term, y: &Term| x.clone() * y.clone();
    let big_p = p(&p(u0, v0), &p(u1, v1));
    let big_q = p(&p(u0, v1), &p(u1, v0));
    let pq = identity(&big_p, &big_q)?; // P = Q
    let qp = sym(nat_env(), &pq)?; //         Q = P
    // the four coordinates of the two products in the determinant
    let a1 = p(&p(sp, sp), &big_p) + p(&p(sn, sn), &big_p);
    let a2 = p(&p(sp, sn), &big_p) + p(&p(sn, sp), &big_p);
    let b1 = p(&p(sp, sp), &big_q) + p(&p(sn, sn), &big_q);
    let b2 = p(&p(sp, sn), &big_q) + p(&p(sn, sp), &big_q);
    let rewrite = |x: &Term, y: &Term| -> Result<Thm, Error> {
        // (x*Q) + (y*Q) = (x*P) + (y*P)
        let first = mul_congr(nat_env(), &refl(nat_env(), x)?, &qp)?;
        let second = mul_congr(nat_env(), &refl(nat_env(), y)?, &qp)?;
        add_congr(nat_env(), &first, &second)
    };
    let b1_rewritten = rewrite(&p(sp, sp), &p(sn, sn))?; // b1 = (sp*sp)*P + (sn*sn)*P
    let b2_rewritten = rewrite(&p(sp, sn), &p(sn, sp))?; // b2 = (sp*sn)*P + (sn*sp)*P
    let _b1p = p(&p(sp, sp), &big_p) + p(&p(sn, sn), &big_p);
    let b2p = p(&p(sp, sn), &big_p) + p(&p(sn, sp), &big_p);
    let chained = peano::chain(&[
        add_congr(nat_env(), &refl(nat_env(), &a1)?, &b2_rewritten)?, // a1 + b2 = a1 + b2'
        peano::add_comm_at(&a1, &b2p)?,                         //        = b2' + a1
        sym(nat_env(), &add_congr(nat_env(), &refl(nat_env(), &a2)?, &b1_rewritten)?)?, // = a2 + b1
    ])?;
    let left = a1.clone() + b2.clone();
    let right = a2.clone() + b1.clone();
    let zero = Term::lit(0);
    let with_zero = peano::chain(&[
        peano::add_zero_at(&left)?,                        // left + 0 = left
        chained,                                           //        = right
        sym(nat_env(), &zero_add_ax(&right)?)?,       //        = 0 + right
    ])?;
    z_intro(&left, &right, &zero, &zero, &with_zero)
}

/// An integer as its two sides: `(p, n)` is `p - n`.
pub type Int = (Term, Term);

/// `x + y` as pairs.
pub fn int_add(x: &Int, y: &Int) -> Int {
    (x.0.clone() + y.0.clone(), x.1.clone() + y.1.clone())
}

/// `-x` as pairs.
pub fn int_neg(x: &Int) -> Int {
    (x.1.clone(), x.0.clone())
}

/// `x - y` as pairs.
pub fn int_sub(x: &Int, y: &Int) -> Int {
    int_add(x, &int_neg(y))
}

/// `x * y` as pairs: `(p1 p2 + n1 n2) - (p1 n2 + n1 p2)`.
pub fn int_mul(x: &Int, y: &Int) -> Int {
    let p = |a: &Term, b: &Term| a.clone() * b.clone();
    (
        p(&x.0, &y.0) + p(&x.1, &y.1),
        p(&x.0, &y.1) + p(&x.1, &y.0),
    )
}

/// A numeral as a pair.
pub fn int_lit(n: u128) -> Int {
    (Term::lit(n), Term::lit(0))
}

/// `b*(a*X + c*Y) - a*(b*X + d*Y) = (b*c - a*d)*Y` over the integers.
///
/// This is one entry of `b*T0 - a*T1 = (b*c - a*d)*u2 v2^T`: `X` and `Y` are the
/// two outer products `u1i*v1j` and `u2i*v2j`. The two sides are the same
/// polynomial, and the pair encoding means the identity is proved on two natural
/// coordinates, so the price is the size of those coordinates and not the number
/// of integer operations.
pub fn linear_step_z(a: &Int, b: &Int, c: &Int, d: &Int, x: &Int, y: &Int) -> Result<Thm, Error> {
    let left = int_sub(
        &int_mul(b, &int_add(&int_mul(a, x), &int_mul(c, y))),
        &int_mul(a, &int_add(&int_mul(b, x), &int_mul(d, y))),
    );
    let right = int_mul(&int_sub(&int_mul(b, c), &int_mul(a, d)), y);
    z_eq_by_identity(&left.0, &left.1, &right.0, &right.1)
}

/// `det(b*T0 - a*T1) = -(a^2 - a*b + b^2)`, with `T0 = [[1,0],[0,-1]]` and
/// `T1 = [[0,1],[1,-1]]`.
pub fn shear_determinant_z(a: &Int, b: &Int) -> Result<Thm, Error> {
    // `b*T0 - a*T1 = [[b, -a], [-a, a-b]]`, written out: the numeral entries of
    // the two slices are folded by hand, because the normal form does not fold a
    // numeral, and a product with a zero or a one would stay a product.
    let m = [[b.clone(), int_neg(a)], [int_neg(a), int_sub(a, b)]];
    let det = int_sub(&int_mul(&m[0][0], &m[1][1]), &int_mul(&m[0][1], &m[1][0]));
    let square = |v: &Int| int_mul(v, v);
    let form = int_add(&int_add(&square(a), &int_neg(&int_mul(a, b))), &square(b));
    let want = int_neg(&form);
    z_eq_by_identity(&det.0, &det.1, &want.0, &want.1)
}

/// `4*(a^2 - a*b + b^2) = (2a-b)^2 + 3*b^2` over the integers.
///
/// The identity that turns the quadratic form into a sum of two squares, which is
/// the only place the argument uses anything about the numbers themselves.
///
/// It did not close until the normal form collected like terms. With the numeral
/// arithmetic in place (`2*2 = 4`, measured) the two sides still differed, and the
/// difference was exactly the summands that are the same monomial written twice:
///
/// ```text
/// left : 4*(an*an) + 4*(an*bp) + 4*(ap*ap) + 4*(ap*bn) + 4*(bn*bn) + 4*(bp*bp)
/// right: 2*(an*bp) + 2*(an*bp) + 2*(ap*bn) + 2*(ap*bn) + 3*(bn*bn) + 3*(bp*bp)
///        + 4*(an*an) + 4*(ap*ap) + (bn*bn) + (bp*bp)
/// ```
///
/// `2*(an*bp) + 2*(an*bp)` is `4*(an*bp)` and `3*(bn*bn) + (bn*bn)` is `4*(bn*bn)`,
/// and a normal form that sorts summands without adding the ones that match cannot
/// see it. This is the gap `docs/burhan-routes-measured.md` records for the
/// partitions route: "`x + x` against `2 * x` is refused there and proved by
/// `ring_nf` in 712 steps". `collect_sorted` closes it: measured at 57,742 steps
/// and no hypotheses, on the integer carrier.
pub fn four_form_z(a: &Int, b: &Int) -> Result<Thm, Error> {
    let square = |v: &Int| int_mul(v, v);
    let form = int_add(&int_add(&square(a), &int_neg(&int_mul(a, b))), &square(b));
    let left = int_mul(&int_lit(4), &form);
    let two_a_minus_b = int_sub(&int_mul(&int_lit(2), a), b);
    let right = int_add(&square(&two_a_minus_b), &int_mul(&int_lit(3), &square(b)));
    z_eq_by_identity(&left.0, &left.1, &right.0, &right.1)
}

/// The whole minimum in one theorem: the determinant of the pencil is a sum of two
/// squares, up to the factor four.
///
/// `shear_determinant_z` is `det(b*T0 - a*T1) = -(a^2 - a*b + b^2)` and
/// `four_form_z` is `4*(a^2 - a*b + b^2) = (2a-b)^2 + 3*b^2`; composed they say
/// `-4*det(b*T0 - a*T1) = (2a-b)^2 + 3*b^2`. The composition is proved the way the
/// two halves are: both sides are written out as polynomials over the integer
/// carrier and the normal form closes them, so the step that would need a
/// congruence rule for the integer multiplication is not taken at all.
pub fn assembly_z(a: &Int, b: &Int) -> Result<Thm, Error> {
    let square = |v: &Int| int_mul(v, v);
    let m = [[b.clone(), int_neg(a)], [int_neg(a), int_sub(a, b)]];
    let det = int_sub(&int_mul(&m[0][0], &m[1][1]), &int_mul(&m[0][1], &m[1][0]));
    let left = int_neg(&int_mul(&int_lit(4), &det));
    let two_a_minus_b = int_sub(&int_mul(&int_lit(2), a), b);
    let right = int_add(&square(&two_a_minus_b), &int_mul(&int_lit(3), &square(b)));
    z_eq_by_identity(&left.0, &left.1, &right.0, &right.1)
}

/// The literal factors of a canonical product multiplied into one, and the proof.
///
/// The normal form sorts by printed shape, and `Lit(..)` sorts before `Var(..)`, so
/// every numeral factor of a canonical product sits at the front of the right-nested
/// product. This walks that front and multiplies them together with `eval_lit`, which
/// is what makes `2*2` and `4` the same term: without it two spellings of one
/// identity whose coefficients are numerals are two different canonical forms.
fn fold_product_literals(e: &Term) -> Result<(Term, Thm), Error> {
    match e {
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); 
            let (b2, _pb) = fold_product_literals(b)?;
            match (a.as_ref(), &b2) {
                (Term::Lit(x), Term::mul(inner, rest)) => match inner.as_ref() {
                    Term::Lit(y) => {
                        let product = {
                            sigha_base::law!(limits, unclassified);
                            x.checked_mul(*y)
                                .ok_or(Error::Numeral("the numeral product overflows u128"))?
                        };
                        let combined = Term::Lit(product);
                        let rest = rest.as_ref().clone();
                        let inner_proof = mul_congr(nat_env(), 
                            &eval_lit(nat_env(), crate::numeral::Op::Mul, *x, *y)?,
                            &refl(nat_env(), &rest)?,
                        )?; // (x*y)*rest = L(x*y)*rest
                        let chained = peano::chain(&[
                            sym(nat_env(), &peano::mul_assoc_at(a, inner, &rest)?)?, // x*(y*rest) = (x*y)*rest
                            inner_proof,                                          //           = L(x*y)*rest
                        ])?;
                        Ok((combined.clone() * rest, chained))
                    }
                    _ => { let term = a.as_ref().clone() * b2; Ok((term.clone(), refl(nat_env(), &term)?)) }
                },
                _ => { let term = a.as_ref().clone() * b2; Ok((term.clone(), refl(nat_env(), &term)?)) }
            }
        }
        _ => { sigha_base::law!(catchall); Ok((e.clone(), refl(nat_env(), e)?)) }
    }
}

/// The literal summands of a canonical sum added into one, and the proof.
fn fold_sum_literals(e: &Term) -> Result<(Term, Thm), Error> {
    match e {
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); 
            let (b2, _pb) = fold_sum_literals(b)?;
            match (a.as_ref(), &b2) {
                (Term::Lit(x), Term::add(inner, rest)) => match inner.as_ref() {
                    Term::Lit(y) => {
                        let sum = {
                            sigha_base::law!(limits, unclassified);
                            x.checked_add(*y)
                                .ok_or(Error::Numeral("the numeral sum overflows u128"))?
                        };
                        let combined = Term::Lit(sum);
                        let rest = rest.as_ref().clone();
                        let inner_proof = add_congr(nat_env(), 
                            &eval_lit(nat_env(), crate::numeral::Op::Add, *x, *y)?,
                            &refl(nat_env(), &rest)?,
                        )?;
                        let chained = peano::chain(&[
                            sym(nat_env(), &peano::add_assoc_at(a, inner, &rest)?)?,
                            inner_proof,
                        ])?;
                        Ok((combined.clone() + rest, chained))
                    }
                    _ => { let term = a.as_ref().clone() + b2; Ok((term.clone(), refl(nat_env(), &term)?)) }
                },
                _ => { let term = a.as_ref().clone() + b2; Ok((term.clone(), refl(nat_env(), &term)?)) }
            }
        }
        _ => { sigha_base::law!(catchall); Ok((e.clone(), refl(nat_env(), e)?)) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_normal_form_is_measured() {
        let v = |n: &str| Term::var(n);
        let (lam, u0, u1, v0, v1) = (v("l"), v("u0"), v("u1"), v("v0"), v("v1"));
        let p = |x: &Term, y: &Term| x.clone() * y.clone();
        for (name, e) in [
            ("two factors", p(&u0, &v0)),
            ("three", p(&p(&u0, &u1), &v0)),
            ("four", p(&p(&u0, &v0), &p(&u1, &v1))),
            ("six", p(&p(&p(&lam, &u0), &v0), &p(&p(&lam, &u1), &v1))),
            ("six swapped", p(&p(&p(&lam, &u0), &v1), &p(&p(&lam, &u1), &v0))),
        ] {
            let (n, t) = normal(&e).expect("normalises");
            println!("{name}: steps={} goal={}", t.steps(), peano::show(t.concl()));
            println!("{name} canon={}", peano::show_term(&n));
        }
        let t = rank_one_determinant(&lam, &u0, &u1, &v0, &v1).expect("rank one determinant");
        println!("rank_one_determinant: steps={} hyps={}", t.steps(), t.hyps().len());
        println!("rank_one_determinant {}", peano::show(t.concl()));

        let (a, b, c, d) = (v("a"), v("b"), v("c"), v("d"));
        let (sp, sn) = (v("sp"), v("sn"));
        let cases: Vec<(&str, Term, Term)> = vec![
            ("distribute one", p(&(a.clone() + b.clone()), &c), p(&a, &c) + p(&b, &c)),
            (
                "distribute two",
                p(&(a.clone() + b.clone()), &(c.clone() + d.clone())),
                (p(&a, &c) + p(&a, &d)) + (p(&b, &c) + p(&b, &d)),
            ),
            (
                "linear step",
                p(&b, &(p(&a, &v("x")) + p(&c, &v("y")))) + p(&p(&a, &d), &v("y")),
                p(&p(&b, &c), &v("y")) + p(&a, &(p(&b, &v("x")) + p(&d, &v("y")))),
            ),
        ];
        for (name, left, right) in cases {
            let t = identity(&left, &right).expect("the identity closes");
            println!("{name}: steps={} hyps={}", t.steps(), t.hyps().len());
            println!("{name} canon={}", peano::show_term(&polynomial(&left).expect("canon").0));
        }

        // the integer bridge, measured on its own
        let (x, y) = (v("x"), v("y"));
        let t = z_eq_by_identity(&p(&x, &y), &Term::lit(0), &p(&y, &x), &Term::lit(0))
            .expect("the integer bridge closes");
        println!("z_eq_by_identity: steps={} hyps={}", t.steps(), t.hyps().len());
        println!("z_eq_by_identity {}", peano::show(t.concl()));

        // the two versions of the rank-one lemma, side by side
        let t = rank_one_determinant_z(&sp, &sn, &u0, &u1, &v0, &v1).expect("integer rank one");
        println!("rank_one_determinant_z: steps={} hyps={}", t.steps(), t.hyps().len());

        let z = |n: &str| -> Int { (v(&format!("{n}p")), v(&format!("{n}n"))) };
        let (za, zb, zc, zd) = (z("a"), z("b"), z("c"), z("d"));
        let (zx, zy) = (z("x"), z("y"));
        let t = linear_step_z(&za, &zb, &zc, &zd, &zx, &zy).expect("integer linear step");
        println!("linear_step_z: steps={} hyps={}", t.steps(), t.hyps().len());
        // the three identities a normal form has to close
        let square = |v: &Term| v.clone() * v.clone();
        let t = identity(&square(&(a.clone() + b.clone())),
                         &(square(&a) + (Term::lit(2) * (a.clone() * b.clone()) + square(&b))))
            .expect("(a+b)^2 = a^2 + 2ab + b^2 on the naturals");
        println!("square_of_sum: steps={} hyps={}", t.steps(), t.hyps().len());
        let t = identity(&((a.clone() + b.clone()) * (c.clone() + d.clone())),
                         &((a.clone() * c.clone() + a.clone() * d.clone())
                           + (b.clone() * c.clone() + b.clone() * d.clone())))
            .expect("(a+b)(c+d) on the naturals");
        println!("product_of_sums: steps={} hyps={}", t.steps(), t.hyps().len());
        // the same square written without the coefficient, and with it: one form
        let t = identity(&(a.clone() * b.clone()), &(Term::lit(1) * (a.clone() * b.clone())))
            .expect("M and 1*M are one canonical form on the naturals");
        println!("coefficient_one: steps={} hyps={}", t.steps(), t.hyps().len());
        let t = int_sub(&int_mul(&za, &za), &int_mul(&zb, &zb));
        let factored = int_mul(&int_sub(&za, &zb), &int_add(&za, &zb));
        let t = z_eq_by_identity(&t.0, &t.1, &factored.0, &factored.1)
            .expect("a^2 - b^2 = (a-b)(a+b) on the integers");
        println!("difference_of_squares: steps={} hyps={}", t.steps(), t.hyps().len());
        // the coefficient one on pairs: the same `M` against `1 * M`, over the
        // integer carrier, so the numeral meets the four products of `int_mul`.
        let ab = int_mul(&za, &zb);
        let one_ab = int_mul(&int_lit(1), &int_mul(&za, &zb));
        let t = z_eq_by_identity(&ab.0, &ab.1, &one_ab.0, &one_ab.1)
            .expect("M and 1*M are one canonical form on the pairs");
        println!("coefficient_one_z: steps={} hyps={}", t.steps(), t.hyps().len());
        // the identity the like-term collection was built for
        let t = four_form_z(&za, &zb).expect("4(a^2-ab+b^2) = (2a-b)^2 + 3b^2");
        println!("four_form_z: steps={} hyps={}", t.steps(), t.hyps().len());
        // the assembly: the two lemmas composed into the one statement the chain
        // exists for, `-4*det(b*T0 - a*T1) = (2a-b)^2 + 3*b^2`
        let t = assembly_z(&za, &zb).expect("the assembly closes");
        println!("assembly_z: steps={} hyps={}", t.steps(), t.hyps().len());
        let t = shear_determinant_z(&za, &zb).expect("integer determinant");
        println!("shear_determinant_z: steps={} hyps={}", t.steps(), t.hyps().len());
        println!("shear_determinant_z {}", peano::show(t.concl()));
    }

    /// The sort on its own: `k` atoms in one order against the same `k` in the
    /// other. Nothing else is in the proof, so the number is the permutation. The
    /// work runs on a thread with a large stack: a term of `k` summands is `k`
    /// deep, and a debug build drops it recursively.
    #[test]
    fn the_sum_sort_is_measured_on_its_own() {
        let handle = std::thread::Builder::new()
            .stack_size(512 * 1024 * 1024)
            .spawn(|| {
                for k in [1usize, 4, 8, 16, 32, 64, 95, 200] {
                    let atoms: Vec<Term> =
                        (0..k).map(|i| Term::var(&format!("t{i:03}"))).collect();
                    let mut reversed = atoms.clone();
                    reversed.reverse();
                    let (left, right) = (rebuild_sum(&atoms), rebuild_sum(&reversed));
                    let t = identity(&left, &right).expect("the two orders are one sum");
                    println!("sort k={k}: steps={}", t.steps());
                }
            })
            .expect("the thread starts");
        handle.join().expect("the sort runs");
    }

    /// The tensor on numerals: one number, one proof, and a count that is the shape
    /// of the term and not the size of the numerals.
    #[test]
    fn a_numeral_identity_is_the_tensor_and_costs_eight() {
        let l = Term::lit;
        let cases: Vec<(Term, Term, usize)> = vec![
            (l(1) + l(1), l(2), 8),
            (l(2) + l(3), l(5), 8),
            (l(3) + l(4), l(7), 8),
            ((l(2) * l(3)) + l(4), l(10), 12),
            ((l(2) + l(3)) * l(2), l(10), 12),
        ];
        for (a, b, want) in cases {
            let t = identity(&a, &b).expect("the tensor closes it");
            assert_eq!(t.steps(), want, "{}", peano::show(t.concl()));
            assert_eq!(t.hyps().len(), 0);
        }
    }

    /// A false numeral identity is still refused: the tensor compares values, so a
    /// disagreement is a mismatch and not a proof.
    #[test]
    fn a_false_numeral_identity_is_refused() {
        let l = Term::lit;
        assert!(identity(&(l(2) + l(3)), &l(6)).is_err());
    }

    /// The non-numeral path is where it was: the tensor is entered only when both
    /// sides are numerals.
    #[test]
    fn the_unit_coefficient_path_is_unchanged() {
        let (x, y) = (Term::var("x"), Term::var("y"));
        let t = identity(&((x.clone() + y.clone()) * Term::lit(1)), &(x.clone() + y.clone()))
            .expect("the unit coefficient is still stripped by the canonical form");
        assert_eq!(t.steps(), 513);
    }

}