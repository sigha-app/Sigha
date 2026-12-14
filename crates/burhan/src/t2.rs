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

use crate::kernel::{self, Error, Expr, Prop, Thm};
use crate::peano;

/// The printed shape of a term, which is the order the factors are put in.
fn shape(e: &Expr) -> String {
    format!("{e:?}")
}

/// A summand split into its numeral coefficient and its monomial.
///
/// The product normal form puts the numeral factors at the front, so a summand is
/// `Lit(c) * M` with `M` a product of variables, or `M` itself when there is no
/// numeral at all, which is the coefficient one.
fn coefficient(e: &Expr) -> (u128, Expr) {
    match e {
        Expr::Mul(a, b) => match a.as_ref() {
            Expr::Lit(c) => (*c, b.as_ref().clone()),
            _ => (1, e.clone()),
        },
        _ => (1, e.clone()),
    }
}

/// The key a summand is sorted by: its monomial, not its coefficient.
///
/// Two summands with the same monomial are the same term up to their coefficients,
/// and they have to be adjacent before they can be collected, so the numeral must
/// not be part of the key.
fn monomial_key(e: &Expr) -> String {
    let (_, m) = coefficient(e);
    if matches!(m, Expr::Lit(_)) {
        // the constant term has the empty monomial, so every constant sorts together
        // and the numeral fold can add them
        return String::new();
    }
    shape(&m)
}

/// The factors of a product, flattened, left to right.
fn factors(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Mul(a, b) => {
            factors(a, out);
            factors(b, out);
        }
        _ => out.push(e.clone()),
    }
}

/// A list of factors as one product, nested to the right.
fn rebuild(list: &[Expr]) -> Expr {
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
fn insert(x: &Expr, ys: &Expr) -> Result<(Expr, Thm), Error> {
    match ys {
        Expr::Mul(y, rest) => {
            let y = y.as_ref().clone();
            let rest = rest.as_ref().clone();
            if shape(x) <= shape(&y) {
                let term = x.clone() * ys.clone();
                Ok((term.clone(), kernel::refl(&term)?))
            } else {
                let (inside, proof) = insert(x, &rest)?;
                let chained = peano::chain(&[
                    kernel::sym(&peano::mul_assoc_at(x, &y, &rest)?)?, // x*(y*rest) = (x*y)*rest
                    kernel::mul_congr(&peano::mul_comm_at(x, &y)?, &kernel::refl(&rest)?)?, // = (y*x)*rest
                    peano::mul_assoc_at(&y, x, &rest)?,                // = y*(x*rest)
                    kernel::mul_congr(&kernel::refl(&y)?, &proof)?,    // = y*(inserted)
                ])?;
                Ok((y.clone() * inside, chained))
            }
        }
        _ => {
            if shape(x) <= shape(ys) {
                let term = x.clone() * ys.clone();
                Ok((term.clone(), kernel::refl(&term)?))
            } else {
                let term = ys.clone() * x.clone();
                Ok((term.clone(), kernel::sym(&peano::mul_comm_at(ys, x)?)?))
            }
        }
    }
}

/// `rebuild(xs)*b2 = x1*(x2*(...*(xn*b2)))`: the left spine carried onto the
/// right, one `mul_assoc` per factor.
fn right_spine(xs: &[Expr], b2: &Expr) -> Result<(Expr, Thm), Error> {
    if xs.is_empty() {
        return Ok((b2.clone(), kernel::refl(b2)?));
    }
    if xs.len() == 1 {
        let term = xs[0].clone() * b2.clone();
        return Ok((term.clone(), kernel::refl(&term)?));
    }
    let head = xs[0].clone();
    let tail = rebuild(&xs[1..]);
    let (inside, proof) = right_spine(&xs[1..], b2)?;
    let step = peano::mul_assoc_at(&head, &tail, b2)?; // (head*tail)*b2 = head*(tail*b2)
    let rest = kernel::mul_congr(&kernel::refl(&head)?, &proof)?; // = head*inside
    let chained = peano::chain(&[step, rest])?;
    Ok((head.clone() * inside, chained))
}

/// `prefix * inner = prefix * next`, given `inner = next`.
fn lift(prefix: &[Expr], proof: &Thm) -> Result<Thm, Error> {
    if prefix.is_empty() {
        return Ok(proof.clone());
    }
    let inner = lift(&prefix[1..], proof)?;
    kernel::mul_congr(&kernel::refl(&prefix[0])?, &inner)
}

/// Is this term the numeral zero?
fn is_zero(e: &Expr) -> bool {
    matches!(e, Expr::Lit(0))
}

/// Is this term the numeral one?
fn is_one(e: &Expr) -> bool {
    matches!(e, Expr::Lit(1))
}

/// `1 * x = x`.
///
/// `1` is `S(0)`, `S(0)*x` is `0*x + x`, `0*x` is `0`, and `0 + x` is `x`. The
/// numeral is read as a successor first because every rule about multiplication
/// is stated at a successor, not at a literal.
fn one_mul(x: &Expr) -> Result<Thm, Error> {
    // `1 * x` is `Lit(1) * x`, and the rule about multiplication is stated at
    // `S(0)`, so the literal is turned into a successor first and back into the
    // numeral only where `add_zero` closes the sum.
    peano::chain(&[
        kernel::mul_congr(&kernel::sym(&kernel::succ_lit(0)?)?, &kernel::refl(x)?)?,
        kernel::succ_mul_ax(&Expr::lit(0), x)?,
        kernel::add_congr(&kernel::refl(x)?, &kernel::zero_mul_ax(x)?)?,
        peano::add_zero_at(x)?,
    ])
}

/// `x * 1 = x`.
fn mul_one(x: &Expr) -> Result<Thm, Error> {
    peano::chain(&[
        kernel::mul_congr(&kernel::refl(x)?, &kernel::sym(&kernel::succ_lit(0)?)?)?,
        peano::mul_succ_at(x, &Expr::lit(0))?,
        kernel::add_congr(&peano::mul_zero_at(x)?, &kernel::refl(x)?)?,
        kernel::zero_add_ax(x)?,
    ])
}

/// Does this sum carry a zero summand?
fn has_zero_summand(e: &Expr) -> bool {
    match e {
        Expr::Add(a, b) => has_zero_summand(a) || has_zero_summand(b),
        other => is_zero(other),
    }
}

/// The products with a zero factor, written as the zero they are, and the proof.
///
/// `int_mul` writes a coordinate as `p*q + r*s`, so a literal zero coordinate puts
/// `0 * M` in the product and `+ 0` in the sum. Neither is a different monomial, and
/// a form that keeps them cannot see that two spellings of one integer are one term:
/// `0 * M` is `0` by `mul_zero`, and the zero summand is then dropped by the fold
/// that already exists.
fn zero_products(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(a, b) => {
            let (a2, pa) = zero_products(a)?;
            let (b2, pb) = zero_products(b)?;
            Ok((a2 + b2, kernel::add_congr(&pa, &pb)?))
        }
        Expr::Mul(a, b) => {
            let (a2, pa) = zero_products(a)?;
            let (b2, pb) = zero_products(b)?;
            let rec = kernel::mul_congr(&pa, &pb)?;
            if is_zero(&a2) {
                let zero = kernel::zero_mul_ax(&b2)?; // 0 * M = 0
                Ok((Expr::lit(0), peano::chain(&[rec, zero])?))
            } else if is_zero(&b2) {
                let comm = peano::mul_comm_at(&a2, &b2)?; // M * 0 = 0 * M
                let zero = kernel::zero_mul_ax(&a2)?; // 0 * M = 0
                Ok((Expr::lit(0), peano::chain(&[rec, comm, zero])?))
            } else {
                Ok((a2 * b2, rec))
            }
        }
        _ => Ok((e.clone(), kernel::refl(e)?)),
    }
}

/// A sum with its zero summands dropped, and the proof.
fn fold_sum(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(a, b) => {
            let (a2, pa) = fold_sum(a)?;
            let (b2, pb) = fold_sum(b)?;
            let joined = kernel::add_congr(&pa, &pb)?;
            if is_zero(&a2) {
                Ok((b2.clone(), peano::chain(&[joined, kernel::zero_add_ax(&b2)?])?))
            } else if is_zero(&b2) {
                Ok((a2.clone(), peano::chain(&[joined, peano::add_zero_at(&a2)?])?))
            } else {
                Ok((a2 + b2, joined))
            }
        }
        _ => Ok((e.clone(), kernel::refl(e)?)),
    }
}

/// `e = rebuild(sorted factors of e)`, and the canonical form.
pub fn normal(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Mul(a, b) => {
            let (a2, left) = normal(a)?;
            let (b2, right) = normal(b)?;
            let joined = kernel::mul_congr(&left, &right)?; // a*b = a2*b2
            // A numeral is folded before the factors are sorted: a product with a
            // zero is zero, and a product with a one is the other factor. Without
            // this every identity written with numerals carries them as factors.
            if is_zero(&a2) || is_zero(&b2) {
                let fold = if is_zero(&a2) {
                    kernel::zero_mul_ax(&b2)?
                } else {
                    peano::mul_zero_at(&a2)?
                };
                return Ok((Expr::lit(0), peano::chain(&[joined, fold])?));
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
        _ => Ok((e.clone(), kernel::refl(e)?)),
    }
}

/// `(lam*u0*v0)*(lam*u1*v1) = (lam*u0*v1)*(lam*u1*v0)`: the determinant of the
/// rank-one matrix `lam * u v^T` is zero.
///
/// The two sides are the same six factors - `lam` twice, `u0`, `u1`, `v0`, `v1` -
/// and `normal` carries both to one shape, so the proof is the two normalisations
/// joined at the middle. Nothing is computed and nothing is distributed.
pub fn rank_one_determinant(
    lam: &Expr,
    u0: &Expr,
    u1: &Expr,
    v0: &Expr,
    v1: &Expr,
) -> Result<Thm, Error> {
    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    let lhs = p(&p(&p(lam, u0), v0), &p(&p(lam, u1), v1));
    let rhs = p(&p(&p(lam, u0), v1), &p(&p(lam, u1), v0));
    let (n1, first) = normal(&lhs)?;
    let (n2, second) = normal(&rhs)?;
    if n1 != n2 {
        return Err(Error::Mismatch(
            "rank_one_determinant: the two sides are not the same product",
        ));
    }
    peano::chain(&[first, kernel::sym(&second)?])
}


/// The summands of a sum, flattened, left to right.
fn summands(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Add(a, b) => {
            summands(a, out);
            summands(b, out);
        }
        _ => out.push(e.clone()),
    }
}

/// A list of summands as one sum, nested to the right.
fn rebuild_sum(list: &[Expr]) -> Expr {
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
pub fn distributed(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(a, b) => {
            let (a2, pa) = distributed(a)?;
            let (b2, pb) = distributed(b)?;
            Ok((a2 + b2, kernel::add_congr(&pa, &pb)?))
        }
        Expr::Mul(a, b) => {
            let (a2, pa) = distributed(a)?;
            let (b2, pb) = distributed(b)?;
            let joined = kernel::mul_congr(&pa, &pb)?;
            match &b2 {
                Expr::Add(p, q) => {
                    let split = peano::distrib_at(&a2, p, q)?;
                    let opened = a2.clone() * p.as_ref().clone() + a2.clone() * q.as_ref().clone();
                    let (value, tail) = distributed(&opened)?;
                    Ok((value, peano::chain(&[joined, split, tail])?))
                }
                _ => match &a2 {
                    Expr::Add(p, q) => {
                        let split = peano::mul_distrib_right(&b2, p, q)?;
                        let opened =
                            p.as_ref().clone() * b2.clone() + q.as_ref().clone() * b2.clone();
                        let (value, tail) = distributed(&opened)?;
                        Ok((value, peano::chain(&[joined, split, tail])?))
                    }
                    _ => Ok((a2 * b2, joined)),
                },
            }
        }
        Expr::Succ(a) => {
            let (a2, pa) = distributed(a)?;
            Ok((Expr::Succ(Box::new(a2)), kernel::succ_congr(&pa)?))
        }
        _ => Ok((e.clone(), kernel::refl(e)?)),
    }
}

/// Every summand in the product normal form, keeping the sum's shape.
fn products_normal(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(a, b) => {
            let (a2, pa) = products_normal(a)?;
            let (b2, pb) = products_normal(b)?;
            Ok((a2 + b2, kernel::add_congr(&pa, &pb)?))
        }
        _ => normal(e),
    }
}

/// A right-nested sum, and the proof.
fn right_nest_sum(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(a, b) => {
            let (a2, pa) = right_nest_sum(a)?;
            let (b2, pb) = right_nest_sum(b)?;
            let joined = kernel::add_congr(&pa, &pb)?;
            match &a2 {
                Expr::Add(head, rest) => {
                    let head = head.as_ref().clone();
                    let rest = rest.as_ref().clone();
                    let step = peano::add_assoc_at(&head, &rest, &b2)?;
                    let (inside, tail) = right_nest_sum(&(rest + b2.clone()))?;
                    let chained =
                        peano::chain(&[joined, step, kernel::add_congr(&kernel::refl(&head)?, &tail)?])?;
                    Ok((head.clone() + inside, chained))
                }
                _ => Ok((a2 + b2, joined)),
            }
        }
        _ => Ok((e.clone(), kernel::refl(e)?)),
    }
}

/// `rebuild(list) = rebuild(list[..mid]) + rebuild(list[mid..])`.
///
/// The right-nested sum split at one place: one `add_assoc` per factor left of the
/// split, and the recursion carries the tail.
fn split_right(list: &[Expr], mid: usize) -> Result<Thm, Error> {
    let head = list[0].clone();
    let right = rebuild_sum(&list[mid..]);
    if mid == 1 {
        let want = head.clone() + rebuild_sum(&list[1..]);
        return Ok(kernel::refl(&want)?);
    }
    let inside = split_right(&list[1..], mid - 1)?;
    let tail_left = rebuild_sum(&list[1..mid]);
    peano::chain(&[
        kernel::add_congr(&kernel::refl(&head)?, &inside)?,
        kernel::sym(&peano::add_assoc_at(&head, &tail_left, &right)?)?,
    ])
}

/// The two sorted lists merged, and `rebuild(xs) + rebuild(ys) = rebuild(merged)`.
///
/// One element is taken off the front of one of the two and the rest is the same
/// problem, so each element moves once per level of the sort instead of once per
/// element of the accumulated sum.
fn merge_sorted(xs: &[Expr], ys: &[Expr]) -> Result<(Vec<Expr>, Thm), Error> {
    if xs.is_empty() || ys.is_empty() {
        let nonempty = if xs.is_empty() { ys } else { xs };
        let term = rebuild_sum(nonempty);
        return Ok((nonempty.to_vec(), kernel::refl(&term)?));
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
            kernel::refl(&term)?
        } else {
            peano::chain(&[
                peano::add_assoc_at(&x, &rebuild_sum(&xs[1..]), &ys_sum)?,
                kernel::add_congr(&kernel::refl(&x)?, &proof)?,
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
            kernel::sym(&peano::add_assoc_at(&xs_sum, &y, &yr_sum)?)?, // s+(y+yr) = (s+y)+yr
            kernel::add_congr(&peano::add_comm_at(&xs_sum, &y)?, &kernel::refl(&yr_sum)?)?, // = (y+s)+yr
            peano::add_assoc_at(&y, &xs_sum, &yr_sum)?,                // = y+(s+yr)
            kernel::add_congr(&kernel::refl(&y)?, &proof)?,            // = y+rebuild(rest)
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
fn sort_sum(list: &[Expr]) -> Result<(Expr, Thm), Error> {
    fn go(list: &[Expr]) -> Result<(Vec<Expr>, Thm), Error> {
        if list.len() <= 1 {
            let term = rebuild_sum(list);
            return Ok((list.to_vec(), kernel::refl(&term)?));
        }
        let mid = list.len() / 2;
        let (l, pl) = go(&list[..mid])?;
        let (r, pr) = go(&list[mid..])?;
        let split = split_right(list, mid)?;
        let joined = kernel::add_congr(&pl, &pr)?;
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
fn coefficient_form(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(a, b) => {
            let (a2, pa) = coefficient_form(a)?;
            let (b2, pb) = coefficient_form(b)?;
            Ok((a2 + b2, kernel::add_congr(&pa, &pb)?))
        }
        _ => {
            let (c, m) = coefficient(e);
            if let Expr::Lit(k) = m {
                // A constant is its own numeral. `Lit(c) * Lit(k)` and `Lit(k)` both
                // become `Lit(c*k)`, which is what lets the numeral fold in the sort
                // add two constants together.
                let total = {
                    sigha_base::law!(limits, unclassified);
                    c.checked_mul(k)
                        .ok_or(Error::Numeral("the constant overflows u128"))?
                };
                let term = Expr::Lit(total);
                if c == 1 {
                    return Ok((term, kernel::refl(e)?));
                }
                let folded = kernel::eval_lit(crate::kernel::Op::Mul, c, k)?;
                return Ok((term, folded)); // Lit(c) * Lit(k) = Lit(c*k)
            }
            if c == 1 {
                let term = Expr::lit(1) * m.clone();
                Ok((term, kernel::sym(&one_mul(&m)?)?)) // `1 * M = M`, reversed
            } else {
                Ok((e.clone(), kernel::refl(e)?))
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
fn merge_two(a: &Expr, b: &Expr) -> Result<(Expr, Thm), Error> {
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
    let term = Expr::Lit(total) * ma.clone();
    let added = kernel::sym(&peano::mul_distrib_right(
        &ma,
        &Expr::Lit(ca),
        &Expr::Lit(cb),
    )?)?; // c*M + c'*M = (c+c')*M, with the sum still written as a sum
    let sum_is_lit = kernel::mul_congr(
        &kernel::eval_lit(crate::kernel::Op::Add, ca, cb)?,
        &kernel::refl(&ma)?,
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
fn collect_sorted(list: &[Expr]) -> Result<(Expr, Thm), Error> {
    if list.is_empty() {
        return Err(Error::Shape("collect_sorted: an empty sum"));
    }
    let head = &list[0];
    if list.len() == 1 {
        return Ok((head.clone(), kernel::refl(head)?));
    }
    let (rest_term, rest_proof) = collect_sorted(&list[1..])?;
    let joined = kernel::add_congr(&kernel::refl(head)?, &rest_proof)?;
    let (_, mh) = coefficient(head);
    let (_, ms) = coefficient(&list[1]);
    if mh != ms {
        return Ok((head.clone() + rest_term, joined));
    }
    match &rest_term {
        Expr::Add(s1, tail) => {
            let (s1, tail) = (s1.as_ref().clone(), tail.as_ref().clone());
            let (group, merge) = merge_two(head, &s1)?;
            let assoc = kernel::sym(&peano::add_assoc_at(head, &s1, &tail)?)?; // head+(s1+tail) = (head+s1)+tail
            let cong = kernel::add_congr(&merge, &kernel::refl(&tail)?)?;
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
/// `distributed` first, so every summand is a product of atoms; then each
/// summand is put in the product normal form, the sum is nested to the right, and
/// the summands are sorted by printed shape. Two spellings of one polynomial
/// arrive at the same term, so a proof about one is a proof about both.
pub fn polynomial(e: &Expr) -> Result<(Expr, Thm), Error> {
    let (open, step) = distributed(e)?;
    let (clean, no_zeros) = zero_products(&open)?;
    let (products, second) = products_normal(&clean)?;
    // The fold is only walked when there is a zero to drop: on a sum with none it
    // would rebuild the whole sum with one `add_congr` per node and cost steps for
    // nothing.
    let (kept, folded) = if has_zero_summand(&products) {
        fold_sum(&products)?
    } else {
        (products.clone(), kernel::refl(&products)?)
    };
    if !matches!(kept, Expr::Add(..)) {
        let steps = vec![step, no_zeros, second, folded];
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
    let steps = vec![step, no_zeros, second, folded, third, fourth, fifth, sixth];
    Ok((collected, peano::chain(&steps)?))
}

/// `a = b` when the two sides are one polynomial written two ways.
///
/// Each side is carried to the canonical sum of sorted products; the two have to
/// be the same term, and a summand that is not on the other side is an error
/// rather than something to compute away.
pub fn identity(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    let (left, first) = polynomial(a)?;
    let (right, second) = polynomial(b)?;
    if left != right {
        return Err(Error::Mismatch("identity: the two sides are not one polynomial"));
    }
    peano::chain(&[first, kernel::sym(&second)?])
}

/// `ZEq(x1, x2, y1, y2)` when `x1 + y2 = y1 + x2` is one polynomial.
///
/// The integer equality `x1 - x2 = y1 - y2` is the natural equality
/// `x1 + y2 = y1 + x2`, which is what `z_intro` reads, so the integer version of
/// the normal form is this one bridge and nothing else: `identity` proves the sum
/// and the kernel reads it back as an equality of pairs.
pub fn z_eq_by_identity(x1: &Expr, x2: &Expr, y1: &Expr, y2: &Expr) -> Result<Thm, Error> {
    let left = x1.clone() + y2.clone();
    let right = y1.clone() + x2.clone();
    let proof = identity(&left, &right)?;
    kernel::z_intro(x1, x2, y1, y2, &proof)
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
    sp: &Expr,
    sn: &Expr,
    u0: &Expr,
    u1: &Expr,
    v0: &Expr,
    v1: &Expr,
) -> Result<Thm, Error> {
    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    let big_p = p(&p(u0, v0), &p(u1, v1));
    let big_q = p(&p(u0, v1), &p(u1, v0));
    let pq = identity(&big_p, &big_q)?; // P = Q
    let qp = kernel::sym(&pq)?; //         Q = P
    // the four coordinates of the two products in the determinant
    let a1 = p(&p(sp, sp), &big_p) + p(&p(sn, sn), &big_p);
    let a2 = p(&p(sp, sn), &big_p) + p(&p(sn, sp), &big_p);
    let b1 = p(&p(sp, sp), &big_q) + p(&p(sn, sn), &big_q);
    let b2 = p(&p(sp, sn), &big_q) + p(&p(sn, sp), &big_q);
    let rewrite = |x: &Expr, y: &Expr| -> Result<Thm, Error> {
        // (x*Q) + (y*Q) = (x*P) + (y*P)
        let first = kernel::mul_congr(&kernel::refl(x)?, &qp)?;
        let second = kernel::mul_congr(&kernel::refl(y)?, &qp)?;
        kernel::add_congr(&first, &second)
    };
    let b1_rewritten = rewrite(&p(sp, sp), &p(sn, sn))?; // b1 = (sp*sp)*P + (sn*sn)*P
    let b2_rewritten = rewrite(&p(sp, sn), &p(sn, sp))?; // b2 = (sp*sn)*P + (sn*sp)*P
    let _b1p = p(&p(sp, sp), &big_p) + p(&p(sn, sn), &big_p);
    let b2p = p(&p(sp, sn), &big_p) + p(&p(sn, sp), &big_p);
    let chained = peano::chain(&[
        kernel::add_congr(&kernel::refl(&a1)?, &b2_rewritten)?, // a1 + b2 = a1 + b2'
        peano::add_comm_at(&a1, &b2p)?,                         //        = b2' + a1
        kernel::sym(&kernel::add_congr(&kernel::refl(&a2)?, &b1_rewritten)?)?, // = a2 + b1
    ])?;
    let left = a1.clone() + b2.clone();
    let right = a2.clone() + b1.clone();
    let zero = Expr::lit(0);
    let with_zero = peano::chain(&[
        peano::add_zero_at(&left)?,                        // left + 0 = left
        chained,                                           //        = right
        kernel::sym(&kernel::zero_add_ax(&right)?)?,       //        = 0 + right
    ])?;
    kernel::z_intro(&left, &right, &zero, &zero, &with_zero)
}

/// An integer as its two sides: `(p, n)` is `p - n`.
pub type Int = (Expr, Expr);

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
    let p = |a: &Expr, b: &Expr| a.clone() * b.clone();
    (
        p(&x.0, &y.0) + p(&x.1, &y.1),
        p(&x.0, &y.1) + p(&x.1, &y.0),
    )
}

/// A numeral as a pair.
pub fn int_lit(n: u128) -> Int {
    (Expr::lit(n), Expr::lit(0))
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

/// The negative of an integer equality, `ZEq(a, b, c, d)` to `ZEq(b, a, d, c)`.
///
/// `z_add_congr` adds two integer equalities and there is no subtraction, so the
/// step that has to take something away carries the flipped equality instead.
fn z_negate(t: &Thm) -> Result<Thm, Error> {
    match t.concl() {
        Prop::ZEq(a, b, c, d) => {
            // `ZEq(a, b, c, d)` is `a - b = c - d`; its negative is `b - a = d - c`,
            // which is `b + c = d + a` read back through the carrier.
            let elim = kernel::z_elim(t)?; // a + d = c + b
            let proof = peano::chain(&[
                peano::add_comm_at(b, c)?,                      // b + c = c + b
                kernel::sym(&elim)?,                            //       = a + d
                peano::add_comm_at(a, d)?,                      //       = d + a
            ])?;
            kernel::z_intro(b, a, d, c, &proof)
        }
        _ => Err(Error::Shape("z_negate: not an integer equality")),
    }
}

/// The rank-two slice of the `Z[omega]` multiplication tensor has no integer
/// solution, in the form the chain can carry.
///
/// `T(alpha, beta) = alpha*T0 + beta*T1` is the slice of the multiplication tensor,
/// and a rank-two decomposition makes it `lambda1(alpha,beta) * lambda2(alpha,beta)
/// * C` with the two `lambda` linear in `(alpha,beta)` and `C` the product of the
/// two constant third factors. At the coefficients of `alpha^2`, `alpha*beta` and
/// `beta^2` that reads
///
/// ```text
/// C*a*c = -1      C*a*d + C*b*c = -1      C*b*d = -1
/// ```
///
/// and the three cannot hold at once: the outer two multiply to `(C*a*c)*(C*b*d) =
/// 1`, the middle one squares to `(C*a*d + C*b*c)^2 = 1`, and `(x-y)^2 + 3 =
/// (x+y)^2 - 1 - 4*(x*y - 1)` turns those into
///
/// ```text
/// (C*a*d - C*b*c)^2 + 3 = 0
/// ```
///
/// The identity is proved at four atoms and then **instantiated**, not expanded:
/// `all_intro` quantifies `xp, xn, yp, yn` and `all_elim` puts the composite terms
/// in their place, which costs one step each. Expanding the same identity at the
/// ten variables of the composite costs 5,696,119 steps - the cost is in the number
/// of summands, and the normal form only has to see four of them this way.
///
/// The conclusion is that equation. The step from it to a contradiction is a square
/// being non-negative; `square_nonneg` is built in another lane and is not used here.
pub fn tensor_slice_z(a: &Int, b: &Int, c: &Int, d: &Int, cc: &Int) -> Result<Thm, Error> {
    let square = |v: &Int| int_mul(v, v);
    let one = int_lit(1);
    let minus_one = int_neg(&one);
    let four = int_lit(4);
    let ac = int_mul(cc, &int_mul(a, c));
    let bd = int_mul(cc, &int_mul(b, d));
    let ad = int_mul(cc, &int_mul(a, d));
    let bc = int_mul(cc, &int_mul(b, c));
    let plus = int_add(&ad, &bc);
    let prod = int_mul(&ad, &bc);
    let other = int_mul(&ac, &bd);

    let h1_prop = Prop::ZEq(ac.0.clone(), ac.1.clone(), minus_one.0.clone(), minus_one.1.clone());
    let h2_prop = Prop::ZEq(plus.0.clone(), plus.1.clone(), minus_one.0.clone(), minus_one.1.clone());
    let h3_prop = Prop::ZEq(bd.0.clone(), bd.1.clone(), minus_one.0.clone(), minus_one.1.clone());
    let h1 = kernel::assume(h1_prop.clone())?;
    let h2 = kernel::assume(h2_prop.clone())?;
    let h3 = kernel::assume(h3_prop.clone())?;

    // (-1) * (-1) = 1
    let mm = int_mul(&minus_one, &minus_one);
    let mm_is_one = z_eq_by_identity(&mm.0, &mm.1, &one.0, &one.1)?;
    // (C*a*c) * (C*b*d) = 1  and  (C*a*d + C*b*c)^2 = 1
    let outer_one = crate::z::z_trans(&crate::z::z_mul_congr(&h1, &h3)?, &mm_is_one)?;
    let sq_one = crate::z::z_trans(&crate::z::z_mul_congr(&h2, &h2)?, &mm_is_one)?;
    // (C*a*d) * (C*b*c) = (C*a*c) * (C*b*d), so the product in the identity is one too
    let bridge = z_eq_by_identity(&prod.0, &prod.1, &other.0, &other.1)?;
    let prod_one = crate::z::z_trans(&bridge, &outer_one)?;

    // the identity at four atoms, quantified, then instantiated at (C*a*d, C*b*c)
    let v = |n: &str| Expr::var(n);
    let x = (v("xp"), v("xn"));
    let y = (v("yp"), v("yn"));
    let lhs = int_add(&square(&int_sub(&x, &y)), &int_lit(3));
    let rhs = int_add(
        &int_add(&square(&int_add(&x, &y)), &minus_one),
        &int_neg(&int_mul(&four, &int_add(&int_mul(&x, &y), &minus_one))),
    );
    let at_atoms = z_eq_by_identity(&lhs.0, &lhs.1, &rhs.0, &rhs.1)?;
    let mut quantified = at_atoms;
    for name in ["xp", "xn", "yp", "yn"] {
        quantified = kernel::all_intro(name, &quantified)?;
    }
    let mut key = quantified;
    for term in [&bc.1, &bc.0, &ad.1, &ad.0] {
        key = kernel::all_elim(&key, term)?;
    }

    // the two hypotheses written into the shape the identity has
    let q1 = crate::z::z_add_congr(&sq_one, &crate::z::z_refl(&minus_one.0, &minus_one.1)?)?;
    let q2 = crate::z::z_add_congr(&prod_one, &crate::z::z_refl(&minus_one.0, &minus_one.1)?)?;
    let q3 = crate::z::z_mul_congr(&crate::z::z_refl(&four.0, &four.1)?, &q2)?;
    let q4 = crate::z::z_add_congr(&q1, &z_negate(&q3)?)?;

    // (1-1) - 4*(1-1) = 0
    let zero_arg = int_add(&int_add(&one, &minus_one), &int_neg(&int_mul(&four, &int_add(&one, &minus_one))));
    let zero_side = z_eq_by_identity(&zero_arg.0, &zero_arg.1, &Expr::lit(0), &Expr::lit(0))?;

    let body = crate::z::z_trans(&crate::z::z_trans(&key, &q4)?, &zero_side)?;
    let with_h3 = kernel::imp_intro(&h3_prop, &body)?;
    let with_h2 = kernel::imp_intro(&h2_prop, &with_h3)?;
    kernel::imp_intro(&h1_prop, &with_h2)
}

/// The literal factors of a canonical product multiplied into one, and the proof.
///
/// The normal form sorts by printed shape, and `Lit(..)` sorts before `Var(..)`, so
/// every numeral factor of a canonical product sits at the front of the right-nested
/// product. This walks that front and multiplies them together with `eval_lit`, which
/// is what makes `2*2` and `4` the same term: without it two spellings of one
/// identity whose coefficients are numerals are two different canonical forms.
fn fold_product_literals(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Mul(a, b) => {
            let (b2, _pb) = fold_product_literals(b)?;
            match (a.as_ref(), &b2) {
                (Expr::Lit(x), Expr::Mul(inner, rest)) => match inner.as_ref() {
                    Expr::Lit(y) => {
                        let product = {
                            sigha_base::law!(limits, unclassified);
                            x.checked_mul(*y)
                                .ok_or(Error::Numeral("the numeral product overflows u128"))?
                        };
                        let combined = Expr::Lit(product);
                        let rest = rest.as_ref().clone();
                        let inner_proof = kernel::mul_congr(
                            &kernel::eval_lit(crate::kernel::Op::Mul, *x, *y)?,
                            &kernel::refl(&rest)?,
                        )?; // (x*y)*rest = L(x*y)*rest
                        let chained = peano::chain(&[
                            kernel::sym(&peano::mul_assoc_at(a, inner, &rest)?)?, // x*(y*rest) = (x*y)*rest
                            inner_proof,                                          //           = L(x*y)*rest
                        ])?;
                        Ok((combined.clone() * rest, chained))
                    }
                    _ => { let term = a.as_ref().clone() * b2; Ok((term.clone(), kernel::refl(&term)?)) }
                },
                _ => { let term = a.as_ref().clone() * b2; Ok((term.clone(), kernel::refl(&term)?)) }
            }
        }
        _ => Ok((e.clone(), kernel::refl(e)?)),
    }
}

/// The literal summands of a canonical sum added into one, and the proof.
fn fold_sum_literals(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(a, b) => {
            let (b2, _pb) = fold_sum_literals(b)?;
            match (a.as_ref(), &b2) {
                (Expr::Lit(x), Expr::Add(inner, rest)) => match inner.as_ref() {
                    Expr::Lit(y) => {
                        let sum = {
                            sigha_base::law!(limits, unclassified);
                            x.checked_add(*y)
                                .ok_or(Error::Numeral("the numeral sum overflows u128"))?
                        };
                        let combined = Expr::Lit(sum);
                        let rest = rest.as_ref().clone();
                        let inner_proof = kernel::add_congr(
                            &kernel::eval_lit(crate::kernel::Op::Add, *x, *y)?,
                            &kernel::refl(&rest)?,
                        )?;
                        let chained = peano::chain(&[
                            kernel::sym(&peano::add_assoc_at(a, inner, &rest)?)?,
                            inner_proof,
                        ])?;
                        Ok((combined.clone() + rest, chained))
                    }
                    _ => { let term = a.as_ref().clone() + b2; Ok((term.clone(), kernel::refl(&term)?)) }
                },
                _ => { let term = a.as_ref().clone() + b2; Ok((term.clone(), kernel::refl(&term)?)) }
            }
        }
        _ => Ok((e.clone(), kernel::refl(e)?)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_normal_form_is_measured() {
        let v = |n: &str| Expr::var(n);
        let (lam, u0, u1, v0, v1) = (v("l"), v("u0"), v("u1"), v("v0"), v("v1"));
        let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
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
        let cases: Vec<(&str, Expr, Expr)> = vec![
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
        let t = z_eq_by_identity(&p(&x, &y), &Expr::lit(0), &p(&y, &x), &Expr::lit(0))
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
        let square = |v: &Expr| v.clone() * v.clone();
        let t = identity(&square(&(a.clone() + b.clone())),
                         &(square(&a) + (Expr::lit(2) * (a.clone() * b.clone()) + square(&b))))
            .expect("(a+b)^2 = a^2 + 2ab + b^2 on the naturals");
        println!("square_of_sum: steps={} hyps={}", t.steps(), t.hyps().len());
        let t = identity(&((a.clone() + b.clone()) * (c.clone() + d.clone())),
                         &((a.clone() * c.clone() + a.clone() * d.clone())
                           + (b.clone() * c.clone() + b.clone() * d.clone())))
            .expect("(a+b)(c+d) on the naturals");
        println!("product_of_sums: steps={} hyps={}", t.steps(), t.hyps().len());
        // the same square written without the coefficient, and with it: one form
        let t = identity(&(a.clone() * b.clone()), &(Expr::lit(1) * (a.clone() * b.clone())))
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

    /// The `key` identity at three sizes, to find where the normal form stops
    /// seeing the two sides as one term.
    #[test]
    fn the_key_identity_is_measured_at_three_sizes() {
        let handle = std::thread::Builder::new()
            .stack_size(1024 * 1024 * 1024)
            .spawn(|| {
                let v = |n: &str| Expr::var(n);
                let z = |n: &str| -> Int { (v(&format!("{n}p")), v(&format!("{n}n"))) };
                let square = |v: &Int| int_mul(v, v);
                let three = int_lit(3);
                let four = int_lit(4);
                let one = int_lit(1);
                let minus_one = int_neg(&one);
                let cases: Vec<(&str, Int, Int)> = vec![
                    ("x,y atoms", z("x"), z("y")),
                    ("x=C*a, y=C*b", int_mul(&z("c"), &z("a")), int_mul(&z("c"), &z("b"))),
                    (
                        "x=C*a*d, y=C*b*c",
                        int_mul(&z("c"), &int_mul(&z("a"), &z("d"))),
                        int_mul(&z("c"), &int_mul(&z("b"), &z("e"))),
                    ),
                ];
                for (name, x, y) in cases {
                    let lhs = int_add(&square(&int_sub(&x, &y)), &three);
                    let rhs = int_add(
                        &int_add(&square(&int_add(&x, &y)), &minus_one),
                        &int_neg(&int_mul(&four, &int_add(&int_mul(&x, &y), &minus_one))),
                    );
                    match z_eq_by_identity(&lhs.0, &lhs.1, &rhs.0, &rhs.1) {
                        Ok(t) => println!("key [{name}]: steps={} hyps={}", t.steps(), t.hyps().len()),
                        Err(e) => {
                            println!("key [{name}]: FAILED {e:?}");
                            let l = lhs.0.clone() + lhs.1.clone();
                            let r = rhs.0.clone() + rhs.1.clone();
                            println!("   lhs in : {}", peano::show_term(&l));
                            println!("   rhs in : {}", peano::show_term(&r));
                            println!("   lhs can: {}", peano::show_term(&polynomial(&l).unwrap().0));
                            println!("   rhs can: {}", peano::show_term(&polynomial(&r).unwrap().0));
                        }
                    }
                }
            })
            .expect("the thread starts");
        handle.join().expect("the key identity runs");
    }

    /// The tensor statement on its own, on a thread with a large stack.
    ///
    /// Ignored by default: it is 2,371,690 steps and takes 74 s even in a release
    /// build, which is a measurement and not a check the suite should pay for. Run
    /// it with `cargo test --release -p burhan --lib the_tensor_statement -- --ignored
    /// --nocapture`.
    #[test]
    #[ignore = "2,371,690 steps; run with --ignored"]
    fn the_tensor_statement_is_measured() {
        let handle = std::thread::Builder::new()
            .stack_size(1024 * 1024 * 1024)
            .spawn(|| {
                let v = |n: &str| Expr::var(n);
                let z = |n: &str| -> Int { (v(&format!("{n}p")), v(&format!("{n}n"))) };
                let (za, zb, zc, zd, ze) = (z("a"), z("b"), z("c"), z("d"), z("e"));
                let t = tensor_slice_z(&za, &zb, &zc, &zd, &ze)
                    .expect("the tensor statement closes");
                println!("tensor_slice_z: steps={} hyps={}", t.steps(), t.hyps().len());
                println!("tensor_slice_z {}", peano::show(t.concl()));
            })
            .expect("the thread starts");
        handle.join().expect("the tensor statement runs");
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
                    let atoms: Vec<Expr> =
                        (0..k).map(|i| Expr::var(&format!("t{i:03}"))).collect();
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
}
