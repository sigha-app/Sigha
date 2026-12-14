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

use crate::kernel::{self, Error, Expr, Thm};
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

        let (a, b, c, d) = (v("a"), v("b"), v("c"), v("d"));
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

        // the canonical form proved by closing identities it has to see as one term
        let square = |v: &Expr| v.clone() * v.clone();
        let t = identity(
            &square(&(a.clone() + b.clone())),
            &(square(&a) + (Expr::lit(2) * (a.clone() * b.clone()) + square(&b))),
        )
        .expect("(a+b)^2 = a^2 + 2ab + b^2 on the naturals");
        println!("square_of_sum: steps={} hyps={}", t.steps(), t.hyps().len());
        let t = identity(
            &((a.clone() + b.clone()) * (c.clone() + d.clone())),
            &((a.clone() * c.clone() + a.clone() * d.clone())
                + (b.clone() * c.clone() + b.clone() * d.clone())),
        )
        .expect("(a+b)(c+d) on the naturals");
        println!("product_of_sums: steps={} hyps={}", t.steps(), t.hyps().len());
        // the same monomial written with the coefficient and without it: one form
        let t = identity(&(a.clone() * b.clone()), &(Expr::lit(1) * (a.clone() * b.clone())))
            .expect("M and 1*M are one canonical form on the naturals");
        println!("coefficient_one: steps={} hyps={}", t.steps(), t.hyps().len());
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
