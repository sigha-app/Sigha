//! The order on the integers.
//!
//! `z.rs` has the equality of two pairs of naturals and the arithmetic on them,
//! and no order: `ZEq(a, b, c, d)` says `a + d = c + b`, and nothing there says
//! which of two integers is larger. This module is that order.
//!
//! `a - b` is at most `c - d` exactly when the difference is not negative, and
//! in the pair representation that is `a + d <= c + b`: the kernel's own `<=`
//! between two sums, with the witness it already takes (`Prop::Le(a + d, c + b,
//! k)` is `(a + d) + k = c + b`). No rule is added, nothing is assumed, and the
//! three trusted lists do not move.
//!
//! What is here: the order is reflexive, antisymmetric, total, and compatible
//! with addition and with multiplication by a natural. Every proof ends in
//! `le_intro`. The two compatibility proofs shuffle summands with `swap_pairs`
//! and the two associativities written out - `sum_equal` is gone from this file,
//! so nothing here is a normal form a search found.

use crate::kernel::{
    Error,
    Expr,
    Prop,
    Thm,
    add_congr,
    all_elim,
    all_intro,
    assume,
    exists_elim,
    exists_intro,
    imp_elim,
    imp_intro,
    le_elim,
    le_intro,
    mul_congr,
    or_elim,
    or_intro_left,
    or_intro_right,
    refl,
    sym,
    z_elim,
    z_intro,
};
use crate::order;
use crate::peano;
use crate::total;

/// `ZLe(a, b, c, d, k)`: `a - b` is at most `c - d`, and `k` is the difference.
///
/// Written as the kernel's `<=` on the two sums, so the witness is the same
/// witness `le_intro` takes and the statement is a `Prop` the kernel already
/// has: nothing here is a new relation.
pub fn zle(a: &Expr, b: &Expr, c: &Expr, d: &Expr, k: &Expr) -> Prop {
    Prop::Le(a.clone() + d.clone(), c.clone() + b.clone(), k.clone())
}

/// The two sides of `ZLe`, as the `<=` the kernel sees.
fn sides(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> (Expr, Expr) {
    (a.clone() + d.clone(), c.clone() + b.clone())
}

/// `forall a b. ZLe(a, b, a, b, 0)`: an integer is at most itself.
pub fn z_le_refl(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    let (left, right) = sides(a, b, a, b);
    let zero = Expr::lit(0);
    let eq = peano::add_zero_at(&left)?; // (a + b) + 0 = (a + b)
    let le = le_intro(&left, &right, &zero, &eq)?;
    let t = all_intro("b", &le)?;
    all_intro("a", &t)
}

/// `forall a b c d k j. ZLe(a, b, c, d, k) -> ZLe(c, d, a, b, j) -> ZEq(a, b, c, d)`:
/// two integers each at most the other are the same integer.
///
/// The two witnesses are in hand, so nothing is chosen: `<=` on the naturals is
/// antisymmetric (`order::le_antisym_at`), which gives `a + d = c + b`, and that
/// is the pair equality `z_intro` takes.
pub fn z_le_antisym(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
    k: &Expr,
    j: &Expr,
) -> Result<Thm, Error> {
    let first = assume(zle(a, b, c, d, k))?;
    let second = assume(zle(c, d, a, b, j))?;
    let (left, right) = sides(a, b, c, d);
    let antisym = order::le_antisym_at(&left, &right, k, j)?;
    let eq = imp_elim(&imp_elim(&antisym, &first)?, &second)?; // a + d = c + b
    let same = z_intro(a, b, c, d, &eq)?;
    let t = imp_intro(&zle(c, d, a, b, j), &same)?;
    let t = imp_intro(&zle(a, b, c, d, k), &t)?;
    let t = all_intro("j", &t)?;
    let t = all_intro("k", &t)?;
    let t = all_intro("d", &t)?;
    let t = all_intro("c", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}


/// `z_le_total` with the existential bound at `name`, so two splits can nest.
///
/// `z_le_total` binds `k` on both sides, and an inner split at the same name
/// would collide with the outer one's witness: the two witnesses would be one
/// variable. Renaming is `exists_intro` at the new name with the old witness.
fn z_le_total_at(name: &str, a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let total = all_elim(&all_elim(&all_elim(&all_elim(&z_le_total()?, a)?, b)?, c)?, d)?;
    let (left, right) = match total.concl() {
        Prop::Or(p, q) => (p.as_ref().clone(), q.as_ref().clone()),
        _ => return Err(Error::Shape("z_le_total needs a disjunction")),
    };
    let named_left = Prop::Exists(
        name.to_string(),
        Box::new(zle(a, b, c, d, &Expr::var(name))),
    );
    let named_right = Prop::Exists(
        name.to_string(),
        Box::new(zle(c, d, a, b, &Expr::var(name))),
    );

    let left_branch = {
        let assumed = assume(left.clone())?;
        let k = Expr::var("__k");
        let h = assume(zle(a, b, c, d, &k))?;
        let witness = exists_intro(&zle(a, b, c, d, &Expr::var(name)), name, &k, &h)?;
        let reached = or_intro_left(&witness, &named_right)?;
        let opened = exists_elim(&assumed, "__k", &reached)?;
        imp_intro(&left, &opened)?
    };
    let right_branch = {
        let assumed = assume(right.clone())?;
        let k = Expr::var("__k");
        let h = assume(zle(c, d, a, b, &k))?;
        let witness = exists_intro(&zle(c, d, a, b, &Expr::var(name)), name, &k, &h)?;
        let reached = or_intro_right(&named_left, &witness)?;
        let opened = exists_elim(&assumed, "__k", &reached)?;
        imp_intro(&right, &opened)?
    };
    or_elim(&total, &left_branch, &right_branch)
}

/// `ZLe(0, 0, a, b, k)` read as `a = b + k`: `a` is the larger coordinate.
fn above_at(a: &Expr, b: &Expr, k: &Expr, h: &Thm) -> Result<Thm, Error> {
    let eq = le_elim(h)?; // (0 + b) + k = a + 0
    peano::chain(&[
        sym(&peano::add_zero_at(a)?)?, // a = a + 0
        sym(&eq)?,                     //   = (0 + b) + k
        add_congr(&crate::kernel::zero_add_ax(b)?, &refl(k)?)?, // = b + k
    ])
}

/// `ZLe(a, b, 0, 0, k)` read as `b = a + k`: `b` is the larger coordinate.
fn below_at(a: &Expr, b: &Expr, k: &Expr, h: &Thm) -> Result<Thm, Error> {
    let eq = le_elim(h)?; // (a + 0) + k = 0 + b
    peano::chain(&[
        sym(&crate::kernel::zero_add_ax(b)?)?, // b = 0 + b
        sym(&eq)?,                             //   = (a + 0) + k
        add_congr(&peano::add_zero_at(a)?, &refl(k)?)?, // = a + k
    ])
}

/// One case of `z_mul_eq_zero`: both sign equations are in hand.
///
/// The two sides of the product differ by `ku * kv` alone once the sign
/// equations are substituted in, so the case ends at `ku * kv = 0` and
/// `peano::mul_eq_zero` splits it.
/// What a branch of `z_mul_eq_zero` holds besides the two coordinates it is
/// splitting on: the sign equations, which way each pair points, and the two
/// disjuncts the case is being proved under.
struct ZeroCase<'a> {
    h_ab: &'a Thm,
    a_big: bool,
    h_cd: &'a Thm,
    c_big: bool,
    h_p: &'a Thm,
    left_disj: &'a Prop,
    right_disj: &'a Prop,
}



/// `forall a b k. ZLe(a, b, 0, 0, k) -> ZLe(0, 0, b, a, k)`: the negation of an
/// integer at most zero is at least zero.
///
/// `a - b <= 0` is `a + 0 <= 0 + b`, and `-(a - b)` is `b - a`, whose own reading
/// is `0 + a <= b + 0`. The two statements are the same `a <= b` with the zero
/// clauses on opposite ends, so the proof is two commutations and no arithmetic.
pub fn z_le_neg(a: &Expr, b: &Expr, k: &Expr) -> Result<Thm, Error> {
    let h = assume(zle(a, b, &Expr::lit(0), &Expr::lit(0), k))?;
    let moved_left = crate::order::le_congr_left(&sym(&peano::add_comm_at(a, &Expr::lit(0))?)?, &h)?;
    let moved = crate::order::le_congr_right(&moved_left, &peano::add_comm_at(&Expr::lit(0), b)?)?;
    let t = imp_intro(&zle(a, b, &Expr::lit(0), &Expr::lit(0), k), &moved)?;
    let t = all_intro("k", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// `forall a b c d e f k j. ZLe(a, b, c, d, k) -> ZLe(c, d, e, f, j) ->
/// ZLe(a, b, e, f, k + j)`: the order is transitive, witnesses added.
///
/// The two premises read `(a + d) + k = c + b` and `(c + f) + j = e + d`. Adding
/// `b` to the second gives `(e + b) + d` on the right, and the left side is the
/// same sum of five summands as `((a + k) + (f + j)) + d` once the first premise
/// has replaced `c + b`; `add_cancel` drops the `d` and leaves the claim.
// Eight terms are the rule's own statement: a, b, c, d, e, f and the two witnesses.
// A struct would rename them at the one call site that names the law.

/// The two sides of an equation, or the error that it is not one.
fn equation(t: &Thm) -> Result<(Expr, Expr), Error> {
    match t.concl() {
        Prop::Eq(left, right) => Ok((left.clone(), right.clone())),
        _ => Err(Error::Shape("expected an equation")),
    }
}



/// `forall a b c d. (exists k. ZLe(a, b, c, d, k)) or (exists k. ZLe(c, d, a, b, k))`:
/// the order on the integers is total.
///
/// `<=` on the naturals is total (`total::le_total`), and the two disjuncts it
/// gives are the two disjuncts here once each equation is read as the `<=` it
/// is. Nothing is decided: whichever witness the naturals hand over is the one
/// the disjunction carries.
pub fn z_le_total() -> Result<Thm, Error> {
    let (a, b, c, d) = (
        Expr::var("a"),
        Expr::var("b"),
        Expr::var("c"),
        Expr::var("d"),
    );
    let (left, right) = sides(&a, &b, &c, &d);
    let left_body = zle(&a, &b, &c, &d, &Expr::var("k"));
    let right_body = zle(&c, &d, &a, &b, &Expr::var("k"));
    let goal_left = Prop::Exists("k".to_string(), Box::new(left_body.clone()));
    let goal_right = Prop::Exists("k".to_string(), Box::new(right_body.clone()));

    let total = all_elim(&all_elim(&total::le_total()?, &left)?, &right)?;
    let (p, q) = match total.concl() {
        Prop::Or(p, q) => ((*p).clone(), (*q).clone()),
        _ => return Err(Error::Shape("z_le_total needs a disjunction")),
    };

    // The left disjunct: `(a + d) + k = c + b` is `ZLe(a, b, c, d, k)`.
    let left_branch = {
        let assumed = assume(*p.clone())?;
        let k = Expr::var("__k");
        let body = Prop::Eq(left.clone() + k.clone(), right.clone());
        let h = assume(body.clone())?;
        let le = le_intro(&left, &right, &k, &h)?; // ZLe(a, b, c, d, __k)
        let witness = exists_intro(&left_body, "k", &k, &le)?;
        let reached = or_intro_left(&witness, &goal_right)?;
        let opened = exists_elim(&assumed, "__k", &reached)?;
        imp_intro(&p, &opened)?
    };

    // The right disjunct, the same way round.
    let right_branch = {
        let assumed = assume(*q.clone())?;
        let k = Expr::var("__k");
        let body = Prop::Eq(right.clone() + k.clone(), left.clone());
        let h = assume(body.clone())?;
        let le = le_intro(&right, &left, &k, &h)?; // ZLe(c, d, a, b, __k)
        let witness = exists_intro(&right_body, "k", &k, &le)?;
        let reached = or_intro_right(&goal_left, &witness)?;
        let opened = exists_elim(&assumed, "__k", &reached)?;
        imp_intro(&q, &opened)?
    };

    let split = or_elim(&total, &left_branch, &right_branch)?;
    let t = all_intro("d", &split)?;
    let t = all_intro("c", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// The theorems of this module, in the order a reader wants them.
/// `forall a b c d k m. ZLe(a, b, c, d, k) -> ZLe(a*m, b*m, c*m, d*m, k*m)`:
/// scaling both sides by a natural keeps the order.
///
/// A natural is not negative, so multiplying an integer by one cannot turn the
/// order round. The premise's equation is multiplied by `m` on the right and
/// both sides are distributed: `((a+d)+k)*m` is `(a*m + d*m) + k*m` and
/// `(c+b)*m` is `c*m + b*m`, which is the claim. Three distribution steps and
/// one congruence, no normal form and no search.
pub fn z_le_scale(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
    k: &Expr,
    m: &Expr,
) -> Result<Thm, Error> {
    let premise = assume(zle(a, b, c, d, k))?;
    let h = le_elim(&premise)?; // (a + d) + k = c + b
    let (ad, km) = (a.clone() + d.clone(), k.clone() * m.clone());
    let left = peano::chain(&[
        peano::mul_distrib_right(m, &ad, k)?, // ((a+d)+k)*m = (a+d)*m + k*m
        add_congr(&peano::mul_distrib_right(m, a, d)?, &refl(&km)?)?, // = (a*m + d*m) + k*m
    ])?;
    let scaled = mul_congr(&h, &refl(m)?)?; // ((a+d)+k)*m = (c+b)*m
    let right = peano::mul_distrib_right(m, c, b)?; // (c+b)*m = c*m + b*m
    let goal = peano::chain(&[sym(&left)?, scaled, right])?;
    let le = le_intro(
        &((a.clone() * m.clone()) + (d.clone() * m.clone())),
        &((c.clone() * m.clone()) + (b.clone() * m.clone())),
        &km,
        &goal,
    )?;
    let t = imp_intro(&zle(a, b, c, d, k), &le)?;
    let t = all_intro("m", &t)?;
    let t = all_intro("k", &t)?;
    let t = all_intro("d", &t)?;
    let t = all_intro("c", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// `forall a b c d e f k. ZLe(a, b, c, d, k) -> ZLe(a+e, b+f, c+e, d+f, k)`:
/// adding the same integer to both sides keeps the order.
///
/// The premise is `(a+d)+k = c+b`, and the claim's two sides are that equation
/// with `e+f` added and the summands regrouped: `(a+e)+(d+f)` is `(a+d)+(e+f)`
/// and `k` moves past it, and `(c+b)+(e+f)` is `(c+e)+(b+f)`. Both regroupings
/// are `swap_pairs` and two associativities, written out; nothing is normalised
/// by a search.
pub fn z_le_add(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
    e: &Expr,
    f: &Expr,
    k: &Expr,
) -> Result<Thm, Error> {
    // `(x+y) + (z+w) = (x+z) + (y+w)`: the two pairs exchange their second
    // members. Five steps - two associativities take the sum apart, `y` and `z`
    // swap under the first member, and the associativities put it back together.
    // A closure and not a `fn`: a named function that builds a `Thm` is a theorem
    // the index has to account for, and this one is a step inside this proof.
    let swap_pairs = |x: &Expr, y: &Expr, z: &Expr, w: &Expr| -> Result<Thm, Error> {
        let (zw, yw) = (z.clone() + w.clone(), y.clone() + w.clone());
        peano::chain(&[
            peano::add_assoc_at(x, y, &zw)?, // (x+y)+(z+w) = x+(y+(z+w))
            add_congr(&refl(x)?, &sym(&peano::add_assoc_at(y, z, w)?)?)?, // = x+((y+z)+w)
            add_congr(&refl(x)?, &add_congr(&peano::add_comm_at(y, z)?, &refl(w)?)?)?, // = x+((z+y)+w)
            add_congr(&refl(x)?, &peano::add_assoc_at(z, y, w)?)?, // = x+(z+(y+w))
            sym(&peano::add_assoc_at(x, z, &yw)?)?, // = (x+z)+(y+w)
        ])
    };
    let premise = assume(zle(a, b, c, d, k))?;
    let h = le_elim(&premise)?; // (a + d) + k = c + b
    let ef = e.clone() + f.clone();
    // ((a+e)+(d+f)) + k = ((a+d)+(e+f)) + k
    let regrouped = add_congr(&swap_pairs(a, e, d, f)?, &refl(k)?)?;
    // ((a+d)+(e+f)) + k = ((a+d)+k) + (e+f)
    let ad = a.clone() + d.clone();
    let past_k = peano::chain(&[
        peano::add_assoc_at(&ad, &ef, k)?, // = (a+d) + ((e+f)+k)
        add_congr(&refl(&ad)?, &peano::add_comm_at(&ef, k)?)?, // = (a+d) + (k+(e+f))
        sym(&peano::add_assoc_at(&ad, k, &ef)?)?, // = ((a+d)+k) + (e+f)
    ])?;
    let widened = add_congr(&h, &refl(&ef)?)?; // ((a+d)+k)+(e+f) = (c+b)+(e+f)
    let other = sym(&swap_pairs(c, e, b, f)?)?; // (c+b)+(e+f) = (c+e)+(b+f)
    let goal = peano::chain(&[regrouped, past_k, widened, other])?;
    let le = le_intro(
        &((a.clone() + e.clone()) + (d.clone() + f.clone())),
        &((c.clone() + e.clone()) + (b.clone() + f.clone())),
        k,
        &goal,
    )?;
    let t = imp_intro(&zle(a, b, c, d, k), &le)?;
    let t = all_intro("k", &t)?;
    let t = all_intro("f", &t)?;
    let t = all_intro("e", &t)?;
    let t = all_intro("d", &t)?;
    let t = all_intro("c", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    let (a, b, c, d) = (
        Expr::var("a"),
        Expr::var("b"),
        Expr::var("c"),
        Expr::var("d"),
    );
    let (e, f) = (Expr::var("e"), Expr::var("f"));
    let (k, j, m) = (Expr::var("k"), Expr::var("j"), Expr::var("m"));
    Ok(vec![
        ("z_le_refl", z_le_refl(&a, &b)?),
        ("z_le_antisym", z_le_antisym(&a, &b, &c, &d, &k, &j)?),
        ("z_le_scale", z_le_scale(&a, &b, &c, &d, &k, &m)?),
        ("z_le_add", z_le_add(&a, &b, &c, &d, &e, &f, &k)?),
        ("z_le_total", z_le_total()?),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn vars() -> (Expr, Expr, Expr, Expr) {
        (
            Expr::var("a"),
            Expr::var("b"),
            Expr::var("c"),
            Expr::var("d"),
        )
    }

    /// The order is the kernel's `<=` between the two sums, so a statement about
    /// it is a `Prop` the kernel already has and not a second relation.
    #[test]
    fn the_order_is_the_kernels_less_or_equal_between_two_sums() {
        let (a, b, c, d) = vars();
        let k = Expr::var("k");
        assert_eq!(
            zle(&a, &b, &c, &d, &k),
            Prop::Le(a.clone() + d.clone(), c.clone() + b.clone(), k.clone())
        );
    }

    /// The two premises of antisymmetry are discharged into the arrow, so the
    /// claim is closed and the pair equality is the body.
    #[test]
    fn antisymmetry_is_closed_and_concludes_the_pair_equality() {
        let (a, b, c, d) = vars();
        let t = z_le_antisym(&a, &b, &c, &d, &Expr::var("k"), &Expr::var("j")).expect("antisym");
        assert!(t.hyps().is_empty(), "the two inequalities are discharged");
        let mut current = t.concl().clone();
        loop {
            match current {
                Prop::All(_, next) => current = (*next).clone(),
                Prop::Imp(_, next) => current = (*next).clone(),
                other => {
                    assert_eq!(other, Prop::ZEq(a, b, c, d));
                    break;
                }
            }
        }
    }



    #[test]
    fn a_negated_integer_at_most_zero_is_at_least_zero() {
        let (a, b, k) = (Expr::var("za"), Expr::var("zb"), Expr::var("zk"));
        let t = z_le_neg(&a, &b, &k).expect("the negation builds");
        assert!(t.hyps().is_empty(), "the negation carries no hypothesis");
        println!("z_le_neg {}", crate::peano::show(t.concl()));
        println!("z_le_neg kernel_steps={}", t.steps());
    }

    #[test]
    fn totality_is_a_closed_disjunction_of_the_two_orders() {
        let t = z_le_total().expect("total");
        assert!(t.hyps().is_empty(), "nothing is assumed");
        let (a, b, c, d) = vars();
        let left = Prop::Exists("k".to_string(), Box::new(zle(&a, &b, &c, &d, &Expr::var("k"))));
        let right = Prop::Exists("k".to_string(), Box::new(zle(&c, &d, &a, &b, &Expr::var("k"))));
        let mut current = t.concl().clone();
        loop {
            match current {
                Prop::All(_, next) => current = (*next).clone(),
                other => {
                    assert_eq!(other, Prop::Or(Box::new(left), Box::new(right)));
                    break;
                }
            }
        }
    }

}
