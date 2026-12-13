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
//! What is here: the order is reflexive, antisymmetric, transitive and total,
//! and it is compatible with addition and with multiplication by a natural.
//! Every proof ends in `le_intro` and moves summands with `prove::sum_equal`, so
//! the arithmetic is the kernel's and the shuffling is the prover's normal form
//! rather than a second set of lemmas written by hand.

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
use crate::prove;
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

/// `forall a b c d k j. ZLe(0, 0, a, b, k) -> ZLe(0, 0, c, d, j) ->
/// ZEq(a + c, b + d, 0, 0) -> ZEq(a, b, 0, 0)`: a sum of two nonnegative integers
/// is zero only when both are.
///
/// The two orders read `b + k = a` and `d + j = c`, and the pair equality reads
/// `a + c = b + d`. Substituting the first two into the third leaves
/// `(k + j) + (b + d) = b + d`, so `k + j = 0`, and a sum that is zero has both
/// summands zero: `k = 0` is `a = b`, which is the pair equality the goal wants.
pub fn z_le_add_zero(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
    k: &Expr,
    j: &Expr,
) -> Result<Thm, Error> {
    let zero = Expr::lit(0);
    let h_x = assume(zle(&zero, &zero, a, b, k))?;
    let h_y = assume(zle(&zero, &zero, c, d, j))?;
    let h_sum = assume(Prop::ZEq(
        a.clone() + c.clone(),
        b.clone() + d.clone(),
        zero.clone(),
        zero.clone(),
    ))?;

    let x_eq = peano::chain(&[
        sym(&add_congr(&crate::kernel::zero_add_ax(b)?, &refl(k)?)?)?, // b + k = (0 + b) + k
        le_elim(&h_x)?,                                                 //       = a + 0
        peano::add_zero_at(a)?,                                         //       = a
    ])?;
    let y_eq = peano::chain(&[
        sym(&add_congr(&crate::kernel::zero_add_ax(d)?, &refl(j)?)?)?,
        le_elim(&h_y)?,
        peano::add_zero_at(c)?,
    ])?;
    let sum_eq = peano::chain(&[
        sym(&peano::add_zero_at(&(a.clone() + c.clone()))?)?, // a + c = (a + c) + 0
        crate::kernel::z_elim(&h_sum)?,                        //       = 0 + (b + d)
        crate::kernel::zero_add_ax(&(b.clone() + d.clone()))?, //       = b + d
    ])?;
    let substituted = peano::chain(&[
        add_congr(&x_eq, &y_eq)?, // (b + k) + (d + j) = a + c
        sum_eq,                   //                 = b + d
    ])?;
    let moved = peano::chain(&[
        sym(&prove::sum_equal(
            &((b.clone() + k.clone()) + (d.clone() + j.clone())),
            &((k.clone() + j.clone()) + (b.clone() + d.clone())),
        )?)?,
        substituted,
        sym(&crate::kernel::zero_add_ax(&(b.clone() + d.clone()))?)?,
    ])?;
    let kj_is_zero = imp_elim(
        &peano::add_cancel_at(&(k.clone() + j.clone()), &zero, &(b.clone() + d.clone()))?,
        &moved,
    )?;
    let k_is_zero = imp_elim(&peano::zero_sum_at(k, j)?, &kj_is_zero)?;
    let a_is_b = peano::chain(&[
        sym(&x_eq)?,                                // a = b + k
        add_congr(&refl(b)?, &k_is_zero)?,          //   = b + 0
        peano::add_zero_at(b)?,                     //   = b
    ])?;
    let eq = peano::chain(&[
        peano::add_zero_at(a)?,                     // a + 0 = a
        a_is_b,                                     //       = b
        sym(&crate::kernel::zero_add_ax(b)?)?,      //       = 0 + b
    ])?;
    let t = z_intro(a, b, &zero, &zero, &eq)?;
    let t = imp_intro(
        &Prop::ZEq(a.clone() + c.clone(), b.clone() + d.clone(), zero.clone(), zero.clone()),
        &t,
    )?;
    let t = imp_intro(&zle(&zero, &zero, c, d, j), &t)?;
    let t = imp_intro(&zle(&zero, &zero, a, b, k), &t)?;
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

fn z_mul_zero_case(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
    ku: &Expr,
    kv: &Expr,
    case: &ZeroCase,
) -> Result<Thm, Error> {
    let ZeroCase {
        h_ab,
        a_big,
        h_cd,
        c_big,
        h_p,
        left_disj,
        right_disj,
    } = *case;
    let zero = Expr::lit(0);
    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    let kukv = p(ku, kv);
    let (bd, bc, ad, ac) = (p(b, d), p(b, c), p(a, d), p(a, c));
    // The larger coordinate of each pair written as the smaller plus the
    // witness: `b + ku` when `a` is the larger one, `a + ku` otherwise.
    let (ab_sum, cd_sum) = if a_big {
        (b.clone() + ku.clone(), if c_big { d.clone() + kv.clone() } else { c.clone() + kv.clone() })
    } else {
        (a.clone() + ku.clone(), if c_big { d.clone() + kv.clone() } else { c.clone() + kv.clone() })
    };

    // `X` is the side without the extra `ku * kv`, and `p1_carries` says which
    // side of the product carries it.
    let (x, mid1, cong1, mid2, cong2, p1_carries) = match (a_big, c_big) {
        (true, true) => (
            ((bd.clone() + p(ku, d)) + bd.clone()) + p(b, kv),
            p(&ab_sum, &cd_sum) + bd.clone(),
            add_congr(&mul_congr(h_ab, h_cd)?, &refl(&bd)?)?,
            p(&ab_sum, d) + p(b, &cd_sum),
            add_congr(&mul_congr(h_ab, &refl(d)?)?, &mul_congr(&refl(b)?, h_cd)?)?,
            true,
        ),
        (true, false) => (
            ((bc.clone() + p(ku, c)) + bc.clone()) + p(b, kv),
            p(&ab_sum, c) + p(b, &cd_sum),
            add_congr(&mul_congr(h_ab, &refl(c)?)?, &mul_congr(&refl(b)?, h_cd)?)?,
            p(&ab_sum, &cd_sum) + bc.clone(),
            add_congr(&mul_congr(h_ab, h_cd)?, &refl(&bc)?)?,
            false,
        ),
        (false, true) => (
            ((ad.clone() + p(a, kv)) + ad.clone()) + p(ku, d),
            p(a, &cd_sum) + p(&ab_sum, d),
            add_congr(&mul_congr(&refl(a)?, h_cd)?, &mul_congr(h_ab, &refl(d)?)?)?,
            ad.clone() + p(&ab_sum, &cd_sum),
            add_congr(&refl(&ad)?, &mul_congr(h_ab, h_cd)?)?,
            false,
        ),
        (false, false) => (
            ((ac.clone() + p(a, kv)) + ac.clone()) + p(ku, c),
            ac.clone() + p(&ab_sum, &cd_sum),
            add_congr(&refl(&ac)?, &mul_congr(h_ab, h_cd)?)?,
            p(a, &cd_sum) + p(&ab_sum, c),
            add_congr(&mul_congr(&refl(a)?, h_cd)?, &mul_congr(h_ab, &refl(c)?)?)?,
            true,
        ),
    };

    let (target1, target2) = if p1_carries {
        (x.clone() + kukv.clone(), x.clone())
    } else {
        (x.clone(), x.clone() + kukv.clone())
    };
    let e1 = peano::chain(&[cong1, prove::sum_equal(&mid1, &target1)?])?; // p1 = target1
    let e2 = peano::chain(&[cong2, prove::sum_equal(&mid2, &target2)?])?; // p2 = target2
    let both = peano::chain(&[sym(&e1)?, h_p.clone(), e2])?; // target1 = target2
    let both = if p1_carries { both } else { sym(&both)? }; // x + ku*kv = x
    let as_cancel = peano::chain(&[
        sym(&peano::add_comm_at(&x, &kukv)?)?, // ku*kv + x = x + ku*kv
        both,                                  //           = x
        sym(&peano::add_zero_at(&x)?)?,        //           = x + 0
        peano::add_comm_at(&x, &zero)?,        //           = 0 + x
    ])?;
    let kukv_zero = imp_elim(&peano::add_cancel_at(&kukv, &zero, &x)?, &as_cancel)?;

    let split = imp_elim(&all_elim(&all_elim(&peano::mul_eq_zero()?, ku)?, kv)?, &kukv_zero)?;

    let ku_branch = {
        let h_ku = assume(Prop::Eq(ku.clone(), zero.clone()))?;
        let eq_ab = if a_big {
            peano::chain(&[
                h_ab.clone(),
                add_congr(&refl(b)?, &h_ku)?,
                peano::add_zero_at(b)?,
            ])?
        } else {
            sym(&peano::chain(&[
                h_ab.clone(),
                add_congr(&refl(a)?, &h_ku)?,
                peano::add_zero_at(a)?,
            ])?)?
        };
        let zeq = z_intro(
            a,
            b,
            &zero,
            &zero,
            &peano::chain(&[
                peano::add_zero_at(a)?,
                eq_ab,
                sym(&crate::kernel::zero_add_ax(b)?)?,
            ])?,
        )?;
        let t = or_intro_left(&zeq, right_disj)?;
        imp_intro(&Prop::Eq(ku.clone(), zero.clone()), &t)?
    };

    let kv_branch = {
        let h_kv = assume(Prop::Eq(kv.clone(), zero.clone()))?;
        let eq_cd = if c_big {
            peano::chain(&[
                h_cd.clone(),
                add_congr(&refl(d)?, &h_kv)?,
                peano::add_zero_at(d)?,
            ])?
        } else {
            sym(&peano::chain(&[
                h_cd.clone(),
                add_congr(&refl(c)?, &h_kv)?,
                peano::add_zero_at(c)?,
            ])?)?
        };
        let zeq = z_intro(
            c,
            d,
            &zero,
            &zero,
            &peano::chain(&[
                peano::add_zero_at(c)?,
                eq_cd,
                sym(&crate::kernel::zero_add_ax(d)?)?,
            ])?,
        )?;
        let t = or_intro_right(left_disj, &zeq)?;
        imp_intro(&Prop::Eq(kv.clone(), zero.clone()), &t)?
    };

    or_elim(&split, &ku_branch, &kv_branch)
}

/// `forall a b c d. ZEq(a*c + b*d, a*d + b*c, 0, 0) -> (ZEq(a, b, 0, 0) or
/// ZEq(c, d, 0, 0))`: a product of two integer pairs is zero only when one of the
/// factors is.
///
/// Each factor is read against zero, which `z_le_total` decides for each, so
/// there are four cases and each is the same step: substitute the sign's
/// equation into both sides of the product and the two sides differ by
/// `ku * kv` alone, which `add_cancel_at` removes and `peano::mul_eq_zero`
/// splits.
pub fn z_mul_eq_zero() -> Result<Thm, Error> {
    let (a, b, c, d) = (
        Expr::var("a"),
        Expr::var("b"),
        Expr::var("c"),
        Expr::var("d"),
    );
    let zero = Expr::lit(0);
    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    let p1 = p(&a, &c) + p(&b, &d);
    let p2 = p(&a, &d) + p(&b, &c);
    let left_disj = Prop::ZEq(a.clone(), b.clone(), zero.clone(), zero.clone());
    let right_disj = Prop::ZEq(c.clone(), d.clone(), zero.clone(), zero.clone());
    let hyp = Prop::ZEq(p1.clone(), p2.clone(), zero.clone(), zero.clone());

    let body = {
        let h = assume(hyp.clone())?;
        let h_p = peano::chain(&[
            sym(&peano::add_zero_at(&p1)?)?,
            z_elim(&h)?,
            crate::kernel::zero_add_ax(&p2)?,
        ])?;

        let v_split = z_le_total_at("j", &zero, &zero, &c, &d)?;
        let (v_left, v_right) = match v_split.concl() {
            Prop::Or(p, q) => (p.as_ref().clone(), q.as_ref().clone()),
            _ => return Err(Error::Shape("z_le_total needs a disjunction")),
        };
        let u_split = all_elim(&all_elim(&all_elim(&all_elim(&z_le_total()?, &zero)?, &zero)?, &a)?, &b)?;
        let (u_left, u_right) = match u_split.concl() {
            Prop::Or(p, q) => (p.as_ref().clone(), q.as_ref().clone()),
            _ => return Err(Error::Shape("z_le_total needs a disjunction")),
        };

        let one = |ku: &Expr, a_big: bool| -> Result<Thm, Error> {
            let h_ab = if a_big {
                above_at(&a, &b, ku, &assume(zle(&zero, &zero, &a, &b, ku))?)?
            } else {
                below_at(&a, &b, ku, &assume(zle(&a, &b, &zero, &zero, ku))?)?
            };
            let v_left_branch = {
                let assumed = assume(v_left.clone())?;
                let kv = Expr::var("j");
                let h_cd = above_at(&c, &d, &kv, &assume(zle(&zero, &zero, &c, &d, &kv))?)?;
                let t = z_mul_zero_case(
                    &a,
                    &b,
                    &c,
                    &d,
                    ku,
                    &kv,
                    &ZeroCase {
                        h_ab: &h_ab,
                        a_big,
                        h_cd: &h_cd,
                        c_big: true,
                        h_p: &h_p,
                        left_disj: &left_disj,
                        right_disj: &right_disj,
                    },
                )?;
                let opened = exists_elim(&assumed, "j", &t)?;
                imp_intro(&v_left, &opened)?
            };
            let v_right_branch = {
                let assumed = assume(v_right.clone())?;
                let kv = Expr::var("j");
                let h_cd = below_at(&c, &d, &kv, &assume(zle(&c, &d, &zero, &zero, &kv))?)?;
                let t = z_mul_zero_case(
                    &a,
                    &b,
                    &c,
                    &d,
                    ku,
                    &kv,
                    &ZeroCase {
                        h_ab: &h_ab,
                        a_big,
                        h_cd: &h_cd,
                        c_big: false,
                        h_p: &h_p,
                        left_disj: &left_disj,
                        right_disj: &right_disj,
                    },
                )?;
                let opened = exists_elim(&assumed, "j", &t)?;
                imp_intro(&v_right, &opened)?
            };
            or_elim(&v_split, &v_left_branch, &v_right_branch)
        };

        let u_left_branch = {
            let assumed = assume(u_left.clone())?;
            let ku = Expr::var("k");
            let t = one(&ku, true)?;
            let opened = exists_elim(&assumed, "k", &t)?;
            imp_intro(&u_left, &opened)?
        };
        let u_right_branch = {
            let assumed = assume(u_right.clone())?;
            let ku = Expr::var("k");
            let t = one(&ku, false)?;
            let opened = exists_elim(&assumed, "k", &t)?;
            imp_intro(&u_right, &opened)?
        };
        let t = or_elim(&u_split, &u_left_branch, &u_right_branch)?;
        imp_intro(&hyp, &t)?
    };

    let t = all_intro("d", &body)?;
    let t = all_intro("c", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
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
#[allow(clippy::too_many_arguments)]
pub fn z_le_trans(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
    e: &Expr,
    f: &Expr,
    k: &Expr,
    j: &Expr,
) -> Result<Thm, Error> {
    let first = assume(zle(a, b, c, d, k))?;
    let second = assume(zle(c, d, e, f, j))?;
    let h1 = le_elim(&first)?; // (a + d) + k = c + b
    let h2 = le_elim(&second)?; // (c + f) + j = e + d
    let (h1_left, _) = equation(&h1)?;

    // ((c + f) + j) + b = (e + d) + b
    let widened = add_congr(&h2, &refl(b)?)?;
    let (wide_left, wide_right) = equation(&widened)?;
    // ((c + f) + j) + b = (c + b) + (f + j)
    let reshaped =
        prove::sum_equal(&wide_left, &((c.clone() + b.clone()) + (f.clone() + j.clone())))?;
    // (c + b) + (f + j) = ((a + d) + k) + (f + j)
    let replaced = add_congr(&h1, &refl(&(f.clone() + j.clone()))?)?;
    // ((a + d) + k) + (f + j) = ((a + k) + (f + j)) + d
    let moved = prove::sum_equal(
        &(h1_left + (f.clone() + j.clone())),
        &(((a.clone() + k.clone()) + (f.clone() + j.clone())) + d.clone()),
    )?;
    // (e + d) + b = (e + b) + d
    let right_moved = prove::sum_equal(&wide_right, &((e.clone() + b.clone()) + d.clone()))?;

    let left_chain = peano::chain(&[reshaped, sym(&replaced)?, moved])?;
    let both = peano::chain(&[sym(&widened)?, left_chain])?;
    let same = peano::chain(&[sym(&right_moved)?, both])?;
    // cancel the `d`: e + b = (a + k) + (f + j)
    let dropped = imp_elim(
        &peano::add_cancel_at(
            &(e.clone() + b.clone()),
            &((a.clone() + k.clone()) + (f.clone() + j.clone())),
            &d.clone(),
        )?,
        &same,
    )?;
    let reordered = prove::sum_equal(
        &((a.clone() + k.clone()) + (f.clone() + j.clone())),
        &((a.clone() + f.clone()) + (k.clone() + j.clone())),
    )?;
    // e + b = (a + k) + (f + j) = (a + f) + (k + j), read the other way round.
    let goal = sym(&peano::chain(&[dropped, reordered])?)?;
    let witness = k.clone() + j.clone();
    let le = le_intro(
        &(a.clone() + f.clone()),
        &(e.clone() + b.clone()),
        &witness,
        &goal,
    )?;
    let t = imp_intro(&zle(c, d, e, f, j), &le)?;
    let t = imp_intro(&zle(a, b, c, d, k), &t)?;
    let t = all_intro("j", &t)?;
    let t = all_intro("k", &t)?;
    let t = all_intro("f", &t)?;
    let t = all_intro("e", &t)?;
    let t = all_intro("d", &t)?;
    let t = all_intro("c", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// The two sides of an equation, or the error that it is not one.
fn equation(t: &Thm) -> Result<(Expr, Expr), Error> {
    match t.concl() {
        Prop::Eq(left, right) => Ok((left.clone(), right.clone())),
        _ => Err(Error::Shape("expected an equation")),
    }
}

/// `forall a b c d e f k. ZLe(a, b, c, d, k) -> ZLe(a + e, b + f, c + e, d + f, k)`:
/// adding the same integer to both sides keeps the order.
///
/// `(a + d) + k = c + b` widened by `e + f` is the same sum of five summands on
/// each side as the claim's two sides, so the proof is the normal form and no
/// arithmetic of its own.
pub fn z_le_add(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
    e: &Expr,
    f: &Expr,
    k: &Expr,
) -> Result<Thm, Error> {
    let premise = assume(zle(a, b, c, d, k))?;
    let h = le_elim(&premise)?; // (a + d) + k = c + b
    let widened = add_congr(&h, &refl(&(e.clone() + f.clone()))?)?;
    let (left_from, right_from) = match widened.concl() {
        Prop::Eq(l, r) => (l.clone(), r.clone()),
        _ => return Err(Error::Shape("z_le_add needs an equation")),
    };
    let base_left = (a.clone() + e.clone()) + (d.clone() + f.clone());
    let target_left = base_left.clone() + k.clone();
    let target_right = (c.clone() + e.clone()) + (b.clone() + f.clone());
    let to_left = prove::sum_equal(&left_from, &target_left)?;
    let to_right = prove::sum_equal(&right_from, &target_right)?;
    let goal = peano::chain(&[sym(&to_left)?, widened, to_right])?;
    let le = le_intro(&base_left, &target_right, k, &goal)?;
    let t = imp_intro(&zle(a, b, c, d, k), &le)?;
    let t = all_intro("k", &t)?;
    let t = all_intro("f", &t)?;
    let t = all_intro("e", &t)?;
    let t = all_intro("d", &t)?;
    let t = all_intro("c", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// `forall a b c d k m. ZLe(a, b, c, d, k) -> ZLe(a*m, b*m, c*m, d*m, k*m)`:
/// multiplying both sides by a natural keeps the order.
///
/// A natural is not negative, so scaling an integer by one cannot turn it round.
/// The proof multiplies the premise's equation by `m` and lets the normal form
/// move the factors: `m * ((a + d) + k)` and `(a*m + d*m) + k*m` are the same
/// sum of the same products.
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
    let scaled = mul_congr(&refl(m)?, &h)?; // m * ((a + d) + k) = m * (c + b)
    let (left_from, right_from) = match scaled.concl() {
        Prop::Eq(l, r) => (l.clone(), r.clone()),
        _ => return Err(Error::Shape("z_le_scale needs an equation")),
    };
    let base_left = (a.clone() * m.clone()) + (d.clone() * m.clone());
    let witness = k.clone() * m.clone();
    let target_left = base_left.clone() + witness.clone();
    let target_right = (c.clone() * m.clone()) + (b.clone() * m.clone());
    let to_left = prove::sum_equal(&left_from, &target_left)?;
    let to_right = prove::sum_equal(&right_from, &target_right)?;
    let goal = peano::chain(&[sym(&to_left)?, scaled, to_right])?;
    let le = le_intro(&base_left, &target_right, &witness, &goal)?;
    let t = imp_intro(&zle(a, b, c, d, k), &le)?;
    let t = all_intro("m", &t)?;
    let t = all_intro("k", &t)?;
    let t = all_intro("d", &t)?;
    let t = all_intro("c", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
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
        ("z_le_trans", z_le_trans(&a, &b, &c, &d, &e, &f, &k, &j)?),
        ("z_le_add", z_le_add(&a, &b, &c, &d, &e, &f, &k)?),
        ("z_le_scale", z_le_scale(&a, &b, &c, &d, &k, &m)?),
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

    /// Totality is a disjunction of the two orders, each with its witness, and
    /// it is closed: nothing is decided and nothing is assumed.
    #[test]
    fn a_product_of_pairs_is_zero_only_when_a_factor_is() {
        let t = z_mul_eq_zero().expect("the pair product lemma builds");
        assert!(
            t.hyps().is_empty(),
            "the pair product lemma carries no hypothesis"
        );
        println!("z_mul_eq_zero {}", crate::peano::show(t.concl()));
        println!("z_mul_eq_zero kernel_steps={}", t.steps());
    }

    #[test]
    fn a_sum_of_two_nonnegatives_is_zero_only_when_both_are() {
        let (a, b, c, d) = (Expr::var("za"), Expr::var("zb"), Expr::var("zc"), Expr::var("zd"));
        let (k, j) = (Expr::var("zk"), Expr::var("zj"));
        let t = z_le_add_zero(&a, &b, &c, &d, &k, &j).expect("the zero sum builds");
        assert!(t.hyps().is_empty(), "the zero sum carries no hypothesis");
        println!("z_le_add_zero {}", crate::peano::show(t.concl()));
        println!("z_le_add_zero kernel_steps={}", t.steps());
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

    /// Transitivity carries the two witnesses as one sum, and the statement says
    /// so: the witness of the conclusion is `k + j`.
    #[test]
    fn transitivity_adds_the_two_witnesses() {
        let (a, b, c, d) = vars();
        let (e, f) = (Expr::var("e"), Expr::var("f"));
        let (k, j) = (Expr::var("k"), Expr::var("j"));
        let t = z_le_trans(&a, &b, &c, &d, &e, &f, &k, &j).expect("trans");
        assert!(t.hyps().is_empty(), "both premises are discharged");
        let expected = zle(&a, &b, &e, &f, &(k + j));
        let mut current = t.concl().clone();
        loop {
            match current {
                Prop::All(_, next) => current = (*next).clone(),
                Prop::Imp(_, next) => current = (*next).clone(),
                other => {
                    assert_eq!(other, expected);
                    break;
                }
            }
        }
    }
}
