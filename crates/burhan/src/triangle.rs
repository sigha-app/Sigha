//! The fundamental-triangle route to `3*N(r) <= N(beta)`, measured.
//!
//! The claim under test is the sharp one: for `alpha, beta` in `Z[omega]` with
//! `beta != 0` there is a `q` with `3*N(alpha - q*beta) <= N(beta)`. The route
//! this file measures is the geometric one, in three cases instead of six:
//!
//! 1. `4*N(x, y) = (2x - y)^2 + 3*y^2` - `four_norm` at `v = y`, `k = x - y`,
//!    which is where the argument stays in the integers. No root, no real.
//! 2. Reduce `alpha - q*beta` into the fundamental triangle with vertices
//!    `0`, `beta`, `beta*omega`, then take the nearest of the three vertices.
//! 3. One case per vertex.
//!
//! What this file adds is the three cases and the split between them, each as a
//! kernel value with its own step count. What it does not add is the assembly
//! around them - the bridge from `3*n <= N*N` to `3*N(r) <= N(beta)` and the
//! division that produces `q` - which both routes pay and which is already
//! measured in `docs/sharp-third-assembly.md`.
//!
//! The coordinates are the ones the region functions use: the point is `a + b*w`
//! with `a`, `b` naturals, `N` the bound, and `n` the numerator of its norm over
//! `N*N`. The triangle is `a + b <= N`.
//!
//! The three vertex cases, in the triangle:
//!
//! * nearest `0`: `2a <= b + N` and `2b <= a + N`. The norm is the same-sign
//!   form `kd*kd + a*b`, and which of `a`, `b` is larger is the disjunction the
//!   norm already carries. This is `region_same`, unchanged.
//! * nearest `beta`: `b + N <= 2a`. With `d = N - a` the difference is
//!   `(d, -b)`, whose norm is the mixed form `d*d + d*b + b*b`, and the corner
//!   gives `2d + b <= N` and `d + 2b <= N`. This is `region_mixed` at `(d, b)`.
//! * nearest `beta*omega`: `a + N <= 2b`, the mirror. `region_mixed` at `(e, a)`
//!   with `e = N - b`.
//!
//! The three cases are exhaustive: given `a + b <= N`, either both inequalities
//! hold, or `2a >= b+N`, or `2b >= a+N`.

//! Six functions here are helpers and not theorems: each takes arguments and
//! builds one step for a caller, and none states a claim of its own. They are in
//! `gates/matrix/helpers.tsv` with the fingerprint of their bodies.
//!
//! * `chain_of` - joins a list of equations into one by `trans`, and prints the
//!   two terms that did not meet when they do not.
//! * `by_total` - the two branches of a total order, each read as an inequality
//!   at the witness the existential names.
//! * `le_exists_at` - an inequality as the existential a split carries.
//! * `cancel_first` - cancels the addend the triangle's sum and the residue's sum
//!   share, which is how `b <= d` and `a <= e` come out.
//! * `far_bound` - `2d + b <= N` from the corner `b + N <= 2a`, by adding `2d` to
//!   both sides and cancelling the two `N`s.
//! * `mixed_slack` - `d + 2b <= N` from that and `b <= d`.
//!
//! The six `*_stated` functions are theorems and not helpers: they take no
//! arguments, their numbers are in `docs/triangle-route-measured.md`, and
//! `gates/matrix/unclaimed.tsv` carries them as `pending` because no cell names
//! them yet.

use crate::eisenstein::{four_norm, region_mixed, region_same, two_at};
use crate::kernel::{Error, Expr, Prop, Thm};
use crate::order;
use crate::peano;
use crate::recorder::{
    add_congr, all_elim, all_intro, and_intro, assume, exists_elim, exists_intro, imp_elim, imp_intro, le_elim,
    le_intro, mul_congr, or_elim, or_intro_left, or_intro_right, refl, subst, sym, trans,
};

fn two() -> Expr {
    Expr::lit(2)
}

fn chain_of(steps: &[Thm]) -> Result<Thm, Error> {
    let mut it = steps.iter();
    let mut acc = it.next().ok_or(Error::Shape("chain_of needs a step"))?.clone();
    for t in it {
        match trans(&acc, t) {
            Ok(n) => acc = n,
            Err(_) => {
                let ends = match acc.concl() {
                    Prop::Eq(_, b) => peano::show_term(b),
                    _ => "?".to_string(),
                };
                let begins = match t.concl() {
                    Prop::Eq(a, _) => peano::show_term(a),
                    _ => "?".to_string(),
                };
                eprintln!("join mismatch:\n  first ends at: {ends}\n  next begins:   {begins}");
                return Err(Error::Shape("join: the middle terms differ"));
            }
        }
    }
    Ok(acc)
}

/// `exists k. x + k = y` from the inequality that carries the witness.
fn le_exists_at(x: &Expr, y: &Expr, binder: &str, t: &Thm) -> Result<Thm, Error> {
    let body = Prop::Eq(x.clone() + Expr::var(binder), y.clone());
    let w = match t.concl() {
        Prop::Le(_, _, w) => w.clone(),
        _ => return Err(Error::Shape("le_exists_at needs an inequality")),
    };
    exists_intro(&body, binder, &w, &le_elim(t)?)
}

/// `x <= y` or `y <= x`, each side read as an inequality at a fresh witness.
///
/// `total::le_total` hands back two existentials; a branch needs the inequality
/// itself, which is `le_intro` at the witness the existential names.
fn by_total(
    x: &Expr,
    y: &Expr,
    fresh: &str,
    f_le: &dyn Fn(&Expr, &Thm) -> Result<Thm, Error>,
    f_ge: &dyn Fn(&Expr, &Thm) -> Result<Thm, Error>,
) -> Result<Thm, Error> {
    let disj_thm = all_elim(&all_elim(&crate::total::le_total()?, x)?, y)?;
    let disj = disj_thm.concl().clone();
    let (left, right) = match disj.clone() {
        Prop::Or(l, r) => (l.as_ref().clone(), r.as_ref().clone()),
        _ => return Err(Error::Shape("by_total: not a disjunction")),
    };
    let branch = |side: &Prop, first: bool| -> Result<Thm, Error> {
        let h = assume(side.clone())?;
        let (name, body) = match side {
            Prop::Exists(n, b) => (n.clone(), (**b).clone()),
            _ => return Err(Error::Shape("by_total: branch is not an existential")),
        };
        let w = Expr::var(fresh);
        let eq = subst(&body, &name, &w)?;
        let he = assume(eq.clone())?;
        let (lx, ry) = match &body {
            Prop::Eq(Expr::Add(p, _), q) => (p.as_ref().clone(), q.clone()),
            _ => return Err(Error::Shape("by_total: body is not x + k = y")),
        };
        let le = le_intro(&lx, &ry, &w, &he)?;
        let goal = if first { f_le(&w, &le)? } else { f_ge(&w, &le)? };
        let inner = exists_elim(&h, fresh, &goal)?;
        imp_intro(side, &inner)
    };
    let a = branch(&left, true)?;
    let b = branch(&right, false)?;
    or_elim(&disj_thm, &a, &b)
}

/// `4*N(x, y) = (2x - y)^2 + 3*y^2`, at `x = v + k` and `y = k`.
///
/// `four_norm` is the identity: `4*(k*k + (v+k)*v) = ((v+k)+v)*((v+k)+v) + 3*(k*k)`.
/// At `y = k` and `x = v + k` the left side is `4*(y*y + x*(x - y))`, which is
/// `4*N(x, y)` because `y*y + x*(x-y) = x*x - x*y + y*y`, and the right side is
/// `(2x - y)^2 + 3*y^2` because `(v+k) + v = 2x - y`. Both readings are the same
/// term; nothing is subtracted and no root appears.
pub fn four_norm_two_x_minus_y() -> Result<Thm, Error> {
    let (v, k) = (Expr::var("v"), Expr::var("k"));
    let t = four_norm(&v, &k)?;
    all_intro("k", &all_intro("v", &t)?)
}

/// `(x + y) + kt = N` and `d + y = N`  |-  `x <= d`.
fn cancel_first(
    x: &Expr,
    y: &Expr,
    d: &Expr,
    kt: &Expr,
    h_sum: &Thm,
    hd: &Thm,
) -> Result<Thm, Error> {
    let at_d = chain_of(&[h_sum.clone(), sym(hd)?])?; // (x+y)+kt = d+y
    let le = le_intro(&(x.clone() + y.clone()), &(d.clone() + y.clone()), kt, &at_d)?;
    imp_elim(&order::le_cancel_right(x, d, y, kt)?, &le)
}

/// `d + 2b <= N` from `2d + b <= N` and `b <= d`.
fn mixed_slack(d: &Expr, b: &Expr, h_two_d: &Thm, h_bd: &Thm) -> Result<Thm, Error> {
    // b + b <= d + b, then d + (b + b) <= d + (d + b)
    let step = crate::divmod::add_le_left(&order::add_le_right(h_bd, b)?, d)?;
    let left = add_congr(&refl(d)?, &sym(&two_at(b)?)?)?; // d+(b+b) = d+2b
    let right = chain_of(&[
        sym(&peano::add_assoc_at(d, d, b)?)?, // d+(d+b) = (d+d)+b
        add_congr(&sym(&two_at(d)?)?, &refl(b)?)?, // = 2d+b
    ])?;
    let at_left = order::le_congr_left(&sym(&left)?, &step)?;
    let shaped = order::le_congr_right(&at_left, &right)?;
    order::le_trans(&shaped, h_two_d)
}

/// `2d + b <= N` from `b + N <= 2a` and `d + a = N`: add `2d` and the two `N`s
/// cancel.
fn far_bound(
    d: &Expr,
    a: &Expr,
    b: &Expr,
    nn: &Expr,
    h_far: &Thm,
    hd: &Thm,
) -> Result<Thm, Error> {
    let two_d = two() * d.clone();
    let grown = crate::divmod::add_le_left(h_far, &two_d)?;
    let left = peano::add_assoc_at(&two_d, b, nn)?; // (2d+b)+N = 2d+(b+N)
    let right = chain_of(&[
        sym(&peano::distrib_at(&two(), d, a)?)?, // 2d+2a = 2*(d+a)
        mul_congr(&refl(&two())?, hd)?,          // = 2*N
        two_at(nn)?,                             // = N+N
    ])?;
    let at_left = order::le_congr_left(&left, &grown)?;
    let both = order::le_congr_right(&at_left, &right)?;
    let j = match both.concl() {
        Prop::Le(_, _, j) => j.clone(),
        _ => return Err(Error::Shape("far_bound: no witness")),
    };
    imp_elim(
        &order::le_cancel_right(&(two_d + b.clone()), nn, nn, &j)?,
        &both,
    )
}

/// The fold, stated: the far corner of the square lands on the near corner of the
/// triangle.
///
/// The point is `(a, b)` with `a + b >= N`, written `N + kt = a + b`. Moving it by
/// the lattice vector `beta + beta*omega` gives the difference `(a-N, b-N)`, whose
/// coordinates are both negative: `a-N = -(N-a)` and `b-N = -(N-b)`. The norm of
/// that difference is the same-sign form read at `(x, y) = (N-a, N-b)`, because
/// `N(-x, -y) = x*x - x*y + y*y`, and `x + y <= N` is `2N - (a+b) <= N`, which is
/// `N <= a+b` - the corner the point came from.
///
/// So the fold is a lattice translation and nothing else: it changes `q`, it does
/// not change the difference, and the difference it produces is the one the
/// triangle's nearest-`0` case already covers. What this proves is that the three
/// hypotheses that case needs hold at `(x, y)`: `(x+y) + kt = N`,
/// `2x + j = y + N` from `b + j = 2a`, and `2y + i = x + N` from `a + i = 2b`.
pub fn fold_stated() -> Result<Thm, Error> {
    let (a, b, x, y, kt, j, i, nn) = (
        Expr::var("a"),
        Expr::var("b"),
        Expr::var("x"),
        Expr::var("y"),
        Expr::var("kt"),
        Expr::var("j"),
        Expr::var("i"),
        Expr::var("N"),
    );
    let hx = Prop::Eq(x.clone() + a.clone(), nn.clone());
    let hy = Prop::Eq(y.clone() + b.clone(), nn.clone());
    let hk = Prop::Eq(nn.clone() + kt.clone(), a.clone() + b.clone());
    let h2a = Prop::Eq(b.clone() + j.clone(), two() * a.clone());
    let h2b = Prop::Eq(a.clone() + i.clone(), two() * b.clone());
    let px = assume(hx.clone())?;
    let py = assume(hy.clone())?;
    let pk = assume(hk.clone())?;
    let p2a = assume(h2a.clone())?;
    let p2b = assume(h2b.clone())?;

    let nn_nn = nn.clone() + nn.clone();
    let sum_xy = x.clone() + y.clone();
    let two_x = two() * x.clone();
    let two_y = two() * y.clone();

    // (1) (x+y) + kt = N: add N on the right, both sides reach N+N, cancel.
    let sum_left = chain_of(&[
        peano::add_assoc_at(&sum_xy, &kt, &nn)?, // ((x+y)+kt)+N = (x+y)+(kt+N)
        add_congr(
            &refl(&sum_xy)?,
            &chain_of(&[peano::add_comm_at(&kt, &nn)?, pk.clone()])?, // = (x+y)+(a+b)
        )?,
        sym(&peano::add_assoc_at(&sum_xy, &a, &b)?)?,
        add_congr(
            &chain_of(&[
                peano::add_assoc_at(&x, &y, &a)?,          // (x+y)+a = x+(y+a)
                add_congr(&refl(&x)?, &peano::add_comm_at(&y, &a)?)?, // x+(a+y)
                sym(&peano::add_assoc_at(&x, &a, &y)?)?,   // (x+a)+y
            ])?,
            &refl(&b)?,
        )?,                                                // ((x+a)+y)+b
        peano::add_assoc_at(&(x.clone() + a.clone()), &y, &b)?, // (x+a)+(y+b)
        add_congr(&px, &py)?,                              // N+N
    ])?;
    let sum_eq = imp_elim(
        &peano::add_cancel_at(&(sum_xy.clone() + kt.clone()), &nn, &nn)?,
        &sum_left,
    )?;

    // (2) 2x + j = y + N: add b on the right, both sides reach N+N, cancel.
    let x_left = chain_of(&[
        peano::add_assoc_at(&two_x, &j, &b)?,                    // (2x+j)+b = 2x+(j+b)
        add_congr(
            &refl(&two_x)?,
            &chain_of(&[peano::add_comm_at(&j, &b)?, p2a.clone()])?, // = 2x+2a
        )?,
        sym(&peano::distrib_at(&two(), &x, &a)?)?,               // 2*(x+a)
        mul_congr(&refl(&two())?, &px)?,                         // 2*N
        two_at(&nn)?,                                            // N+N
    ])?;
    let x_right = chain_of(&[
        peano::add_assoc_at(&y, &nn, &b)?,                       // (y+N)+b = y+(N+b)
        add_congr(&refl(&y)?, &peano::add_comm_at(&nn, &b)?)?,   // y+(b+N)
        sym(&peano::add_assoc_at(&y, &b, &nn)?)?,                // (y+b)+N
        add_congr(&py, &refl(&nn)?)?,                            // N+N
    ])?;
    let x_eq = imp_elim(
        &peano::add_cancel_at(&(two_x.clone() + j.clone()), &(y.clone() + nn.clone()), &b)?,
        &chain_of(&[x_left, sym(&x_right)?])?,
    )?;
    let x_le = le_intro(&two_x, &(y.clone() + nn.clone()), &j, &x_eq)?;

    // (3) 2y + i = x + N, the mirror.
    let y_left = chain_of(&[
        peano::add_assoc_at(&two_y, &i, &a)?,
        add_congr(
            &refl(&two_y)?,
            &chain_of(&[peano::add_comm_at(&i, &a)?, p2b.clone()])?,
        )?,
        sym(&peano::distrib_at(&two(), &y, &b)?)?,
        mul_congr(&refl(&two())?, &py)?,
        two_at(&nn)?,
    ])?;
    let y_right = chain_of(&[
        peano::add_assoc_at(&x, &nn, &a)?,
        add_congr(&refl(&x)?, &peano::add_comm_at(&nn, &a)?)?,
        sym(&peano::add_assoc_at(&x, &a, &nn)?)?,
        add_congr(&px, &refl(&nn)?)?,
    ])?;
    let y_eq = imp_elim(
        &peano::add_cancel_at(&(two_y.clone() + i.clone()), &(x.clone() + nn.clone()), &a)?,
        &chain_of(&[y_left, sym(&y_right)?])?,
    )?;
    let y_le = le_intro(&two_y, &(x.clone() + nn.clone()), &i, &y_eq)?;

    let sum_le = le_intro(&sum_xy, &nn, &kt, &sum_eq)?;
    let _ = &nn_nn;
    let t = and_intro(&sum_le, &and_intro(&x_le, &y_le)?)?;
    imp_intro(
        &h2b,
        &imp_intro(&h2a, &imp_intro(&hk, &imp_intro(&hy, &imp_intro(&hx, &t)?)?)?)?,
    )
}

/// The nearest-`0` case, stated: `region_same` at the triangle's own point.
///
/// `(a+b)+k = N`, `2a <= b+N`, `2b <= a+N`, `n = kd*kd + a*b`, and the norm's own
/// disjunction on the pair's order.
pub fn case_zero_stated() -> Result<Thm, Error> {
    let (a, b, kd, k, n, nn) = (
        Expr::var("a"),
        Expr::var("b"),
        Expr::var("kd"),
        Expr::var("k"),
        Expr::var("n"),
        Expr::var("N"),
    );
    let apart = Prop::Or(
        Box::new(Prop::Eq(b.clone() + kd.clone(), a.clone())),
        Box::new(Prop::Eq(a.clone() + kd.clone(), b.clone())),
    );
    let h_ab = Prop::Le(two() * a.clone(), b.clone() + nn.clone(), Expr::var("j1"));
    let h_ba = Prop::Le(two() * b.clone(), a.clone() + nn.clone(), Expr::var("j2"));
    let h_n = Prop::Eq((a.clone() + b.clone()) + k.clone(), nn.clone());
    let hn = Prop::Eq(n.clone(), kd.clone() * kd.clone() + a.clone() * b.clone());
    let pa = assume(apart.clone())?;
    let pab = assume(h_ab.clone())?;
    let pba = assume(h_ba.clone())?;
    let pn = assume(h_n.clone())?;
    let phn = assume(hn.clone())?;
    let t = region_same(&a, &b, &kd, &k, &n, &nn, &pa, &pab, &pba, &pn, &phn)?;
    imp_intro(
        &hn,
        &imp_intro(&h_n, &imp_intro(&h_ba, &imp_intro(&h_ab, &imp_intro(&apart, &t)?)?)?)?,
    )
}

/// The nearest-`beta` case, stated.
///
/// `d = N - a`, the corner `b + N <= 2a`, and `n` the mixed form at `(d, b)`.
/// `region_mixed` is the chain; the two hypotheses it wants are derived here:
/// `2d + b <= N` from the corner, and `d + 2b <= N` from that plus `b <= d`.
pub fn case_beta_stated() -> Result<Thm, Error> {
    let (a, b, d, kt, n, nn) = (
        Expr::var("a"),
        Expr::var("b"),
        Expr::var("d"),
        Expr::var("kt"),
        Expr::var("n"),
        Expr::var("N"),
    );
    let h_t = Prop::Eq((a.clone() + b.clone()) + kt.clone(), nn.clone());
    let hd = Prop::Eq(d.clone() + a.clone(), nn.clone());
    let h_far = Prop::Le(b.clone() + nn.clone(), two() * a.clone(), Expr::var("j3"));
    let hn = Prop::Eq(
        n.clone(),
        (d.clone() * d.clone() + d.clone() * b.clone()) + b.clone() * b.clone(),
    );
    let p_t = assume(h_t.clone())?;
    let pd = assume(hd.clone())?;
    let pf = assume(h_far.clone())?;
    let pn = assume(hn.clone())?;

    // (b+a)+kt = N, so that the `a` in `(a+b)+kt` cancels against the `a` in `d+a`
    let sum_ba = chain_of(&[
        add_congr(&sym(&peano::add_comm_at(&a, &b)?)?, &refl(&kt)?)?,
        p_t.clone(),
    ])?;
    let h_bd = cancel_first(&b, &a, &d, &kt, &sum_ba, &pd)?;
    let h_two_d = far_bound(&d, &a, &b, &nn, &pf, &pd)?;
    let h_slack = mixed_slack(&d, &b, &h_two_d, &h_bd)?;
    let h_n = le_elim(&h_two_d)?;
    let k = match h_n.concl() {
        Prop::Eq(Expr::Add(_, k), _) => k.clone(),
        _ => return Err(Error::Shape("case_beta: no witness")),
    };
    let t = region_mixed(&d, &b, &k, &n, &nn, &h_slack, &h_n, &pn)?;
    imp_intro(&hn, &imp_intro(&h_far, &imp_intro(&hd, &imp_intro(&h_t, &t)?)?)?)
}

/// The nearest-`beta*omega` case, stated: the mirror, `e = N - b`.
pub fn case_omega_stated() -> Result<Thm, Error> {
    let (a, b, e, kt, n, nn) = (
        Expr::var("a"),
        Expr::var("b"),
        Expr::var("e"),
        Expr::var("kt"),
        Expr::var("n"),
        Expr::var("N"),
    );
    let h_t = Prop::Eq((a.clone() + b.clone()) + kt.clone(), nn.clone());
    let he = Prop::Eq(e.clone() + b.clone(), nn.clone());
    let h_far = Prop::Le(a.clone() + nn.clone(), two() * b.clone(), Expr::var("j3"));
    let hn = Prop::Eq(
        n.clone(),
        (e.clone() * e.clone() + e.clone() * a.clone()) + a.clone() * a.clone(),
    );
    let p_t = assume(h_t.clone())?;
    let pe = assume(he.clone())?;
    let pf = assume(h_far.clone())?;
    let pn = assume(hn.clone())?;

    let h_ae = cancel_first(&a, &b, &e, &kt, &p_t, &pe)?;
    let h_two_e = far_bound(&e, &b, &a, &nn, &pf, &pe)?;
    let h_slack = mixed_slack(&e, &a, &h_two_e, &h_ae)?;
    let h_n = le_elim(&h_two_e)?;
    let k = match h_n.concl() {
        Prop::Eq(Expr::Add(_, k), _) => k.clone(),
        _ => return Err(Error::Shape("case_omega: no witness")),
    };
    let t = region_mixed(&e, &a, &k, &n, &nn, &h_slack, &h_n, &pn)?;
    imp_intro(&hn, &imp_intro(&h_far, &imp_intro(&he, &imp_intro(&h_t, &t)?)?)?)
}

/// The three corners cover the triangle: `a + b <= N` gives one of
/// `(2a <= b+N and 2b <= a+N)`, `b+N <= 2a`, `a+N <= 2b`.
///
/// Two uses of the total order on the two comparisons. The first decides whether
/// the point is nearer `0` than `beta`; if it is, the second decides between `0`
/// and `beta*omega`; if it is not, the point is in the `beta` corner and the
/// second comparison is never read.
pub fn triangle_split_stated() -> Result<Thm, Error> {
    let (a, b, nn) = (Expr::var("a"), Expr::var("b"), Expr::var("N"));
    let (two_a, two_b) = (two() * a.clone(), two() * b.clone());
    let (b_n, a_n) = (b.clone() + nn.clone(), a.clone() + nn.clone());
    let exists_at = |x: &Expr, y: &Expr, binder: &str| {
        Prop::Exists(
            binder.to_string(),
            Box::new(Prop::Eq(x.clone() + Expr::var(binder), y.clone())),
        )
    };
    let c00 = Prop::And(
        Box::new(exists_at(&two_a, &b_n, "k00a")),
        Box::new(exists_at(&two_b, &a_n, "k00b")),
    );
    let c_beta = exists_at(&b_n, &two_a, "k10");
    let c_omega = exists_at(&a_n, &two_b, "k01");
    let rest = Prop::Or(Box::new(c_beta.clone()), Box::new(c_omega.clone()));

    let t = by_total(
        &two_a,
        &b_n,
        "k1",
        &|_w, h_first| {
            by_total(
                &two_b,
                &a_n,
                "k2",
                &|_w2, h_second| {
                    let both = and_intro(
                        &le_exists_at(&two_a, &b_n, "k00a", h_first)?,
                        &le_exists_at(&two_b, &a_n, "k00b", h_second)?,
                    )?;
                    or_intro_left(&both, &rest)
                },
                &|_w2, h_second| {
                    or_intro_right(&c00, &or_intro_right(&c_beta, &le_exists_at(&a_n, &two_b, "k01", h_second)?)?)
                },
            )
        },
        &|_w, h_first| {
            or_intro_right(&c00, &or_intro_left(&le_exists_at(&b_n, &two_a, "k10", h_first)?, &c_omega)?)
        },
    )?;
    all_intro("N", &all_intro("b", &all_intro("a", &t)?)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn line(name: &str, t: &Thm) {
        println!(
            "{name}\tdistinct={} occurrences={}",
            t.steps(),
            t.occurrences()
        );
    }

    #[test]
    fn the_identity_and_the_three_cases() {
        line("four_norm_two_x_minus_y", &four_norm_two_x_minus_y().unwrap());
        line("case_zero", &case_zero_stated().unwrap());
        line("case_beta", &case_beta_stated().unwrap());
        line("case_omega", &case_omega_stated().unwrap());
        line("fold", &fold_stated().unwrap());
        let s = triangle_split_stated().unwrap();
        println!("triangle_split {}", crate::peano::show(s.concl()));
        line("triangle_split", &s);
    }
}
