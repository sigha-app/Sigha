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
use crate::kernel::{Error, Term, Prop, Thm};
use crate::order;
use crate::peano;
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts};
use crate::recorder::{
    add_congr, all_elim, all_intro, and_intro, assume, exists_elim, exists_intro, imp_elim, imp_intro, le_elim,
    le_intro, mul_congr, or_elim, or_intro_left, or_intro_right, refl, subst, sym, trans,
};

fn two() -> Term {
    Term::lit(2)
}

fn chain_of(steps: &[Thm]) -> Result<Thm, Error> {
    let mut it = steps.iter();
    let mut acc = it.next().ok_or(Error::Shape("chain_of needs a step"))?.clone();
    for t in it {
        match trans(nat_env(), &acc, t) {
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
fn le_exists_at(x: &Term, y: &Term, binder: &str, t: &Thm) -> Result<Thm, Error> {
    let body = Prop::Eq(x.clone() + Term::var(binder), y.clone());
    let w = match t.concl() {
        Prop::Le(_, _, w) => w.clone(),
        _ => return Err(Error::Shape("le_exists_at needs an inequality")),
    };
    exists_intro(nat_env(), &body, binder, &w, &le_elim(nat_env(), t)?)
}

/// `x <= y` or `y <= x`, each side read as an inequality at a fresh witness.
///
/// `total::le_total` hands back two existentials; a branch needs the inequality
/// itself, which is `le_intro` at the witness the existential names.
fn by_total(
    x: &Term,
    y: &Term,
    fresh: &str,
    f_le: &dyn Fn(&Term, &Thm) -> Result<Thm, Error>,
    f_ge: &dyn Fn(&Term, &Thm) -> Result<Thm, Error>,
) -> Result<Thm, Error> {
    let disj_thm = all_elim(nat_env(), &all_elim(nat_env(), &crate::total::le_total()?, x)?, y)?;
    let disj = disj_thm.concl().clone();
    let (left, right) = match disj.clone() {
        Prop::Or(l, r) => (l.as_ref().clone(), r.as_ref().clone()),
        _ => return Err(Error::Shape("by_total: not a disjunction")),
    };
    let branch = |side: &Prop, first: bool| -> Result<Thm, Error> {
        let h = assume(nat_env(), side.clone())?;
        let (name, body) = match side {
            Prop::Exists(n, b) => (n.clone(), (**b).clone()),
            _ => return Err(Error::Shape("by_total: branch is not an existential")),
        };
        let w = Term::var(fresh);
        let eq = subst(&body, &name, &w)?;
        let he = assume(nat_env(), eq.clone())?;
        let (lx, ry) = match &body {
            Prop::Eq(Term::add(p, _), q) => (p.as_ref().clone(), q.clone()),
            _ => return Err(Error::Shape("by_total: body is not x + k = y")),
        };
        let le = le_intro(nat_env(), &lx, &ry, &w, &he)?;
        let goal = if first { f_le(&w, &le)? } else { f_ge(&w, &le)? };
        let inner = exists_elim(nat_env(), &h, fresh, &goal)?;
        imp_intro(nat_env(), side, &inner)
    };
    let a = branch(&left, true)?;
    let b = branch(&right, false)?;
    or_elim(nat_env(), &disj_thm, &a, &b)
}

/// `4*N(x, y) = (2x - y)^2 + 3*y^2`, at `x = v + k` and `y = k`.
///
/// `four_norm` is the identity: `4*(k*k + (v+k)*v) = ((v+k)+v)*((v+k)+v) + 3*(k*k)`.
/// At `y = k` and `x = v + k` the left side is `4*(y*y + x*(x - y))`, which is
/// `4*N(x, y)` because `y*y + x*(x-y) = x*x - x*y + y*y`, and the right side is
/// `(2x - y)^2 + 3*y^2` because `(v+k) + v = 2x - y`. Both readings are the same
/// term; nothing is subtracted and no root appears.
pub fn four_norm_two_x_minus_y() -> Result<Thm, Error> {
    let (v, k) = (Term::var("v"), Term::var("k"));
    let t = four_norm(&v, &k)?;
    all_intro(nat_env(), "k", &all_intro(nat_env(), "v", &t)?)
}

/// `(x + y) + kt = N` and `d + y = N`  |-  `x <= d`.
fn cancel_first(
    x: &Term,
    y: &Term,
    d: &Term,
    kt: &Term,
    h_sum: &Thm,
    hd: &Thm,
) -> Result<Thm, Error> {
    let at_d = chain_of(&[h_sum.clone(), sym(nat_env(), hd)?])?; // (x+y)+kt = d+y
    let le = le_intro(nat_env(), &(x.clone() + y.clone()), &(d.clone() + y.clone()), kt, &at_d)?;
    imp_elim(nat_env(), &order::le_cancel_right(x, d, y, kt)?, &le)
}

/// `d + 2b <= N` from `2d + b <= N` and `b <= d`.
fn mixed_slack(d: &Term, b: &Term, h_two_d: &Thm, h_bd: &Thm) -> Result<Thm, Error> {
    // b + b <= d + b, then d + (b + b) <= d + (d + b)
    let step = crate::divmod::add_le_left(&order::add_le_right(h_bd, b)?, d)?;
    let left = add_congr(nat_env(), &refl(nat_env(), d)?, &sym(nat_env(), &two_at(b)?)?)?; // d+(b+b) = d+2b
    let right = chain_of(&[
        sym(nat_env(), &peano::add_assoc_at(d, d, b)?)?, // d+(d+b) = (d+d)+b
        add_congr(nat_env(), &sym(nat_env(), &two_at(d)?)?, &refl(nat_env(), b)?)?, // = 2d+b
    ])?;
    let at_left = order::le_congr_left(&sym(nat_env(), &left)?, &step)?;
    let shaped = order::le_congr_right(&at_left, &right)?;
    order::le_trans(&shaped, h_two_d)
}

/// `2d + b <= N` from `b + N <= 2a` and `d + a = N`: add `2d` and the two `N`s
/// cancel.
fn far_bound(
    d: &Term,
    a: &Term,
    b: &Term,
    nn: &Term,
    h_far: &Thm,
    hd: &Thm,
) -> Result<Thm, Error> {
    let two_d = two() * d.clone();
    let grown = crate::divmod::add_le_left(h_far, &two_d)?;
    let left = peano::add_assoc_at(&two_d, b, nn)?; // (2d+b)+N = 2d+(b+N)
    let right = chain_of(&[
        sym(nat_env(), &peano::distrib_at(&two(), d, a)?)?, // 2d+2a = 2*(d+a)
        mul_congr(nat_env(), &refl(nat_env(), &two())?, hd)?,          // = 2*N
        two_at(nn)?,                             // = N+N
    ])?;
    let at_left = order::le_congr_left(&left, &grown)?;
    let both = order::le_congr_right(&at_left, &right)?;
    let j = match both.concl() {
        Prop::Le(_, _, j) => j.clone(),
        _ => return Err(Error::Shape("far_bound: no witness")),
    };
    imp_elim(nat_env(), 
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
        Term::var("a"),
        Term::var("b"),
        Term::var("x"),
        Term::var("y"),
        Term::var("kt"),
        Term::var("j"),
        Term::var("i"),
        Term::var("N"),
    );
    let hx = Prop::Eq(x.clone() + a.clone(), nn.clone());
    let hy = Prop::Eq(y.clone() + b.clone(), nn.clone());
    let hk = Prop::Eq(nn.clone() + kt.clone(), a.clone() + b.clone());
    let h2a = Prop::Eq(b.clone() + j.clone(), two() * a.clone());
    let h2b = Prop::Eq(a.clone() + i.clone(), two() * b.clone());
    let px = assume(nat_env(), hx.clone())?;
    let py = assume(nat_env(), hy.clone())?;
    let pk = assume(nat_env(), hk.clone())?;
    let p2a = assume(nat_env(), h2a.clone())?;
    let p2b = assume(nat_env(), h2b.clone())?;

    let nn_nn = nn.clone() + nn.clone();
    let sum_xy = x.clone() + y.clone();
    let two_x = two() * x.clone();
    let two_y = two() * y.clone();

    // (1) (x+y) + kt = N: add N on the right, both sides reach N+N, cancel.
    let sum_left = chain_of(&[
        peano::add_assoc_at(&sum_xy, &kt, &nn)?, // ((x+y)+kt)+N = (x+y)+(kt+N)
        add_congr(nat_env(), 
            &refl(nat_env(), &sum_xy)?,
            &chain_of(&[peano::add_comm_at(&kt, &nn)?, pk.clone()])?, // = (x+y)+(a+b)
        )?,
        sym(nat_env(), &peano::add_assoc_at(&sum_xy, &a, &b)?)?,
        add_congr(nat_env(), 
            &chain_of(&[
                peano::add_assoc_at(&x, &y, &a)?,          // (x+y)+a = x+(y+a)
                add_congr(nat_env(), &refl(nat_env(), &x)?, &peano::add_comm_at(&y, &a)?)?, // x+(a+y)
                sym(nat_env(), &peano::add_assoc_at(&x, &a, &y)?)?,   // (x+a)+y
            ])?,
            &refl(nat_env(), &b)?,
        )?,                                                // ((x+a)+y)+b
        peano::add_assoc_at(&(x.clone() + a.clone()), &y, &b)?, // (x+a)+(y+b)
        add_congr(nat_env(), &px, &py)?,                              // N+N
    ])?;
    let sum_eq = imp_elim(nat_env(), 
        &peano::add_cancel_at(&(sum_xy.clone() + kt.clone()), &nn, &nn)?,
        &sum_left,
    )?;

    // (2) 2x + j = y + N: add b on the right, both sides reach N+N, cancel.
    let x_left = chain_of(&[
        peano::add_assoc_at(&two_x, &j, &b)?,                    // (2x+j)+b = 2x+(j+b)
        add_congr(nat_env(), 
            &refl(nat_env(), &two_x)?,
            &chain_of(&[peano::add_comm_at(&j, &b)?, p2a.clone()])?, // = 2x+2a
        )?,
        sym(nat_env(), &peano::distrib_at(&two(), &x, &a)?)?,               // 2*(x+a)
        mul_congr(nat_env(), &refl(nat_env(), &two())?, &px)?,                         // 2*N
        two_at(&nn)?,                                            // N+N
    ])?;
    let x_right = chain_of(&[
        peano::add_assoc_at(&y, &nn, &b)?,                       // (y+N)+b = y+(N+b)
        add_congr(nat_env(), &refl(nat_env(), &y)?, &peano::add_comm_at(&nn, &b)?)?,   // y+(b+N)
        sym(nat_env(), &peano::add_assoc_at(&y, &b, &nn)?)?,                // (y+b)+N
        add_congr(nat_env(), &py, &refl(nat_env(), &nn)?)?,                            // N+N
    ])?;
    let x_eq = imp_elim(nat_env(), 
        &peano::add_cancel_at(&(two_x.clone() + j.clone()), &(y.clone() + nn.clone()), &b)?,
        &chain_of(&[x_left, sym(nat_env(), &x_right)?])?,
    )?;
    let x_le = le_intro(nat_env(), &two_x, &(y.clone() + nn.clone()), &j, &x_eq)?;

    // (3) 2y + i = x + N, the mirror.
    let y_left = chain_of(&[
        peano::add_assoc_at(&two_y, &i, &a)?,
        add_congr(nat_env(), 
            &refl(nat_env(), &two_y)?,
            &chain_of(&[peano::add_comm_at(&i, &a)?, p2b.clone()])?,
        )?,
        sym(nat_env(), &peano::distrib_at(&two(), &y, &b)?)?,
        mul_congr(nat_env(), &refl(nat_env(), &two())?, &py)?,
        two_at(&nn)?,
    ])?;
    let y_right = chain_of(&[
        peano::add_assoc_at(&x, &nn, &a)?,
        add_congr(nat_env(), &refl(nat_env(), &x)?, &peano::add_comm_at(&nn, &a)?)?,
        sym(nat_env(), &peano::add_assoc_at(&x, &a, &nn)?)?,
        add_congr(nat_env(), &px, &refl(nat_env(), &nn)?)?,
    ])?;
    let y_eq = imp_elim(nat_env(), 
        &peano::add_cancel_at(&(two_y.clone() + i.clone()), &(x.clone() + nn.clone()), &a)?,
        &chain_of(&[y_left, sym(nat_env(), &y_right)?])?,
    )?;
    let y_le = le_intro(nat_env(), &two_y, &(x.clone() + nn.clone()), &i, &y_eq)?;

    let sum_le = le_intro(nat_env(), &sum_xy, &nn, &kt, &sum_eq)?;
    let _ = &nn_nn;
    let t = and_intro(nat_env(), &sum_le, &and_intro(nat_env(), &x_le, &y_le)?)?;
    imp_intro(nat_env(), 
        &h2b,
        &imp_intro(nat_env(), &h2a, &imp_intro(nat_env(), &hk, &imp_intro(nat_env(), &hy, &imp_intro(nat_env(), &hx, &t)?)?)?)?,
    )
}

/// The nearest-`0` case, stated: `region_same` at the triangle's own point.
///
/// `(a+b)+k = N`, `2a <= b+N`, `2b <= a+N`, `n = kd*kd + a*b`, and the norm's own
/// disjunction on the pair's order.
pub fn case_zero_stated() -> Result<Thm, Error> {
    let (a, b, kd, k, n, nn) = (
        Term::var("a"),
        Term::var("b"),
        Term::var("kd"),
        Term::var("k"),
        Term::var("n"),
        Term::var("N"),
    );
    let apart = Prop::Or(
        Box::new(Prop::Eq(b.clone() + kd.clone(), a.clone())),
        Box::new(Prop::Eq(a.clone() + kd.clone(), b.clone())),
    );
    let h_ab = Prop::Le(two() * a.clone(), b.clone() + nn.clone(), Term::var("j1"));
    let h_ba = Prop::Le(two() * b.clone(), a.clone() + nn.clone(), Term::var("j2"));
    let h_n = Prop::Eq((a.clone() + b.clone()) + k.clone(), nn.clone());
    let hn = Prop::Eq(n.clone(), kd.clone() * kd.clone() + a.clone() * b.clone());
    let pa = assume(nat_env(), apart.clone())?;
    let pab = assume(nat_env(), h_ab.clone())?;
    let pba = assume(nat_env(), h_ba.clone())?;
    let pn = assume(nat_env(), h_n.clone())?;
    let phn = assume(nat_env(), hn.clone())?;
    let t = region_same(&a, &b, &kd, &k, &n, &nn, &pa, &pab, &pba, &pn, &phn)?;
    imp_intro(nat_env(), 
        &hn,
        &imp_intro(nat_env(), &h_n, &imp_intro(nat_env(), &h_ba, &imp_intro(nat_env(), &h_ab, &imp_intro(nat_env(), &apart, &t)?)?)?)?,
    )
}

/// The nearest-`beta` case, stated.
///
/// `d = N - a`, the corner `b + N <= 2a`, and `n` the mixed form at `(d, b)`.
/// `region_mixed` is the chain; the two hypotheses it wants are derived here:
/// `2d + b <= N` from the corner, and `d + 2b <= N` from that plus `b <= d`.
pub fn case_beta_stated() -> Result<Thm, Error> {
    let (a, b, d, kt, n, nn) = (
        Term::var("a"),
        Term::var("b"),
        Term::var("d"),
        Term::var("kt"),
        Term::var("n"),
        Term::var("N"),
    );
    let h_t = Prop::Eq((a.clone() + b.clone()) + kt.clone(), nn.clone());
    let hd = Prop::Eq(d.clone() + a.clone(), nn.clone());
    let h_far = Prop::Le(b.clone() + nn.clone(), two() * a.clone(), Term::var("j3"));
    let hn = Prop::Eq(
        n.clone(),
        (d.clone() * d.clone() + d.clone() * b.clone()) + b.clone() * b.clone(),
    );
    let p_t = assume(nat_env(), h_t.clone())?;
    let pd = assume(nat_env(), hd.clone())?;
    let pf = assume(nat_env(), h_far.clone())?;
    let pn = assume(nat_env(), hn.clone())?;

    // (b+a)+kt = N, so that the `a` in `(a+b)+kt` cancels against the `a` in `d+a`
    let sum_ba = chain_of(&[
        add_congr(nat_env(), &sym(nat_env(), &peano::add_comm_at(&a, &b)?)?, &refl(nat_env(), &kt)?)?,
        p_t.clone(),
    ])?;
    let h_bd = cancel_first(&b, &a, &d, &kt, &sum_ba, &pd)?;
    let h_two_d = far_bound(&d, &a, &b, &nn, &pf, &pd)?;
    let h_slack = mixed_slack(&d, &b, &h_two_d, &h_bd)?;
    let h_n = le_elim(nat_env(), &h_two_d)?;
    let k = match h_n.concl() {
        Prop::Eq(Term::add(_, k), _) => k.clone(),
        _ => return Err(Error::Shape("case_beta: no witness")),
    };
    let t = region_mixed(&d, &b, &k, &n, &nn, &h_slack, &h_n, &pn)?;
    imp_intro(nat_env(), &hn, &imp_intro(nat_env(), &h_far, &imp_intro(nat_env(), &hd, &imp_intro(nat_env(), &h_t, &t)?)?)?)
}

/// The nearest-`beta*omega` case, stated: the mirror, `e = N - b`.
pub fn case_omega_stated() -> Result<Thm, Error> {
    let (a, b, e, kt, n, nn) = (
        Term::var("a"),
        Term::var("b"),
        Term::var("e"),
        Term::var("kt"),
        Term::var("n"),
        Term::var("N"),
    );
    let h_t = Prop::Eq((a.clone() + b.clone()) + kt.clone(), nn.clone());
    let he = Prop::Eq(e.clone() + b.clone(), nn.clone());
    let h_far = Prop::Le(a.clone() + nn.clone(), two() * b.clone(), Term::var("j3"));
    let hn = Prop::Eq(
        n.clone(),
        (e.clone() * e.clone() + e.clone() * a.clone()) + a.clone() * a.clone(),
    );
    let p_t = assume(nat_env(), h_t.clone())?;
    let pe = assume(nat_env(), he.clone())?;
    let pf = assume(nat_env(), h_far.clone())?;
    let pn = assume(nat_env(), hn.clone())?;

    let h_ae = cancel_first(&a, &b, &e, &kt, &p_t, &pe)?;
    let h_two_e = far_bound(&e, &b, &a, &nn, &pf, &pe)?;
    let h_slack = mixed_slack(&e, &a, &h_two_e, &h_ae)?;
    let h_n = le_elim(nat_env(), &h_two_e)?;
    let k = match h_n.concl() {
        Prop::Eq(Term::add(_, k), _) => k.clone(),
        _ => return Err(Error::Shape("case_omega: no witness")),
    };
    let t = region_mixed(&e, &a, &k, &n, &nn, &h_slack, &h_n, &pn)?;
    imp_intro(nat_env(), &hn, &imp_intro(nat_env(), &h_far, &imp_intro(nat_env(), &he, &imp_intro(nat_env(), &h_t, &t)?)?)?)
}

/// The three corners cover the triangle: `a + b <= N` gives one of
/// `(2a <= b+N and 2b <= a+N)`, `b+N <= 2a`, `a+N <= 2b`.
///
/// Two uses of the total order on the two comparisons. The first decides whether
/// the point is nearer `0` than `beta`; if it is, the second decides between `0`
/// and `beta*omega`; if it is not, the point is in the `beta` corner and the
/// second comparison is never read.
pub fn triangle_split_stated() -> Result<Thm, Error> {
    let (a, b, nn) = (Term::var("a"), Term::var("b"), Term::var("N"));
    let (two_a, two_b) = (two() * a.clone(), two() * b.clone());
    let (b_n, a_n) = (b.clone() + nn.clone(), a.clone() + nn.clone());
    let exists_at = |x: &Term, y: &Term, binder: &str| {
        Prop::Exists(
            binder.to_string(),
            Box::new(Prop::Eq(x.clone() + Term::var(binder), y.clone())),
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
                    let both = and_intro(nat_env(), 
                        &le_exists_at(&two_a, &b_n, "k00a", h_first)?,
                        &le_exists_at(&two_b, &a_n, "k00b", h_second)?,
                    )?;
                    or_intro_left(nat_env(), &both, &rest)
                },
                &|_w2, h_second| {
                    or_intro_right(nat_env(), &c00, &or_intro_right(nat_env(), &c_beta, &le_exists_at(&a_n, &two_b, "k01", h_second)?)?)
                },
            )
        },
        &|_w, h_first| {
            or_intro_right(nat_env(), &c00, &or_intro_left(nat_env(), &le_exists_at(&b_n, &two_a, "k10", h_first)?, &c_omega)?)
        },
    )?;
    all_intro(nat_env(), "N", &all_intro(nat_env(), "b", &all_intro(nat_env(), "a", &t)?)?)
}

/// The upper half folds into the triangle:
/// `forall a b x y N kt. a+x=N -> b+y=N -> N+kt=a+b -> (x+y)+kt=N`.
///
/// This does not pick a corner. For `(a,b,N)=(2,9,10)`, `b<=2a` is false and
/// the reflected `(8,1)` is in the beta corner, not the zero corner.
/// `fold_stated` also proves the zero-corner inequalities, under stronger
/// hypotheses; neither that theorem nor its proof is changed here.
pub fn fold_triangle_stated() -> Result<Thm, Error> {
    let v = Term::var;
    let (a, b, x, y, nn, kt) = (v("a"), v("b"), v("x"), v("y"), v("N"), v("kt"));
    let ax = a.clone() + x.clone();
    let by = b.clone() + y.clone();
    let ab = a.clone() + b.clone();
    let xy = x.clone() + y.clone();
    let above = nn.clone() + kt.clone();
    let below = xy.clone() + kt.clone();
    let t = crate::under!(Prop::Eq(ax.clone(), nn.clone()), |ha| {
        crate::under!(Prop::Eq(by.clone(), nn.clone()), |hb| {
            crate::under!(Prop::Eq(above.clone(), ab.clone()), |h_above| {
                let with_nn = chain_of(&[
                    crate::eisenstein::same_sum(&(below.clone() + nn.clone()), &(xy.clone() + above))?,
                    add_congr(nat_env(), &refl(nat_env(), &xy)?, &h_above)?,
                    crate::eisenstein::same_sum(&(xy.clone() + ab), &(ax + by))?,
                    add_congr(nat_env(), &ha, &hb)?,
                ])?;
                imp_elim(nat_env(), &peano::add_cancel_at(&below, &nn, &nn)?, &with_nn)
            })
        })
    })?;
    crate::close!(t, "a", "b", "x", "y", "N", "kt")
}

/// Introduce witnesses from a single symbolic template. Outer witnesses are
/// substituted before introducing the inner binder, never inferred from the
/// concrete branch expression.
pub(crate) fn pack(body: &Prop, witnesses: &[(&str, &Term)], proof: &Thm) -> Result<Thm, Error> {
    let Some(((name, term), tail)) = witnesses.split_first() else {
        return Ok(proof.clone());
    };
    let inner = pack(&subst(body, name, term)?, tail, proof)?;
    let template = tail.iter().rev().fold(body.clone(), |p, (name, _)| {
        Prop::Exists((*name).to_string(), Box::new(p))
    });
    exists_intro(nat_env(), &template, name, term, &inner)
}

/// Rewrite all occurrences in one pass over a norm polynomial. Do not revisit
/// a replacement or treat a natural term as a subtraction.
fn norm_rewrite(term: &Term, eq: &Thm) -> Result<Thm, Error> {
    let Prop::Eq(from, _) = eq.concl() else {
        return Err(Error::Shape("norm_rewrite needs an equation"));
    };
    if term == from {
        return Ok(eq.clone());
    }
    match term {
        _ if add_parts(term).is_some() => { let (l, r) = add_parts(term).unwrap(); add_congr(nat_env(), &norm_rewrite(l, eq)?, &norm_rewrite(r, eq)?) },
        _ if mul_parts(term).is_some() => { let (l, r) = mul_parts(term).unwrap(); mul_congr(nat_env(), &norm_rewrite(l, eq)?, &norm_rewrite(r, eq)?) },
        _ => refl(nat_env(), term),
    }
}

/// A case's natural norm formula is the norm of its signed numerator.
/// Same signs use one direction of `apart`; opposite signs are a polynomial
/// identity without any extra hypothesis.
fn corner_norm(
    coords: &[Term; 4],
    n: &Term,
    value: &Thm,
    apart: Option<&Thm>,
) -> Result<Thm, Error> {
    let [a, b, c, d] = coords;
    let Prop::Eq(lhs, rhs) = crate::eisenstein::norm_z(a, b, c, d, n) else {
        return Err(Error::Shape("corner_norm needs a norm equation"));
    };
    let with_value = crate::eisenstein::rewrite_in(&lhs, value)?;
    let finish = |direction: Option<&Thm>| -> Result<Thm, Error> {
        let Prop::Eq(_, start) = with_value.concl() else {
            return Err(Error::Shape("corner_norm needs the norm's value"));
        };
        let (l, r) = match direction {
            Some(eq) => (norm_rewrite(start, &sym(nat_env(), eq)?)?, norm_rewrite(&rhs, &sym(nat_env(), eq)?)?),
            None => (refl(nat_env(), start)?, refl(nat_env(), &rhs)?),
        };
        let (Prop::Eq(_, ln), Prop::Eq(_, rn)) = (l.concl(), r.concl()) else {
            return Err(Error::Shape("corner_norm needs polynomial equations"));
        };
        let (left, pl) = crate::eisenstein::opened(ln)?;
        let (right, pr) = crate::eisenstein::opened(rn)?;
        let identity = crate::eisenstein::same_terms_flat(&left, &right)?;
        chain_of(&[with_value.clone(), l.clone(), pl, identity, sym(nat_env(), &pr)?, sym(nat_env(), &r)?])
    };
    match apart {
        Some(disj) => {
            let Prop::Or(l, r) = disj.concl() else {
                return Err(Error::Shape("corner_norm needs the two directions of apart"));
            };
            let branch = |p: &Prop| imp_intro(nat_env(), p, &finish(Some(&assume(nat_env(), p.clone())?))?);
            or_elim(nat_env(), disj, &branch(l)?, &branch(r)?)
        }
        None => finish(None),
    }
}

/// The translation adds one lattice corner, never a larger displacement.
pub(crate) fn corner_bits(cx: &Term, cy: &Term) -> Prop {
    let bit = |c: &Term| Prop::Or(
        Box::new(Prop::Eq(c.clone(), Term::lit(0))),
        Box::new(Prop::Eq(c.clone(), Term::lit(1))),
    );
    Prop::And(Box::new(bit(cx)), Box::new(bit(cy)))
}

/// The common corner result. The two signed pairs are the actual numerator
/// after subtracting the corner, and the bound uses its norm, not a free `n`.
fn corner_body(a: &Term, b: &Term, nn: &Term) -> Prop {
    let v = Term::var;
    let (cx, cy, u, v1, w, z, n) = (
        v("corner_x"), v("corner_y"), v("xr_pos"), v("xr_neg"),
        v("yi_pos"), v("yi_neg"), v("chosen_norm"),
    );
    let x_eq = Prop::ZEq(a.clone(), nn.clone() * cx.clone(), u.clone(), v1.clone());
    let y_eq = Prop::ZEq(b.clone(), nn.clone() * cy.clone(), w.clone(), z.clone());
    let norm = crate::eisenstein::norm_z(&u, &v1, &w, &z, &n);
    let limit = Prop::Exists("kz".to_string(), Box::new(Prop::Eq(
        Term::lit(3) * n + v("kz"), nn.clone() * nn.clone(),
    )));
    [corner_bits(&cx, &cy), x_eq, y_eq, norm].into_iter().rev().fold(limit, |rest, p| {
        Prop::And(Box::new(p), Box::new(rest))
    })
}

/// Choose the corner, then bind the normalized signed coordinates and their
/// norm in the same result. `present` supplies `r + gap = N` for a shifted axis.
fn corner_result(
    a: &Term, b: &Term, nn: &Term,
    ax: Option<(&Term, &Thm)>, ay: Option<(&Term, &Thm)>,
    n: &Term, value: &Thm, apart: Option<&Thm>, bound: &Thm,
) -> Result<Thm, Error> {
    let axis = |r: &Term, present: Option<(&Term, &Thm)>| -> Result<_, Error> {
        let zero = Term::lit(0);
        if let Some((gap, sum)) = present {
            let one = Term::lit(1);
            let multiple = nn.clone() * one.clone();
            let eq = chain_of(&[
                sum.clone(),
                sym(nat_env(), &chain_of(&[
                    crate::recorder::zero_add_ax(&multiple)?,
                    peano::mul_comm_at(nn, &one)?,
                    peano::one_mul_at(nn)?,
                ])?)?,
            ])?;
            let t = crate::recorder::z_intro(r, &multiple, &zero, gap, &eq)?;
            let bit = or_intro_right(nat_env(), &Prop::Eq(one.clone(), zero.clone()), &refl(nat_env(), &one)?)?;
            Ok((one, zero, gap.clone(), t, bit))
        } else {
            let multiple = nn.clone() * zero.clone();
            let eq = add_congr(nat_env(), &refl(nat_env(), r)?, &sym(nat_env(), &peano::mul_zero_at(nn)?)?)?;
            let t = crate::recorder::z_intro(r, &multiple, r, &zero, &eq)?;
            let bit = or_intro_left(nat_env(), &refl(nat_env(), &zero)?, &Prop::Eq(zero.clone(), Term::lit(1)))?;
            Ok((zero.clone(), r.clone(), zero, t, bit))
        }
    };
    let (cx, u, v, xe, x_bit) = axis(a, ax)?;
    let (cy, w, z, ye, y_bit) = axis(b, ay)?;
    let norm = corner_norm(&[u.clone(), v.clone(), w.clone(), z.clone()], n, value, apart)?;
    let slack = crate::open!(bound, "__corner_slack", |h| {
        let goal = Prop::Eq(Term::lit(3) * n.clone() + Term::var("kz"), nn.clone() * nn.clone());
        exists_intro(nat_env(), &goal, "kz", &Term::var("__corner_slack"), &h)
    })?;
    let bits = and_intro(nat_env(), &x_bit, &y_bit)?;
    let proof = [&bits, &xe, &ye, &norm].into_iter().rev().try_fold(slack, |rest, h| {
        and_intro(nat_env(), h, &rest)
    })?;
    pack(&corner_body(a, b, nn), &[
        ("corner_x", &cx), ("corner_y", &cy), ("xr_pos", &u), ("xr_neg", &v),
        ("yi_pos", &w), ("yi_neg", &z), ("chosen_norm", n),
    ], &proof)
}

/// Eliminate the exact alternatives in the theorem, without re-stating them.
fn cases(
    split: &Thm,
    left: impl FnOnce(&Thm) -> Result<Thm, Error>,
    right: impl FnOnce(&Thm) -> Result<Thm, Error>,
) -> Result<Thm, Error> {
    let Prop::Or(l, r) = split.concl() else {
        return Err(Error::Shape("cases needs a disjunction"));
    };
    let l = crate::under!((**l).clone(), |h| { left(&h) })?;
    let r = crate::under!((**r).clone(), |h| { right(&h) })?;
    or_elim(nat_env(), split, &l, &r)
}

/// The zero case uses `k` both for the input triangle slack and for the
/// existential bound's binder. Rename the latter by elimination/introduction
/// before universally closing the former; the kernel refuses shadowing.
fn rename_case_slack(t: &Thm) -> Result<Thm, Error> {
    match t.concl() {
        Prop::Imp(hyp, _) => crate::under!((**hyp).clone(), |h| {
            rename_case_slack(&imp_elim(nat_env(), t, &h)?)
        }),
        Prop::Exists(name, body) => {
            let binder = "__case_slack";
            let template = subst(body, name, &Term::var(binder))?;
            crate::open!(t.clone(), "__case_slack_witness", |h| {
                exists_intro(nat_env(), &template, binder, &Term::var("__case_slack_witness"), &h)
            })
        }
        _ => Err(Error::Shape("corner case has no existential bound")),
    }
}

#[derive(Clone, Copy)]
enum TriangleCorner {
    Zero,
    Beta,
    Omega,
}

impl TriangleCorner {
    fn original_shift(self, reflected: bool) -> (bool, bool) {
        use TriangleCorner::{Beta, Omega, Zero};
        match (reflected, self) {
            (false, Zero) => (false, false),
            (false, Beta) => (true, false),
            (false, Omega) => (false, true),
            (true, Zero) => (true, true),
            (true, Beta) => (false, true),
            (true, Omega) => (true, false),
        }
    }
}

struct Square<'a> {
    a: &'a Term,
    b: &'a Term,
    x: &'a Term,
    y: &'a Term,
    nn: &'a Term,
    ax: &'a Thm,
    by: &'a Thm,
}

impl Square<'_> {
    fn triangle(&self, reflected: bool, kt: &Term, sum: &Thm) -> Result<Thm, Error> {
        use crate::recorder::{and_elim_left, and_elim_right};
        let Self { a, b, x, y, nn, ax, by } = *self;
        let (p, q, d, e) = if reflected { (x, y, a, b) } else { (a, b, x, y) };
        let split = crate::at!(triangle_split_stated()?, nn, q, p)?;
        let finish = |corner: TriangleCorner, n: &Term, value: &Thm, apart: Option<&Thm>, bound: &Thm| {
            // The reflected point is the negative of the original point
            // translated by (N,N). A local corner (cx,cy) therefore maps to
            // (1-cx,1-cy), not to (1+cx,1+cy).
            let (cx, cy) = corner.original_shift(reflected);
            let ax = cx.then_some((x, ax));
            let ay = cy.then_some((y, by));
            corner_result(a, b, nn, ax, ay, n, value, apart, bound)
        };
        let lift_le = |h: &Thm, w: &Term| {
            let Prop::Eq(Term::add(lhs, _), rhs) = h.concl() else {
                return Err(Error::Shape("corner comparison needs an additive witness"));
            };
            le_intro(nat_env(), lhs, rhs, w, h)
        };
        let same = |h: &Thm| {
            crate::open!(and_elim_left(nat_env(), h)?, "__corner_j1", |h1| {
                crate::open!(and_elim_right(nat_env(), h)?, "__corner_j2", |h2| {
                    let j1 = Term::var("__corner_j1");
                    let j2 = Term::var("__corner_j2");
                    let pn = crate::at!(crate::eisenstein::norm_nat_total()?, p, q)?;
                    crate::open!(pn, "__corner_d", |distance| {
                        crate::open!(distance, "__corner_n", |norm| {
                            let kd = Term::var("__corner_d");
                            let n = Term::var("__corner_n");
                            let apart = and_elim_left(nat_env(), &norm)?;
                            let value = and_elim_right(nat_env(), &norm)?;
                            let zero = crate::close!(rename_case_slack(&case_zero_stated()?)?, "a", "b", "kd", "k", "n", "N", "j1", "j2")?;
                            let at = crate::at!(zero, p, q, &kd, kt, &n, nn, &j1, &j2)?;
                            let bound = imp_elim(nat_env(), &at, &value)?;
                            let bound = imp_elim(nat_env(), &bound, sum)?;
                            let bound = imp_elim(nat_env(), &bound, &lift_le(&h2, &j2)?)?;
                            let bound = imp_elim(nat_env(), &bound, &lift_le(&h1, &j1)?)?;
                            let bound = imp_elim(nat_env(), &bound, &apart)?;
                            finish(TriangleCorner::Zero, &n, &value, Some(&apart), &bound)
                        })
                    })
                })
            })
        };
        let mixed = |h: &Thm, beta: bool| {
            crate::open!(h.clone(), "__corner_far", |far| {
                let j = Term::var("__corner_far");
                let (less, other) = if beta { (d, q) } else { (e, p) };
                let n = (less.clone() * less.clone() + less.clone() * other.clone())
                    + other.clone() * other.clone();
                let shape = refl(nat_env(), &n)?;
                let (case, comp) = if beta {
                    let t = crate::close!(case_beta_stated()?, "a", "b", "d", "kt", "n", "N", "j3")?;
                    let comp = if reflected { ax.clone() } else {
                        chain_of(&[peano::add_comm_at(x, a)?, ax.clone()])?
                    };
                    (t, comp)
                } else {
                    let t = crate::close!(case_omega_stated()?, "a", "b", "e", "kt", "n", "N", "j3")?;
                    let comp = if reflected { by.clone() } else {
                        chain_of(&[peano::add_comm_at(y, b)?, by.clone()])?
                    };
                    (t, comp)
                };
                let at = crate::at!(case, p, q, less, kt, &n, nn, &j)?;
                let bound = imp_elim(nat_env(), &at, &shape)?;
                let bound = imp_elim(nat_env(), &bound, &lift_le(&far, &j)?)?;
                let bound = imp_elim(nat_env(), &bound, &comp)?;
                let bound = imp_elim(nat_env(), &bound, sum)?;
                let corner = if beta { TriangleCorner::Beta } else { TriangleCorner::Omega };
                finish(corner, &n, &shape, None, &bound)
            })
        };
        cases(&split, same, |h| cases(h, |h| mixed(h, true), |h| mixed(h, false)))
    }
}

/// A corner of the residue square, with its signed numerator, norm and slack.
/// Below the diagonal use the triangle at `(a,b)`. Above it use `fold_triangle`
/// and apply exactly the same triangle split at the reflected coordinates.
pub(crate) fn square_corner_stated() -> Result<Thm, Error> {
    let v = Term::var;
    let (a, b, x, y, nn) = (v("a"), v("b"), v("x"), v("y"), v("N"));
    let sum = a.clone() + b.clone();
    let t = crate::under!(Prop::Eq(a.clone() + x.clone(), nn.clone()), |ax| {
        crate::under!(Prop::Eq(b.clone() + y.clone(), nn.clone()), |by| {
            let square = Square { a: &a, b: &b, x: &x, y: &y, nn: &nn, ax: &ax, by: &by };
            by_total(&sum, &nn, "__triangle_kt", &|kt, h| {
                square.triangle(false, kt, &le_elim(nat_env(), h)?)
            }, &|kt, h| {
                let fold = crate::at!(fold_triangle_stated()?, &a, &b, &x, &y, &nn, kt)?;
                let fold = imp_elim(nat_env(), &imp_elim(nat_env(), &imp_elim(nat_env(), &fold, &ax)?, &by)?, &le_elim(nat_env(), h)?)?;
                square.triangle(true, kt, &fold)
            })
        })
    })?;
    crate::close!(t, "a", "b", "x", "y", "N")
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the fundamental triangle";

pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("fold_triangle", fold_triangle_stated()?),
        ("triangle_split", triangle_split_stated()?),
        ("case_zero", case_zero_stated()?),
        ("case_beta", case_beta_stated()?),
        ("case_omega", case_omega_stated()?),
        ("square_corner", square_corner_stated()?),
    ])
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
    fn upper_fold_keeps_the_two_mixed_corners() -> Result<(), Error> {
        use TriangleCorner::{Beta, Omega, Zero};
        let (a, b, x, y, nn, kt) = (2, 9, 8, 1, 10, 1);
        assert!(a + b > nn && b > 2 * a);
        let [a, b, x, y, nn, kt] = [a, b, x, y, nn, kt].map(Term::lit);
        let prove_sum = |a: &Term, b: &Term| {
            let (Term::Lit(i), Term::Lit(j)) = (a, b) else { unreachable!() };
            crate::recorder::eval_lit(crate::numeral::Op::Add, *i, *j)
        };
        let folded = crate::at!(fold_triangle_stated()?, &a, &b, &x, &y, &nn, &kt)?;
        let folded = imp_elim(nat_env(), &folded, &prove_sum(&a, &x)?)?;
        let folded = imp_elim(nat_env(), &folded, &prove_sum(&b, &y)?)?;
        let above = chain_of(&[prove_sum(&nn, &kt)?, sym(nat_env(), &prove_sum(&a, &b)?)?])?;
        let folded = imp_elim(nat_env(), &folded, &above)?;
        assert_eq!(*folded.concl(), Prop::Eq((x + y) + kt, nn));
        assert!(1 + 10 < 2 * 8);
        assert_eq!(Beta.original_shift(true), (false, true));
        assert_eq!(Omega.original_shift(true), (true, false));
        assert_eq!(Zero.original_shift(true), (true, true));
        Ok(())
    }

    #[test]
    fn the_identity_and_the_three_cases() {
        line("four_norm_two_x_minus_y", &four_norm_two_x_minus_y().unwrap());
        line("case_zero", &case_zero_stated().unwrap());
        line("case_beta", &case_beta_stated().unwrap());
        line("case_omega", &case_omega_stated().unwrap());
        line("fold", &fold_stated().unwrap());
        let fold_triangle = fold_triangle_stated().unwrap();
        assert!(fold_triangle.hyps().is_empty());
        assert_eq!(fold_triangle.derivation_state().to_string(), "emittable");
        line("fold_triangle", &fold_triangle);
        let corner = square_corner_stated().expect("every point in the square has a bounded corner");
        line("square_corner", &corner);
        assert_eq!(corner.derivation_state().to_string(), "emittable");
        let s = triangle_split_stated().unwrap();
        println!("triangle_split {}", crate::peano::show(s.concl()));
        line("triangle_split", &s);
    }
}
