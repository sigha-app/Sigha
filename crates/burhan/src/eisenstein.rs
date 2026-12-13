//! The norm of `a + bω`, as a natural number.
//!
//! `N(a + bω) = a² − ab + b²` is the form the Eisenstein lane is built on, and it
//! has a subtraction in it. The naturals here have no `-`, so the form has to be
//! written in the shape that has none: `a² − ab + b² = (a − b)² + ab`, and the
//! difference `a - b` is the witness `k` that `b <= a` carries. The form is
//! `k*k + a*b` - two products added - and nothing is subtracted.
//!
//! Which coordinate is the larger is not something the form decides, and when it
//! is `b` the difference runs the other way. So the relation `norm_nat` carries
//! both directions as a disjunction, and `k` is the distance between the
//! coordinates. `norm_nat_swap` says the value does not depend on the order the
//! pair is written in; `norm_nat_distance` and `norm_nat_unique` say there is one
//! value per pair, whichever direction the witness runs. The two directions are
//! the two halves of one function, and that is what these four theorems say.
//!
//! Why a relation and not a function: a term here is `0`, `+` and `*` over
//! variables, so a function of the pair would be a polynomial, and no polynomial
//! without a subtraction in it equals `a² − ab + b²` at `a = a1 - a2` - the
//! coefficient of `a1*a2` in `a²` is negative, and every other term of the
//! expansion keeps its sign. The value is carried the way `<=` and division carry
//! theirs: written down, and shown to be the only one.
//!
//! No kernel rule is added, and the three trusted lists do not move.

use crate::kernel::{
    add_congr, all_elim, all_intro, and_elim_left, and_elim_right, and_intro, assume, exists_elim,
    exists_intro, imp_elim, imp_intro, le_elim, le_intro, mul_congr, or_elim, or_intro_left, or_intro_right,
    refl,
    sym, z_elim, z_intro, zero_add_ax, Error, Expr, Prop, Thm,
};
use crate::{peano, prove, total};

/// `NormNat(a, b, k, n)`: `k` is the distance between `a` and `b`, and `n` is
/// `a² − ab + b²` written without a subtraction.
///
/// The distance is one of the two directions, `b + k = a` or `a + k = b`, and the
/// value is `k*k + a*b`, which is `(a − b)² + ab` with the difference standing in
/// as the witness. At `a = b` both directions hold at `k = 0` and both give the
/// same value, which is what `norm_nat_unique` turns into one value per pair.
pub fn norm_nat(a: &Expr, b: &Expr, k: &Expr, n: &Expr) -> Prop {
    Prop::And(Box::new(apart(a, b, k)), Box::new(value(a, b, k, n)))
}

/// `b + k = a or a + k = b`: `k` is the distance between the two coordinates.
fn apart(a: &Expr, b: &Expr, k: &Expr) -> Prop {
    Prop::Or(
        Box::new(Prop::Eq(b.clone() + k.clone(), a.clone())),
        Box::new(Prop::Eq(a.clone() + k.clone(), b.clone())),
    )
}

/// `n = k*k + a*b`: the value half of the relation.
fn value(a: &Expr, b: &Expr, k: &Expr, n: &Expr) -> Prop {
    Prop::Eq(n.clone(), (k.clone() * k.clone()) + (a.clone() * b.clone()))
}

/// `exists k. a + k = b`, which is the shape `total::le_total` states.
fn le_at(a: &Expr, b: &Expr) -> Prop {
    Prop::Exists(
        "k".to_string(),
        Box::new(Prop::Eq(a.clone() + Expr::var("k"), b.clone())),
    )
}

/// `exists k n. NormNat(a, b, k, n)`.
fn norm_at(a: &Expr, b: &Expr) -> Prop {
    Prop::Exists(
        "k".to_string(),
        Box::new(Prop::Exists(
            "n".to_string(),
            Box::new(norm_nat(a, b, &Expr::var("k"), &Expr::var("n"))),
        )),
    )
}





/// `x + k = y`  |-  `ZLe(0, 0, x, y, k)`: `x - y` is at most zero, with the room
/// the caller already holds as the witness.
///
/// The reading of `ZLe(0, 0, x, y, k)` is `(0 + y) + k = x + 0`, so the two zero
/// clauses are the whole difference from the equation the caller has.
fn zle_zero_at(x: &Expr, y: &Expr, k: &Expr, eq: &Thm) -> Result<Thm, Error> {
    let zero = Expr::lit(0);
    let step = peano::chain(&[
        add_congr(&zero_add_ax(y)?, &refl(k)?)?, // (0 + y) + k = y + k
        eq.clone(),                              //             = x
        sym(&peano::add_zero_at(x)?)?,           //             = x + 0
    ])?;
    le_intro(&(zero.clone() + y.clone()), &(x.clone() + zero.clone()), k, &step)
}



/// The four coordinates of an element of `Z[w]`: `(r1 - r2) + (i1 - i2)w`.
///
/// The kernel states an integer as a pair of naturals, so an element is two pairs
/// and every coordinate formula reads all four. This is the one place they travel
/// together, so a formula takes two of these instead of eight naturals.
#[derive(Clone)]
pub struct Coords {
    pub(crate) r1: Expr,
    pub(crate) r2: Expr,
    pub(crate) i1: Expr,
    pub(crate) i2: Expr,
}

impl Coords {
    pub(crate) fn new(a1: &Expr, a2: &Expr, b1: &Expr, b2: &Expr) -> Self {
        Coords {
            r1: a1.clone(),
            r2: a2.clone(),
            i1: b1.clone(),
            i2: b2.clone(),
        }
    }
}

/// The four coordinates of the sum `x + y` in `Z[w]`, as pairs of naturals.
///
/// Addition is coordinate-wise on the two integers: `(a1 - a2) + (c1 - c2)` is
/// `(a1 + c1) - (a2 + c2)`, and the same on the `w` axis. The element's addition
/// was never defined in this tree - `z_add_congr` adds integers, not elements -
/// so this is the definition the ring laws need, in the same shape as
/// `mul_coordinates`.
pub(crate) fn add_coordinates(x: &Coords, y: &Coords) -> Coords {
    Coords {
        r1: x.r1.clone() + y.r1.clone(),
        r2: x.r2.clone() + y.r2.clone(),
        i1: x.i1.clone() + y.i1.clone(),
        i2: x.i2.clone() + y.i2.clone(),
    }
}



/// `(t1 + ... + tn) * v = t1*v + ... + tn*v`, one distributivity per term, read
/// through `mul_comm_at` because the factor is on the right.
fn structural_expand_left(s: &Expr, v: &Expr) -> Result<Thm, Error> {
    match s {
        Expr::Add(l, r) => {
            let el = structural_expand_left(l, v)?;
            let er = structural_expand_left(r, v)?;
            let head = peano::chain(&[
                peano::mul_comm_at(&((**l).clone() + (**r).clone()), v)?, // (l+r)*v = v*(l+r)
                peano::distrib_at(v, l, r)?,                              // v*(l+r) = v*l + v*r
                add_congr(&peano::mul_comm_at(v, l)?, &peano::mul_comm_at(v, r)?)?, // = l*v + r*v
            ])?;
            peano::chain(&[head, add_congr(&el, &er)?])
        }
        _ => refl(&(s.clone() * v.clone())),
    }
}

/// `x * (t1 + ... + tn) = x*t1 + ... + x*tn`, one distributivity per term.
fn structural_expand_right(x: &Expr, s: &Expr) -> Result<Thm, Error> {
    match s {
        Expr::Add(l, r) => {
            let head = peano::distrib_at(x, l, r)?; // x*(l+r) = x*l + x*r
            let el = structural_expand_right(x, l)?;
            let er = structural_expand_right(x, r)?;
            peano::chain(&[head, add_congr(&el, &er)?])
        }
        _ => refl(&(x.clone() * s.clone())),
    }
}

/// The leaves of a sum, left to right.
fn structural_leaves(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Add(l, r) => {
            structural_leaves(l, out);
            structural_leaves(r, out);
        }
        _ => out.push(e.clone()),
    }
}

/// The expansion of `target`, following `target`'s own bracketing so that the
/// equation starts at exactly the term the claim names. `order` holds the
/// `(sum, factor)` pair behind each leaf, in the same left-to-right order.
fn structural_expand_tree(
    target: &Expr,
    order: &[(Expr, Expr)],
    pos: &mut usize,
    right_factor: bool,
) -> Result<Thm, Error> {
    match target {
        Expr::Add(l, r) => {
            let el = structural_expand_tree(l, order, pos, right_factor)?;
            let er = structural_expand_tree(r, order, pos, right_factor)?;
            add_congr(&el, &er)
        }
        _ => {
            let (sum, factor) = &order[*pos];
            *pos += 1;
            if right_factor {
                structural_expand_right(factor, sum)
            } else {
                structural_expand_left(sum, factor)
            }
        }
    }
}

/// One coordinate of the product, expanded into its monomials.
fn structural_expand_coordinate(target: &Expr, order: &[(Expr, Expr)], right_factor: bool) -> Result<Thm, Error> {
    let mut leaves = Vec::new();
    structural_leaves(target, &mut leaves);
    if leaves.len() != order.len() {
        return Err(Error::Shape("structural_expand_coordinate: the leaf count does not match"));
    }
    let mut pos = 0;
    structural_expand_tree(target, order, &mut pos, right_factor)
}

/// `(x*y)*z = x*(y*z)` on the real axis: the product of two elements of `Z[w]`
/// associates, read at the coordinate that lives in the integers.
///
/// Each side is expanded into its forty monomials, every monomial is carried to
/// its left-associated form, the left side is flattened and the right side is
/// sorted into the left side's order, so the two sides meet on the same term.
/// Nothing is searched for.
///
/// 78,153 kernel steps and no hypothesis, against 131,253 for the version that
/// handed the goal to `prove::prove` with a depth of 8 and a budget of 4,000. The
/// measured pieces: `structural_expand_left` 352 steps per coordinate product (four
/// of them on the left), `structural_expand_right` 202 (four on the right),
/// `peano::mul_assoc_at` 491 for each of the forty monomials that has to be
/// re-bracketed, and one permutation of forty terms. Sorting the *other* side as
/// well costs 59,082 more, which is why only one side is sorted.
pub fn mul_real_is_associative() -> Result<Thm, Error> {
    let (a1, a2, b1, b2) = (
        Expr::var("a1"),
        Expr::var("a2"),
        Expr::var("b1"),
        Expr::var("b2"),
    );
    let (c1, c2, d1, d2) = (
        Expr::var("c1"),
        Expr::var("c2"),
        Expr::var("d1"),
        Expr::var("d2"),
    );
    let (e1, e2, f1, f2) = (
        Expr::var("e1"),
        Expr::var("e2"),
        Expr::var("f1"),
        Expr::var("f2"),
    );
    let Coords { r1: xy_r1, r2: xy_r2, i1: xy_i1, i2: xy_i2 } =
        mul_coordinates(&Coords::new(&a1, &a2, &b1, &b2), &Coords::new(&c1, &c2, &d1, &d2));
    let Coords { r1: yz_r1, r2: yz_r2, i1: yz_i1, i2: yz_i2 } =
        mul_coordinates(&Coords::new(&c1, &c2, &d1, &d2), &Coords::new(&e1, &e2, &f1, &f2));
    let Coords { r1: lr1, r2: lr2, i1: _, i2: _ } =
        mul_coordinates(&Coords::new(&xy_r1, &xy_r2, &xy_i1, &xy_i2), &Coords::new(&e1, &e2, &f1, &f2));
    let Coords { r1: rr1, r2: rr2, i1: _, i2: _ } =
        mul_coordinates(&Coords::new(&a1, &a2, &b1, &b2), &Coords::new(&yz_r1, &yz_r2, &yz_i1, &yz_i2));

    // left coordinates: (xy's coordinate) * (e or f)
    let exp_lr1 = structural_expand_coordinate(
        &lr1,
        &[
            (xy_r1.clone(), e1.clone()),
            (xy_r2.clone(), e2.clone()),
            (xy_i1.clone(), f2.clone()),
            (xy_i2.clone(), f1.clone()),
        ],
        false,
    )?;
    let exp_lr2 = structural_expand_coordinate(
        &lr2,
        &[
            (xy_r1.clone(), e2.clone()),
            (xy_r2.clone(), e1.clone()),
            (xy_i1.clone(), f1.clone()),
            (xy_i2.clone(), f2.clone()),
        ],
        false,
    )?;
    // right coordinates: (a or b) * (yz's coordinate)
    // `mul_coordinates` pairs `b1` with the *second* imaginary coordinate and `b2`
    // with the first, so the last two factors swap here.
    let exp_rr1 = structural_expand_coordinate(
        &rr1,
        &[
            (yz_r1.clone(), a1.clone()),
            (yz_r2.clone(), a2.clone()),
            (yz_i2.clone(), b1.clone()),
            (yz_i1.clone(), b2.clone()),
        ],
        true,
    )?;
    let exp_rr2 = structural_expand_coordinate(
        &rr2,
        &[
            (yz_r2.clone(), a1.clone()),
            (yz_r1.clone(), a2.clone()),
            (yz_i1.clone(), b1.clone()),
            (yz_i2.clone(), b2.clone()),
        ],
        true,
    )?;

    let lhs_exp = add_congr(&exp_lr1, &exp_rr2)?; // lr1 + rr2 = expanded lhs
    let rhs_exp = add_congr(&exp_rr1, &exp_lr2)?; // rr1 + lr2 = expanded rhs
    let expanded_lhs = match lhs_exp.concl() {
        Prop::Eq(_, r) => r.clone(),
        _ => return Err(Error::Shape("mul_real_is_associative: not an equation")),
    };
    let expanded_rhs = match rhs_exp.concl() {
        Prop::Eq(_, r) => r.clone(),
        _ => return Err(Error::Shape("mul_real_is_associative: not an equation")),
    };

    // Only the right side is sorted: the left keeps the order it arrives in, which
    // saves one whole permutation of forty terms.
    let (to_flat_lhs, order) = crate::z::tmp_flattened(&expanded_lhs)?;
    let canon_lhs = crate::z::tmp_right_build(&order);
    let (to_canon_rhs, canon_rhs) = crate::z::tmp_canonical_to(&expanded_rhs, &order)?;
    if canon_lhs != canon_rhs {
        return Err(Error::Mismatch("mul_real_is_associative: the two sides do not meet"));
    }

    let rhs_to_canon = crate::kernel::trans(&rhs_exp, &to_canon_rhs)?;
    let eq = crate::kernel::trans(&crate::kernel::trans(&lhs_exp, &to_flat_lhs)?, &sym(&rhs_to_canon)?)?;
    let t = z_intro(&lr1, &lr2, &rr1, &rr2, &eq)?;
    let t = all_intro("f2", &t)?;
    let t = all_intro("f1", &t)?;
    let t = all_intro("e2", &t)?;
    let t = all_intro("e1", &t)?;
    let t = all_intro("d2", &t)?;
    let t = all_intro("d1", &t)?;
    let t = all_intro("c2", &t)?;
    let t = all_intro("c1", &t)?;
    let t = all_intro("b2", &t)?;
    let t = all_intro("b1", &t)?;
    let t = all_intro("a2", &t)?;
    all_intro("a1", &t)
}

/// The four coordinates of the product `x * y` in `Z[w]`, as pairs of naturals.
///
/// `x` is `(a1 - a2) + (b1 - b2)w` and `y` is `(c1 - c2) + (d1 - d2)w`, and
/// `w^2 = -1 - w`, so the product is `(ac - bd) + (ad + bc - bd)w`. Each of the
/// two integers is a difference of two sums of products, which is the pair the
/// kernel's `ZEq` reads.
pub(crate) fn mul_coordinates(x: &Coords, y: &Coords) -> Coords {
    let (a1, a2, b1, b2) = (&x.r1, &x.r2, &x.i1, &x.i2);
    let (c1, c2, d1, d2) = (&y.r1, &y.r2, &y.i1, &y.i2);
    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    let real_first = p(a1, c1) + p(a2, c2) + p(b1, d2) + p(b2, d1);
    let real_second = p(a1, c2) + p(a2, c1) + p(b1, d1) + p(b2, d2);
    let imag_first =
        p(a1, d1) + p(a2, d2) + p(b1, c1) + p(b2, c2) + p(b1, d2) + p(b2, d1);
    let imag_second =
        p(a1, d2) + p(a2, d1) + p(b1, c2) + p(b2, c1) + p(b1, d1) + p(b2, d2);
    Coords {
        r1: real_first,
        r2: real_second,
        i1: imag_first,
        i2: imag_second,
    }
}




/// The four coordinate pairs of `conj(x) * conj(y)`, and of `conj(x*y)`, as
/// `(real_first, real_second, imag_first, imag_second)`.
///
/// The conjugate of `(a, b)` is `(a - b, -b)`, so `conj(x)` is the pair
/// `((a1 + b2, a2 + b1), (b2, b1))`, and the product of two such pairs is
/// `z_mul`'s formula twice.
fn conj_product_coordinates(x: &Coords, y: &Coords) -> Coords {
    let (a1, a2, b1, b2) = (&x.r1, &x.r2, &x.i1, &x.i2);
    let (c1, c2, d1, d2) = (&y.r1, &y.r2, &y.i1, &y.i2);
    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    // conj(x) = (alpha, beta) with alpha = a - b and beta = -b, at the pairs.
    let (alpha_first, alpha_second) = (a1.clone() + b2.clone(), a2.clone() + b1.clone());
    let (beta_first, beta_second) = (b2.clone(), b1.clone());
    let (gamma_first, gamma_second) = (c1.clone() + d2.clone(), c2.clone() + d1.clone());
    let (delta_first, delta_second) = (d2.clone(), d1.clone());
    let alpha_gamma_first = p(&alpha_first, &gamma_first) + p(&alpha_second, &gamma_second);
    let alpha_gamma_second = p(&alpha_first, &gamma_second) + p(&alpha_second, &gamma_first);
    let beta_delta_first = p(&beta_first, &delta_first) + p(&beta_second, &delta_second);
    let beta_delta_second = p(&beta_first, &delta_second) + p(&beta_second, &delta_first);
    let alpha_delta_first = p(&alpha_first, &delta_first) + p(&alpha_second, &delta_second);
    let alpha_delta_second = p(&alpha_first, &delta_second) + p(&alpha_second, &delta_first);
    let beta_gamma_first = p(&beta_first, &gamma_first) + p(&beta_second, &gamma_second);
    let beta_gamma_second = p(&beta_first, &gamma_second) + p(&beta_second, &gamma_first);
    // real = alpha*gamma - beta*delta, imag = alpha*delta + beta*gamma - beta*delta
    let real_first = alpha_gamma_first + beta_delta_second.clone();
    let real_second = alpha_gamma_second + beta_delta_first.clone();
    let imag_first = alpha_delta_first + beta_gamma_first + beta_delta_second.clone();
    let imag_second = alpha_delta_second + beta_gamma_second + beta_delta_first.clone();
    Coords {
        r1: real_first,
        r2: real_second,
        i1: imag_first,
        i2: imag_second,
    }
}




/// `forall a1 a2 b1 b2. ZEq(a1, a2, 0, 0) -> ZEq(b1, b2, 0, 0) -> ZEq(nx, ny, 0, 0)`:
/// an element whose two coordinates are both zero has norm zero.
///
/// `ZEq(a1, a2, 0, 0)` is `a1 = a2`, and substituting `a1 = a2` and `b1 = b2`
/// into `z::norm_coordinates` lands the two sides of the norm on the same six
/// products, so the pair equality is `refl` once the zero clauses are put back.
/// One direction of `N = 0` iff the element is zero, and the cheap one.
pub fn norm_is_zero_at_zero() -> Result<Thm, Error> {
    let (a1, a2, b1, b2) = (
        Expr::var("a1"),
        Expr::var("a2"),
        Expr::var("b1"),
        Expr::var("b2"),
    );
    let zero = Expr::lit(0);
    let (nx, ny) = crate::z::norm_coordinates(&a1, &a2, &b1, &b2);
    let hyp_a = Prop::ZEq(a1.clone(), a2.clone(), zero.clone(), zero.clone());
    let hyp_b = Prop::ZEq(b1.clone(), b2.clone(), zero.clone(), zero.clone());

    let body = {
        let h_a = assume(hyp_a.clone())?;
        let h_b = assume(hyp_b.clone())?;
        let eq_a = peano::chain(&[
            sym(&peano::add_zero_at(&a1)?)?, // a1 = a1 + 0
            z_elim(&h_a)?,                   //    = 0 + a2
            zero_add_ax(&a2)?,               //    = a2
        ])?;
        let eq_b = peano::chain(&[
            sym(&peano::add_zero_at(&b1)?)?,
            z_elim(&h_b)?,
            zero_add_ax(&b2)?,
        ])?;

        let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
        let (a1a1, a2a2) = (p(&a1, &a1), p(&a2, &a2));
        let (b1b1, b2b2) = (p(&b1, &b1), p(&b2, &b2));
        let (a1b2, a2b1) = (p(&a1, &b2), p(&a2, &b1));
        let (a1b1, a2b2) = (p(&a1, &b1), p(&a2, &b2));
        let (a1a2, a2a1) = (p(&a1, &a2), p(&a2, &a1));
        let (b1b2, b2b1) = (p(&b1, &b2), p(&b2, &b1));
        // The norm at `a1 = a2` and `b1 = b2`, the same six products from either
        // side of the pair.
        let shape = (a2a2.clone() + a2a2.clone())
            + ((b2b2.clone() + b2b2.clone()) + (a2b2.clone() + a2b2.clone()));

        let nx_at = add_congr(
            &add_congr(&mul_congr(&eq_a, &eq_a)?, &refl(&a2a2)?)?,
            &add_congr(
                &add_congr(&mul_congr(&eq_b, &eq_b)?, &refl(&b2b2)?)?,
                &add_congr(&mul_congr(&eq_a, &refl(&b2)?)?, &mul_congr(&refl(&a2)?, &eq_b)?)?,
            )?,
        )?;
        let ny_at = add_congr(
            &add_congr(&mul_congr(&eq_a, &refl(&a2)?)?, &mul_congr(&refl(&a2)?, &eq_a)?)?,
            &add_congr(
                &add_congr(&mul_congr(&eq_b, &refl(&b2)?)?, &mul_congr(&refl(&b2)?, &eq_b)?)?,
                &add_congr(&mul_congr(&eq_a, &eq_b)?, &refl(&a2b2)?)?,
            )?,
        )?;

        let eq = peano::chain(&[
            peano::add_zero_at(&nx)?, // nx + 0 = nx
            nx_at,                    //        = the shape
            sym(&ny_at)?,             //        = ny
            sym(&zero_add_ax(&ny)?)?, //        = 0 + ny
        ])?;
        let zeq = z_intro(&nx, &ny, &zero, &zero, &eq)?;
        let t = imp_intro(&hyp_b, &zeq)?;
        let _ = (&a1a1, &b1b1, &a1b2, &a2b1, &a1b1, &a1a2, &a2a1, &b1b2, &b2b1, &shape);
        imp_intro(&hyp_a, &t)?
    };

    let t = all_intro("b2", &body)?;
    let t = all_intro("b1", &t)?;
    let t = all_intro("a2", &t)?;
    all_intro("a1", &t)
}

/// `forall a b. exists k n. NormNat(a, b, k, n)`: every pair of naturals has a
/// distance and a norm.
///
/// `total::le_total` decides which coordinate is the larger and hands over the
/// difference as the witness of the order it chose. The value is then the term
/// `k*k + a*b`, so nothing has to be chosen for it: it is the same term the
/// relation names, and the proof of it is `refl`.
pub fn norm_nat_total() -> Result<Thm, Error> {
    let (a, b) = (Expr::var("a"), Expr::var("b"));
    let split = all_elim(&all_elim(&total::le_total()?, &a)?, &b)?;

    // a + k = b: the distance runs from a up to b, which is the second disjunct.
    let up = {
        let k0 = Expr::var("k0");
        let h = assume(Prop::Eq(a.clone() + k0.clone(), b.clone()))?;
        let n = (k0.clone() * k0.clone()) + (a.clone() * b.clone());
        let both = and_intro(
            &or_intro_right(&Prop::Eq(b.clone() + k0.clone(), a.clone()), &h)?,
            &refl(&n)?,
        )?;
        let inner = exists_intro(&norm_nat(&a, &b, &k0, &Expr::var("n")), "n", &n, &both)?;
        let outer = exists_intro(
            &Prop::Exists(
                "n".to_string(),
                Box::new(norm_nat(&a, &b, &Expr::var("k"), &Expr::var("n"))),
            ),
            "k",
            &k0,
            &inner,
        )?;
        let opened = exists_elim(&assume(le_at(&a, &b))?, "k0", &outer)?;
        imp_intro(&le_at(&a, &b), &opened)?
    };

    // b + k = a: the distance runs from b up to a, the first disjunct.
    let down = {
        let k0 = Expr::var("k0");
        let h = assume(Prop::Eq(b.clone() + k0.clone(), a.clone()))?;
        let n = (k0.clone() * k0.clone()) + (a.clone() * b.clone());
        let both = and_intro(
            &or_intro_left(&h, &Prop::Eq(a.clone() + k0.clone(), b.clone()))?,
            &refl(&n)?,
        )?;
        let inner = exists_intro(&norm_nat(&a, &b, &k0, &Expr::var("n")), "n", &n, &both)?;
        let outer = exists_intro(
            &Prop::Exists(
                "n".to_string(),
                Box::new(norm_nat(&a, &b, &Expr::var("k"), &Expr::var("n"))),
            ),
            "k",
            &k0,
            &inner,
        )?;
        let opened = exists_elim(&assume(le_at(&b, &a))?, "k0", &outer)?;
        imp_intro(&le_at(&b, &a), &opened)?
    };

    let t = or_elim(&split, &up, &down)?;
    debug_assert_eq!(
        *t.concl(),
        norm_at(&a, &b),
        "totality proves the relation it states"
    );
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// `forall a b k n. NormNat(a, b, k, n) -> NormNat(b, a, k, n)`: the norm does
/// not depend on the order the pair is written in.
///
/// The two directions of the distance swap places, and the value is the same
/// product in the other order. Nothing else changes, and `mul_comm` is the whole
/// of the arithmetic.
pub fn norm_nat_swap() -> Result<Thm, Error> {
    let (a, b, k, n) = (
        Expr::var("a"),
        Expr::var("b"),
        Expr::var("k"),
        Expr::var("n"),
    );
    let h = assume(norm_nat(&a, &b, &k, &n))?;
    let left = Prop::Eq(b.clone() + k.clone(), a.clone());
    let right = Prop::Eq(a.clone() + k.clone(), b.clone());

    let swapped = or_elim(
        &and_elim_left(&h)?,
        &imp_intro(&left, &or_intro_right(&right, &assume(left.clone())?)?)?,
        &imp_intro(&right, &or_intro_left(&assume(right.clone())?, &left)?)?,
    )?;

    let product = peano::mul_comm_at(&a, &b)?;
    let same_value = peano::chain(&[
        and_elim_right(&h)?,                                    // n = k*k + a*b
        add_congr(&refl(&(k.clone() * k.clone()))?, &product)?, //   = k*k + b*a
    ])?;

    let both = and_intro(&swapped, &same_value)?;
    let t = imp_intro(&norm_nat(&a, &b, &k, &n), &both)?;
    let t = all_intro("n", &t)?;
    let t = all_intro("k", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// `(outer + j) + k = outer` gives `k = j`: a distance that closes on itself is
/// zero in both directions.
///
/// The sum is `outer + (j + k)`, which is `outer + 0` because it is `outer`, so
/// cancellation leaves `j + k = 0`. `zero_sum_at` then reads both summands as
/// zero, once each way round, and two zeros are equal.
fn closes_to_zero(outer: &Expr, k: &Expr, j: &Expr, sum_eq: &Thm) -> Result<Thm, Error> {
    let sum = j.clone() + k.clone();
    let zero = Expr::lit(0);
    let as_sum = peano::chain(&[
        sym(&peano::add_assoc_at(outer, j, k)?)?, // outer + (j + k) = (outer + j) + k
        sum_eq.clone(),                           //                 = outer
    ])?;
    // (j + k) + outer = 0 + outer, and the outer cancels.
    let moved = peano::chain(&[
        peano::add_comm_at(&sum, outer)?, // (j + k) + outer = outer + (j + k)
        as_sum,                           //                 = outer
        sym(&zero_add_ax(outer)?)?,       //                 = 0 + outer
    ])?;
    let is_zero = imp_elim(&peano::add_cancel_at(&sum, &zero, outer)?, &moved)?;
    let k_is_zero = imp_elim(
        &peano::zero_sum_at(k, j)?,
        &peano::chain(&[sym(&peano::add_comm_at(j, k)?)?, is_zero.clone()])?,
    )?;
    // The other summand is read off the same equation: `j + k` is `j + 0`
    // because `k` is zero, and `j + 0` is `j`.
    let j_is_zero = peano::chain(&[
        sym(&peano::add_zero_at(j)?)?,            // j = j + 0
        sym(&add_congr(&refl(j)?, &k_is_zero)?)?, //   = j + k
        is_zero,                                  //   = 0
    ])?;
    peano::chain(&[k_is_zero, sym(&j_is_zero)?])
}

/// `forall a b k j. (b + k = a or a + k = b) -> (b + j = a or a + j = b) -> k = j`:
/// the distance is one number, not one per direction.
///
/// Four cases, one per pair of directions. The two that agree cancel the shared
/// coordinate; the two that disagree close the distance on itself and both are
/// zero.
pub fn norm_nat_distance() -> Result<Thm, Error> {
    let (a, b, k, j) = (
        Expr::var("a"),
        Expr::var("b"),
        Expr::var("k"),
        Expr::var("j"),
    );
    let first = apart(&a, &b, &k);
    let second = apart(&a, &b, &j);
    let h_first = assume(first.clone())?;
    let h_second = assume(second.clone())?;

    // b + k = a and b + j = a: the b cancels, and it cancels on the right of
    // the two distances once they are commuted onto it.
    let from_b = {
        let h1 = assume(Prop::Eq(b.clone() + k.clone(), a.clone()))?;
        let h2 = assume(Prop::Eq(b.clone() + j.clone(), a.clone()))?;
        let same = peano::chain(&[
            peano::add_comm_at(&k, &b)?, // k + b = b + k
            h1,                          //       = a
            sym(&h2)?,                   //       = b + j
            peano::add_comm_at(&b, &j)?, //       = j + b
        ])?;
        imp_intro(
            &Prop::Eq(b.clone() + j.clone(), a.clone()),
            &imp_elim(&peano::add_cancel_at(&k, &j, &b)?, &same)?,
        )?
    };

    // b + k = a and a + j = b: (a + j) + k = a, so both are zero.
    let crossing_right = {
        let h1 = assume(Prop::Eq(b.clone() + k.clone(), a.clone()))?;
        let h2 = assume(Prop::Eq(a.clone() + j.clone(), b.clone()))?;
        let closes = peano::chain(&[
            add_congr(&h2, &refl(&k)?)?, // (a + j) + k = b + k
            h1,                          //             = a
        ])?;
        imp_intro(
            &Prop::Eq(a.clone() + j.clone(), b.clone()),
            &closes_to_zero(&a, &k, &j, &closes)?,
        )?
    };

    // a + k = b and b + j = a: the same crossing the other way round.
    let crossing_left = {
        let h1 = assume(Prop::Eq(a.clone() + k.clone(), b.clone()))?;
        let h2 = assume(Prop::Eq(b.clone() + j.clone(), a.clone()))?;
        let closes = peano::chain(&[
            add_congr(&h2, &refl(&k)?)?, // (b + j) + k = a + k
            h1,                          //             = b
        ])?;
        imp_intro(
            &Prop::Eq(b.clone() + j.clone(), a.clone()),
            &closes_to_zero(&b, &k, &j, &closes)?,
        )?
    };

    // a + k = b and a + j = b: the a cancels the same way.
    let from_a = {
        let h1 = assume(Prop::Eq(a.clone() + k.clone(), b.clone()))?;
        let h2 = assume(Prop::Eq(a.clone() + j.clone(), b.clone()))?;
        let same = peano::chain(&[
            peano::add_comm_at(&k, &a)?, // k + a = a + k
            h1,                          //       = b
            sym(&h2)?,                   //       = a + j
            peano::add_comm_at(&a, &j)?, //       = j + a
        ])?;
        imp_intro(
            &Prop::Eq(a.clone() + j.clone(), b.clone()),
            &imp_elim(&peano::add_cancel_at(&k, &j, &a)?, &same)?,
        )?
    };

    // b + k = a: the second disjunction decides the case, and both of its
    // branches were written under that assumption.
    let left = imp_intro(
        &Prop::Eq(b.clone() + k.clone(), a.clone()),
        &or_elim(&h_second, &from_b, &crossing_right)?,
    )?;

    // a + k = b: the same split, the other way round.
    let right = imp_intro(
        &Prop::Eq(a.clone() + k.clone(), b.clone()),
        &or_elim(&h_second, &crossing_left, &from_a)?,
    )?;

    let t = or_elim(&h_first, &left, &right)?;
    let t = imp_intro(&second, &t)?;
    let t = imp_intro(&first, &t)?;
    let t = all_intro("j", &t)?;
    let t = all_intro("k", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// `forall a b k j n n'. NormNat(a, b, k, n) -> NormNat(a, b, j, n') -> n = n'`:
/// the value is a function of the pair.
///
/// The two witnesses are the same distance by `norm_nat_distance`, so the two
/// values are the same term, and the equation between them is the two values
/// chained through it.
pub fn norm_nat_unique() -> Result<Thm, Error> {
    let (a, b, k, j, n, m) = (
        Expr::var("a"),
        Expr::var("b"),
        Expr::var("k"),
        Expr::var("j"),
        Expr::var("n"),
        Expr::var("m"),
    );
    let first = assume(norm_nat(&a, &b, &k, &n))?;
    let second = assume(norm_nat(&a, &b, &j, &m))?;
    let distance = imp_elim(
        &imp_elim(
            &all_elim(
                &all_elim(&all_elim(&all_elim(&norm_nat_distance()?, &a)?, &b)?, &k)?,
                &j,
            )?,
            &and_elim_left(&first)?,
        )?,
        &and_elim_left(&second)?,
    )?;
    let squares = mul_congr(&distance, &distance)?; // k*k = j*j
    let eq = peano::chain(&[
        and_elim_right(&first)?,                                // n = k*k + a*b
        add_congr(&squares, &refl(&(a.clone() * b.clone()))?)?, //   = j*j + a*b
        sym(&and_elim_right(&second)?)?,                        //   = m
    ])?;
    let t = imp_intro(&norm_nat(&a, &b, &j, &m), &eq)?;
    let t = imp_intro(&norm_nat(&a, &b, &k, &n), &t)?;
    let t = all_intro("m", &t)?;
    let t = all_intro("n", &t)?;
    let t = all_intro("j", &t)?;
    let t = all_intro("k", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

// ---------------------------------------------------------------------------
// The element's own laws: `Z[w]` as a ring and not as four coordinates.
//
// An element is the four naturals `Coords` already carries, and an equality of
// two elements is the conjunction of the two integer equalities, one per axis.
// Every lemma below therefore ends the same way: `sum_equal` on the naturals,
// `z_intro` on each axis, `and_intro` on the pair. Nothing here is a new rule
// and nothing here is an axiom.
// ---------------------------------------------------------------------------

/// `x = y` in `Z[w]`: the real axes are the same integer and the `w` axes are.
pub(crate) fn element_eq(x: &Coords, y: &Coords) -> Prop {
    Prop::And(
        Box::new(Prop::ZEq(
            x.r1.clone(),
            x.r2.clone(),
            y.r1.clone(),
            y.r2.clone(),
        )),
        Box::new(Prop::ZEq(
            x.i1.clone(),
            x.i2.clone(),
            y.i1.clone(),
            y.i2.clone(),
        )),
    )
}

/// `1 * x = x`, the other side of `divmod::mul_one`.
pub(crate) fn one_mul(x: &Expr) -> Result<Thm, Error> {
    crate::peano::chain(&[
        crate::peano::mul_comm_at(&Expr::lit(1), x)?, // 1*x = x*1
        crate::divmod::mul_one(x)?,                   // x*1 = x
    ])
}

/// The numerals a coordinate polynomial carries, put away: `0` terms, `1`
/// factors, and the zero on either side of a sum.
///
/// `sum_equal` compares sums of monomials and reads a numeral as a factor, so
/// `1*c1 + 0*d2` is two monomials and not one. The four unit elements are
/// written in numerals, so every unit case has to put them away first. These are
/// the same laws the prover's own `simplify` applies, written here because the
/// search that would apply them is not affordable on a polynomial of degree two
/// in eight coordinates: it was killed for memory on the first unit case.
pub(crate) fn reduce_numerals(term: &Expr) -> Result<(Expr, Thm), Error> {
    match term {
        Expr::Lit(_) | Expr::Var(_) | Expr::App(..) | Expr::Sym(..) | Expr::Apply(..) => {
            Ok((term.clone(), refl(term)?))
        }
        Expr::Succ(a) => {
            let (inner, proof) = reduce_numerals(a)?;
            let t = crate::kernel::succ_congr(&proof)?;
            Ok((Expr::Succ(Box::new(inner)), t))
        }
        Expr::Add(a, b) => {
            let (left, left_proof) = reduce_numerals(a)?;
            let (right, right_proof) = reduce_numerals(b)?;
            let joined = add_congr(&left_proof, &right_proof)?;
            if left == Expr::lit(0) {
                let t = zero_add_ax(&right)?;
                return Ok((right, crate::kernel::trans(&joined, &t)?));
            }
            if right == Expr::lit(0) {
                let t = crate::peano::add_zero_at(&left)?;
                return Ok((left, crate::kernel::trans(&joined, &t)?));
            }
            Ok((left + right, joined))
        }
        Expr::Mul(a, b) => {
            let (left, left_proof) = reduce_numerals(a)?;
            let (right, right_proof) = reduce_numerals(b)?;
            let joined = mul_congr(&left_proof, &right_proof)?;
            if left == Expr::lit(0) {
                let t = crate::kernel::zero_mul_ax(&right)?;
                return Ok((Expr::lit(0), crate::kernel::trans(&joined, &t)?));
            }
            if right == Expr::lit(0) {
                let t = crate::peano::mul_zero_at(&left)?;
                return Ok((Expr::lit(0), crate::kernel::trans(&joined, &t)?));
            }
            if left == Expr::lit(1) {
                let t = one_mul(&right)?;
                return Ok((right, crate::kernel::trans(&joined, &t)?));
            }
            if right == Expr::lit(1) {
                let t = crate::divmod::mul_one(&left)?;
                return Ok((left, crate::kernel::trans(&joined, &t)?));
            }
            Ok((left * right, joined))
        }
    }
}



/// A theorem instantiated at one term per binder, outermost first.
fn eliminate(t: &Thm, args: &[Expr]) -> Result<Thm, Error> {
    let mut out = t.clone();
    for arg in args {
        out = crate::kernel::all_elim(&out, arg)?;
    }
    Ok(out)
}





/// The four elements a coordinate counts in: `1`, `-1`, `w` and `-w`.
///
/// An element is `(r1 - r2) + (i1 - i2)w`, so growing one coordinate by one
/// adds one of these four: the first coordinate counts `1`, the second `-1`,
/// the third `w` and the fourth `-w`. Written as literals, they are what the
/// eight base cases of a trilinear argument are made of.
pub(crate) fn unit(index: usize) -> Coords {
    let (r1, r2, i1, i2) = match index {
        0 => (1, 0, 0, 0),
        1 => (0, 1, 0, 0),
        2 => (0, 0, 1, 0),
        3 => (0, 0, 0, 1),
        _ => panic!("unit: there are four coordinates"),
    };
    Coords::new(
        &Expr::lit(r1),
        &Expr::lit(r2),
        &Expr::lit(i1),
        &Expr::lit(i2),
    )
}


/// The coordinate names the element laws are stated at.
const X_NAMES: [&str; 4] = ["a1", "a2", "b1", "b2"];
const Y_NAMES: [&str; 4] = ["c1", "c2", "d1", "d2"];
const Z_NAMES: [&str; 4] = ["e1", "e2", "f1", "f2"];

/// The element whose four coordinates are `names`, in order.
fn named(names: &[&str; 4]) -> Coords {
    Coords::new(
        &Expr::var(names[0]),
        &Expr::var(names[1]),
        &Expr::var(names[2]),
        &Expr::var(names[3]),
    )
}

/// An element whose four coordinates are named `name1`..`name4`, for the
/// `derived()` list: the theorems are schemes, so the list registers them at
/// variables rather than at a caller's terms.
fn coords(name: &str) -> Coords {
    Coords::new(
        &Expr::var(&format!("{name}1")),
        &Expr::var(&format!("{name}2")),
        &Expr::var(&format!("{name}3")),
        &Expr::var(&format!("{name}4")),
    )
}

/// The list this module registers: the theorems it proves, by the names the index
/// knows them by.
///
/// The order is the order a reader needs them in. The norm's shape and its sign
/// come first, because every statement after them is written in terms of the
/// norm. Then the pair arithmetic that the product and the conjugate are proved
/// from. Then the three zero cases, which are what makes the norm a measure and
/// not just a formula. Last the norm's own arithmetic, which is what a caller
/// reaches for: a total value, one value for a pair either way round, a distance
/// between two naturals, and the value being the same number however it is
/// reached.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    let (a1, a2, b1, b2) = (
        Expr::var("a1"),
        Expr::var("a2"),
        Expr::var("b1"),
        Expr::var("b2"),
    );
    Ok(vec![
        ("mul_real_is_associative", mul_real_is_associative()?),
        ("norm_is_zero_at_zero", norm_is_zero_at_zero()?),
        ("norm_nat_total", norm_nat_total()?),
        ("norm_nat_swap", norm_nat_swap()?),
        ("norm_nat_distance", norm_nat_distance()?),
        ("norm_nat_unique", norm_nat_unique()?),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;




    #[test]
    fn every_pair_of_naturals_has_a_distance_and_a_norm() {
        let t = norm_nat_total().expect("the relation is total");
        assert!(t.hyps().is_empty(), "totality carries no hypothesis");
        println!("norm_nat_total {}", crate::peano::show(t.concl()));
        println!("norm_nat_total kernel_steps={}", t.steps());
    }

    #[test]
    fn the_norm_does_not_depend_on_the_order_of_the_pair() {
        let t = norm_nat_swap().expect("the value is symmetric");
        assert!(t.hyps().is_empty(), "symmetry carries no hypothesis");
        println!("norm_nat_swap {}", crate::peano::show(t.concl()));
        println!("norm_nat_swap kernel_steps={}", t.steps());
    }

    #[test]
    fn the_distance_is_one_number() {
        let t = norm_nat_distance().expect("the distance is unique");
        assert!(t.hyps().is_empty(), "the distance carries no hypothesis");
        println!("norm_nat_distance {}", crate::peano::show(t.concl()));
        println!("norm_nat_distance kernel_steps={}", t.steps());
    }

    #[test]
    fn the_value_is_a_function_of_the_pair() {
        let t = norm_nat_unique().expect("the value is unique");
        assert!(t.hyps().is_empty(), "uniqueness carries no hypothesis");
        println!("norm_nat_unique {}", crate::peano::show(t.concl()));
        println!("norm_nat_unique kernel_steps={}", t.steps());
    }






    #[test]
    fn the_real_coordinate_of_a_product_is_associative() {
        let t = mul_real_is_associative().expect("the real axis builds");
        assert!(t.hyps().is_empty(), "the real axis carries no hypothesis");
        println!("mul_real_is_associative kernel_steps={}", t.steps());
        println!("mul_real_is_associative {}", crate::peano::show(t.concl()));
    }





    #[test]
    fn a_zero_element_has_zero_norm() {
        let t = norm_is_zero_at_zero().expect("the zero direction builds");
        assert!(t.hyps().is_empty(), "the zero direction carries no hypothesis");
        println!("norm_is_zero_at_zero {}", crate::peano::show(t.concl()));
        println!("norm_is_zero_at_zero kernel_steps={}", t.steps());
    }


}




