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
    add_congr, le_elim, le_intro, all_elim, all_intro, and_elim_left, and_elim_right, and_intro, assume, exists_elim,
    exists_intro, imp_elim, imp_intro, mul_congr, or_elim, or_intro_left, or_intro_right,
    refl,
    sym, z_elim, z_intro, zero_add_ax, Error, Expr, Prop, Thm,
};
use crate::{divmod, order, peano, total};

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

/// `S(y + (x + t)) <= x + x  |-  S(y + t) <= x`: the slack the constraint states
/// is the same one after the divisor comes out of the sum.
///
/// The constraint on the hexagon case is stated at `y + N` with `N = x + t`, and
/// what the bound is compared against is `x`. `S(y + (x + t))` is `S(y + t) + x`,
/// so the hypothesis is `S(y + t) + x <= x + x` and `x` cancels on the right.
pub fn succ_slack_cancel(y: &Expr, t: &Expr, x: &Expr, j: &Expr) -> Result<Thm, Error> {
    let (yt, xt) = (y.clone() + t.clone(), x.clone() + t.clone());
    let hyp = Prop::Le(
        Expr::Succ(Box::new(y.clone() + xt.clone())),
        x.clone() + x.clone(),
        j.clone(),
    );
    let h = assume(hyp.clone())?;
    let inner = peano::chain(&[
        sym(&peano::add_assoc_at(y, x, t)?)?,           // y+(x+t) = (y+x)+t
        add_congr(&peano::add_comm_at(y, x)?, &refl(t)?)?, // = (x+y)+t
        peano::add_assoc_at(x, y, t)?,                  // = x+(y+t)
        peano::add_comm_at(x, &yt)?,                    // = (y+t)+x
    ])?;
    let moved = peano::chain(&[
        crate::kernel::succ_congr(&inner)?,             // S(y+(x+t)) = S((y+t)+x)
        sym(&crate::kernel::succ_add_ax(&yt, x)?)?,     // S((y+t)+x) = S(y+t)+x
    ])?;
    let h2 = order::le_congr_left(&sym(&moved)?, &h)?; // S(y+t)+x <= x+x
    let sy = Expr::Succ(Box::new(yt.clone()));
    let cancel = order::le_cancel_right(&sy, x, x, j)?;
    let le = imp_elim(&cancel, &h2)?;
    imp_intro(&hyp, &le)
}

/// `S(y) <= x  |-  y*y + 1 <= x*x`: one more than the square of a number is at most
/// the square of any number the successor is at most.
///
/// This is the `t = 0` case of the hexagon. `S(y)*S(y)` is `y*y` plus the gap
/// `1*y + (y*1 + 1*1)`, and that gap is at least one, because `1 + (y + y)` is the
/// same sum once the two factors of one are written down. So `y*y + 1 <= S(y)*S(y)
/// <= x*x`, and the last step is `square_monotone` at `S(y) <= x`.
///
/// The square is opened at `y + 1` and then carried to `S(y)`, because the
/// successor is the term the bound is stated at.
pub fn square_succ_le(t: &Thm) -> Result<Thm, Error> {
    let (left, _x) = match t.concl() {
        Prop::Le(a, b, _) => (a.clone(), b.clone()),
        _ => return Err(Error::Shape("square_succ_le needs an inequality")),
    };
    let y = match left {
        Expr::Succ(inner) => (*inner).clone(),
        _ => return Err(Error::Shape("square_succ_le needs a successor on the left")),
    };
    let one = Expr::lit(1);
    let (yy, y1, one1) = (y.clone() * y.clone(), y.clone() * one.clone(), one.clone() * one.clone());
    // y + 1 = S(y)
    let succ_eq = peano::chain(&[
        add_congr(&refl(&y)?, &sym(&crate::kernel::succ_lit(0)?)?)?, // y+1 = y+S(0)
        peano::add_succ_at(&y, &Expr::lit(0))?,                      // y+S(0) = S(y+0)
        crate::kernel::succ_congr(&peano::add_zero_at(&y)?)?,        // S(y+0) = S(y)
    ])?;
    // y*y <= (y+1)*(y+1), carried to S(y)*S(y)
    let at_one = square_monotone_at(&y, &one)?;
    let sy = Expr::Succ(Box::new(y.clone()));
    let syy = sy.clone() * sy.clone();
    let at_succ = order::le_congr_right(&at_one, &mul_congr(&succ_eq, &succ_eq)?)?;
    // 1 + (y + y) = 1*y + (y*1 + 1*1), which is the gap
    let gap = (one.clone() * y.clone()) + (y1.clone() + one1.clone());
    let one_mul = peano::chain(&[peano::mul_comm_at(&one, &y)?, divmod::mul_one(&y)?])?;
    let w = y.clone() + y.clone();
    let eq = peano::chain(&[
        peano::add_comm_at(&one, &w)?,                                    // 1+(y+y) = (y+y)+1
        peano::add_assoc_at(&y, &y, &one)?,                               // = y+(y+1)
        add_congr(
            &refl(&y)?,
            &add_congr(&sym(&divmod::mul_one(&y)?)?, &sym(&divmod::mul_one(&one)?)?)?,
        )?,                                                                // = y+(y*1+1*1)
        sym(&add_congr(&one_mul, &refl(&(y1.clone() + one1.clone()))?)?)?,  // = 1*y+(y*1+1*1)
    ])?;
    let one_le_gap = le_intro(&one, &gap, &w, &eq)?;
    // y*y + 1 <= y*y + gap = S(y)*S(y)
    let with_one = divmod::add_le_left(&one_le_gap, &yy)?;
    let at_upper = order::le_congr_right(&with_one, &le_elim(&at_succ)?)?;
    // S(y)*S(y) <= x*x
    let upper = square_monotone(t)?;
    let _ = syy;
    order::le_trans(&at_upper, &upper)
}

/// `y + d = x` and `x <= n + y`  |-  `d*d <= n*n`: a difference bounded on both
/// sides has its square under the bound's square.
///
/// This is the whole of `|u| <= N/2` read in the naturals: `x = 2a` and `y = 2b`
/// are the doubled coordinates, `d = x - y` is the distance between them, and the
/// hypothesis `x <= n + y` is one of the two sides of the absolute value. The
/// other side is the same statement with the two names swapped, which is why the
/// caller proves it twice and picks the one that holds.
pub fn difference_square_le(t: &Thm, bound: &Thm) -> Result<Thm, Error> {
    let d = match t.concl() {
        Prop::Eq(l, _) => match l {
            Expr::Add(_, d) => (**d).clone(),
            _ => return Err(Error::Shape("difference_square_le needs y + d = x")),
        },
        _ => return Err(Error::Shape("difference_square_le needs y + d = x")),
    };
    let (n, y) = match bound.concl() {
        Prop::Le(_, r, _) => match r {
            Expr::Add(n, y) => ((**n).clone(), (**y).clone()),
            _ => return Err(Error::Shape("difference_square_le needs x <= n + y")),
        },
        _ => return Err(Error::Shape("difference_square_le needs x <= n + y")),
    };
    let (d, n, y) = (d, n, y);
    // d + y <= n + y, then cancel y
    let j = match bound.concl() {
        Prop::Le(_, _, j) => j.clone(),
        _ => return Err(Error::Shape("difference_square_le needs an inequality")),
    };
    // d + y = x, so the bound is stated at the sum the cancellation needs
    let at_sum = peano::chain(&[
        peano::add_comm_at(&d, &y)?, // d+y = y+d
        t.clone(),                   // y+d = x
    ])?;
    let moved = order::le_congr_left(&at_sum, bound)?; // d+y <= n+y
    let cancel = order::le_cancel_right(&d, &n, &y, &j)?;
    let d_le_n = imp_elim(&cancel, &moved)?;
    let _ = t;
    square_monotone(&d_le_n)
}

/// `q + d = p`, `p <= n + q`, `r + e = s`, `s <= n + r`  |-  `d*e <= n*n`.
///
/// The cross term: two differences, each bounded by `n`, and their product under
/// `n*n`. This is the `-u*v` of the quadratic form in the case where the two
/// differences run the same way, and it is `mul_le_mul` at the two bounds the
/// cancellation gives.
pub fn cross_le(
    left: &Thm,
    left_bound: &Thm,
    right: &Thm,
    right_bound: &Thm,
) -> Result<Thm, Error> {
    let d_le_n = cancel_difference(left, left_bound)?;
    let e_le_n = cancel_difference(right, right_bound)?;
    mul_le_mul(&d_le_n, &e_le_n)
}

/// `q + d = p` and `p <= n + q`  |-  `d <= n`.
pub fn cancel_difference(shifted: &Thm, bound: &Thm) -> Result<Thm, Error> {
    let (d, q) = match shifted.concl() {
        Prop::Eq(l, _) => match l {
            Expr::Add(q, d) => ((**d).clone(), (**q).clone()),
            _ => return Err(Error::Shape("cancel_difference needs q + d = p")),
        },
        _ => return Err(Error::Shape("cancel_difference needs q + d = p")),
    };
    let n = match bound.concl() {
        Prop::Le(_, r, _) => match r {
            Expr::Add(n, _) => (**n).clone(),
            _ => return Err(Error::Shape("cancel_difference needs p <= n + q")),
        },
        _ => return Err(Error::Shape("cancel_difference needs p <= n + q")),
    };
    let j = match bound.concl() {
        Prop::Le(_, _, j) => j.clone(),
        _ => return Err(Error::Shape("cancel_difference needs an inequality")),
    };
    let at_sum = peano::chain(&[
        peano::add_comm_at(&d, &q)?, // d+q = q+d
        shifted.clone(),             // q+d = p
    ])?;
    let moved = order::le_congr_left(&at_sum, bound)?; // d+q <= n+q
    let cancel = order::le_cancel_right(&d, &n, &q, &j)?;
    imp_elim(&cancel, &moved)
}

/// `z + 3*z = 4*z`: the numeral four is three plus one.
fn three_plus_one(z: &Expr) -> Result<Thm, Error> {
    let three = Expr::lit(3);
    peano::chain(&[
        sym(&crate::kernel::succ_mul_ax(&three, z)?)?,                        // z+3*z = S(3)*z
        sym(&mul_congr(&sym(&crate::kernel::succ_lit(3)?)?, &refl(z)?)?)?,    // = 4*z
    ])
}

/// `4*(k*k + (v+k)*v) = ((v+k)+v)*((v+k)+v) + 3*(k*k)`: four times the norm is a
/// sum of two squares.
///
/// This is `4(u² − uv + v²) = (u+v)² + 3(u−v)²` at `u = v + k`, with the distance
/// `k` the norm already carries. Both sides are carried to `4*(k*k + (v*v + v*k))`:
/// nothing is subtracted, so a bound on the norm is a bound on two squares.
pub fn four_norm(v: &Expr, k: &Expr) -> Result<Thm, Error> {
    let (four, three) = (Expr::lit(4), Expr::lit(3));
    let (x, y, z) = (
        v.clone() * v.clone(),
        v.clone() * k.clone(),
        k.clone() * k.clone(),
    );
    let _sum = (v.clone() + k.clone()) + v.clone();
    let four_sum = four.clone() * (x.clone() + y.clone());
    // u*v = v*v + v*k
    let uv = peano::chain(&[
        peano::mul_distrib_right(v, v, k)?,                   // (v+k)*v = v*v + k*v
        add_congr(&refl(&x)?, &peano::mul_comm_at(k, v)?)?,   // = v*v + v*k
    ])?;
    let left = mul_congr(&refl(&four)?, &add_congr(&refl(&z)?, &uv)?)?;
    // right: sum*sum + 3*z = 4*(z + (x+y))
    let right = peano::chain(&[
        add_congr(&sum_square_at(v, k)?, &refl(&(three.clone() * z.clone()))?)?,
        peano::add_assoc_at(&four_sum, &z, &(three.clone() * z.clone()))?,
        add_congr(&refl(&four_sum)?, &three_plus_one(&z)?)?,
        sym(&peano::distrib_at(&four, &(x.clone() + y.clone()), &z)?)?,
        mul_congr(&refl(&four)?, &peano::add_comm_at(&(x.clone() + y.clone()), &z)?)?,
    ])?;
    let out = peano::chain(&[left, sym(&right)?])?;
    Ok(out)
}

/// `((v+k)+v)*((v+k)+v) = 4*(v*v + v*k) + k*k`: the square of the sum, with the
/// numeral work done by `four_at`.
///
/// The right-hand side of `4(u² − uv + v²) = (u+v)² + 3(u−v)²` at `u = v + k`.
pub fn sum_square_at(v: &Expr, k: &Expr) -> Result<Thm, Error> {
    let four = Expr::lit(4);
    let (x, y, z) = (
        v.clone() * v.clone(),
        v.clone() * k.clone(),
        k.clone() * k.clone(),
    );
    let (xx, yy) = (x.clone() + x.clone(), y.clone() + y.clone());
    let _sum = (v.clone() + k.clone()) + v.clone();
    let vv2 = v.clone() + v.clone();
    let sum_as = vv2.clone() + k.clone();
    // sum = (v+v)+k
    let reorder = peano::chain(&[
        peano::add_assoc_at(v, k, v)?,                        // (v+k)+v = v+(k+v)
        add_congr(&refl(v)?, &peano::add_comm_at(k, v)?)?,    // = v+(v+k)
        sym(&peano::add_assoc_at(v, v, k)?)?,                 // = (v+v)+k
    ])?;
    // (v+v)*(v+v) = 4*x
    let four_x = peano::chain(&[
        peano::mul_distrib_right(&vv2, v, v)?,                // (v+v)*(v+v) = v*(v+v) + v*(v+v)
        add_congr(&peano::distrib_at(v, v, v)?, &peano::distrib_at(v, v, v)?)?, // = (x+x)+(x+x)
        sym(&four_at(&x)?)?,                                  // = 4*x
    ])?;
    // k*(v+v) = y+y
    let k_vv = peano::chain(&[
        peano::distrib_at(k, v, v)?,                          // k*(v+v) = k*v + k*v
        add_congr(&peano::mul_comm_at(k, v)?, &peano::mul_comm_at(k, v)?)?, // = v*k + v*k
    ])?;
    // (v+v)*k = y+y
    let vv_k = peano::mul_distrib_right(k, v, v)?;             // (v+v)*k = v*k + v*k
    let expanded = peano::chain(&[
        mul_congr(&reorder, &reorder)?,                       // sum*sum = ((v+v)+k)*((v+v)+k)
        peano::distrib_at(&sum_as, &vv2, &k)?,                // = ((v+v)+k)*(v+v) + ((v+v)+k)*k
        add_congr(
            &peano::mul_distrib_right(&vv2, &vv2, k)?,        // = ((v+v)*(v+v) + k*(v+v))
            &peano::mul_distrib_right(k, &vv2, k)?,           //   + ((v+v)*k + k*k)
        )?,
        add_congr(&add_congr(&four_x, &k_vv)?, &add_congr(&vv_k, &refl(&z)?)?)?,
    ])?;                                                      // = (4x + (y+y)) + ((y+y) + z)
    let _ = (&four, &xx, &yy);
    // reassociate to (4*(x+y)) + k*k
    let with_z = peano::chain(&[
        peano::add_assoc_at(&(four.clone() * x.clone()), &yy, &(yy.clone() + z.clone()))?,
        add_congr(
            &refl(&(four.clone() * x.clone()))?,
            &sym(&peano::add_assoc_at(&yy, &yy, &z)?)?,
        )?,
        add_congr(
            &refl(&(four.clone() * x.clone()))?,
            &add_congr(&sym(&four_at(&y)?)?, &refl(&z)?)?,
        )?,
        sym(&peano::add_assoc_at(&(four.clone() * x.clone()), &(four.clone() * y.clone()), &z)?)?,
        add_congr(
            &sym(&peano::distrib_at(&four, &x, &y)?)?,
            &refl(&z)?,
        )?,
    ])?;                                                      // = 4*(x+y) + k*k
    peano::chain(&[expanded, with_z])
}

/// `(x+x) + (x+x) = 4*x`: the numeral four is two twos added.
pub fn four_at(x: &Expr) -> Result<Thm, Error> {
    let (one, two, three) = (Expr::lit(1), Expr::lit(2), Expr::lit(3));
    let xx = x.clone() + x.clone();
    let to_succ = |m: u128| -> Result<Thm, Error> {
        mul_congr(&sym(&crate::kernel::succ_lit(m)?)?, &refl(x)?)
    };
    let inner = |t: &Thm| add_congr(&refl(x)?, t);
    // 1*x = x, the shape the numeral leaves behind
    let one_mul = peano::chain(&[peano::mul_comm_at(&one, x)?, divmod::mul_one(x)?])?;
    peano::chain(&[
        to_succ(3)?,                                    // 4*x = S(3)*x
        crate::kernel::succ_mul_ax(&three, x)?,         // = x + 3*x
        inner(&to_succ(2)?)?,                           // = x + S(2)*x
        inner(&crate::kernel::succ_mul_ax(&two, x)?)?,  // = x + (x + 2*x)
        inner(&inner(&to_succ(1)?)?)?,                  // = x + (x + S(1)*x)
        inner(&inner(&crate::kernel::succ_mul_ax(&one, x)?)?)?, // = x + (x + (x + 1*x))
        inner(&inner(&inner(&one_mul)?)?)?,               // = x + (x + (x + x))
        sym(&peano::add_assoc_at(x, x, &xx)?)?,         // = (x+x) + (x+x)
    ])
}

/// `3*x = (x+x) + x`: the numeral three is two plus one.
pub fn three_at(x: &Expr) -> Result<Thm, Error> {
    let (one, two) = (Expr::lit(1), Expr::lit(2));
    let to_succ = |m: u128| -> Result<Thm, Error> {
        mul_congr(&sym(&crate::kernel::succ_lit(m)?)?, &refl(x)?)
    };
    let inner = |t: &Thm| add_congr(&refl(x)?, t);
    let one_mul = peano::chain(&[peano::mul_comm_at(&one, x)?, divmod::mul_one(x)?])?;
    peano::chain(&[
        to_succ(2)?,                                            // 3*x = S(2)*x
        crate::kernel::succ_mul_ax(&two, x)?,                   // = x + 2*x
        inner(&to_succ(1)?)?,                                   // = x + S(1)*x
        inner(&crate::kernel::succ_mul_ax(&one, x)?)?,          // = x + (x + 1*x)
        inner(&inner(&one_mul)?)?,                              // = x + (x + x)
        sym(&peano::add_assoc_at(x, x, x)?)?,                   // = (x+x) + x
    ])
}

/// `(x+x)*(x+x) = 4*(x*x)`: the square of a double is four times the square.
///
/// The two coordinates of a point are each at most half the bound, so the bound
/// on a coordinate is stated at its double; a bound on a square then has to read
/// the doubled coordinate's square as four squares, and this is that step.
pub fn double_square(x: &Expr) -> Result<Thm, Error> {
    let xx = x.clone() + x.clone();
    let sq = x.clone() * x.clone();
    peano::chain(&[
        peano::mul_distrib_right(&xx, x, x)?,                   // (x+x)*(x+x) = x*(x+x) + x*(x+x)
        add_congr(&peano::distrib_at(x, x, x)?, &peano::distrib_at(x, x, x)?)?, // = (x*x + x*x) + (x*x + x*x)
        sym(&four_at(&sq)?)?,                                   // = 4*(x*x)
    ])
}

/// `(x+x)*(y+y) = 4*(x*y)`: a double times a double is four times the product.
///
/// The cross term `u*v` of the form is bounded by the product of the two
/// doubled coordinates, and this is the step that reads that product back as
/// four times `u*v`.
pub fn double_mul(x: &Expr, y: &Expr) -> Result<Thm, Error> {
    let xx = x.clone() + x.clone();
    let _yy = y.clone() + y.clone();
    let xy = x.clone() * y.clone();
    peano::chain(&[
        peano::distrib_at(&xx, y, y)?,                          // (x+x)*(y+y) = (x+x)*y + (x+x)*y
        add_congr(&peano::mul_distrib_right(y, x, x)?, &peano::mul_distrib_right(y, x, x)?)?, // = (x*y + x*y) + (x*y + x*y)
        sym(&four_at(&xy)?)?,                                   // = 4*(x*y)
    ])
}

/// `(v+k)+(v+k) <= N` and `(v+v)+(k+k)` is the same sum  |-  `k+k <= N`: the
/// distance between the coordinates is bounded by the bound too.
///
/// Both coordinates are within half the bound, so their distance is: the doubled
/// coordinate is the doubled smaller one plus the doubled distance, and a sum is
/// at least its own right summand.
pub fn two_k_le(v: &Expr, k: &Expr, u_bound: &Thm) -> Result<Thm, Error> {
    let (vv, kk) = (v.clone() + v.clone(), k.clone() + k.clone());
    let (vk, u) = (v.clone() + k.clone(), v.clone() + k.clone());
    let _at_u = u.clone() + u.clone();
    let _at_parts = vv.clone() + kk.clone();
    let both = peano::chain(&[
        peano::add_assoc_at(v, k, &vk)?,   // (v+k)+(v+k) = v+(k+(v+k))
        add_congr(&refl(v)?, &sym(&peano::add_assoc_at(k, v, k)?)?)?, // = v+((k+v)+k)
        add_congr(&refl(v)?, &add_congr(&peano::add_comm_at(k, v)?, &refl(k)?)?)?, // = v+((v+k)+k)
        add_congr(&refl(v)?, &peano::add_assoc_at(v, k, k)?)?, // = v+(v+(k+k))
        sym(&peano::add_assoc_at(v, v, &kk)?)?,              // = (v+v)+(k+k)
    ])?;
    let _ = vk;
    let at_bound = order::le_congr_left(&sym(&both)?, u_bound)?; // (v+v)+(k+k) <= N
    let zero_v = order::zero_le(&vv)?;
    let refl_kk = order::le_refl(&kk)?;
    let padded = order::le_add(&zero_v, &refl_kk)?;              // 0+(k+k) <= (v+v)+(k+k)
    let bare = order::le_congr_left(&sym(&zero_add_ax(&kk)?)?, &padded)?; // k+k <= (v+v)+(k+k)
    order::le_trans(&bare, &at_bound)
}

/// `a <= b  |-  S(a) <= S(b)`: the successor keeps the order.
pub fn succ_le_of_le(t: &Thm) -> Result<Thm, Error> {
    let (a, b, k) = match t.concl() {
        Prop::Le(a, b, k) => (a.clone(), b.clone(), k.clone()),
        _ => return Err(Error::Shape("succ_le_of_le needs an inequality")),
    };
    let sa = Expr::Succ(Box::new(a.clone()));
    let sb = Expr::Succ(Box::new(b.clone()));
    let body = peano::chain(&[
        crate::kernel::succ_add_ax(&a, &k)?,          // S(a)+k = S(a+k)
        crate::kernel::succ_congr(&le_elim(t)?)?,     // = S(b)
    ])?;
    le_intro(&sa, &sb, &k, &body)
}

/// `S(a) <= S(b)  |-  a <= b`: the successor loses nothing on the way back.
pub fn succ_le_inj(t: &Thm) -> Result<Thm, Error> {
    let (sa, sb, k) = match t.concl() {
        Prop::Le(a, b, k) => (a.clone(), b.clone(), k.clone()),
        _ => return Err(Error::Shape("succ_le_inj needs an inequality")),
    };
    let (a, b) = match (&sa, &sb) {
        (Expr::Succ(a), Expr::Succ(b)) => ((**a).clone(), (**b).clone()),
        _ => return Err(Error::Shape("succ_le_inj needs two successors")),
    };
    let at_succ = peano::chain(&[
        sym(&crate::kernel::succ_add_ax(&a, &k)?)?,   // S(a+k) = S(a)+k
        le_elim(t)?,                                  // = S(b)
    ])?;
    let body = crate::kernel::succ_inj(&at_succ)?;     // a+k = b
    le_intro(&a, &b, &k, &body)
}

/// `4*n <= 3*(N*N)` and `1 <= N`  |-  `S(n) <= N*N`: a number whose four is under
/// three quarters of the square is under the square.
///
/// The bound `0 < N` alone does not carry this: at `N = 1` there is no `4 <= N*N`,
/// and the case closes because `4*n <= 3` leaves `n = 0`. So the proof divides by
/// four instead of multiplying the bound: `S(4*n) <= 4*(N*N)` because the three
/// quarters plus one is under the four, and a number that were not under `N*N`
/// would give `4*(N*N) <= 4*n` and so a number at most its own predecessor.
pub fn four_norm_lt_square(
    n: &Expr,
    big: &Expr,
    four_n_le: &Thm,
    positive: &Thm,
) -> Result<Thm, Error> {
    let (four, three) = (Expr::lit(4), Expr::lit(3));
    let (_four_n, _three_big, _four_big) = (
        four.clone() * n.clone(),
        three.clone() * big.clone(),
        four.clone() * big.clone(),
    );
    // 1 <= N*N
    let one_le_square = {
        let one = Expr::lit(1);
        let at_one = mul_le_mul(positive, positive)?;   // 1*1 <= N*N
        order::le_congr_left(&sym(&divmod::mul_one(&one)?)?, &at_one)?
    };
    let over_three = three_lt_four(big, &one_le_square)?; // S(3*big) <= 4*big
    let stepped = succ_le_of_le(four_n_le)?;              // S(4n) <= S(3*big)
    let under_four = order::le_trans(&stepped, &over_three)?; // S(4n) <= 4*big
    let sbig = Expr::Succ(Box::new(big.clone()));
    let sn = Expr::Succ(Box::new(n.clone()));
    // `big <= n` is refuted: it scales to `4*big <= 4*n`, and then `S(4n) <= 4n`.
    let refute_le = {
        let j = Expr::var("k");
        let body = Prop::Eq(big.clone() + j.clone(), n.clone());
        let ex = Prop::Exists("k".to_string(), Box::new(body.clone()));
        let hex = assume(ex.clone())?;
        let opened = assume(body.clone())?;
        let le_big_n = le_intro(big, n, &j, &opened)?;
        let scaled = order::mul_le_left(&le_big_n, &four)?;      // 4*big <= 4*n
        let collapsed = order::le_trans(&under_four, &scaled)?;  // S(4n) <= 4*n
        let absurd = not_succ_le_self(&collapsed)?;              // false
        let closed = exists_elim(&hex, "k", &absurd)?;
        imp_intro(&ex, &closed)?
    };
    // `S(big) <= S(n)` is refuted the same way, through `big <= n`.
    let refute_succ = {
        let j = Expr::var("k");
        let body = Prop::Eq(sbig.clone() + j.clone(), sn.clone());
        let ex = Prop::Exists("k".to_string(), Box::new(body.clone()));
        let hex = assume(ex.clone())?;
        let opened = assume(body.clone())?;
        let as_le = le_intro(&sbig, &sn, &j, &opened)?;
        let back = succ_le_inj(&as_le)?;                          // big <= n
        let as_exists = exists_intro(&Prop::Eq(big.clone() + j.clone(), n.clone()), "k", &j, &le_elim(&back)?)?;
        let absurd = imp_elim(&refute_le, &as_exists)?;
        let closed = exists_elim(&hex, "k", &absurd)?;
        imp_intro(&ex, &closed)?
    };
    imp_elim(&crate::total::le_of_not_succ_le(&sn, big)?, &refute_succ)
}

/// `S(x) <= x  |-  False`: nothing is at most its own predecessor.
///
/// A division step needs it: an inequality that survives multiplying by four and
/// still holds one short of the next multiple would make a number its own
/// successor.
pub fn not_succ_le_self(t: &Thm) -> Result<Thm, Error> {
    let (sx, _x, j) = match t.concl() {
        Prop::Le(a, b, k) => (a.clone(), b.clone(), k.clone()),
        _ => return Err(Error::Shape("not_succ_le_self needs an inequality")),
    };
    let x = match &sx {
        Expr::Succ(inner) => (**inner).clone(),
        _ => return Err(Error::Shape("not_succ_le_self needs a successor on the left")),
    };
    let _sx = Expr::Succ(Box::new(x.clone()));
    let h = t.clone();
    let sj = Expr::Succ(Box::new(j.clone()));
    let moved = peano::chain(&[
        crate::kernel::succ_add_ax(&x, &j)?,        // S(x)+j = S(x+j)
        sym(&peano::add_succ_at(&x, &j)?)?,         // = x+S(j)
    ])?;
    let at_x = peano::chain(&[
        sym(&moved)?,                                 // x+S(j) = S(x)+j
        le_elim(&h)?,                                 // = x
    ])?;
    let left_first = peano::chain(&[
        peano::add_comm_at(&sj, &x)?,                 // S(j)+x = x+S(j)
        at_x,                                         // = x
        sym(&crate::kernel::zero_add_ax(&x)?)?,       // = 0+x
    ])?;
    let sj_zero = peano::add_cancel_at(&sj, &Expr::lit(0), &x)?;
    let zero = imp_elim(&sj_zero, &left_first)?;      // S(j) = 0
    crate::kernel::succ_ne_zero(&zero)
}

/// `not_succ_le_self` with its inequality in front of it.
fn not_succ_le_self_stated() -> Result<Thm, Error> {
    let x = Expr::var("x");
    let hyp = Prop::Le(Expr::Succ(Box::new(x.clone())), x, Expr::var("j"));
    let h = assume(hyp.clone())?;
    imp_intro(&hyp, &not_succ_le_self(&h)?)
}

/// `1 <= x  |-  S(3*x) <= 4*x`: a positive number is one short of four of itself
/// being one of itself.
pub fn three_lt_four(x: &Expr, positive: &Thm) -> Result<Thm, Error> {
    let _one = Expr::lit(1);
    let three = Expr::lit(3);
    let (three_x, four_x) = (three.clone() * x.clone(), Expr::lit(4) * x.clone());
    let at_three = three_x.clone() + x.clone();
    let padded = order::le_add(positive, &order::le_refl(&three_x)?)?; // 1+3x <= x+3x
    let left = peano::chain(&[
        add_congr(&sym(&crate::kernel::succ_lit(0)?)?, &refl(&three_x)?)?, // 1+3x = S(0)+3x
        crate::kernel::succ_add_ax(&Expr::lit(0), &three_x)?,   // = S(0+3x)
        crate::kernel::succ_congr(&crate::kernel::zero_add_ax(&three_x)?)?, // = S(3x)
    ])?;
    let at_left = order::le_congr_left(&sym(&left)?, &padded)?; // S(3x) <= x+3x
    let right = three_plus_one(x)?;                             // x+3x = 4x
    let _ = (at_three, four_x);
    order::le_congr_right(&at_left, &right)
}

/// `(v+k)+(v+k) <= N` and `(v+v) <= N`  |-  `4*(k*k + (v+k)*v) <= 3*(N*N)`: the
/// norm of a point whose coordinates are within half the bound is under three
/// quarters of the square of the bound.
///
/// The form is `k*k + (v+k)*v` and four times it is `4*(v*v) + 4*(k*k) + 4*(v*k)`
/// once the product is opened. Each of the three is under `N*N`: a doubled
/// coordinate is within the bound, so its square and the product of the two
/// doubles are, and the distance `k` is within it as well. Three terms under
/// `N*N` are under `3*(N*N)`.
pub fn four_norm_le(
    v: &Expr,
    k: &Expr,
    n: &Expr,
    u_bound: &Thm,
    v_bound: &Thm,
) -> Result<Thm, Error> {
    let (four, _three) = (Expr::lit(4), Expr::lit(3));
    let (vv, kk) = (v.clone() + v.clone(), k.clone() + k.clone());
    let (vkv, vk) = (v.clone() + k.clone(), v.clone() + k.clone());
    let (sq_v, sq_k, cross) = (
        v.clone() * v.clone(),
        k.clone() * k.clone(),
        v.clone() * k.clone(),
    );
    let four_vv = four.clone() * sq_v.clone();
    let four_kk = four.clone() * sq_k.clone();
    let four_vk = four.clone() * cross.clone();
    let nn = n.clone() * n.clone();
    let k2 = two_k_le(v, k, u_bound)?;                       // (k+k) <= N
    // each of the three terms under N*N
    let bound_vv = order::le_congr_left(&sym(&double_square(v)?)?, &mul_le_mul(v_bound, v_bound)?)?;
    let bound_kk = order::le_congr_left(&sym(&double_square(k)?)?, &mul_le_mul(&k2, &k2)?)?;
    let bound_vk = order::le_congr_left(&sym(&double_mul(v, k)?)?, &mul_le_mul(v_bound, &k2)?)?;
    let two_terms = order::le_add(&bound_vv, &bound_kk)?;    // 4v²+4k² <= N²+N²
    let three_terms = order::le_add(&two_terms, &bound_vk)?; // +4vk
    // the form opened: 4*(k*k + (v+k)*v) = (4v² + 4k²) + 4vk
    let open_v = peano::chain(&[
        peano::mul_distrib_right(v, v, k)?,                  // (v+k)*v = v*v + k*v
        add_congr(&refl(&sq_v)?, &peano::mul_comm_at(k, v)?)?, // = v*v + v*k
    ])?;
    let form = peano::chain(&[
        peano::distrib_at(&four, &sq_k, &(vkv.clone() * v.clone()))?, // 4*(k*k + (v+k)*v) = 4k² + 4*((v+k)*v)
        add_congr(&refl(&four_kk)?, &mul_congr(&refl(&four)?, &open_v)?)?, // = 4k² + 4*(v*v + v*k)
        add_congr(&refl(&four_kk)?, &peano::distrib_at(&four, &sq_v, &cross)?)?, // = 4k² + (4v² + 4vk)
        sym(&peano::add_assoc_at(&four_kk, &four_vv, &four_vk)?)?,   // = (4k² + 4v²) + 4vk
        add_congr(&peano::add_comm_at(&four_kk, &four_vv)?, &refl(&four_vk)?)?, // = (4v² + 4k²) + 4vk
    ])?;
    let _ = (vv, kk, vk);
    let lhs = order::le_congr_left(&form, &three_terms)?;
    order::le_congr_right(&lhs, &sym(&three_at(&nn)?)?)
}

/// `a <= c` and `b <= d`  |-  `a*b <= c*d`: both factors may grow.
///
/// The tree had one factor at a time (`order::mul_le_left` grows the right one,
/// `divmod::mul_le_right` the left one); a bound on a product needs both, and the
/// two steps meet at `c*b`.
pub fn mul_le_mul(ac: &Thm, bd: &Thm) -> Result<Thm, Error> {
    let (a, c, b, d) = match (ac.concl(), bd.concl()) {
        (Prop::Le(a, c, _), Prop::Le(b, d, _)) => {
            (a.clone(), c.clone(), b.clone(), d.clone())
        }
        _ => return Err(Error::Shape("mul_le_mul needs two inequalities")),
    };
    let left = divmod::mul_le_right(ac, &b)?; // a*b <= c*b
    let right = order::mul_le_left(bd, &c)?; // c*b <= c*d
    let _ = (a, d);
    order::le_trans(&left, &right)
}

/// `y <= x  |-  y*y <= x*x`: the square does not shrink the order.
///
/// `x = y + d`, so `x*x = (y+d)*(y+d) = y*y + (d*y + (y*d + d*d))` and the gap is
/// the witness. Both cases of the hexagon bound need it, and it is the only place
/// the square of a bound is opened.
pub fn square_monotone(t: &Thm) -> Result<Thm, Error> {
    let (y, _x, d) = match t.concl() {
        Prop::Le(a, b, k) => (a.clone(), b.clone(), k.clone()),
        _ => return Err(Error::Shape("square_monotone needs an inequality")),
    };
    // the bound is `y + d = x`, so the square is opened at `y + d` first and the
    // result is carried to `x*x` along the equation itself
    let at_sum = square_monotone_at(&y, &d)?;
    let eq = mul_congr(&le_elim(t)?, &le_elim(t)?)?; // (y+d)*(y+d) = x*x
    order::le_congr_right(&at_sum, &eq)
}

/// `y*y <= (y+d)*(y+d)`: the square of a sum is the square of the first term plus
/// a gap, and the gap is the witness.
pub fn square_monotone_at(y: &Expr, d: &Expr) -> Result<Thm, Error> {
    let sum = y.clone() + d.clone();
    let (yy, dy, yd, dd) = (
        y.clone() * y.clone(),
        d.clone() * y.clone(),
        y.clone() * d.clone(),
        d.clone() * d.clone(),
    );
    let expand = peano::chain(&[
        peano::distrib_at(&sum, y, d)?,                          // (y+d)*(y+d) = (y+d)*y + (y+d)*d
        add_congr(&peano::mul_distrib_right(y, y, d)?, &peano::mul_distrib_right(d, y, d)?)?,
    ])?;                                                          // = (y*y + d*y) + (y*d + d*d)
    let gap = dy.clone() + (yd.clone() + dd.clone());
    let with_gap = peano::chain(&[
        sym(&peano::add_assoc_at(&yy, &dy, &(yd.clone() + dd.clone()))?)?,
        sym(&expand)?,
    ])?;                                                          // y*y + gap = (y+d)*(y+d)
    le_intro(&yy, &(sum.clone() * sum.clone()), &gap, &with_gap)
}

/// `NormZ(a1, b1, a2, b2, n)`: the norm of the point `(a1 - b1, a2 - b2)`, with the
/// subtraction carried as a pair of naturals rather than as a negative number.
///
/// `x = a1 - b1` and `y = a2 - b2`, and the value is `x*x - x*y + y*y`. Expanded,
/// the positive terms are `a1*a1 + b1*b1 + a2*a2 + b2*b2 + a1*b2 + b1*a2` and the
/// negative ones are `2*a1*b1 + a1*a2 + b1*b2 + 2*a2*b2`, so the value is written
/// the way this tree writes every value it cannot name as a term: one equation
/// between two sums of naturals, `n + negative = positive`. A pair `(a, b)` is the
/// signed coordinate `a - b`, which is the shape the integers already have here,
/// and the two coordinates are a pair of pairs.
pub fn norm_z(a1: &Expr, b1: &Expr, a2: &Expr, b2: &Expr, n: &Expr) -> Prop {
    let positive = (a1.clone() * a1.clone())
        + (b1.clone() * b1.clone())
        + ((a2.clone() * a2.clone()) + (b2.clone() * b2.clone()))
        + ((a1.clone() * b2.clone()) + (b1.clone() * a2.clone()));
    let negative = (Expr::lit(2) * (a1.clone() * b1.clone()))
        + ((a1.clone() * a2.clone()) + (b1.clone() * b2.clone()))
        + (Expr::lit(2) * (a2.clone() * b2.clone()));
    Prop::Eq(n.clone() + negative, positive)
}

/// The norm of a signed point is one value: two naturals that both carry it are
/// equal.
///
/// `n1 + negative = positive` and `n2 + negative = positive` give `n1 + negative =
/// n2 + negative`, and cancelling the common sum is `peano::add_cancel_at`. This is
/// what lets `norm_z` be read as a value rather than as a relation with several
/// answers, which is the same service `norm_nat_unique` does for the unsigned pair.
pub fn norm_z_unique(
    a1: &Expr,
    b1: &Expr,
    a2: &Expr,
    b2: &Expr,
) -> Result<Thm, Error> {
    let (n1, n2) = (Expr::var("n1"), Expr::var("n2"));
    let h1 = assume(norm_z(a1, b1, a2, b2, &n1))?;
    let h2 = assume(norm_z(a1, b1, a2, b2, &n2))?;
    let positive = match h1.concl() {
        Prop::Eq(_, p) => p.clone(),
        _ => return Err(Error::Shape("norm_z_unique needs the norm equation")),
    };
    let negative = match h1.concl() {
        Prop::Eq(l, _) => match l {
            Expr::Add(_, b) => (**b).clone(),
            _ => return Err(Error::Shape("norm_z_unique needs n + negative")),
        },
        _ => return Err(Error::Shape("norm_z_unique needs the norm equation")),
    };
    let chain_eq = peano::chain(&[h1.clone(), sym(&h2)?])?; // n1 + negative = n2 + negative
    let eq = peano::add_cancel_at(&n1, &n2, &negative)?;
    let _ = positive;
    let t = imp_elim(&eq, &chain_eq)?;
    let t = imp_intro(&norm_z(a1, b1, a2, b2, &n2), &t)?;
    let t = imp_intro(&norm_z(a1, b1, a2, b2, &n1), &t)?;
    let t = all_intro("n2", &t)?;
    all_intro("n1", &t)
}

/// `k*k + x*y <= x*x`, where `y + k = x`: the form is at most the square of the
/// larger coordinate.
///
/// The form `x*x - x*y + y*y` is written the way the tree writes it, `k*k + x*y`
/// with `k` the distance between the coordinates. `x*x` is `x*y + x*k`, so the
/// claim is `k*k + x*y <= x*y + x*k`, and that is `k*k <= x*k`, which is `k <= x`
/// with both sides multiplied by `k`. The gap is `x*y - y*y`, which is what the
/// inequality carries and the equation would not.
pub fn form_at_most_square(y: &Expr, k: &Expr) -> Result<Thm, Error> {
    let x = y.clone() + k.clone();
    let (xy, _xk, kk) = (x.clone() * y.clone(), x.clone() * k.clone(), k.clone() * k.clone());
    // k <= x, witness y: k + y = x
    let k_le_x = le_intro(k, &x, y, &peano::add_comm_at(k, y)?)?;
    // k*k <= k*x, then k*x = x*k
    let step = order::mul_le_left(&k_le_x, k)?;
    let kk_le_xk = order::le_congr_right(&step, &peano::mul_comm_at(k, &x)?)?;
    // x*y + k*k <= x*y + x*k
    let with_xy = divmod::add_le_left(&kk_le_xk, &xy)?;
    // x*y + x*k = x*x
    let expand = sym(&peano::distrib_at(&x, y, k)?)?;
    let both = order::le_congr_right(&with_xy, &expand)?;
    // k*k + x*y <= x*x
    order::le_congr_left(&peano::add_comm_at(&kk, &xy)?, &both)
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


/// `forall a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2. ZEq(Lr1, Lr2, Rr1, Rr2)`: the real
/// coordinate of `(x*y)*z` is the real coordinate of `x*(y*z)`.
///
/// The two sides are products of sums of products, so the identity cannot be
/// written out: expanding it at twelve coordinates is killed for memory before the
/// kernel sees the term. `prove::prove` closes it by meeting the two sides in its
/// own normal form, and reports no rewrite chain because they do not meet through
/// a sequence of laws. 131,240 kernel steps, no hypothesis, nothing discharged.
///
/// The `w` coordinate is NOT here: the same call on that axis is killed for memory
/// at every limit tried, (12, 40,000), (8, 4,000) and (4, 600), so the two axes do
/// not cost the same and associativity is half-built. Recorded in the README.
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

    let limits = crate::prove::Limits {
        depth: 8,
        budget: 4_000,
    };
    let goal = Prop::Eq(lr1.clone() + rr2.clone(), rr1.clone() + lr2.clone());
    let proof = match crate::prove::prove(&goal, limits)? {
        Some(proof) => proof,
        None => return Err(Error::Shape("mul_real_is_associative: the search found nothing")),
    };
    let eq = proof.theorem;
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
/// `two_k_le` with its hypothesis in front of it: the one form of the lemma a
/// reader can state without assuming anything.
fn two_k_le_stated() -> Result<Thm, Error> {
    let (v, k, n) = (Expr::var("v"), Expr::var("k"), Expr::var("N"));
    let u = v.clone() + k.clone();
    let hyp = Prop::Le(u.clone() + u.clone(), n.clone(), Expr::var("a"));
    let h = assume(hyp.clone())?;
    imp_intro(&hyp, &two_k_le(&v, &k, &h)?)
}

/// `four_norm_le` with both of its hypotheses in front of it.
fn four_norm_le_stated() -> Result<Thm, Error> {
    let (v, k, n) = (Expr::var("v"), Expr::var("k"), Expr::var("N"));
    let u = v.clone() + k.clone();
    let hu = Prop::Le(u.clone() + u.clone(), n.clone(), Expr::var("a"));
    let hv = Prop::Le(v.clone() + v.clone(), n.clone(), Expr::var("b"));
    let (h_u, h_v) = (assume(hu.clone())?, assume(hv.clone())?);
    let t = four_norm_le(&v, &k, &n, &h_u, &h_v)?;
    imp_intro(&hv, &imp_intro(&hu, &t)?)
}

/// `succ_le_of_le` with its inequality in front of it.
fn succ_le_of_le_stated() -> Result<Thm, Error> {
    let (x, a) = (Expr::var("x"), Expr::var("a"));
    let hyp = Prop::Le(Expr::var("y"), x.clone(), a);
    let h = assume(hyp.clone())?;
    imp_intro(&hyp, &succ_le_of_le(&h)?)
}

/// `three_lt_four` with its positivity in front of it.
fn three_lt_four_stated() -> Result<Thm, Error> {
    let (x, a) = (Expr::var("x"), Expr::var("a"));
    let hyp = Prop::Le(Expr::lit(1), x.clone(), a);
    let h = assume(hyp.clone())?;
    imp_intro(&hyp, &three_lt_four(&x, &h)?)
}

/// `succ_le_inj` with its inequality in front of it.
fn succ_le_inj_stated() -> Result<Thm, Error> {
    let (a, b, k) = (Expr::var("a"), Expr::var("b"), Expr::var("k"));
    let hyp = Prop::Le(
        Expr::Succ(Box::new(a.clone())),
        Expr::Succ(Box::new(b.clone())),
        k,
    );
    let h = assume(hyp.clone())?;
    imp_intro(&hyp, &succ_le_inj(&h)?)
}

/// `four_norm_lt_square` with both of its hypotheses in front of it.
fn four_norm_lt_square_stated() -> Result<Thm, Error> {
    let (n, big_n) = (Expr::var("n"), Expr::var("N"));
    let big = big_n.clone() * big_n.clone();
    let h1 = Prop::Le(
        Expr::lit(4) * n.clone(),
        Expr::lit(3) * big.clone(),
        Expr::var("s"),
    );
    let h2 = Prop::Le(Expr::lit(1), big_n.clone(), Expr::var("p"));
    let (a, b) = (assume(h1.clone())?, assume(h2.clone())?);
    let t = four_norm_lt_square(&n, &big, &a, &b)?;
    imp_intro(&h2, &imp_intro(&h1, &t)?)
}

pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    let (_a1, _a2, _b1, _b2) = (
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
        ("three_plus_one", three_plus_one(&Expr::var("z"))?),
        ("sum_square_at", sum_square_at(&Expr::var("v"), &Expr::var("k"))?),
        ("four_norm", four_norm(&Expr::var("v"), &Expr::var("k"))?),
        ("three_at", three_at(&Expr::var("x"))?),
        ("double_square", double_square(&Expr::var("x"))?),
        ("double_mul", double_mul(&Expr::var("x"), &Expr::var("y"))?),
        ("two_k_le", two_k_le_stated()?),
        ("four_norm_le", four_norm_le_stated()?),
        ("succ_le_of_le", succ_le_of_le_stated()?),
        ("not_succ_le_self", not_succ_le_self_stated()?),
        ("three_lt_four", three_lt_four_stated()?),
        ("succ_le_inj", succ_le_inj_stated()?),
        ("four_norm_lt_square", four_norm_lt_square_stated()?),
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
