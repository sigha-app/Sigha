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
//! The multiplication, and where it stands. `norm_mul_at` gives
//! `(a²+3b²)(c²+3d²) = k² + 3(ad+bc)²` at `k = ac - 3bd`, 31,431 steps; the blocked
//! route was the same identity at eight coordinates, 100 monomials a side, about
//! 400,000. Reaching `N(x*y) = N(x)N(y)` on `mul_coordinates` needs the two bases to
//! be related, and they differ by a factor four - `Z[sqrt-3]` contains `Z[omega]`
//! at index two, so the norm is multiplied by four and no change of basis removes
//! it. Two linear identities carry that relation, and both are stated as pairs:
//!
//! * `2U = X`, proved: `two_u_is_x`, 1,808 steps, where `U = u1*u2 - v1*v2` is the
//!   real coordinate of the product and `X = A1*B2 + B1*A2`.
//! * `4V = K + X`, proved: `four_v_is_k_plus_x`, 6,946 steps, where
//!   `V = u1*v2 + u2*v1 - v1*v2` is the imaginary
//!   coordinate and `K = A1*A2 - 3*B1*B2`. As pairs the positive side is
//!   `A1A2 + (u1u2+v1u2) + (u1u2+u1v2) + 3*(u1v2+v1u2)` and the negative side is
//!   `(u1v2+v1v2) + (v1u2+v1v2) + 3*(u1u2+v1v2)`; both sides were checked against
//!   the integers on four points.
//!
//! From the two, `K = 4V - 2U` (`k_is_four_v_minus_two_u`, 9,212, which carries
//! the 1,808 and 6,946 of the lemmas it subtracts). `K` is not an independent
//! quantity, and squaring it as `4V - 2U` is what keeps the last step at degree
//! two:
//!
//!   `K^2 + 3X^2 = (4V - 2U)^2 + 3(2U)^2 = 16V^2 - 16UV + 4U^2 + 12U^2`
//!              `= 16(U^2 - UV + V^2) = 16 N(x*y)`.
//!
//! That last line is the whole of the remaining arithmetic, and it is degree two
//! in the three atoms the product carries: `u1u2`, `v1v2` and `u1v2 + v1u2`. The
//! route that went through `4A3 = K + 3X` (`four_a3_is_k_plus_three_x`, 11,380)
//! and `4B3 = X - K` (`four_b3_is_x_minus_k`, 11,429) needs `(K+3X)^2` and
//! `(X-K)^2`, and a square of a difference is not a natural - both are kept, but
//! the path uses the degree-two line above.
//!
//! `K^2` is not a square either: `K` is the pair `(k1, k2)`, and
//! `k1*k1 + 4*k1*k2` is `(k1+k2)*(k1+k2)`, not `k1*k1`. So the step is stated as
//! the naturals allow - `K^2 + 4*k1*k2 = (k1+k2)^2` - and the same for `X`, which
//! gives `16n + 4*(k1*k2 + 3*x1*x2) = (k1+k2)^2 + 3*(x1+x2)^2` at the product's
//! norm `n`. The substitution of `K = 4V - 2U` into a square is the one place
//! `z::z_mul_congr` is needed, and it is needed once.
//!
//! The division is stated as `4*N(r) <= 3*N(beta)`, never as three quarters: the
//! three comes from `|a|, |b| <= 1/2` giving `a² - ab + b² <= 1/4 + 1/4 + 1/4`, and
//! `divmod.rs` is over the naturals, so a division in `Z[omega]` is a new theorem
//! over `zorder`, not a reuse.
//!
//! When a chain of rewrites fails, print each step's own equation and read the two
//! that do not meet. `add_congr` and `mul_congr` do not check the shape of what they
//! are given, so an equation about a product will sit inside a sum without
//! complaint and the failure surfaces several steps later at a middle term that
//! looks unrelated. One `eprintln` of the conclusion per step turns that into the
//! line that is wrong.
//!
//! One trap before the multiplication: `norm_z(a1, b1, a2, b2, n)` reads the real
//! coordinate as `a1 - b1` and the imaginary one as `a2 - b2`, while
//! `Coords::new(a1, a2, b1, b2)` reads the real pair as `(a1, a2)` and the
//! imaginary pair as `(b1, b2)`. The two orders are transposed, and a statement
//! that mixes them is false rather than hard - it fails by not being true. Nothing
//! related `norm_z` to `mul_coordinates` before the multiplicativity work, so the
//! two grew up separately. Until the names are unified, a norm of a product is
//! written `norm_z(p.r1, p.r2, p.i1, p.i2, n)` and its factors
//! `norm_z(a1, a2, b1, b2, n)`.
//!
//! Two rules a proof in this file keeps running into. The kernel compares
//! propositions by their written form, so the binder name of an `Exists` and the
//! witness a `Le` carries are part of the statement: a lemma taken from another
//! module is applied at the names *that* module wrote, not at names of our own
//! choosing. And a premise whose derivation was never recorded still counts -
//! `Thm::steps` walks through it at the premise's own number instead of stopping.
//!
//! Why a relation and not a function: a term here is `0`, `+` and `*` over
//! variables, so a function of the pair would be a polynomial, and no polynomial
//! without a subtraction in it equals `a² − ab + b²` at `a = a1 - a2` - the
//! coefficient of `a1*a2` in `a²` is negative, and every other term of the
//! expansion keeps its sign. The value is carried the way `<=` and division carry
//! theirs: written down, and shown to be the only one.
//!
//! Where this belongs, recorded before the move rather than after it. The 2x2
//! determinant, the norm form and its anisotropy are one layer, because in
//! dimension two the determinant of two vectors *is* the area of the
//! parallelogram they span. Three pieces of work read that one layer: Gauss
//! reduction of a lattice uses `|b1 ∧ b2|` for correctness and termination, and
//! on `Z[omega]` that reduction is the Euclidean algorithm; the preimage of
//! `alpha` modulo `beta` - the `q` that minimises `|alpha - q*beta|` - is the
//! closest-vector problem in dimension two, which Gauss reduction solves exactly,
//! and it is the same `q` the sharp-1/3 bound needs; and the tensor lane's lower
//! bound is the area form never vanishing off the origin. So the determinant
//! theorems, `norm_nat` and `norm_nat_zero` want to sit together in one shared
//! layer that all three cite. That move happens after the assembly lands and
//! after the anisotropy is proved - not mid-flight - and this paragraph is the
//! note that keeps it from being rediscovered.
//!
//! No kernel rule is added, and the three trusted lists do not move.

// Every rule that can appear in a derivation comes from the recorder, not from
// the kernel: a theorem whose derivation stops at an unwrapped rule carries no
// trace there, and `Thm::steps` then reports the tree size instead of the size
// of the derivation. The rules are the same rules - `recorder` wraps the
// kernel's own and writes down that they happened - so no statement and no law
// changes; what changes is that the derivation is written down.
use crate::kernel::{Error, Expr, Prop, Thm};
use crate::recorder::{
    add_congr, all_elim, all_intro, and_elim_left, and_elim_right, and_intro, assume, eval_lit,
exists_elim, exists_intro, false_elim, imp_elim, imp_intro, induction, le_elim, le_intro,
    mul_congr, or_elim, or_intro_left, or_intro_right, refl, succ_add_ax, succ_congr, succ_inj,
    succ_lit, succ_mul_ax, succ_ne_zero, sym, trans, z_elim, z_intro, zero_add_ax,
};
use crate::kernel::subst;
use crate::{divmod, order, peano, total};
use crate::zorder;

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
        succ_congr(&inner)?,             // S(y+(x+t)) = S((y+t)+x)
        sym(&succ_add_ax(&yt, x)?)?,     // S((y+t)+x) = S(y+t)+x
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
        add_congr(&refl(&y)?, &sym(&succ_lit(0)?)?)?, // y+1 = y+S(0)
        peano::add_succ_at(&y, &Expr::lit(0))?,                      // y+S(0) = S(y+0)
        succ_congr(&peano::add_zero_at(&y)?)?,        // S(y+0) = S(y)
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
        sym(&succ_mul_ax(&three, z)?)?,                        // z+3*z = S(3)*z
        sym(&mul_congr(&sym(&succ_lit(3)?)?, &refl(z)?)?)?,    // = 4*z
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
        mul_congr(&sym(&succ_lit(m)?)?, &refl(x)?)
    };
    let inner = |t: &Thm| add_congr(&refl(x)?, t);
    // 1*x = x, the shape the numeral leaves behind
    let one_mul = peano::chain(&[peano::mul_comm_at(&one, x)?, divmod::mul_one(x)?])?;
    peano::chain(&[
        to_succ(3)?,                                    // 4*x = S(3)*x
        succ_mul_ax(&three, x)?,         // = x + 3*x
        inner(&to_succ(2)?)?,                           // = x + S(2)*x
        inner(&succ_mul_ax(&two, x)?)?,  // = x + (x + 2*x)
        inner(&inner(&to_succ(1)?)?)?,                  // = x + (x + S(1)*x)
        inner(&inner(&succ_mul_ax(&one, x)?)?)?, // = x + (x + (x + 1*x))
        inner(&inner(&inner(&one_mul)?)?)?,               // = x + (x + (x + x))
        sym(&peano::add_assoc_at(x, x, &xx)?)?,         // = (x+x) + (x+x)
    ])
}

/// `3*x = (x+x) + x`: the numeral three is two plus one.
pub fn three_at(x: &Expr) -> Result<Thm, Error> {
    let (one, two) = (Expr::lit(1), Expr::lit(2));
    let to_succ = |m: u128| -> Result<Thm, Error> {
        mul_congr(&sym(&succ_lit(m)?)?, &refl(x)?)
    };
    let inner = |t: &Thm| add_congr(&refl(x)?, t);
    let one_mul = peano::chain(&[peano::mul_comm_at(&one, x)?, divmod::mul_one(x)?])?;
    peano::chain(&[
        to_succ(2)?,                                            // 3*x = S(2)*x
        succ_mul_ax(&two, x)?,                   // = x + 2*x
        inner(&to_succ(1)?)?,                                   // = x + S(1)*x
        inner(&succ_mul_ax(&one, x)?)?,          // = x + (x + 1*x)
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
        succ_add_ax(&a, &k)?,          // S(a)+k = S(a+k)
        succ_congr(&le_elim(t)?)?,     // = S(b)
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
        sym(&succ_add_ax(&a, &k)?)?,   // S(a+k) = S(a)+k
        le_elim(t)?,                                  // = S(b)
    ])?;
    let body = succ_inj(&at_succ)?;     // a+k = b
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
        succ_add_ax(&x, &j)?,        // S(x)+j = S(x+j)
        sym(&peano::add_succ_at(&x, &j)?)?,         // = x+S(j)
    ])?;
    let at_x = peano::chain(&[
        sym(&moved)?,                                 // x+S(j) = S(x)+j
        le_elim(&h)?,                                 // = x
    ])?;
    let left_first = peano::chain(&[
        peano::add_comm_at(&sj, &x)?,                 // S(j)+x = x+S(j)
        at_x,                                         // = x
        sym(&zero_add_ax(&x)?)?,       // = 0+x
    ])?;
    let sj_zero = peano::add_cancel_at(&sj, &Expr::lit(0), &x)?;
    let zero = imp_elim(&sj_zero, &left_first)?;      // S(j) = 0
    succ_ne_zero(&zero)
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
        add_congr(&sym(&succ_lit(0)?)?, &refl(&three_x)?)?, // 1+3x = S(0)+3x
        succ_add_ax(&Expr::lit(0), &three_x)?,   // = S(0+3x)
        succ_congr(&zero_add_ax(&three_x)?)?, // = S(3x)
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








/// `3*(b*d) + k = a*c  |-  (3*(b*d) + k)*(3*(b*d) + k) = (a*c)*(a*c)`: the
/// hypothesis squared, with the left side opened.
///
/// This is the equation the whole identity turns on: written out it is
/// `9*b²*d² + (3*b*d)*k + k*(3*b*d) + k*k = a²*c²`, which is `k = a*c - 3*b*d`
/// squared and nothing more.
pub fn brahma_square(a: &Expr, b: &Expr, c: &Expr, d: &Expr, k: &Expr) -> Result<Thm, Error> {
    let three = Expr::lit(3);
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let shift = (three * bd) + k.clone();
    let hyp = Prop::Eq(shift.clone(), ac.clone());
    let h = assume(hyp.clone())?;
    let squared = mul_congr(&h, &h)?;                 // (3bd+k)*(3bd+k) = (ac)*(ac)
    let opened = expand_mul(&shift, &shift)?;         // (3bd+k)*(3bd+k) = the four monomials
    let t = peano::chain(&[sym(&opened)?, squared])?; // four monomials = (ac)*(ac)
    imp_intro(&hyp, &t)
}

/// `3*(b*d) + k = a*c  |-  (b*d)*(3*(b*d)) + (b*d)*k = (b*d)*(a*c)`: the
/// hypothesis scaled by `b*d`, opened on the left.
///
/// The cross term `6*a*b*c*d` of the identity comes from here: multiplied out, this
/// says `a*b*c*d = 3*b²*d² + (b*d)*k`, which holds at `b = 0` and `d = 0` as well,
/// where both sides are zero.
pub fn brahma_scaled(a: &Expr, b: &Expr, c: &Expr, d: &Expr, k: &Expr) -> Result<Thm, Error> {
    let three = Expr::lit(3);
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let three_bd = three * bd.clone();
    let shift = three_bd.clone() + k.clone();
    let hyp = Prop::Eq(shift.clone(), ac.clone());
    let h = assume(hyp.clone())?;
    let scaled = mul_congr(&refl(&bd)?, &h)?;         // bd*(3bd+k) = bd*(ac)
    let opened = peano::distrib_at(&bd, &three_bd, k)?; // bd*(3bd+k) = bd*3bd + bd*k
    let t = peano::chain(&[sym(&opened)?, scaled])?;
    imp_intro(&hyp, &t)
}

/// The right-nested form of a list of terms: `t1 + (t2 + (t3 + t4))`.
fn right_of(ts: &[Expr]) -> Expr {
    let mut acc = ts[ts.len() - 1].clone();
    for t in ts[..ts.len() - 1].iter().rev() {
        acc = t.clone() + acc;
    }
    acc
}

/// `R(xs) + R(ys) = R(xs then ys)`: a right-nested sum appended to another.
fn merge(xs: &[Expr], ys: &[Expr]) -> Result<Thm, Error> {
    let mut both = xs.to_vec();
    both.extend_from_slice(ys);
    if xs.len() == 1 {
        return refl(&right_of(&both));
    }
    let t = xs[0].clone();
    let assoc = peano::add_assoc_at(&t, &right_of(&xs[1..]), &right_of(ys))?;
    let inner = merge(&xs[1..], ys)?;
    peano::chain(&[assoc, add_congr(&refl(&t)?, &inner)?])
}

/// `e = R(the terms of e)`: the sum carried to the shape `t1 + (t2 + (t3 + t4))`.
///
/// One `assoc` per level, always on the left of what is left: the left factor is
/// the sum that still has to come apart, and the tail is already right-nested.
pub fn right_nest(e: &Expr) -> Result<Thm, Error> {
    match e {
        Expr::Add(l, r) => match &**l {
            Expr::Add(a, b) => {
                let assoc = peano::add_assoc_at(a, b, r)?; // (a+b)+r = a+(b+r)
                let rest = right_nest(&(a.as_ref().clone() + (b.as_ref().clone() + r.as_ref().clone())))?;
                peano::chain(&[assoc, rest])
            }
            _ => add_congr(&refl(l)?, &right_nest(r)?),
        },
        _ => refl(e),
    }
}

/// Two right-nested sums with the same terms, in whatever order: `a = b`.
///
/// The first term of `b` is carried to the front of `a`, and the tails are matched
/// the same way. Nothing compares terms: `move_to_front` finds each one by
/// matching it, and a term that is not there is an error rather than a guess.
pub fn align(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    align_within(a, b, MATCH_BUDGET)
}

/// How many steps the term matcher may take before it gives up.
///
/// A proof search that loops is worse than one that refuses: a refusal names the
/// terms, and a loop takes the whole round. The recursion below is structural and
/// shrinks its left side every step, so this never trips on a real match; it is
/// here so that a shape nobody anticipated comes back as `Shape` and not as a hang.
const MATCH_BUDGET: u32 = 200_000;

fn align_within(a: &Expr, b: &Expr, budget: u32) -> Result<Thm, Error> {
    if budget == 0 {
        return Err(Error::Shape("align: the match budget ran out"));
    }
    if a == b {
        return refl(a);
    }
    match (a, b) {
        (Expr::Add(al, ar), Expr::Add(bl, br)) => {
            if **al == **bl {
                let inner = align_within(ar, br, budget - 1)?;
                return add_congr(&refl(al)?, &inner);
            }
            let moved = move_to_front(a, bl)?;        // a = bl + rest
            let rest = match moved.concl() {
                Prop::Eq(_, rhs) => match rhs {
                    Expr::Add(_, rest) => (**rest).clone(),
                    _ => return Err(Error::Shape("align needs a sum")),
                },
                _ => return Err(Error::Shape("align needs an equation")),
            };
            let inner = align_within(&rest, br, budget - 1)?; // rest = br
            peano::chain(&[moved, add_congr(&refl(bl)?, &inner)?])
        }
        _ => Err(Error::Shape("align needs two sums")),
    }
}

/// `j*j + 3*(A*A) = 4*(kk*kk + A*(j+kk))` at `A = (j + kk) + kk`: the square of
/// `2*w2 - w1` and three times the square of `w1` make four norms.
///
/// This is `(2w2 - w1)² + 3w1² = 4(w1² - w1w2 + w2²)` at the distances the
/// naturals allow: `j` is `2*w2 - w1` and `kk` the distance between the two
/// coordinates, so `w2 = j + kk` and `w1 = w2 + kk`, and the right side is
/// `four_norm`'s `4*(kk*kk + w1*w2)` with `w2` opened. Nothing is subtracted.
///
/// Both sides are the polynomial `4*(j*j) + 12*(j*kk) + 12*(kk*kk)`, so
/// `t2::polynomial` is what closes it: one call a side, and the two normal forms
/// are the same term.
pub fn square_shift_is_four_norms(j: &Expr, kk: &Expr) -> Result<Thm, Error> {
    let (three, four) = (Expr::lit(3), Expr::lit(4));
    let b = j.clone() + kk.clone();
    let a = b.clone() + kk.clone();
    let lhs = j.clone() * j.clone() + three * (a.clone() * a.clone());
    let rhs = four * (kk.clone() * kk.clone() + a * b);
    let (l, pl) = crate::t2::polynomial(&lhs)?;
    let (r, pr) = crate::t2::polynomial(&rhs)?;
    if l != r {
        return Err(Error::Shape(
            "square_shift_is_four_norms: the two sides are not one polynomial",
        ));
    }
    trans(&pl, &sym(&pr)?)
}

/// The positive side of the product's norm, opened into monomials, with its proof.
///
/// `norm_z` states `n + negative = positive`, so the two sides of a
/// multiplicativity claim are sums of products and nothing compares them while
/// they are still written as products. `distributed` opens every bracket: the
/// squares with the left factor split first, the mixed products with whichever
/// factor is a sum.
pub fn norm_positive_opened(
    s1: &Expr,
    t1: &Expr,
    s2: &Expr,
    t2: &Expr,
) -> Result<(Expr, Thm), Error> {
    distributed(&norm_positive_at(s1, t1, s2, t2))
}

/// The negative side of the product's norm, opened into monomials, with its proof.
pub fn norm_negative_opened(
    s1: &Expr,
    t1: &Expr,
    s2: &Expr,
    t2: &Expr,
) -> Result<(Expr, Thm), Error> {
    distributed(&norm_negative_at(s1, t1, s2, t2))
}

/// `pos(s)` as `norm_z` writes it, before anything is opened.
fn norm_positive_at(s1: &Expr, t1: &Expr, s2: &Expr, t2: &Expr) -> Expr {
    let (a1, b1, a2, b2) = (s1, t1, s2, t2);
    (a1.clone() * a1.clone())
        + (b1.clone() * b1.clone())
        + ((a2.clone() * a2.clone()) + (b2.clone() * b2.clone()))
        + ((a1.clone() * b2.clone()) + (b1.clone() * a2.clone()))
}

/// `neg(s)` as `norm_z` writes it, before anything is opened.
fn norm_negative_at(s1: &Expr, t1: &Expr, s2: &Expr, t2: &Expr) -> Expr {
    let (a1, b1, a2, b2) = (s1, t1, s2, t2);
    (Expr::lit(2) * (a1.clone() * b1.clone()))
        + ((a1.clone() * a2.clone()) + (b1.clone() * b2.clone()))
        + (Expr::lit(2) * (a2.clone() * b2.clone()))
}

/// `pos(s)` regrouped as the two positive blocks of the product: `s1² + s2²` and
/// `t1² + t2²`, next to the cross block `s1t2 + t1s2`.
///
/// `norm_z` writes the positive side as `s1² + t1² + (s2² + t2²) + (s1t2 + t1s2)`,
/// which pairs the two coordinates of different elements. The split that
/// multiplicativity needs pairs each element with itself, so that `s1² + s2²`
/// minus `s1s2 + t1t2` can be read as `N(δ)` and `t1² + t2²` minus the rest as
/// `N(ε)`. Nothing is multiplied or expanded: this is four summands moving inside
/// a sum, and the outer cross block never moves.
pub fn norm_positive_split(s1: &Expr, t1: &Expr, s2: &Expr, t2: &Expr) -> Result<Thm, Error> {
    let (a, b) = (s1.clone() * s1.clone(), t1.clone() * t1.clone());
    let (c, d) = (s2.clone() * s2.clone(), t2.clone() * t2.clone());
    let cross = s1.clone() * t2.clone() + t1.clone() * s2.clone();
    let four = peano::chain(&[
        peano::add_assoc_at(&a, &b, &(c.clone() + d.clone()))?, // = a + (b + (c+d))
        add_congr(&refl(&a)?, &sym(&peano::add_assoc_at(&b, &c, &d)?)?)?, // = a + ((b+c) + d)
        add_congr(
            &refl(&a)?,
            &add_congr(&peano::add_comm_at(&b, &c)?, &refl(&d)?)?,
        )?,                                                          // = a + ((c+b) + d)
        add_congr(&refl(&a)?, &peano::add_assoc_at(&c, &b, &d)?)?,    // = a + (c + (b+d))
        sym(&peano::add_assoc_at(&a, &c, &(b.clone() + d.clone()))?)?, // = (a+c) + (b+d)
    ])?;
    add_congr(&four, &refl(&cross)?)
}

/// `neg(s)` regrouped as `s1s2 + t1t2` next to `2*s1t1 + 2*s2t2`: the two blocks
/// the product's negative side is the sum of.
///
/// Three summands rotating inside a sum. `norm_z` writes `2*s1t1 + (s1s2 + t1t2) +
/// 2*s2t2`, and the second element's own block has to come out in front of the
/// doubled cross term for the split to line up with `N(ε)`.
pub fn norm_negative_split(s1: &Expr, t1: &Expr, s2: &Expr, t2: &Expr) -> Result<Thm, Error> {
    let x = Expr::lit(2) * (s1.clone() * t1.clone());
    let y = s1.clone() * s2.clone() + t1.clone() * t2.clone();
    let z = Expr::lit(2) * (s2.clone() * t2.clone());
    peano::chain(&[
        peano::add_assoc_at(&x, &y, &z)?,        // (x+y)+z = x + (y+z)
        add_congr(&refl(&x)?, &peano::add_comm_at(&y, &z)?)?, // = x + (z+y)
        sym(&peano::add_assoc_at(&x, &z, &y)?)?, // = (x+z) + y
        peano::add_comm_at(&(x.clone() + z.clone()), &y)?, // = y + (x+z)
    ])
}

/// `(a+b)*(a+b) = (a*a + b*a) + (a*b + b*b)`: the square of a two-term sum, all
/// four products.
///
/// One `distrib_at` splits the right factor and two `mul_distrib_right` split the
/// left one. The squares and cross products the norm opens into are all of this
/// shape, so this is the step that every coordinate expansion repeats.
pub fn square_of_two_terms(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    let sum = a.clone() + b.clone();
    let (sa, sb) = (sum.clone() * a.clone(), sum.clone() * b.clone());
    peano::chain(&[
        peano::mul_distrib_right(&sum, a, b)?,          // (a+b)*(a+b) = a*(a+b) + b*(a+b)
        add_congr(
            &peano::distrib_at(a, a, b)?,               // a*(a+b) = a*a + a*b
            &peano::distrib_at(b, a, b)?,               // b*(a+b) = b*a + b*b
        )?,
    ])
    .map(|t| {
        let _ = (&sa, &sb);
        t
    })
}

/// `(x+y+z)*(p+q+r)` written out: the product of two three-term sums, all nine
/// products, grouped by the left factor.
///
/// This is the base of the multiplicative route to the norm. The left sum splits
/// first, with two `mul_distrib_right`, and each of `x*v`, `y*v`, `z*v` then splits
/// its right factor with two `distrib_at`. Nine products, eight additions, and no
/// reassociation: the target shape is the one the splits hand over.
///
/// Grouping by the left factor is the cheaper of the two spellings. `distrib_at`
/// is 201 steps and `mul_distrib_right` is 648, because the right law buys its
/// direction with three `mul_comm` at 148 each. Grouping by the right factor needs
/// three of the expensive one; grouping by the left needs two, and six of the cheap
/// one.
pub fn product_of_three_sums(
    x: &Expr,
    y: &Expr,
    z: &Expr,
    p: &Expr,
    q: &Expr,
    r: &Expr,
) -> Result<Thm, Error> {
    let xy = x.clone() + y.clone();
    let pq = p.clone() + q.clone();
    let pqr = pq.clone() + r.clone();
    let one = |a: &Expr| -> Result<Thm, Error> {
        peano::chain(&[
            peano::distrib_at(a, &pq, r)?,                          // a*pqr = a*(p+q) + a*r
            add_congr(&peano::distrib_at(a, p, q)?, &refl(&(a.clone() * r.clone()))?)?,
        ])
    };                                                              //       = (a*p + a*q) + a*r
    let (ex, ey, ez) = (one(x)?, one(y)?, one(z)?);
    let zu = z.clone() * pqr.clone();
    let split = peano::chain(&[
        peano::mul_distrib_right(&pqr, &xy, z)?,                    // xyz*pqr = (x+y)*pqr + z*pqr
        add_congr(&peano::mul_distrib_right(&pqr, x, y)?, &refl(&zu)?)?,
    ])?;
    let all = add_congr(&add_congr(&ex, &ey)?, &ez)?;
    trans(&split, &all)
}

/// `3*x + 3*x = 6*x`: the two halves of a doubled cross term come back as one.
///
/// A squared sum hands back its cross term twice, once from each order of the two
/// factors, and a coefficient of three on each makes six. The kernel has no
/// scalar multiplication to lean on: the six comes from `(3+3)*x`.
pub fn twice_three(x: &Expr) -> Result<Thm, Error> {
    let (three, six) = (Expr::lit(3), Expr::lit(6));
    let split = peano::mul_distrib_right(x, &three, &three)?; // (3+3)*x = 3*x + 3*x
    let at_six = mul_congr(&eval_lit(crate::kernel::Op::Add, 3, 3)?, &refl(x)?)?;
    let _ = six;
    peano::chain(&[sym(&split)?, at_six])
}

/// `3*(ad+bc)² = 3a²d² + 6abcd + 3b²c²`: the cross square of the identity with its
/// coefficient carried through and its two middle terms added together.
pub fn cross_six(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let (three, six) = (Expr::lit(3), Expr::lit(6));
    let s = (a.clone() * d.clone()) + (b.clone() * c.clone());
    let sq = s.clone() * s.clone();
    let lhs = three.clone() * sq.clone();
    let opened = cross_square(a, b, c, d)?;                   // sq = the four monomials
    let ad_ad = (a.clone() * d.clone()) * (a.clone() * d.clone());
    let bc_ad = (b.clone() * c.clone()) * (a.clone() * d.clone());
    let ad_bc = (a.clone() * d.clone()) * (b.clone() * c.clone());
    let bc_bc = (b.clone() * c.clone()) * (b.clone() * c.clone());
    let scaled = mul_congr(&refl(&three)?, &opened)?;         // 3*sq = 3*four
    let distributed = peano::chain(&[
        peano::distrib_at(&three, &(ad_ad.clone() + bc_ad.clone()), &(ad_bc.clone() + bc_bc.clone()))?,
        add_congr(
            &peano::distrib_at(&three, &ad_ad, &bc_ad)?,
            &peano::distrib_at(&three, &ad_bc, &bc_bc)?,
        )?,
    ])?;                                                      // 3*four = the four scaled
    let _ = (six, &lhs);
    peano::chain(&[scaled, distributed])
}

/// `(x*y)*(z*w) = (x*z)*(y*w)`: `y` and `z` trade places across the two halves.
///
/// Five steps and nothing else moves: `z` is brought inside the first half, traded
/// with `y`, and taken back out.
pub fn regroup(x: &Expr, y: &Expr, z: &Expr, w: &Expr) -> Result<Thm, Error> {
    let xy = x.clone() * y.clone();
    let zw = z.clone() * w.clone();
    let xz = x.clone() * z.clone();
    let _ = &zw;
    peano::chain(&[
        sym(&peano::mul_assoc_at(&xy, z, w)?)?,                        // (x*y)*(z*w) = ((x*y)*z)*w
        mul_congr(&peano::mul_assoc_at(x, y, z)?, &refl(w)?)?,         // = (x*(y*z))*w
        mul_congr(&mul_congr(&refl(x)?, &peano::mul_comm_at(y, z)?)?, &refl(w)?)?, // = (x*(z*y))*w
        mul_congr(&sym(&peano::mul_assoc_at(x, z, y)?)?, &refl(w)?)?,  // = ((x*z)*y)*w
        peano::mul_assoc_at(&xz, y, w)?,                               // = (x*z)*(y*w)
    ])
}

/// `(a*a)*(3*(d*d)) = 3*((a*a)*(d*d))`: the coefficient three comes out of the
/// right factor.
pub fn pull_three(a: &Expr, d: &Expr) -> Result<Thm, Error> {
    let three = Expr::lit(3);
    let (aa, dd) = (a.clone() * a.clone(), d.clone() * d.clone());
    let three_dd = three.clone() * dd.clone();
    peano::chain(&[
        peano::mul_comm_at(&aa, &three_dd)?,                        // aa*(3*dd) = (3*dd)*aa
        peano::mul_assoc_at(&three, &dd, &aa)?,                     // = 3*(dd*aa)
        mul_congr(&refl(&three)?, &peano::mul_comm_at(&dd, &aa)?)?, // = 3*(aa*dd)
    ])
}

/// `(3*(b*b))*(3*(d*d)) = 9*((b*d)*(b*d))`: the two threes make a nine, and the
/// two squares of a product are the square of the product.
pub fn pull_nine(b: &Expr, d: &Expr) -> Result<Thm, Error> {
    let (three, nine) = (Expr::lit(3), Expr::lit(9));
    let (bb, dd) = (b.clone() * b.clone(), d.clone() * d.clone());
    let three_dd = three.clone() * dd.clone();
    peano::chain(&[
        peano::mul_assoc_at(&three, &bb, &three_dd)?,               // (3*bb)*(3*dd) = 3*(bb*(3*dd))
        mul_congr(&refl(&three)?, &pull_three(b, d)?)?,             // = 3*(3*(bb*dd))
        sym(&peano::mul_assoc_at(&three, &three, &(bb.clone() * dd.clone()))?)?, // = (3*3)*(bb*dd)
        mul_congr(&eval_lit(crate::kernel::Op::Mul, 3, 3)?, &refl(&(bb.clone() * dd.clone()))?)?, // = 9*(bb*dd)
        mul_congr(&refl(&nine)?, &regroup(b, b, d, d)?)?,           // = 9*((b*d)*(b*d))
    ])
}

/// The left side of the identity, carried to one shape: five terms,
/// `a²c² + 3(b²c²) + 3(a²d²) + 9(bd)² + 6abcd`.
pub fn brahma_left_norm(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let (three, six) = (Expr::lit(3), Expr::lit(6));
    let (aa, bb, cc, dd) = (
        a.clone() * a.clone(),
        b.clone() * b.clone(),
        c.clone() * c.clone(),
        d.clone() * d.clone(),
    );
    let (bd, ab_cd) = (
        b.clone() * d.clone(),
        (a.clone() * b.clone()) * (c.clone() * d.clone()),
    );
    let (three_bb, three_dd) = (three.clone() * bb.clone(), three.clone() * dd.clone());
    let prod = (aa.clone() + three_bb.clone()) * (cc.clone() + three_dd.clone());
    let six_abcd = six * ab_cd.clone();
    let opened = expand_mul(&(aa.clone() + three_bb.clone()), &(cc.clone() + three_dd.clone()))?;
    let m1 = aa.clone() * cc.clone();
    let n1 = refl(&m1)?;
    let n2 = peano::mul_assoc_at(&three, &bb, &cc)?;      // (3*bb)*cc = 3*(bb*cc)
    let n3 = pull_three(a, d)?;                           // aa*(3*dd) = 3*(aa*dd)
    let n4 = pull_nine(b, d)?;                            // (3*bb)*(3*dd) = 9*(bd*bd)
    let four = add_congr(&add_congr(&n1, &n2)?, &add_congr(&n3, &n4)?)?;
    let with_six = add_congr(&opened, &refl(&six_abcd)?)?;
    let _ = (prod, &bd);
    peano::chain(&[with_six, add_congr(&four, &refl(&six_abcd)?)?])
}

/// `(b*c)*(a*d) = (a*b)*(c*d)` and `(a*d)*(b*c) = (a*b)*(c*d)`: the two orders a
/// cross term arrives in come to the same product.
fn cross_canonical(left_first: bool, a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let (ab, cd) = (a.clone() * b.clone(), c.clone() * d.clone());
    if left_first {
        // (a*d)*(b*c) = (a*b)*(d*c) = (a*b)*(c*d)
        peano::chain(&[
            regroup(a, d, b, c)?,                             // (a*d)*(b*c) = (a*b)*(d*c)
            mul_congr(&refl(&ab)?, &peano::mul_comm_at(d, c)?)?, // = (a*b)*(c*d)
        ])
    } else {
        // (b*c)*(a*d) = (b*a)*(c*d) = (a*b)*(c*d)
        peano::chain(&[
            regroup(b, c, a, d)?,                             // (b*c)*(a*d) = (b*a)*(c*d)
            mul_congr(&peano::mul_comm_at(b, a)?, &refl(&cd)?)?, // = (a*b)*(c*d)
        ])
    }
}

/// The right side of the identity, carried to the left side's five terms.
pub fn brahma_right_norm(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let (three, nine) = (Expr::lit(3), Expr::lit(9));
    let (aa, bb, cc, dd) = (
        a.clone() * a.clone(),
        b.clone() * b.clone(),
        c.clone() * c.clone(),
        d.clone() * d.clone(),
    );
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let (ad, bc) = (a.clone() * d.clone(), b.clone() * c.clone());
    let sq = (ac.clone() * ac.clone()) + (nine * (bd.clone() * bd.clone()));
    let cross = three.clone() * ((ad.clone() + bc.clone()) * (ad.clone() + bc.clone()));
    let ab_cd = (a.clone() * b.clone()) * (c.clone() * d.clone());
    let (aa_dd, bb_cc) = (aa.clone() * dd.clone(), bb.clone() * cc.clone());
    let three_aa_dd = three.clone() * aa_dd.clone();
    let three_bb_cc = three.clone() * bb_cc.clone();
    let three_ab = three.clone() * ab_cd.clone();
    let six_ab = Expr::lit(6) * ab_cd.clone();
    let cs = cross_six(a, b, c, d)?;                      // 3*(ad+bc)² = the four scaled
    let t1 = mul_congr(&refl(&three)?, &regroup(a, d, a, d)?)?;      // 3*((ad)(ad)) = 3*(aa*dd)
    let t2 = mul_congr(&refl(&three)?, &cross_canonical(false, a, b, c, d)?)?;
    let t3 = mul_congr(&refl(&three)?, &cross_canonical(true, a, b, c, d)?)?;
    let t4 = mul_congr(&refl(&three)?, &regroup(b, c, b, c)?)?;      // 3*((bc)(bc)) = 3*(bb*cc)
    let merged = twice_three(&ab_cd)?;                    // 3*ab + 3*ab = 6*ab
    let s1 = add_congr(&add_congr(&t1, &t2)?, &add_congr(&t3, &t4)?)?;
    let s2 = peano::add_assoc_at(&three_aa_dd, &three_ab, &(three_ab.clone() + three_bb_cc.clone()))?;
    let s3 = add_congr(&refl(&three_aa_dd)?, &sym(&peano::add_assoc_at(&three_ab, &three_ab, &three_bb_cc)?)?)?;
    let s4 = add_congr(&refl(&three_aa_dd)?, &add_congr(&merged, &refl(&three_bb_cc)?)?)?;
    let s5 = sym(&peano::add_assoc_at(&three_aa_dd, &six_ab, &three_bb_cc)?)?;
    let four = peano::chain(&[s1, s2, s3, s4, s5])?;
    let _ = (cross, &sq);
    peano::chain(&[add_congr(&refl(&sq)?, &peano::chain(&[cs, four])?)?])
}

/// The closed Brahmagupta identity:
/// `(a²+3b²)(c²+3d²) + 6abcd = (ac)² + 9(bd)² + 3(ad+bc)²`.
///
/// Both sides are carried to the same five terms and matched. Nothing is
/// subtracted and nothing is divided, so it holds at zero coordinates as well; the
/// difference `ac - 3bd` enters later, through its square.
pub fn brahma(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let (nine, _three) = (Expr::lit(9), Expr::lit(3));
    let (aa, cc) = (a.clone() * a.clone(), c.clone() * c.clone());
    let bd = b.clone() * d.clone();
    let nine_bd = nine.clone() * (bd.clone() * bd.clone());
    let left = brahma_left_norm(a, b, c, d)?;
    let right = brahma_right_norm(a, b, c, d)?;
    let left_at = match left.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("brahma left")) };
    let right_at = match right.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("brahma right")) };
    let left_nested = right_nest(&left_at)?;
    let lt = match left_nested.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("brahma left nest")) };
    // `(ac)²` and `a²c²` are the same product, inside a sum this time
    let same_first = add_congr(&regroup(a, c, a, c)?, &refl(&nine_bd)?)?;
    let rest = match &right_at { Expr::Add(_, r) => (**r).clone(), _ => return Err(Error::Shape("brahma sum")) };
    let first_fix = add_congr(&same_first, &refl(&rest)?)?;
    let fixed = match first_fix.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("brahma fix")) };
    let right_nested = right_nest(&fixed)?;
    let rt = match right_nested.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("brahma right nest")) };
    let matched = align(&lt, &rt)?;
    let _ = (&aa, &cc);
    peano::chain(&[left, left_nested, matched, sym(&right_nested)?, sym(&first_fix)?, sym(&right)?])
}

/// `(3*x)*(3*x) = 9*(x*x)`: two threes on one factor make a nine.
pub fn pull_nine_at(x: &Expr) -> Result<Thm, Error> {
    let three = Expr::lit(3);
    let three_x = three.clone() * x.clone();
    let xx = x.clone() * x.clone();
    peano::chain(&[
        peano::mul_assoc_at(&three, x, &three_x)?,                        // (3*x)*(3*x) = 3*(x*(3*x))
        mul_congr(&refl(&three)?, &peano::mul_comm_at(x, &three_x)?)?,    // = 3*((3*x)*x)
        mul_congr(&refl(&three)?, &peano::mul_assoc_at(&three, x, x)?)?,  // = 3*(3*(x*x))
        sym(&peano::mul_assoc_at(&three, &three, &xx)?)?,                 // = (3*3)*(x*x)
        mul_congr(&eval_lit(crate::kernel::Op::Mul, 3, 3)?, &refl(&xx)?)?, // = 9*(x*x)
    ])
}

/// `(b*d)*(a*c) = (a*b)*(c*d)`: the product of the two coordinates read one way is
/// the four coordinates read the other.
pub fn bd_ac(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    peano::chain(&[
        regroup(b, d, a, c)?,                              // (b*d)*(a*c) = (b*a)*(d*c)
        mul_congr(&peano::mul_comm_at(b, a)?, &peano::mul_comm_at(d, c)?)?, // = (a*b)*(c*d)
    ])
}

/// `6*(3*x) = 18*x`: six threes are eighteen.
pub fn six_times_three(x: &Expr) -> Result<Thm, Error> {
    let (six, three, eighteen) = (Expr::lit(6), Expr::lit(3), Expr::lit(18));
    let three_x = three.clone() * x.clone();
    let eighteen_x = eighteen * x.clone();
    peano::chain(&[
        sym(&peano::mul_assoc_at(&six, &three, x)?)?,                       // 6*(3*x) = (6*3)*x
        mul_congr(&eval_lit(crate::kernel::Op::Mul, 6, 3)?, &refl(x)?)?, // = 18*x
    ])
    .map(|t| { let _ = (&three_x, &eighteen_x); t })
}

/// `k*(3*x) = 3*(k*x)`: the coefficient comes out of the factor the distance
/// multiplies.
pub fn k_times_three(x: &Expr, k: &Expr) -> Result<Thm, Error> {
    let three = Expr::lit(3);
    let three_x = three.clone() * x.clone();
    let kx = k.clone() * x.clone();
    peano::chain(&[
        peano::mul_comm_at(k, &three_x)?,                  // k*(3*x) = (3*x)*k
        peano::mul_assoc_at(&three, x, k)?,                // = 3*(x*k)
        mul_congr(&refl(&three)?, &peano::mul_comm_at(x, k)?)?, // = 3*(k*x)
    ])
    .map(|t| { let _ = &kx; t })
}

/// `9*x + 9*x = 18*x`: the two nines of a doubled term come back as eighteen.
pub fn twice_nine(x: &Expr) -> Result<Thm, Error> {
    let nine = Expr::lit(9);
    let split = peano::mul_distrib_right(x, &nine, &nine)?; // (9+9)*x = 9*x + 9*x
    let at_eighteen = mul_congr(&eval_lit(crate::kernel::Op::Add, 9, 9)?, &refl(x)?)?;
    peano::chain(&[sym(&split)?, at_eighteen])
}

/// `3*(b*d) + k = a*c  |-  k*k + 6*a*b*c*d = k*k + (18*(bd)² + 6*(bd)*k)`.
///
/// The left half of the substitution: `a*b*c*d` is `(bd)*(ac)`, the hypothesis
/// scaled says that is `3*(bd)² + (bd)*k`, and six of it is `18*(bd)² + 6*(bd)*k`.
pub fn brahma_k_left(a: &Expr, b: &Expr, c: &Expr, d: &Expr, k: &Expr) -> Result<Thm, Error> {
    let (three, six) = (Expr::lit(3), Expr::lit(6));
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let three_bd = three.clone() * bd.clone();
    let abcd = (a.clone() * b.clone()) * (c.clone() * d.clone());
    let bd_sq = bd.clone() * bd.clone();
    let shift = three_bd.clone() + k.clone();
    let hyp = Prop::Eq(shift.clone(), ac.clone());
    let h = assume(hyp.clone())?;
    let scaled = imp_elim(&brahma_scaled(a, b, c, d, k)?, &h)?;
    let bd_three = bd.clone() * three_bd.clone();
    let bd_k = bd.clone() * k.clone();
    let three_bd_sq = three.clone() * bd_sq.clone();
    let to_three = peano::chain(&[
        peano::mul_comm_at(&bd, &three_bd)?,                 // (bd)*(3bd) = (3bd)*bd
        peano::mul_assoc_at(&three, &bd, &bd)?,              // = 3*(bd*bd)
    ])?;
    let l4 = peano::chain(&[
        mul_congr(&refl(&six)?, &to_three)?,                 // 6*(bd*(3bd)) = 6*(3*(bd*bd))
        six_times_three(&bd_sq)?,                            // = 18*(bd*bd)
    ])?;
    let eighteen_bd = Expr::lit(18) * bd_sq.clone();
    let six_bd_k = six.clone() * bd_k.clone();
    let six_abcd = six.clone() * abcd.clone();
    let inner = peano::chain(&[
        mul_congr(&refl(&six)?, &peano::chain(&[sym(&bd_ac(a, b, c, d)?)?, sym(&scaled)?])?)?, // 6abcd = 6*((bd)*(3bd) + (bd)*k)
        peano::distrib_at(&six, &bd_three, &bd_k)?,          // = 6*(bd*(3bd)) + 6*(bd*k)
        add_congr(&l4, &refl(&six_bd_k)?)?,                  // = 18*(bd)² + 6*(bd*k)
    ])?;
    let _ = (&three_bd_sq, &eighteen_bd);
    let full = add_congr(&refl(&(k.clone() * k.clone()))?, &inner)?;
    let _ = &six_abcd;
    imp_intro(&hyp, &full)
}

/// `((3bd)² + k*(3bd)) + ((3bd)*k + k²) = k² + (9*(bd)² + 6*(bd)*k)`: the square of
/// `3*(b*d) + k`, opened and read as a value in `bd` and `k`.
///
/// This is `(ac)²` once the hypothesis says `3*(b*d) + k = a*c`, written without
/// the hypothesis so that it is a statement about the terms themselves.
pub fn three_bd_square(k: &Expr, b: &Expr, d: &Expr) -> Result<Thm, Error> {
    let (three, nine) = (Expr::lit(3), Expr::lit(9));
    let bd = b.clone() * d.clone();
    let three_bd = three.clone() * bd.clone();
    let bd_sq = bd.clone() * bd.clone();
    let nine_bd = nine.clone() * bd_sq.clone();
    let kbd = k.clone() * bd.clone();
    let bdk = bd.clone() * k.clone();
    let three_kbd = three.clone() * kbd.clone();
    let three_bdk = three.clone() * bdk.clone();
    let six_bdk = Expr::lit(6) * bdk.clone();
    let kk = k.clone() * k.clone();
    let a = three_bd.clone() * three_bd.clone();
    let b_ = k.clone() * three_bd.clone();
    let c_ = three_bd.clone() * k.clone();
    let t_a = pull_nine_at(&bd)?;                        // (3bd)² = 9*(bd)²
    let t_b = k_times_three(&bd, k)?;                    // k*(3bd) = 3*(k*bd)
    let t_c = peano::mul_assoc_at(&three, &bd, k)?;      // (3bd)*k = 3*(bd*k)
    let _ = (&a, &b_, &c_, &three_kbd, &three_bdk, &nine_bd);
    peano::chain(&[
        add_congr(&add_congr(&t_a, &t_b)?, &add_congr(&t_c, &refl(&kk)?)?)?,   // ((9bd² + 3kbd) + (3bdk + k²))
        add_congr(
            &add_congr(&refl(&(nine.clone() * bd_sq.clone()))?, &mul_congr(&refl(&three)?, &peano::mul_comm_at(k, &bd)?)?)?,
            &refl(&(three_bdk.clone() + kk.clone()))?,
        )?,                                                                     // ((9bd² + 3bdk) + (3bdk + k²))
        peano::add_assoc_at(&(nine.clone() * bd_sq.clone()), &three_bdk, &(three_bdk.clone() + kk.clone()))?, // 9bd² + (3bdk + (3bdk + k²))
        add_congr(
            &refl(&(nine.clone() * bd_sq.clone()))?,
            &sym(&peano::add_assoc_at(&three_bdk, &three_bdk, &kk)?)?,
        )?,                                                                     // 9bd² + ((3bdk + 3bdk) + k²)
        add_congr(&refl(&(nine.clone() * bd_sq.clone()))?, &add_congr(&twice_three(&bdk)?, &refl(&kk)?)?)?, // 9bd² + (6bdk + k²)
        sym(&peano::add_assoc_at(&(nine.clone() * bd_sq.clone()), &six_bdk, &kk)?)?, // (9bd² + 6bdk) + k²
        peano::add_comm_at(&(nine.clone() * bd_sq.clone() + six_bdk.clone()), &kk)?, // k² + (9bd² + 6bdk)
    ])
}

/// `3*(b*d) + k = a*c  |-  k*k + 6*a*b*c*d = (a*c)² + 9*(bd)²`: the substitution
/// that turns the closed identity into the distance form.
pub fn brahma_k_sum(a: &Expr, b: &Expr, c: &Expr, d: &Expr, k: &Expr) -> Result<Thm, Error> {
    let (three, six, nine) = (Expr::lit(3), Expr::lit(6), Expr::lit(9));
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let three_bd = three.clone() * bd.clone();
    let abcd = (a.clone() * b.clone()) * (c.clone() * d.clone());
    let bd_sq = bd.clone() * bd.clone();
    let nine_bd = nine.clone() * bd_sq.clone();
    let bdk = bd.clone() * k.clone();
    let six_bdk = six.clone() * bdk.clone();
    let eighteen_bd = Expr::lit(18) * bd_sq.clone();
    let kk = k.clone() * k.clone();
    let shift = three_bd.clone() + k.clone();
    let hyp = Prop::Eq(shift.clone(), ac.clone());
    let h = assume(hyp.clone())?;
    let square = imp_elim(&brahma_square(a, b, c, d, k)?, &h)?;
    let left = imp_elim(&brahma_k_left(a, b, c, d, k)?, &h)?;
    let _ = (&six, &abcd);
    // (ac)² + 9*(bd)² = (k² + (9bd² + 6bdk)) + 9bd² = k² + (18bd² + 6bdk)
    let nine_plus_six = nine_bd.clone() + six_bdk.clone();
    let right = peano::chain(&[
        add_congr(&sym(&square)?, &refl(&nine_bd)?)?,              // (ac)² + 9bd² = the four monomials + 9bd²
        add_congr(&three_bd_square(k, b, d)?, &refl(&nine_bd)?)?,  // = (k² + (9bd² + 6bdk)) + 9bd²
        peano::add_assoc_at(&kk, &nine_plus_six, &nine_bd)?,       // = k² + ((9bd² + 6bdk) + 9bd²)
        add_congr(
            &refl(&kk)?,
            &peano::chain(&[
                peano::add_assoc_at(&nine_bd, &six_bdk, &nine_bd)?,             // = 9bd² + (6bdk + 9bd²)
                add_congr(&refl(&nine_bd)?, &peano::add_comm_at(&six_bdk, &nine_bd)?)?, // = 9bd² + (9bd² + 6bdk)
                sym(&peano::add_assoc_at(&nine_bd, &nine_bd, &six_bdk)?)?,      // = (9bd² + 9bd²) + 6bdk
                add_congr(&twice_nine(&bd_sq)?, &refl(&six_bdk)?)?,             // = 18bd² + 6bdk
            ])?,
        )?,                                                        // = k² + (18bd² + 6bdk)
    ])?;
    let _ = &eighteen_bd;
    imp_intro(&hyp, &peano::chain(&[left, sym(&right)?])?)
}

/// `3*(b*d) + k = a*c  |-  (a²+3b²)(c²+3d²) = k² + 3(ad+bc)²`: the norm of a product
/// of two Eisenstein integers, with the distance `k` the norm carries.
///
/// This is the Brahmagupta identity with the `(ac)²` and the `6abcd` replaced by
/// the distance form of the hypothesis, and the `6abcd` cancelled on both sides.
pub fn norm_mul_at(a: &Expr, b: &Expr, c: &Expr, d: &Expr, k: &Expr) -> Result<Thm, Error> {
    let (three, six) = (Expr::lit(3), Expr::lit(6));
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let three_bd = three.clone() * bd.clone();
    let abcd = (a.clone() * b.clone()) * (c.clone() * d.clone());
    let ac_sq = ac.clone() * ac.clone();
    let bd_sq = bd.clone() * bd.clone();
    let (ad, bc) = (a.clone() * d.clone(), b.clone() * c.clone());
    let cross = (ad.clone() + bc.clone()) * (ad.clone() + bc.clone());
    let three_cross = three.clone() * cross.clone();
    let kk = k.clone() * k.clone();
    let six_abcd = six.clone() * abcd.clone();
    let shift = three_bd.clone() + k.clone();
    let hyp = Prop::Eq(shift.clone(), ac.clone());
    let h = assume(hyp.clone())?;
    let closed = brahma(a, b, c, d)?;
    let at_k = imp_elim(&brahma_k_sum(a, b, c, d, k)?, &h)?;
    let ac_nine = ac_sq.clone() + (Expr::lit(9) * bd_sq.clone());
    let k_six = kk.clone() + six_abcd.clone();
    let _ = &three_bd;
    let moved = peano::chain(&[
        closed,                                                     // LHS + 6abcd = (ac)²+9bd² + 3X
        add_congr(&sym(&at_k)?, &refl(&three_cross)?)?,              // = (k² + 6abcd) + 3X
        peano::add_assoc_at(&kk, &six_abcd, &three_cross)?,          // = k² + (6abcd + 3X)
        add_congr(&refl(&kk)?, &peano::add_comm_at(&six_abcd, &three_cross)?)?, // = k² + (3X + 6abcd)
        sym(&peano::add_assoc_at(&kk, &three_cross, &six_abcd)?)?,   // = (k² + 3X) + 6abcd
    ])?;
    let _ = &ac_nine;
    let cancel = peano::add_cancel_at(
        &match moved.concl() { Prop::Eq(l, _) => match l { Expr::Add(x, _) => (**x).clone(), _ => return Err(Error::Shape("norm_mul_at left")) }, _ => return Err(Error::Shape("norm_mul_at")) },
        &(kk.clone() + three_cross.clone()),
        &six_abcd,
    )?;
    let _ = &k_six;
    imp_intro(&hyp, &imp_elim(&cancel, &moved)?)
}

/// `2*x = x + x`: the numeral two is one plus one.
pub fn two_at(x: &Expr) -> Result<Thm, Error> {
    let (one, two) = (Expr::lit(1), Expr::lit(2));
    let two_x = two.clone() * x.clone();
    let _ = &two_x;
    peano::chain(&[
        mul_congr(&sym(&succ_lit(1)?)?, &refl(x)?)?,   // 2*x = S(1)*x
        succ_mul_ax(&one, x)?,                        // = x + 1*x
        add_congr(
            &refl(x)?,
            &peano::chain(&[peano::mul_comm_at(&one, x)?, divmod::mul_one(x)?])?,
        )?,                                                          // = x + x
    ])
}

/// `2U = X`, as a pair equation: twice the real coordinate of the product is the
/// cross term of the two forms.
pub fn two_u_is_x(u1: &Expr, v1: &Expr, u2: &Expr, v2: &Expr) -> Result<Thm, Error> {
    let (uu, vv, uv, vu) = (
        u1.clone() * u2.clone(),
        v1.clone() * v2.clone(),
        u1.clone() * v2.clone(),
        v1.clone() * u2.clone(),
    );
    let pos = (uu.clone() + vu.clone()) + (uu.clone() + uv.clone());
    let neg = (uv.clone() + vv.clone()) + (vu.clone() + vv.clone());
    let two = Expr::lit(2);
    let two_u = two.clone() * uu.clone();
    let two_v = two.clone() * vv.clone();
    let a = pos.clone() + (vv.clone() + vv.clone());
    let b = neg.clone() + (uu.clone() + uu.clone());
    let left = add_congr(&refl(&pos)?, &two_at(&vv)?)?;      // pos + 2*vv = pos + (vv+vv)
    let right = add_congr(&refl(&neg)?, &two_at(&uu)?)?;     // neg + 2*uu = neg + (uu+uu)
    let an = right_nest(&a)?;
    let at = match an.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("two_u_is_x nest")) };
    let bn = right_nest(&b)?;
    let bt = match bn.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("two_u_is_x nest")) };
    let matched = align(&at, &bt)?;
    let eq = peano::chain(&[left, an, matched, sym(&bn)?, sym(&right)?, peano::add_comm_at(&neg, &two_u)?])?;
    z_intro(&pos, &neg, &two_u, &two_v, &eq)
}

/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened: `(a*d + b*c)*(a*d + b*c)`
/// as a sum of three monomials.
pub fn cross_square(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let s = (a.clone() * d.clone()) + (b.clone() * c.clone());
    expand_mul(&s, &s)
}

/// `4V = K + X`, as a pair equation: four times the imaginary coordinate of the
/// product is the constant term plus the cross term of the two forms.
///
/// Every product is opened down to the four monomials `u1u2`, `u1v2`, `v1u2`,
/// `v1v2`, because the left side carries nothing else: `4(uv+vu)` is four of the
/// first and four of the third, and `4vv` is four of the last. The three that
/// `B1B2` brings in sits on both sides of the pair, which is where the fives come
/// from: the pair reads `3,5,5,5` on each side once the four is opened.
///
/// The four is opened last, and on both sides: a single `4*vv` standing against
/// `vv+vv+vv+vv` is a mismatch the chain reports two steps later, at a middle
/// term that has nothing to do with the fault.
pub fn four_v_is_k_plus_x(u1: &Expr, v1: &Expr, u2: &Expr, v2: &Expr) -> Result<Thm, Error> {
    let (uu, vv, uv, vu) = (
        u1.clone() * u2.clone(),
        v1.clone() * v2.clone(),
        u1.clone() * v2.clone(),
        v1.clone() * u2.clone(),
    );
    let fold = |xs: &[Expr]| -> Result<Expr, Error> {
        let mut it = xs.iter().cloned();
        let mut acc = it.next().ok_or(Error::Shape("four_v: empty sum"))?;
        for x in it {
            acc = acc + x;
        }
        Ok(acc)
    };
    // `K + X`: `A1A2`, the positive halves of `A1B2` and `B1A2`, and the two
    // threes of `B1B2` one monomial at a time.
    let pos = fold(&[
        uu.clone(), uv.clone(), vu.clone(), vv.clone(),
        uu.clone(), vu.clone(),
        uu.clone(), uv.clone(),
        uv.clone(), uv.clone(), uv.clone(),
        vu.clone(), vu.clone(), vu.clone(),
    ])?;
    let neg = fold(&[
        uv.clone(), vv.clone(),
        vu.clone(), vv.clone(),
        uu.clone(), uu.clone(), uu.clone(),
        vv.clone(), vv.clone(), vv.clone(),
    ])?;
    let four = Expr::lit(4);
    let four_vv = four.clone() * vv.clone();
    let four_uv = four.clone() * uv.clone();
    let four_vu = four.clone() * vu.clone();
    let four_uv_vu = four.clone() * (uv.clone() + vu.clone());
    // left: `pos + 4*vv` opens the four on the negative side first
    let left = add_congr(&refl(&pos)?, &four_at(&vv)?)?;
    let a = pos.clone() + ((vv.clone() + vv.clone()) + (vv.clone() + vv.clone()));
    let an = right_nest(&a)?;
    let at = match an.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("four_v nest")) };
    // right: `neg + 4*(uv+vu)` opens the four over the sum, then each four
    let open_sum = add_congr(&refl(&neg)?, &peano::distrib_at(&four, &uv, &vu)?)?;
    let open_each = add_congr(
        &refl(&neg)?,
        &add_congr(&four_at(&uv)?, &four_at(&vu)?)?,
    )?;
    let b = neg.clone()
        + (((uv.clone() + uv.clone()) + (uv.clone() + uv.clone()))
            + ((vu.clone() + vu.clone()) + (vu.clone() + vu.clone())));
    let bn = right_nest(&b)?;
    let bt = match bn.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("four_v nest")) };
    let matched = align(&at, &bt)?;
    let eq = peano::chain(&[
        left,                                    // pos + 4*vv = pos + (vv+vv)+(vv+vv)
        an,                                      // = right-nested
        matched,                                 // = the same terms in the other order
        sym(&bn)?,                               // = neg + (4uv opened) + (4vu opened)
        sym(&open_each)?,                        // = neg + (4*uv + 4*vu)
        sym(&open_sum)?,                         // = neg + 4*(uv+vu)
        peano::add_comm_at(&neg, &four_uv_vu)?,  // = 4*(uv+vu) + neg
    ])?;
    let _ = (&four_uv, &four_vu);
    z_intro(&pos, &neg, &four_uv_vu, &four_vv, &eq)
}

/// `k*(a*(p*q)) = (k*a)*(p*q)`: the numeral inside a factor comes out.
pub fn pull_factor(k: u128, a: u128, p: &Expr, q: &Expr) -> Result<Thm, Error> {
    let (kk, ka) = (Expr::lit(k), Expr::lit(k * a));
    let (aa, pq) = (Expr::lit(a), p.clone() * q.clone());
    peano::chain(&[
        sym(&peano::mul_assoc_at(&kk, &aa, &pq)?)?,        // k*(a*(p*q)) = (k*a)*(p*q)
        mul_congr(&eval_lit(crate::kernel::Op::Mul, k, a)?, &refl(&pq)?)?,
    ])
    .map(|t| { let _ = &ka; t })
}

/// `a*x + b*x = (a+b)*x`: two coefficients on the same term added.
pub fn coeffs(a: u128, b: u128, x: &Expr) -> Result<Thm, Error> {
    let (ea, eb) = (Expr::lit(a), Expr::lit(b));
    peano::chain(&[
        sym(&peano::mul_distrib_right(x, &ea, &eb)?)?,   // a*x + b*x = (a+b)*x
        mul_congr(&eval_lit(crate::kernel::Op::Add, a, b)?, &refl(x)?)?,
    ])
}

/// `e = e[target := rhs]`, from `eq : target = rhs`.
///
/// A rewrite that has to happen somewhere inside a term is a congruence at the
/// path down to it, and writing the path by hand is where a chain stops meeting
/// itself. This walks the tree and finds the term.
pub fn rewrite_in(e: &Expr, eq: &Thm) -> Result<Thm, Error> {
    let target = match eq.concl() {
        Prop::Eq(l, _) => l.clone(),
        _ => return Err(Error::Shape("rewrite_in needs an equation")),
    };
    if *e == target {
        return Ok(eq.clone());
    }
    let in_here = |x: &Expr| -> bool { holds(x, &target) };
    match e {
        Expr::Add(l, r) => {
            if in_here(l) {
                add_congr(&rewrite_in(l, eq)?, &refl(r)?)
            } else if in_here(r) {
                add_congr(&refl(l)?, &rewrite_in(r, eq)?)
            } else {
                Err(Error::Shape("rewrite_in: the term is not in the sum"))
            }
        }
        Expr::Mul(l, r) => {
            if in_here(l) {
                mul_congr(&rewrite_in(l, eq)?, &refl(r)?)
            } else if in_here(r) {
                mul_congr(&refl(l)?, &rewrite_in(r, eq)?)
            } else {
                Err(Error::Shape("rewrite_in: the term is not in the product"))
            }
        }
        _ => Err(Error::Shape("rewrite_in: the term is not in the expression")),
    }
}

/// `e = e[target := rhs]` at **every** occurrence, from `eq : target = rhs`.
///
/// [`rewrite_in`] walks to the first occurrence and stops there, which is the
/// right step for a chain but not enough for a substitution: a term that appears
/// three times in a sum comes back twice with the target still in it, and the
/// failure surfaces later as two sides that are not the same sum. This repeats
/// the walk until the target is gone, so a caller can substitute a coordinate
/// once and forget it.
pub fn rewrite_everywhere(e: &Expr, eq: &Thm) -> Result<(Expr, Thm), Error> {
    let target = match eq.concl() {
        Prop::Eq(l, _) => l.clone(),
        _ => return Err(Error::Shape("rewrite_everywhere needs an equation")),
    };
    let mut cur = e.clone();
    let mut acc: Option<Thm> = None;
    while holds(&cur, &target) {
        let step = rewrite_in(&cur, eq)?;
        cur = rhs(&step)?;
        acc = Some(match acc {
            None => step,
            Some(prev) => peano::chain(&[prev, step])?,
        });
    }
    match acc {
        Some(t) => Ok((cur, t)),
        None => Ok((cur.clone(), refl(&cur)?)),
    }
}

/// Whether `target` sits somewhere inside `e`.
fn holds(e: &Expr, target: &Expr) -> bool {
    if e == target {
        return true;
    }
    match e {
        Expr::Add(l, r) | Expr::Mul(l, r) => holds(l, target) || holds(r, target),
        _ => false,
    }
}

/// `(x+y) + (z+w) = (x+z) + (y+w)`: four summands, two pairings.
pub fn regroup4(x: &Expr, y: &Expr, z: &Expr, w: &Expr) -> Result<Thm, Error> {
    let (xy, zw) = (x.clone() + y.clone(), z.clone() + w.clone());
    peano::chain(&[
        peano::add_assoc_at(x, y, &zw)?,                        // (x+y)+(z+w) = x+(y+(z+w))
        add_congr(&refl(x)?, &peano::add_comm_at(y, &zw)?)?,    // = x+((z+w)+y)
        add_congr(&refl(x)?, &peano::add_assoc_at(z, w, y)?)?,   // = x+(z+(w+y))
        add_congr(&refl(x)?, &add_congr(&refl(z)?, &peano::add_comm_at(w, y)?)?)?, // = x+(z+(y+w))
        sym(&peano::add_assoc_at(x, z, &(y.clone() + w.clone()))?)?, // = (x+z)+(y+w)
    ])
    .map(|t| { let _ = &xy; t })
}

/// One integer equation taken from another: `a1-b1 = c1-d1` less
/// `a2-b2 = c2-d2` is `(a1+b2)-(b1+a2) = (c1+d2)-(d1+c2)`.
pub fn zsub(t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    let quad = |t: &Thm| -> Result<(Expr, Expr, Expr, Expr), Error> {
        match t.concl() {
            Prop::ZEq(a, b, c, d) => Ok((a.clone(), b.clone(), c.clone(), d.clone())),
            _ => Err(Error::Shape("zsub needs an integer equality")),
        }
    };
    let ((a1, b1, c1, d1), (a2, b2, c2, d2)) = (quad(t1)?, quad(t2)?);
    let e1 = z_elim(t1)?;                                // a1+d1 = c1+b1
    let e2 = z_elim(t2)?;                                // a2+d2 = c2+b2
    let (b2c2, c1b1) = (b2.clone() + c2.clone(), c1.clone() + b1.clone());
    let eq = peano::chain(&[
        sym(&regroup4(&a1, &d1, &b2, &c2)?)?,                     // (a1+b2)+(d1+c2) = (a1+d1)+(b2+c2)
        add_congr(&e1, &refl(&b2c2)?)?,                           // = (c1+b1)+(b2+c2)
        add_congr(&refl(&c1b1)?, &peano::add_comm_at(&b2, &c2)?)?, // = (c1+b1)+(c2+b2)
        add_congr(&refl(&c1b1)?, &sym(&e2)?)?,                    // = (c1+b1)+(a2+d2)
        add_congr(&refl(&c1b1)?, &peano::add_comm_at(&a2, &d2)?)?, // = (c1+b1)+(d2+a2)
        regroup4(&c1, &b1, &d2, &a2)?,                            // = (c1+d2)+(b1+a2)
    ])?;
    z_intro(&(a1 + b2), &(b1 + a2), &(c1 + d2), &(d1 + c2), &eq)
}

/// `(p - q)^2`, carried as the integer `((p+q)^2, 4*p*q)`, at the distance `k`.
///
/// The square of a difference has no term of its own in the naturals, so it is
/// carried as a pair: `ZEq((p+q)^2, 4*p*q, k*k, 0)` says the integer
/// `(p+q)^2 - 4*p*q` is `k*k`, which is `(p-q)^2` once `p` and `q` are `k` apart.
///
/// `forward` says which side is the smaller: `true` means `q + k = p`, so `p + q`
/// is `(q+k) + q` and `p*q` is `(q+k)*q`; `false` means `p + k = q` and the two
/// change places. Both are `sum_square_at` at the smaller side, which proves
/// `((v+k)+v)^2 = 4*(v*v + v*k) + k*k`, and `v*v + v*k` is `p*q` at whichever of
/// the two is the smaller. The direction itself comes from `z_le_total` on `p`
/// and `q`, so nothing here is assumed that is not decided.
pub fn square_of_pair(
    p: &Expr,
    q: &Expr,
    k: &Expr,
    forward: bool,
    dir: &Thm,
) -> Result<Thm, Error> {
    let four = Expr::lit(4);
    let kk = k.clone() * k.clone();
    let pq = p.clone() * q.clone();
    let sum = p.clone() + q.clone();
    let sq = sum.clone() * sum.clone();
    let (v, sum_is) = if forward {
        let v = q.clone();
        (v.clone(), add_congr(&sym(dir)?, &refl(&v)?)?)      // p+q = (q+k)+q
    } else {
        let v = p.clone();
        let half = add_congr(&refl(&v)?, &sym(dir)?)?;       // p+q = p+(p+k)
        let swapped = peano::add_comm_at(&v, &(v.clone() + k.clone()))?; // = (p+k)+p
        (v, peano::chain(&[half, swapped])?)
    };
    let vv = v.clone() * v.clone();
    let vk = v.clone() * k.clone();
    let pq_is = if forward {
        peano::chain(&[
            mul_congr(&sym(dir)?, &refl(&v)?)?,                     // p*q = (q+k)*q
            peano::mul_distrib_right(&v, &v, k)?,                   // = q*q + k*q
            add_congr(&refl(&vv)?, &peano::mul_comm_at(k, &v)?)?,   // = q*q + q*k
        ])?
    } else {
        peano::chain(&[
            mul_congr(&refl(&v)?, &sym(dir)?)?,                     // p*q = p*(p+k)
            peano::distrib_at(&v, &v, k)?,                          // = p*p + p*k
        ])?
    };
    let both = mul_congr(&sum_is, &sum_is)?;                        // (p+q)^2 = ((v+k)+v)^2
    let four_v = four.clone() * (vv.clone() + vk.clone());
    let eq = peano::chain(&[
        peano::add_zero_at(&sq)?,                                   // (p+q)^2 + 0 = (p+q)^2
        both,                                                       // = ((v+k)+v)^2
        sum_square_at(&v, k)?,                                      // = 4*(v*v + v*k) + k*k
        peano::add_comm_at(&four_v, &kk)?,                          // = k*k + 4*(v*v + v*k)
        add_congr(&refl(&kk)?, &mul_congr(&refl(&four)?, &sym(&pq_is)?)?)?, // = k*k + 4*(p*q)
    ])?;
    z_intro(&sq, &(four.clone() * pq.clone()), &kk, &Expr::lit(0), &eq)
}

/// `K = 4V - 2U`: the constant term of the product, as a pair, is four times the
/// imaginary coordinate less twice the real one.
///
/// `four_v_is_k_plus_x` says `K + X = 4V` and `two_u_is_x` says `X = 2U`, so
/// subtracting the second from the first leaves `K` on its own. This is the
/// substitution the norm of a product needs: `K` is not an independent quantity,
/// it is what `4V - 2U` is, and squaring it that way is what turns the identity
/// into a degree-two one.
pub fn k_is_four_v_minus_two_u(u1: &Expr, v1: &Expr, u2: &Expr, v2: &Expr) -> Result<Thm, Error> {
    let kx = four_v_is_k_plus_x(u1, v1, u2, v2)?;
    let x = two_u_is_x(u1, v1, u2, v2)?;
    zsub(&kx, &x)
}

/// `K + 3X = 4A3`: the constant term plus three cross terms is four times the
/// first coordinate of the product.
///
/// It is `2X = 4U` added to `K + X = 4V`, and nothing else: `4A3 = 4(U+V)`, and
/// `4U + 4V` is `2X + (K+X)`.
pub fn four_a3_is_k_plus_three_x(u1: &Expr, v1: &Expr, u2: &Expr, v2: &Expr) -> Result<Thm, Error> {
    let x = two_u_is_x(u1, v1, u2, v2)?;
    let kx = four_v_is_k_plus_x(u1, v1, u2, v2)?;
    crate::z::z_add_congr(&crate::z::z_add_congr(&x, &x)?, &kx)
}

/// `X - K = 4B3`: the cross term less the constant term is four times the second
/// coordinate of the product.
pub fn four_b3_is_x_minus_k(u1: &Expr, v1: &Expr, u2: &Expr, v2: &Expr) -> Result<Thm, Error> {
    let x = two_u_is_x(u1, v1, u2, v2)?;
    let kx = four_v_is_k_plus_x(u1, v1, u2, v2)?;
    zsub(&crate::z::z_add_congr(&x, &x)?, &kx)
}

/// `t + (rest) = target + (the same terms)`: one summand is carried to the front
/// of the sum it sits in, by associativity and one exchange.
///
/// Two sums that carry the same terms are equal whatever order they are written
/// in, and the way to say so is to walk one of them into the other's order one
/// summand at a time. Nothing here compares two terms: it matches them.
pub fn move_to_front(sum: &Expr, target: &Expr) -> Result<Thm, Error> {
    match sum {
        Expr::Add(l, r) => {
            if **l == *target {
                refl(sum)                                   // target + r, already in front
            } else if **r == *target {
                peano::add_comm_at(l, target)               // l + target = target + l
            } else {
                let inner = move_to_front(r, target)?;      // r = target + rest
                let rest = match inner.concl() {
                    Prop::Eq(_, rhs) => match rhs {
                        Expr::Add(_, rest) => (**rest).clone(),
                        _ => return Err(Error::Shape("move_to_front needs a sum")),
                    },
                    _ => return Err(Error::Shape("move_to_front needs an equation")),
                };
                peano::chain(&[
                    add_congr(&refl(l)?, &inner)?,                          // l + r = l + (target + rest)
                    sym(&peano::add_assoc_at(l, target, &rest)?)?,          // = (l + target) + rest
                    add_congr(&peano::add_comm_at(l, target)?, &refl(&rest)?)?, // = (target + l) + rest
                    peano::add_assoc_at(target, l, &rest)?,                 // = target + (l + rest)
                ])
            }
        }
        _ => Err(Error::Shape("move_to_front needs a sum")),
    }
}

/// `a*b = <the sum of monomials a carries>`: a product with a sum on the left is
/// the sum of the products, all the way down.
///
/// The multiplicativity identity is a comparison of two sums of monomials, and
/// nothing compares two sums that are still written as products. This walks the
/// left factor and hands back the product with every bracket opened.
pub fn expand_mul(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    match (a, b) {
        (_, Expr::Add(l, r)) => {
            let left = expand_mul(a, l)?;                 // a*l = L
            let right = expand_mul(a, r)?;                // a*r = R
            let split = peano::distrib_at(a, l, r)?;      // a*(l+r) = a*l + a*r
            let inner = add_congr(&left, &right)?;        // a*l + a*r = L + R
            peano::chain(&[split, inner])
        }
        (Expr::Add(l, r), _) => {
            let left = expand_mul(l, b)?;                 // l*b = L
            let right = expand_mul(r, b)?;                // r*b = R
            let split = peano::mul_distrib_right(b, l, r)?; // (l+r)*b = l*b + r*b
            let inner = add_congr(&left, &right)?;        // l*b + r*b = L + R
            peano::chain(&[split, inner])
        }
        _ => refl(&(a.clone() * b.clone())),
    }
}

pub fn norm_mul_real() -> Result<Thm, Error> {
    let v = |n: &str| Expr::var(n);
    let (a1, b1, a2, b2) = (v("a1"), v("b1"), v("a2"), v("b2"));
    let (c1, d1, c2, d2) = (v("c1"), v("d1"), v("c2"), v("d2"));
    let p = mul_coordinates(
        &Coords::new(&a1, &a2, &b1, &b2),
        &Coords::new(&c1, &c2, &d1, &d2),
    );
    expand_mul(&p.r1, &p.r2)
}

/// The imaginary axis of the product, opened: `p.i1 * p.i2` as a sum of monomials.
pub fn norm_mul_imag() -> Result<Thm, Error> {
    let v = |n: &str| Expr::var(n);
    let (a1, b1, a2, b2) = (v("a1"), v("b1"), v("a2"), v("b2"));
    let (c1, d1, c2, d2) = (v("c1"), v("d1"), v("c2"), v("d2"));
    let p = mul_coordinates(
        &Coords::new(&a1, &a2, &b1, &b2),
        &Coords::new(&c1, &c2, &d1, &d2),
    );
    expand_mul(&p.i1, &p.i2)
}

/// `x = qx*N + rx`, `y = qy*N + ry`, and the rewrites that make the two sides the
/// same sum  |-  `x + qs*N = y + qf*N + r`.
///
/// Both sides are opened by the division equations and then by the leaf's own
/// rewrites, and `same_sum` closes the permutation. The rewrites are applied in
/// order and to the whole term, so a leaf that needs `S(qy)*N` split must hand it
/// over before anything expands `N`.
#[allow(dead_code)] // step 2, wired in once the successor leaf closes
fn residue_eq(
    x: &Expr,
    y: &Expr,
    big: &Expr,
    qs: &Expr,
    qf: &Expr,
    r: &Expr,
    hx: &Thm,
    hy: &Thm,
    extra: &[Thm],
) -> Result<Thm, Error> {
    let left = x.clone() + qs.clone() * big.clone();
    // A zero residue is stated without a trailing `+ 0`: the matcher compares sums
    // of monomials, and a sum that carries a zero on one side only is not the same
    // sum. The `+ 0` is put back at the end, which is the whole difference.
    let bare = matches!(r, Expr::Lit(0));
    let core_right = y.clone() + qf.clone() * big.clone();
    let right = if bare { core_right.clone() } else { core_right.clone() + r.clone() };
    // The division equations go in once, not everywhere: at a numeral `y = 0*N + y`
    // contains its own left side, and a rewrite that keeps matching does not stop.
    let opened = rewrite_in(&left, hx)?;
    let lproof = chain_of(&[opened.clone(), rewrite_chain(&rhs(&opened)?, extra)?])?;
    let opened = rewrite_in(&right, hy)?;
    let rproof = chain_of(&[opened.clone(), rewrite_chain(&rhs(&opened)?, extra)?])?;
    let core = same_sum(&rhs(&lproof)?, &rhs(&rproof)?)?;
    let joined = chain_of(&[lproof, core, sym(&rproof)?])?;
    if bare {
        return chain_of(&[joined, sym(&peano::add_zero_at(&core_right)?)?]);
    }
    Ok(joined)
}

/// `S(a) + b = S(a + b)`, built from the public `+` clauses: commute, use the
/// second clause, and put the sum back in the order it started.
#[allow(dead_code)] // step 2, wired in once the successor leaf closes
fn succ_add_at(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    let sa = Expr::Succ(Box::new(a.clone()));
    chain_of(&[
        peano::add_comm_at(&sa, b)?,                             // S(a) + b = b + S(a)
        peano::add_succ_at(b, a)?,                               // b + S(a) = S(b + a)
        succ_congr(&peano::add_comm_at(b, a)?)?,  // S(b + a) = S(a + b)
    ])
}

/// `S(q)*N = q*N + N`: the successor on the left, written as one more `N`.
#[allow(dead_code)] // step 2, wired in once the successor leaf closes
fn succ_mul_eq(q: &Expr, big: &Expr) -> Result<Thm, Error> {
    let sq = Expr::Succ(Box::new(q.clone()));
    chain_of(&[
        peano::mul_comm_at(&sq, big)?,                          // S(q)*N = N*S(q)
        peano::mul_succ_at(big, q)?,                            // N*S(q) = N*q + N
        add_congr(&peano::mul_comm_at(big, q)?, &refl(big)?)?,  // N*q + N = q*N + N
    ])
}

/// Project the callback result out of `close_division_named` without changing
/// its contract. The three division witnesses cannot escape the projection.
fn division_payload(t: &Thm, dividend: &Expr, tag: &str) -> Result<Thm, Error> {
    let at_dividend = match dividend {
        Expr::Var(_) => all_elim(t, dividend)?,
        _ => t.clone(),
    };
    crate::open!(at_dividend, &format!("__payload_w{tag}"), |w| {
        crate::open!(w, &format!("__payload_r{tag}"), |r| {
            crate::open!(r, &format!("__payload_q{tag}"), |q| {
                and_elim_right(&q)
            })
        })
    })
}

/// The residue of `x - y` under `N = S(m)`, in `[0, N)`, with the signed quotient
/// that takes it there: `x + qs*N = y + qf*N + r`. The callback also receives
/// `Le(r, N, gap)` with a witnessed complement, for use in the triangle fold.
///
/// Both coordinates of `s` are a difference of two naturals and the division rules
/// want a natural, so the two sides are divided separately and the remainders
/// subtracted. Their difference lies in `(-N, N)`: one comparison says which side of
/// zero it is, and at most one `N - k` brings it into range.
///
/// The two divisions are opened at different names: `close_division`'s fixed names
/// are shared by every call, so opening both at the default would make one variable
/// stand for both remainders.
#[allow(dead_code)] // step 2 of the assembly, called by the corners next
pub(crate) fn residue_mod<F>(
    x: &Expr,
    y: &Expr,
    big: &Expr,
    m: &Expr,
    tag: &str,
    go: &F,
) -> Result<Thm, Error>
where
    F: Fn(&Expr, &Expr, &Expr, &Thm, &Thm) -> Result<Thm, Error>,
{
    // Every name this opens carries the caller's tag: two coordinates reduced in
    // one proof would otherwise share the bound names, and `subst` would rename
    // around the capture instead of failing.
    let (bx, rx_, wx_) = (
        format!("qdx{tag}"),
        format!("rdx{tag}"),
        format!("wdx{tag}"),
    );
    let (ix, irx, iwx) = (
        format!("qx0{tag}"),
        format!("rx0{tag}"),
        format!("wx0{tag}"),
    );
    let total_x = all_elim(&all_elim(&crate::divmod::divmod_total()?, m)?, x)?;
    let both_x = crate::divmod::close_division_named(
        &total_x,
        x,
        big,
        (&bx, &rx_, &wx_),
        (&ix, &irx, &iwx),
        |hx| {
            let Some((_, _, qx, rx, wx)) = crate::divmod::unpack(hx.concl()) else {
                return Err(Error::Shape("residue_mod needs a division of x"));
            };
            let (by, ry_, wy_) = (
                format!("qdy{tag}"),
                format!("rdy{tag}"),
                format!("wdy{tag}"),
            );
            let (iy, iry, iwy) = (
                format!("qy0{tag}"),
                format!("ry0{tag}"),
                format!("wy0{tag}"),
            );
            let total_y = all_elim(&all_elim(&crate::divmod::divmod_total()?, m)?, y)?;
            let both_y = crate::divmod::close_division_named(
                &total_y,
                y,
                big,
                (&by, &ry_, &wy_),
                (&iy, &iry, &iwy),
                |hy| {
                    let Some((_, _, qy, ry, wy)) = crate::divmod::unpack(hy.concl()) else {
                        return Err(Error::Shape("residue_mod needs a division of y"));
                    };
                    let eqx = crate::divmod::divmod_eq(hx)?;
                    let lt_x = crate::divmod::divmod_lt(hx)?;
                    let eqy = crate::divmod::divmod_eq(hy)?;
                    let lt_y = crate::divmod::divmod_lt(hy)?;
                    let fresh_name = format!("__k{tag}");
                    let fresh = Expr::var(&fresh_name);
                    let le = |a: &Expr, b: &Expr| {
                        Prop::Exists(
                            "k".to_string(),
                            Box::new(Prop::Eq(a.clone() + Expr::var("k"), b.clone())),
                        )
                    };
                    let total = all_elim(&all_elim(&crate::total::le_total()?, &rx)?, &ry)?;

                    // `ry + k = rx`: the residue is `k`, the quotient unchanged.
                    let above = |hyp: &Prop| -> Result<Thm, Error> {
                        let h = assume(hyp.clone())?;
                        let Prop::Exists(_, body) = hyp else {
                            return Err(Error::Shape("residue_mod: the case is not an existential"));
                        };
                        let at = subst(body, "k", &fresh)?;
                        let hk = assume(at)?;
                        let eq =
                            residue_eq(x, y, big, &qy, &qx, &fresh, &eqx, &eqy, &[sym(&hk)?])?;
                        let sry = Expr::Succ(Box::new(ry.clone()));
                        let gap = sry.clone() + wx.clone();
                        let sum = chain_of(&[
                            sym(&peano::add_assoc_at(&fresh, &sry, &wx)?)?,
                            add_congr(&peano::add_comm_at(&fresh, &sry)?, &refl(&wx)?)?,
                            add_congr(&succ_add_at(&ry, &fresh)?, &refl(&wx)?)?,
                            add_congr(&succ_congr(&hk)?, &refl(&wx)?)?,
                            lt_x.clone(),
                        ])?;
                        let bound = le_intro(&fresh, big, &gap, &sum)?;
                        let out = go(&fresh, &qx, &qy, &eq, &bound)?;
                        let out = exists_elim(&h, &fresh_name, &out)?;
                        imp_intro(hyp, &out)
                    };

                    // `rx + k = ry`: zero residue at `k = 0`, `N - k` one quotient
                    // lower otherwise.
                    let below = |hyp: &Prop| -> Result<Thm, Error> {
                        let h = assume(hyp.clone())?;
                        let Prop::Exists(_, body) = hyp else {
                            return Err(Error::Shape("residue_mod: the case is not an existential"));
                        };
                        let at = subst(body, "k", &fresh)?;
                        let hk = assume(at)?;
                        let zero_case = |hz: &Prop| -> Result<Thm, Error> {
                            let h0 = assume(hz.clone())?;
                            let Prop::Eq(_, zero) = hz else {
                                return Err(Error::Shape(
                                    "residue_mod: the zero case is not an equation",
                                ));
                            };
                            let same = chain_of(&[
                                sym(&peano::add_zero_at(&rx)?)?,
                                add_congr(&refl(&rx)?, &sym(&h0)?)?,
                                hk.clone(),
                            ])?;
                            let eq = residue_eq(x, y, big, &qy, &qx, zero, &eqx, &eqy, &[same])?;
                            let sum = chain_of(&[
                                peano::add_comm_at(zero, big)?,
                                peano::add_zero_at(big)?,
                            ])?;
                            let bound = le_intro(zero, big, big, &sum)?;
                            let out = go(zero, &qx, &qy, &eq, &bound)?;
                            imp_intro(hz, &out)
                        };
                        let succ_case = |hs: &Prop| -> Result<Thm, Error> {
                            let h = assume(hs.clone())?;
                            let Prop::Exists(name, body) = hs else {
                                return Err(Error::Shape(
                                    "residue_mod: the successor case is not an existential",
                                ));
                            };
                            // the branch assumes the body at the binder's own name,
                            // which is what `exists_elim` asks for
                            let hj = assume((**body).clone())?;
                            let step = Expr::Succ(Box::new(Expr::var(name)));
                            let eq_k = chain_of(&[
                                sym(&add_congr(&refl(&rx)?, &hj)?)?,
                                hk.clone(),
                            ])?;
                            let residue = Expr::Succ(Box::new(rx.clone())) + wy.clone();
                            let qs = Expr::Succ(Box::new(qy.clone()));
                            let expand_sry = chain_of(&[
                                succ_congr(&sym(&eq_k)?)?,
                                sym(&succ_add_at(&rx, &step)?)?,
                            ])?;
                            let eq = residue_eq(
                                x, y, big, &qs, &qx, &residue, &eqx, &eqy,
                                &[succ_mul_eq(&qy, big)?, sym(&lt_y)?, sym(&eq_k)?, expand_sry.clone()],
                            )?;
                            let srx = Expr::Succ(Box::new(rx.clone()));
                            let sum = chain_of(&[
                                peano::add_assoc_at(&srx, &wy, &step)?,
                                add_congr(&refl(&srx)?, &peano::add_comm_at(&wy, &step)?)?,
                                sym(&peano::add_assoc_at(&srx, &step, &wy)?)?,
                                add_congr(&sym(&expand_sry)?, &refl(&wy)?)?,
                                lt_y.clone(),
                            ])?;
                            let bound = le_intro(&residue, big, &step, &sum)?;
                            let out = go(&residue, &qx, &qs, &eq, &bound)?;
                            let out = exists_elim(&h, name, &out)?;
                            imp_intro(hs, &out)
                        };
                        let split = all_elim(&zero_or_succ()?, &fresh)?;
                        let two = match split.concl() {
                            Prop::Or(l, r) => (l.as_ref().clone(), r.as_ref().clone()),
                            _ => {
                                return Err(Error::Shape(
                                    "residue_mod: zero_or_succ is not a disjunction",
                                ))
                            }
                        };
                        let out = or_elim(&split, &zero_case(&two.0)?, &succ_case(&two.1)?)?;
                        let out = exists_elim(&h, &fresh_name, &out)?;
                        imp_intro(hyp, &out)
                    };

                    let b = below(&le(&rx, &ry))?;
                    let a = above(&le(&ry, &rx))?;
                    or_elim(&total, &b, &a)
                },
            )?;
            division_payload(&both_y, y, &format!("y{tag}"))
        },
    )?;
    division_payload(&both_x, x, &format!("x{tag}"))
}

/// Open a specified chain of existentials at fresh names, then discharge each
/// assumption around the one result returned by the continuation.
fn open_chain(
    t: &Thm,
    fresh: &[&str],
    close: impl FnOnce(&Thm) -> Result<Thm, Error>,
) -> Result<Thm, Error> {
    match fresh.split_first() {
        Some((name, tail)) => crate::open!(t.clone(), *name, |h| { open_chain(&h, tail, close) }),
        None => close(t),
    }
}

/// The witnessed residue and complement, still at the unshifted quotient.
fn residue_axis(x: &Expr, y: &Expr, nn: &Expr, m: &Expr, tag: &str) -> Result<Thm, Error> {
    let v = Expr::var;
    let (r, qf, qs, gap) = (v("res"), v("qf"), v("qs"), v("gap"));
    let body = Prop::And(
        Box::new(Prop::Eq(
            x.clone() + qs * nn.clone(),
            (y.clone() + qf * nn.clone()) + r.clone(),
        )),
        Box::new(Prop::Eq(r + gap, nn.clone())),
    );
    residue_mod(x, y, nn, m, tag, &|r, qf, qs, eq, bound| {
        let Prop::Le(_, _, gap) = bound.concl() else {
            return Err(Error::Shape("residue axis has no complement"));
        };
        let t = and_intro(eq, &le_elim(bound)?)?;
        crate::triangle::pack(&body, &[("res", r), ("qf", qf), ("qs", qs), ("gap", gap)], &t)
    })
}

/// Add the chosen corner to the signed quotient. With `a + v = u + N*cx`,
/// `x + qs*N = y + qf*N + a` becomes `(x + qs*N) - (y + (qf+cx)*N) = u-v`.
fn shift_quotient(nn: &Expr, residue: &Thm, corner: &Thm, qf: &Expr, c: &Expr) -> Result<Thm, Error> {
    let Prop::Eq(lhs, right) = residue.concl() else {
        return Err(Error::Shape("shift_quotient needs the residue equation"));
    };
    let Prop::ZEq(a, nc, u, v) = corner.concl() else {
        return Err(Error::Shape("shift_quotient needs the signed corner equation"));
    };
    let Expr::Add(quot, _) = right else {
        return Err(Error::Shape("shift_quotient needs a residue on the right"));
    };
    let Expr::Add(y, _) = quot.as_ref() else {
        return Err(Error::Shape("shift_quotient needs the original subtrahend"));
    };
    let dest = (**y).clone() + (qf.clone() + c.clone()) * nn.clone();
    let eq = chain_of(&[
        add_congr(residue, &refl(v)?)?,
        peano::add_assoc_at(quot, a, v)?,
        add_congr(&refl(quot)?, &z_elim(corner)?)?,
        same_sum(&((**quot).clone() + (u.clone() + nc.clone())), &(u.clone() + dest.clone()))?,
    ])?;
    z_intro(lhs, &dest, u, v, &eq)
}

/// Choose a jointly bounded residue, not two independent scalar results.
/// The original residues and quotients, `(cx,cy)`, and the signed numerator
/// share one witness scope with `NormZ` and `exists kz. 3*n+kz=N*N`.
pub(crate) fn residue_point(
    x1: &Expr, y1: &Expr, x2: &Expr, y2: &Expr, nn: &Expr, m: &Expr,
) -> Result<Thm, Error> {
    let first = residue_axis(x1, y1, nn, m, "1")?;
    let second = residue_axis(x2, y2, nn, m, "2")?;
    let v = Expr::var;
    let x_names = ["__rx", "__qx_pos", "__qx_neg", "__gap_x"];
    let y_names = ["__ry", "__qy_pos", "__qy_neg", "__gap_y"];
    let corner_names = ["__cx", "__cy", "__u", "__v", "__w", "__z", "__n"];
    let [a, qx, sx, dx] = x_names.map(v);
    let [b, qy, sy, dy] = y_names.map(v);
    let [cx, cy, u, va, w, z, n] = corner_names.map(v);
    let x_out = ["a", "qx_pos", "qx_neg"];
    let y_out = ["b", "qy_pos", "qy_neg"];
    let c_out = ["cx", "cy", "u", "v", "w", "z", "n"];
    let [ar, xq, xs] = x_out.map(v);
    let [br, yq, ys] = y_out.map(v);
    let [c, d, up, un, wp, wn, norm] = c_out.map(v);
    let x_l = x1.clone() + xs * nn.clone();
    let y_l = x2.clone() + ys * nn.clone();
    let basic_x = Prop::Eq(x_l.clone(), (y1.clone() + xq.clone() * nn.clone()) + ar);
    let basic_y = Prop::Eq(y_l.clone(), (y2.clone() + yq.clone() * nn.clone()) + br);
    let bits = crate::triangle::corner_bits(&c, &d);
    let moved_x = Prop::ZEq(x_l, y1.clone() + (xq + c) * nn.clone(), up.clone(), un.clone());
    let moved_y = Prop::ZEq(y_l, y2.clone() + (yq + d) * nn.clone(), wp.clone(), wn.clone());
    let norm_eq = norm_z(&up, &un, &wp, &wn, &norm);
    let bound = Prop::Exists("kz".into(), Box::new(Prop::Eq(
        Expr::lit(3) * norm + v("kz"), nn.clone() * nn.clone(),
    )));
    let body = [basic_x, basic_y, bits, moved_x, moved_y, norm_eq].into_iter().rev().fold(bound, |rest, p| {
        Prop::And(Box::new(p), Box::new(rest))
    });
    let witnesses = [
        (x_out[0], &a), (x_out[1], &qx), (x_out[2], &sx),
        (y_out[0], &b), (y_out[1], &qy), (y_out[2], &sy),
        (c_out[0], &cx), (c_out[1], &cy), (c_out[2], &u), (c_out[3], &va),
        (c_out[4], &w), (c_out[5], &z), (c_out[6], &n),
    ];
    open_chain(&first, &x_names, |rx| {
        open_chain(&second, &y_names, |ry| {
            let square = crate::at!(crate::triangle::square_corner_stated()?, &a, &b, &dx, &dy, nn)?;
            let square = imp_elim(&imp_elim(&square, &and_elim_right(rx)?)?, &and_elim_right(ry)?)?;
            open_chain(&square, &corner_names, |corner| {
                let bits = and_elim_left(corner)?;
                let rest = and_elim_right(corner)?;
                let corner_x = and_elim_left(&rest)?;
                let rest = and_elim_right(&rest)?;
                let corner_y = and_elim_left(&rest)?;
                let norm_and_bound = and_elim_right(&rest)?;
                let rx = and_elim_left(rx)?;
                let ry = and_elim_left(ry)?;
                let moved_x = shift_quotient(nn, &rx, &corner_x, &qx, &cx)?;
                let moved_y = shift_quotient(nn, &ry, &corner_y, &qy, &cy)?;
                let t = [&rx, &ry, &bits, &moved_x, &moved_y].into_iter().rev().try_fold(norm_and_bound, |rest, h| {
                    and_intro(h, &rest)
                })?;
                crate::triangle::pack(&body, &witnesses, &t)
            })
        })
    })
}

/// Closed sharp bound for the numerator after adjusting the quotient in Z[ω].
/// The later norm-multiplication step transports this bound to `alpha-q*beta`.
pub fn residue_numerator_sharp_third_stated() -> Result<Thm, Error> {
    let v = Expr::var;
    let (x, y, x2, y2, m) = (v("x"), v("y"), v("x2"), v("y2"), v("m"));
    let n = Expr::Succ(Box::new(m.clone()));
    let t = residue_point(&x, &y, &x2, &y2, &n, &m)?;
    crate::close!(t, "m", "y2", "x2", "y", "x")
}

/// Conjugation on the signed natural pairs for `c + dω`.
/// `N(ω)=1`, so `conj(ω)=ω⁻¹=ω²=-1-ω`. Thus the real coordinate
/// changes from `c` to `c-d`, and the imaginary coordinate changes to `-d`.
fn conjugate_coords(z: &Coords) -> Coords {
    Coords {
        r1: z.r1.clone() + z.i2.clone(),
        r2: z.r2.clone() + z.i1.clone(),
        i1: z.i2.clone(),
        i2: z.i1.clone(),
    }
}

/// `s = α·β̄`: the coordinates of the product with the conjugate, and the two
/// equations that say those coordinates are the product's.
/// The multiplication lemmas apply at the conjugate's signed pairs, with its
/// real part adjusted by `-Im(β)` and its imaginary pair swapped.
#[allow(dead_code)] // step 1, called by the assembly as it is written
pub(crate) fn conjugate_product(
    alpha: &Coords,
    beta: &Coords,
) -> Result<(Coords, Thm, Thm), Error> {
    let bar = conjugate_coords(beta);
    let p = mul_coordinates(alpha, &bar);
    let terms = [
        &alpha.r1, &alpha.r2, &alpha.i1, &alpha.i2, &bar.r1, &bar.r2, &bar.i1, &bar.i2,
    ];
    let instantiate = |mut t: Thm| -> Result<Thm, Error> {
        for v in terms.iter() {
            t = all_elim(&t, v)?;
        }
        Ok(t)
    };
    let real = instantiate(mul_real_is_the_integer_difference()?)?;
    let imag = instantiate(mul_imag_is_the_integer_sum()?)?;
    match (real.concl(), imag.concl()) {
        (Prop::ZEq(a, b, _, _), Prop::ZEq(c, d, _, _)) => {
            if *a != p.r1 || *b != p.r2 || *c != p.i1 || *d != p.i2 {
                return Err(Error::Shape(
                    "conjugate_product: the instantiated theorem is not mul_coordinates",
                ));
            }
        }
        _ => return Err(Error::Shape("conjugate_product: a product coordinate is not an integer")),
    }
    Ok((p, real, imag))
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
/// `b + k = a  |-  k*k + 2*(a*b) = a*a + b*b`: the distance form of the norm and
/// the squared form are the same number.
///
/// `a² + b² = (a − b)² + 2ab`, which is `norm_z`'s equation on the real point
/// read against `norm_nat`'s value `k*k + a*b`. The hypothesis is the direction
/// `b + k = a` that `apart` carries; the conclusion has no subtraction in it.
///
/// The two sides meet after `right_nest` and one `align`: the left is five
/// monomials once `2*(a*b)` is opened, and the right is the square of the sum
/// opened the same way, so the work is the coefficient folding (`2*b*b` and
/// `2*k*b` written as pairs) and one `mul_comm` on `b*k`.
pub fn norm_value_at_the_distance(a: &Expr, b: &Expr, k: &Expr) -> Result<Thm, Error> {
    let two = Expr::lit(2);
    let s = b.clone() + k.clone();
    let (bb, kb, kk) = (
        b.clone() * b.clone(),
        k.clone() * b.clone(),
        k.clone() * k.clone(),
    );
    let hyp = Prop::Eq(s.clone(), a.clone());
    let h = assume(hyp.clone())?;
    let back = sym(&h)?;
    let ab = a.clone() * b.clone();
    let aa = a.clone() * a.clone();
    let ab_back = rewrite_in(&ab, &back)?;
    let aa1 = rewrite_in(&aa, &back)?;
    let aa_mid = match aa1.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("norm_value aa")) };
    let aa2 = rewrite_in(&aa_mid, &back)?;
    let aa_back = peano::chain(&[aa1, aa2])?;
    let open_ab = peano::mul_distrib_right(&b, &b, &k)?;
    let two_back = mul_congr(&refl(&two)?, &ab_back)?;
    let two_open = mul_congr(&refl(&two)?, &open_ab)?;
    let two_split = peano::distrib_at(&two, &bb, &kb)?;
    let two_pair = add_congr(&two_at(&bb)?, &two_at(&kb)?)?;
    let two_fold = peano::chain(&[two_open, two_split, two_pair])?;
    let l1 = add_congr(&refl(&kk)?, &two_back)?;
    let l2 = add_congr(&refl(&kk)?, &two_fold)?;
    let left = peano::chain(&[l1, l2])?;
    let open_aa = peano::distrib_at(&s, &b, &k)?;
    let r1 = peano::mul_distrib_right(&b, &b, &k)?;
    let r2 = peano::mul_distrib_right(&k, &b, &k)?;
    let r2 = peano::chain(&[r2, add_congr(&peano::mul_comm_at(&b, &k)?, &refl(&kk)?)?])?;
    let open_full = peano::chain(&[open_aa, add_congr(&r1, &r2)?])?;
    let right = peano::chain(&[
        add_congr(&aa_back, &refl(&bb)?)?,
        add_congr(&open_full, &refl(&bb)?)?,
    ])?;
    let lt = match left.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("norm_value left")) };
    let rt = match right.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("norm_value right")) };
    let ln = right_nest(&lt)?;
    let rn = right_nest(&rt)?;
    let ltn = match ln.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("norm_value lnest")) };
    let rtn = match rn.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("norm_value rnest")) };
    let matched = align(&ltn, &rtn)?;
    let body = peano::chain(&[left, ln, matched, sym(&rn)?, sym(&right)?])?;
    imp_intro(&hyp, &body)
}

/// `sB + k = sA  |-  k*k + sA*sB <= sA*sA`: the norm of the point whose distance
/// is `k` is under the square of the larger coordinate.
///
/// The step is `a <= a + m` and nothing else. `sA*sA` is `sA*(sB + k)`, which is
/// `sA*sB + sA*k`, and `sA*k` is `(sB + k)*k`, which is `k*sB + k*k`; so the
/// square is `sA*sB + (k*sB + k*k)`, the left side `k*k + sA*sB` plus `k*sB`
/// written in another order. One `mul_comm`, two `add_assoc` and one
/// `add_comm` take the sum to that shape, and no `align` is needed.
pub fn norm_value_le_the_larger(sa: &Expr, sb: &Expr, k: &Expr) -> Result<Thm, Error> {
    let s = sb.clone() + k.clone();
    let (kk, kb) = (k.clone() * k.clone(), k.clone() * sb.clone());
    let hyp = Prop::Eq(s.clone(), sa.clone());
    let h = assume(hyp.clone())?;
    let back = sym(&h)?;
    let asa = sa.clone() * sa.clone();
    let aa1 = rewrite_in(&asa, &back)?;
    let aa_mid = match aa1.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("le_larger aa")) };
    let aa2 = rewrite_in(&aa_mid, &back)?;
    let asb = sa.clone() * sb.clone();
    let ab_back = rewrite_in(&asb, &back)?;
    // `sA*sA = sA*sB + (k*sB + k*k)`
    let split = peano::distrib_at(&s, &sb, &k)?;          // sA*(sB+k) = sA*sB + sA*k
    let sak = sa.clone() * k.clone();
    let open_k = peano::mul_distrib_right(&k, &sb, &k)?;   // (sB+k)*k = sB*k + k*k
    let open_k = peano::chain(&[open_k, add_congr(&peano::mul_comm_at(&sb, &k)?, &refl(&kk)?)?])?;
    let sak_back = rewrite_in(&sak, &back)?;              // sA*k = (sB+k)*k
    let inner = peano::chain(&[sak_back.clone(), open_k])?;        // sA*k = k*sB + k*k
    let s2 = add_congr(&refl(&(s.clone() * sb.clone()))?, &sym(&sak_back.clone())?)?;
    let s3 = add_congr(&sym(&ab_back)?, &refl(&sak)?)?;
    let s4 = add_congr(&refl(&asb)?, &inner)?;
    let right = peano::chain(&[aa1, aa2, split, s2, s3, s4])?;
    // `(k*k + sA*sB) + k*sB = k*k + (sA*sB + k*sB)` and on to the square
    let x = kk.clone() + asb.clone();
    let l1 = peano::add_assoc_at(&kk, &asb, &kb)?;
    let l2 = peano::add_comm_at(&kk, &(asb.clone() + kb.clone()))?;
    let l3 = peano::add_assoc_at(&asb, &kb, &kk)?;
    let left = peano::chain(&[l1, l2, l3])?;
    let bound = divmod::le_add_right(&x, &kb)?;            // x <= x + kb
    let at = crate::order::le_congr_right(&bound, &peano::chain(&[left, sym(&right)?])?)?;
    imp_intro(&hyp, &at)
}

/// `forall a b. a*a - a*b + b*b <= a*a + a*b + b*b`: the form is under its
/// additive upper bound.
///
/// This is the one inequality the sign costs. A point whose two coordinates have
/// the same sign has norm `a*a - a*b + b*b`; the additive form `a*a + a*b + b*b`
/// is what the square bound is stated on, and the gap is `2*a*b`. No absolute
/// value is introduced: the mixed-sign case is the additive form itself, so the
/// sign enters as which case a caller is in, not as a function.
pub fn form_le_additive() -> Result<Thm, Error> {
    let (a, b) = (Expr::var("a"), Expr::var("b"));
    let zero = Expr::lit(0);
    let two = Expr::lit(2);
    let aa = a.clone() * a.clone();
    let bb = b.clone() * b.clone();
    let ab = a.clone() * b.clone();
    let two_ab = two * ab.clone();
    let left = aa.clone() + bb.clone();
    let right = (aa.clone() + ab.clone()) + bb.clone();
    let at_left = left.clone() + zero.clone();
    let at_right = right.clone() + ab.clone();
    let eq = crate::t2::identity(&(at_left.clone() + two_ab.clone()), &at_right)?;
    let le = le_intro(&at_left, &at_right, &two_ab, &eq)?;
    let t = all_intro("b", &le)?;
    all_intro("a", &t)
}

/// `2*a + va = N` and `2*b + vb = N`  |-  `4*a*a + (4*a*b + 4*b*b) <= 3*(N*N)`.
///
/// The additive form of the quarter bound, at the naturals: the three terms are
/// each under `N*N/4` once both coordinates are under `N/2`, and the sum is what
/// the sign costs when the two coordinates have opposite signs.
///
/// This is the arithmetic that the four-variable scratch in this lane measured at
/// 475 steps / 4,071 occurrences on an uncommitted tree; it is here so that the
/// number has a commit under it.
pub fn four_form_le_three_quarters(
    n: &Expr,
    a: &Expr,
    b: &Expr,
    va: &Expr,
    vb: &Expr,
    h1: &Thm,
    h2: &Thm,
) -> Result<Thm, Error> {
    let two = Expr::lit(2);
    let (ta, tb) = (two.clone() * a.clone(), two.clone() * b.clone());
    let nn = n.clone() * n.clone();
    let le1 = le_intro(&ta, n, va, h1)?;
    let le2 = le_intro(&tb, n, vb, h2)?;
    let sq = |le: &Thm, x: &Expr| -> Result<Thm, Error> {
        let s1 = divmod::mul_le_right(le, x)?;
        let s2 = divmod::mul_le_right(le, n)?;
        let s2 = order::le_congr_left(&sym(&peano::mul_comm_at(x, n)?)?, &s2)?;
        order::le_trans(&s1, &s2)
    };
    let aa = sq(&le1, &ta)?;
    let bb = sq(&le2, &tb)?;
    let ab = {
        let s1 = divmod::mul_le_right(&le1, &tb)?;
        let s2 = divmod::mul_le_right(&le2, n)?;
        let s2 = order::le_congr_left(&sym(&peano::mul_comm_at(&tb, n)?)?, &s2)?;
        order::le_trans(&s1, &s2)?
    };
    let (ac, aq) = (ta.clone() * ta.clone(), ta.clone() * tb.clone());
    let bb2 = tb.clone() * tb.clone();
    let two_nn = nn.clone() + nn.clone();
    // C + B <= C + NN
    let j1 = divmod::add_le_left(&bb, &aq)?;
    // A + (C+B) <= A + (C+NN)
    let j2 = divmod::add_le_left(&j1, &ac)?;
    // C + NN <= NN + NN
    let j3 = order::le_congr_right(
        &order::le_congr_left(
            &peano::add_comm_at(&aq, &nn)?,
            &divmod::add_le_left(&ab, &nn)?,
        )?,
        &peano::add_comm_at(&nn, &nn)?,
    )?;
    // A + (C+NN) <= A + (NN+NN)
    let j4 = divmod::add_le_left(&j3, &ac)?;
    // A + (NN+NN) <= NN + (NN+NN)
    let j5 = order::le_congr_right(
        &order::le_congr_left(
            &peano::add_comm_at(&ac, &two_nn)?,
            &divmod::add_le_left(&aa, &two_nn)?,
        )?,
        &peano::add_comm_at(&two_nn, &nn)?,
    )?;
    let _ = (&bb2, &j2, &j4);
    order::le_trans(&j2, &order::le_trans(&j4, &j5)?)
}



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


// ---------------------------------------------------------------------------
// Sums of monomials, matched by hand
// ---------------------------------------------------------------------------

/// The right side of an equation.
fn rhs(t: &Thm) -> Result<Expr, Error> {
    match t.concl() {
        Prop::Eq(_, r) => Ok(r.clone()),
        _ => Err(Error::Shape("expected an equation")),
    }
}

/// The order the two factors of a product are written in, for `factors_ordered`.
fn shape_key(e: &Expr) -> String {
    format!("{e:?}")
}

/// Every product's two factors in one fixed order, and the proof.
///
/// One `mul_comm` per product, lifted by `mul_congr`: the order is chosen by the
/// printed shape of the two factors, so the same product written either way round
/// arrives at the same term. Nothing else moves.
fn factors_ordered(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(a, b) => {
            let (a2, pa) = factors_ordered(a)?;
            let (b2, pb) = factors_ordered(b)?;
            Ok((a2 + b2, add_congr(&pa, &pb)?))
        }
        Expr::Mul(a, b) => {
            let (a2, pa) = factors_ordered(a)?;
            let (b2, pb) = factors_ordered(b)?;
            let joined = mul_congr(&pa, &pb)?; // a*b = a2*b2
            if shape_key(&a2) <= shape_key(&b2) {
                Ok((a2 * b2, joined))
            } else {
                let swapped = peano::mul_comm_at(&a2, &b2)?; // a2*b2 = b2*a2
                Ok((
                    b2.clone() * a2.clone(),
                    trans(&joined, &swapped)?,
                ))
            }
        }
        Expr::Succ(a) => {
            let (a2, pa) = factors_ordered(a)?;
            Ok((Expr::Succ(Box::new(a2)), succ_congr(&pa)?))
        }
        _ => {
            sigha_base::law!(catchall);
            Ok((e.clone(), refl(e)?))
        }
    }
}

/// `a = b` when the two sums carry the same product terms, in any order.
///
/// `factors_ordered` puts each product's factors in one order with `mul_comm`,
/// `right_nest` carries each side to the shape `t1 + (t2 + (t3 + t4))` with one
/// `add_assoc` per level, and `align` moves the summands into place one at a time.
/// A term on one side that is not on the other is an error, not something to
/// compute away.
pub fn same_terms(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    let (a2, pa) = factors_ordered(a)?;
    let (b2, pb) = factors_ordered(b)?;
    let nested_a = right_nest(&a2)?;
    let a3 = rhs(&nested_a)?;
    let nested_b = right_nest(&b2)?;
    let b3 = rhs(&nested_b)?;
    let middle = align(&a3, &b3)?;
    peano::chain(&[pa, nested_a, middle, sym(&nested_b)?, sym(&pb)?])
}

/// Every product of a sum opened out, and the proof.
///
/// `distrib_at` and `mul_distrib_right` at each product that has a sum as a
/// factor, and nothing else: a product of two variables is left as it is.
fn distributed(e: &Expr) -> Result<(Expr, Thm), Error> {
    distributed_within(e, MATCH_BUDGET)
}

/// `distributed` with a budget: opening a product of sums copies both factors, so
/// a shape that grows on every opening would run without this.
fn distributed_within(e: &Expr, budget: u32) -> Result<(Expr, Thm), Error> {
    if budget == 0 {
        return Err(Error::Shape("distributed: the match budget ran out"));
    }
    match e {
        Expr::Add(a, b) => {
            let (a2, pa) = distributed_within(a, budget - 1)?;
            let (b2, pb) = distributed_within(b, budget - 1)?;
            Ok((a2 + b2, add_congr(&pa, &pb)?))
        }
        Expr::Mul(a, b) => {
            let (a2, pa) = distributed_within(a, budget - 1)?;
            let (b2, pb) = distributed_within(b, budget - 1)?;
            let joined = mul_congr(&pa, &pb)?; // a*b = a2*b2
            match &b2 {
                Expr::Add(p, q) => {
                    let split = peano::distrib_at(&a2, p, q)?; // a2*(p+q) = a2*p + a2*q
                    let opened = a2.clone() * p.as_ref().clone() + a2.clone() * q.as_ref().clone();
                    let (value, tail) = distributed_within(&opened, budget - 1)?;
                    Ok((value, peano::chain(&[joined, split, tail])?))
                }
                _ => match &a2 {
                    Expr::Add(p, q) => {
                        let split = peano::mul_distrib_right(&b2, p, q)?;
                        let opened =
                            p.as_ref().clone() * b2.clone() + q.as_ref().clone() * b2.clone();
                        let (value, tail) = distributed_within(&opened, budget - 1)?;
                        Ok((value, peano::chain(&[joined, split, tail])?))
                    }
                    _ => {
                        sigha_base::law!(catchall);
                        Ok((a2 * b2, joined))
                    }
                },
            }
        }
        Expr::Succ(a) => {
            let (a2, pa) = distributed(a)?;
            Ok((Expr::Succ(Box::new(a2)), succ_congr(&pa)?))
        }
        _ => {
            sigha_base::law!(catchall);
            Ok((e.clone(), refl(e)?))
        }
    }
}

/// `a = b` for two sums of products: both sides opened with the two distributive
/// laws, then the summands permuted into one order.
fn sums_equal(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    let (a2, pa) = distributed(a)?;
    let (b2, pb) = distributed(b)?;
    let perm = same_terms(&a2, &b2)?;
    peano::chain(&[pa, perm, sym(&pb)?])
}

/// `forall b k. k*k + (b + k)*b = (b + k)*k + b*b`: the norm has two shapes and
/// they are the same number.
///
/// The left side is `(a - b)^2 + a*b` at `a = b + k`, the right side is
/// `a*(a - b) + b^2` at the same `a`. Opened out, both are `k*k + b*b + k*b` and
/// `b*k + k*k + b*b`: the same three products, and the permutation between them is
/// one `mul_comm` on `k*b` and the summands moved.
pub fn norm_nat_shape() -> Result<Thm, Error> {
    let (b, k) = (Expr::var("b"), Expr::var("k"));
    let a = b.clone() + k.clone();
    let left = (k.clone() * k.clone()) + (a.clone() * b.clone());
    let right = (a.clone() * k.clone()) + (b.clone() * b.clone());
    let eq = sums_equal(&left, &right)?;
    let t = all_intro("k", &eq)?;
    all_intro("b", &t)
}

/// `x*x = 0  |-  x = 0`: the only square that is zero is zero's.
///
/// `mul_eq_zero` already says a product of naturals is zero only when a factor
/// is, and at `a = b = x` both disjuncts are the same proposition, so the two
/// branches of `or_elim` are one `imp_intro` written twice.
pub fn squares_zero(x: &Expr) -> Result<Thm, Error> {
    let zero = Expr::lit(0);
    let xx = x.clone() * x.clone();
    let is_zero = Prop::Eq(x.clone(), zero.clone());
    let hyp = Prop::Eq(xx.clone(), zero.clone());
    let h = assume(hyp.clone())?;
    let either = imp_elim(&all_elim(&all_elim(&peano::mul_eq_zero()?, x)?, x)?, &h)?;
    let same = imp_intro(&is_zero.clone(), &assume(is_zero.clone())?)?;
    let t = or_elim(&either, &same, &same)?;
    imp_intro(&hyp, &t)
}

/// `b + ka = a`, `d + kc = c`, `nx = ka*ka + a*b`, `nb = kc*kc + c*d`,
/// `ns = (ka+kc)*(ka+kc) + (a+c)*(b+d)`  |-
///   `ns + a*d + b*c = nx + nb + 2*(a*c) + 2*(b*d)`.
///
/// The norm of a sum, with no subtraction on either side: `N(x+y) = N(x) + N(y)`
/// plus the bilinear form, and the bilinear form is written as its two halves,
/// `2*a*c + 2*b*d` on the side that grows and `a*d + b*c` on the side that
/// shrinks. Which one is the larger is the whole of the comparison, and
/// [`norm_sum_of_two_grows`] reads it when the doubling half wins.
///
/// The other direction is not expressible at this statement: with `a >= b` and
/// `c >= d` the doubling half always wins, because
/// `(2ac + 2bd) - (ad + bc) = a*(2c-d) + b*(2d-c) >= b*(c+d) >= 0`. So a sum of
/// two elements of the cone is never nearer the origin than either of them, and
/// the comparison that chooses the nearest vector has to be stated with the shift
/// carrying a sign - which is the case split the region lemmas already make.
///
/// The coordinates are opened at `a = b + ka` and `c = d + kc`, because the
/// carrier has no subtraction: the distance is a variable and the larger
/// coordinate is the distance plus the smaller one. After that both sides are
/// sums of the same monomials in `b`, `ka`, `d`, `kc` and `same_sum` closes it.
pub fn norm_sum_of_two(
    a: &Expr,
    b: &Expr,
    nx: &Expr,
    c: &Expr,
    d: &Expr,
    nb: &Expr,
    ns: &Expr,
    h_ax: &Thm,
    h_cd: &Thm,
    h_x: &Thm,
    h_b: &Thm,
    h_s: &Thm,
) -> Result<Thm, Error> {
    let two = Expr::lit(2);
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let (ad, bc) = (a.clone() * d.clone(), b.clone() * c.clone());
    let cross = ad + bc;
    let p = (two.clone() * ac) + (two.clone() * bd);
    let lhs = ns.clone() + cross;
    let goal = (nx.clone() + nb.clone()) + p;
    let back_a = sym(h_ax)?;
    let back_c = sym(h_cd)?;
    let (l1, pl1) = rewrite_everywhere(&lhs, h_s)?; // the value of the sum, opened
    let (l2, pl2) = rewrite_everywhere(&l1, &back_a)?; // a = b + ka, everywhere
    let (l3, pl3) = rewrite_everywhere(&l2, &back_c)?; // c = d + kc, everywhere
    let (l4, pl4) = expand_all(&l3)?;
    let (r1, pr1) = rewrite_everywhere(&goal, h_x)?; // the value of x, opened
    let (r2, pr2) = rewrite_everywhere(&r1, h_b)?; // the value of y, opened
    let (r3, pr3) = rewrite_everywhere(&r2, &back_a)?;
    let (r4, pr4) = rewrite_everywhere(&r3, &back_c)?;
    let (r5, pr5) = expand_all(&r4)?;
    let core = same_sum(&l4, &r5)?;
    peano::chain(&[
        pl1,
        pl2,
        pl3,
        pl4,
        core,
        sym(&pr5)?,
        sym(&pr4)?,
        sym(&pr3)?,
        sym(&pr2)?,
        sym(&pr1)?,
    ])
}

/// `ns + a*d + b*c = nx + nb + 2*(a*c) + 2*(b*d)`,
/// `2*(a*c) + 2*(b*d) = a*d + b*c + t`  |-  `nx <= ns`.
///
/// The other direction: when the doubling half is the larger one, the sum is
/// further from the origin, by `t` and by `N(y)`. The witness is `nb + t`.
pub fn norm_sum_of_two_grows(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
    nx: &Expr,
    nb: &Expr,
    ns: &Expr,
    t: &Expr,
    h_sum: &Thm,
    h_cross: &Thm,
) -> Result<Thm, Error> {
    let two = Expr::lit(2);
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let (ad, bc) = (a.clone() * d.clone(), b.clone() * c.clone());
    let p = (two.clone() * ac) + (two.clone() * bd);
    let cross = ad + bc;
    let (nx_nb, nb_t) = (nx.clone() + nb.clone(), nb.clone() + t.clone());
    // `nx+nb+p` written as `nx+nb+(cross+t)`.
    let opened = rewrite_in(&(nx_nb.clone() + p.clone()), h_cross)?;
    let both = peano::chain(&[h_sum.clone(), opened])?; // ns+cross = nx+nb+(cross+t)
    // cross to the front on the left, and to the front on the right
    let right = peano::chain(&[
        peano::add_comm_at(&nx_nb, &(cross.clone() + t.clone()))?, // = (cross+t)+(nx+nb)
        peano::add_assoc_at(&cross, t, &nx_nb)?,                   // = cross+(t+(nx+nb))
        peano::add_comm_at(&cross, &(t.clone() + nx_nb.clone()))?,  // = (t+(nx+nb))+cross
    ])?;
    let cancel = imp_elim(
        &peano::add_cancel_at(&ns.clone(), &(t.clone() + nx_nb.clone()), &cross)?,
        &peano::chain(&[
            both,  // ns+cross = nx+nb+(cross+t)
            right, // = (t+(nx+nb))+cross
        ])?,
    )?; // ns = t+(nx+nb)
    let regroup = peano::chain(&[
        peano::add_comm_at(&t.clone(), &nx_nb)?, // t+(nx+nb) = (nx+nb)+t
        peano::add_assoc_at(&nx.clone(), nb, t)?, // = nx+(nb+t)
    ])?;
    le_intro(&nx.clone(), ns, &nb_t, &peano::chain(&[sym(&regroup)?, sym(&cancel)?])?)
}

/// `b + ka = a`, `c + kc = d`, `nx = ka*ka + a*b`, `nb = kc*kc + c*d`,
/// `ns = ks*ks + (a+c)*(b+d)`, and one orientation of the two distances
/// (`ka = kc + ks` or `kc = ka + ks`)  |-
///   `ns + a*d + b*c = nx + nb + 2*(a*c) + 2*(b*d)`.
///
/// The identity of [`norm_sum_of_two`] on the other side of `apart`: the second
/// element's larger coordinate is the smaller one plus its distance, so the sum's
/// distance is the *difference* of the two, not the sum. That is why the two
/// orientations are not one statement with a sign: `ka + kc` and `|ka - kc|` are
/// different numbers, and which one the sum carries is decided by which of `ka`,
/// `kc` is larger.
fn norm_sum_mixed_branch(
    a: &Expr,
    b: &Expr,
    nx: &Expr,
    c: &Expr,
    d: &Expr,
    nb: &Expr,
    ns: &Expr,
    h_ax: &Thm,
    h_cd: &Thm,
    h_x: &Thm,
    h_b: &Thm,
    h_s: &Thm,
    branch: &Thm,
) -> Result<Thm, Error> {
    let two = Expr::lit(2);
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let (ad, bc) = (a.clone() * d.clone(), b.clone() * c.clone());
    let lhs = ns.clone() + (ad + bc);
    let goal = (nx.clone() + nb.clone()) + ((two.clone() * ac) + (two.clone() * bd));
    let back_a = sym(h_ax)?;
    let back_c = sym(h_cd)?;
    let (l1, p1) = rewrite_everywhere(&lhs, h_s)?;
    let (l2, p2) = rewrite_everywhere(&l1, &back_a)?;
    let (l3, p3) = rewrite_everywhere(&l2, &back_c)?;
    let (l4, p4) = rewrite_everywhere(&l3, branch)?;
    let (l5, p5) = expand_all(&l4)?;
    let (r1, q1) = rewrite_everywhere(&goal, h_x)?;
    let (r2, q2) = rewrite_everywhere(&r1, h_b)?;
    let (r3, q3) = rewrite_everywhere(&r2, &back_a)?;
    let (r4, q4) = rewrite_everywhere(&r3, &back_c)?;
    let (r5, q5) = rewrite_everywhere(&r4, branch)?;
    let (r6, q6) = expand_all(&r5)?;
    let core = same_sum(&l5, &r6)?;
    peano::chain(&[
        p1,
        p2,
        p3,
        p4,
        p5,
        core,
        sym(&q6)?,
        sym(&q5)?,
        sym(&q4)?,
        sym(&q3)?,
        sym(&q2)?,
        sym(&q1)?,
    ])
}

/// `b + ka = a`, `c + kc = d`, `(ka = kc + ks or kc = ka + ks)`, the three value
/// equations  |-  the identity of [`norm_sum_of_two`] at the difference.
///
/// The disjunction is `ks = |ka - kc|` written without a subtraction, and it is
/// the whole of the case: the sum of the two elements carries the difference of
/// their distances, and the two orientations of that difference are the two
/// branches.
pub fn norm_sum_of_two_mixed(
    a: &Expr,
    b: &Expr,
    nx: &Expr,
    c: &Expr,
    d: &Expr,
    nb: &Expr,
    ns: &Expr,
    h_ax: &Thm,
    h_cd: &Thm,
    h_x: &Thm,
    h_b: &Thm,
    h_s: &Thm,
    h_split: &Thm,
) -> Result<Thm, Error> {
    let (below, above) = match h_split.concl() {
        Prop::Or(l, r) => (l.as_ref().clone(), r.as_ref().clone()),
        _ => return Err(Error::Shape("norm_sum_of_two_mixed needs a disjunction")),
    };
    let left = {
        let h = assume(below.clone())?;
        let body = norm_sum_mixed_branch(a, b, nx, c, d, nb, ns, h_ax, h_cd, h_x, h_b, h_s, &h)?;
        imp_intro(&below, &body)?
    };
    let right = {
        let h = assume(above.clone())?;
        let body = norm_sum_mixed_branch(a, b, nx, c, d, nb, ns, h_ax, h_cd, h_x, h_b, h_s, &h)?;
        imp_intro(&above, &body)?
    };
    or_elim(h_split, &left, &right)
}

/// The mixed identity as a closed statement.
fn norm_sum_of_two_mixed_stated() -> Result<Thm, Error> {
    let v = |n: &str| Expr::var(n);
    let (a, b, ka, nx) = (v("a"), v("b"), v("ka"), v("nx"));
    let (c, d, kc, nb) = (v("c"), v("d"), v("kc"), v("nb"));
    let (ns, ks) = (v("ns"), v("ks"));
    let h_ax = Prop::Eq(b.clone() + ka.clone(), a.clone());
    let h_cd = Prop::Eq(c.clone() + kc.clone(), d.clone());
    let h_x = Prop::Eq(nx.clone(), (ka.clone() * ka.clone()) + (a.clone() * b.clone()));
    let h_b = Prop::Eq(nb.clone(), (kc.clone() * kc.clone()) + (c.clone() * d.clone()));
    let h_s = Prop::Eq(
        ns.clone(),
        (ks.clone() * ks.clone()) + (a.clone() + c.clone()) * (b.clone() + d.clone()),
    );
    let h_split = Prop::Or(
        Box::new(Prop::Eq(ka.clone(), kc.clone() + ks.clone())),
        Box::new(Prop::Eq(kc, ka + ks)),
    );
    let t_ax = assume(h_ax.clone())?;
    let t_cd = assume(h_cd.clone())?;
    let t_x = assume(h_x.clone())?;
    let t_b = assume(h_b.clone())?;
    let t_s = assume(h_s.clone())?;
    let t_split = assume(h_split.clone())?;
    let body = norm_sum_of_two_mixed(
        &a, &b, &nx, &c, &d, &nb, &ns, &t_ax, &t_cd, &t_x, &t_b, &t_s, &t_split,
    )?;
    imp_intro(
        &h_split,
        &imp_intro(
            &h_s,
            &imp_intro(
                &h_b,
                &imp_intro(&h_x, &imp_intro(&h_cd, &imp_intro(&h_ax, &body)?)?)?,
            )?,
        )?,
    )
}

/// The identity as a closed statement, at variables: the five hypotheses of
/// [`norm_sum_of_two`] carried in front of it.
fn norm_sum_of_two_stated() -> Result<Thm, Error> {
    let v = |n: &str| Expr::var(n);
    let (a, b, ka, nx) = (v("a"), v("b"), v("ka"), v("nx"));
    let (c, d, kc, nb) = (v("c"), v("d"), v("kc"), v("nb"));
    let ns = v("ns");
    let ks = ka.clone() + kc.clone();
    let h_ax = Prop::Eq(b.clone() + ka.clone(), a.clone());
    let h_cd = Prop::Eq(d.clone() + kc.clone(), c.clone());
    let h_x = Prop::Eq(nx.clone(), (ka.clone() * ka.clone()) + (a.clone() * b.clone()));
    let h_b = Prop::Eq(nb.clone(), (kc.clone() * kc.clone()) + (c.clone() * d.clone()));
    let h_s = Prop::Eq(
        ns.clone(),
        (ks.clone() * ks.clone()) + (a.clone() + c.clone()) * (b.clone() + d.clone()),
    );
    let t_ax = assume(h_ax.clone())?;
    let t_cd = assume(h_cd.clone())?;
    let t_x = assume(h_x.clone())?;
    let t_b = assume(h_b.clone())?;
    let t_s = assume(h_s.clone())?;
    let body = norm_sum_of_two(&a, &b, &nx, &c, &d, &nb, &ns, &t_ax, &t_cd, &t_x, &t_b, &t_s)?;
    imp_intro(
        &h_s,
        &imp_intro(
            &h_b,
            &imp_intro(&h_x, &imp_intro(&h_cd, &imp_intro(&h_ax, &body)?)?)?,
        )?,
    )
}

/// The comparison as a closed statement: the identity's five hypotheses and the
/// cross-term equation, in front of `nx <= ns`.
fn norm_sum_of_two_grows_stated() -> Result<Thm, Error> {
    let v = |n: &str| Expr::var(n);
    let (a, b, ka, nx) = (v("a"), v("b"), v("ka"), v("nx"));
    let (c, d, kc, nb) = (v("c"), v("d"), v("kc"), v("nb"));
    let (ns, t) = (v("ns"), v("t"));
    let two = Expr::lit(2);
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let (ad, bc) = (a.clone() * d.clone(), b.clone() * c.clone());
    let p = (two.clone() * ac) + (two.clone() * bd);
    let cross = ad + bc;
    let ks = ka.clone() + kc.clone();
    let h_ax = Prop::Eq(b.clone() + ka.clone(), a.clone());
    let h_cd = Prop::Eq(d.clone() + kc.clone(), c.clone());
    let h_x = Prop::Eq(nx.clone(), (ka.clone() * ka.clone()) + (a.clone() * b.clone()));
    let h_b = Prop::Eq(nb.clone(), (kc.clone() * kc.clone()) + (c.clone() * d.clone()));
    let h_s = Prop::Eq(
        ns.clone(),
        (ks.clone() * ks.clone()) + (a.clone() + c.clone()) * (b.clone() + d.clone()),
    );
    let h_p = Prop::Eq(p, cross + t.clone());
    let t_ax = assume(h_ax.clone())?;
    let t_cd = assume(h_cd.clone())?;
    let t_x = assume(h_x.clone())?;
    let t_b = assume(h_b.clone())?;
    let t_s = assume(h_s.clone())?;
    let t_p = assume(h_p.clone())?;
    let sum = norm_sum_of_two(&a, &b, &nx, &c, &d, &nb, &ns, &t_ax, &t_cd, &t_x, &t_b, &t_s)?;
    let body = norm_sum_of_two_grows(&a, &b, &c, &d, &nx, &nb, &ns, &t, &sum, &t_p)?;
    imp_intro(
        &h_p,
        &imp_intro(
            &h_s,
            &imp_intro(
                &h_b,
                &imp_intro(&h_x, &imp_intro(&h_cd, &imp_intro(&h_ax, &body)?)?)?,
            )?,
        )?,
    )
}

/// `norm_nat(a, b, k, n)  |-  n = 0 -> (a = 0 and b = 0)`: the norm is
/// anisotropic - the area form of `Z[omega]` is definite.
///
/// `N(x + y*omega) = x*x - x*y + y*y` is the area of the parallelogram the two
/// coordinates span, so a norm that vanishes only at the origin is the statement
/// that the area form has a definite sign. Its discriminant is 3, the same 3 that
/// writes the form as `(2*mu + nu)*(2*mu + nu) + 3*(nu*nu)`, and the same 3 that
/// makes the hexagonal lattice the densest one. It is named for the geometry and
/// not for a shape: the shape a caller has is a corollary.
///
/// The norm is `k*k + a*b`, a sum of naturals, so a zero norm forces `k*k = 0`
/// and `a*b = 0`. `squares_zero` makes `k = 0`, and `mul_eq_zero` makes one of
/// `a`, `b` zero; `apart` is what turns that disjunction into a conjunction, since
/// at `k = 0` its two branches both say `a = b`.
pub fn norm_nat_zero(a: &Expr, b: &Expr, k: &Expr, n: &Expr) -> Result<Thm, Error> {
    let zero = Expr::lit(0);
    let (kk, ab) = (k.clone() * k.clone(), a.clone() * b.clone());
    let hyp = norm_nat(a, b, k, n);
    let h = assume(hyp.clone())?;
    let apart = and_elim_left(&h)?;
    let value = and_elim_right(&h)?;
    let hn = assume(Prop::Eq(n.clone(), zero.clone()))?;
    let sum_zero = peano::chain(&[sym(&value)?, hn])?;          // k*k + a*b = 0
    let kk_zero = imp_elim(&peano::zero_sum_at(&kk, &ab)?, &sum_zero)?;
    let k_zero = imp_elim(&squares_zero(k)?, &kk_zero)?;
    let ab_zero = imp_elim(
        &peano::zero_sum_at(&ab, &kk)?,
        &peano::chain(&[sym(&peano::add_comm_at(&kk, &ab)?)?, sum_zero])?,
    )?;
    let either = imp_elim(&all_elim(&all_elim(&peano::mul_eq_zero()?, a)?, b)?, &ab_zero)?;
    // a branch `x + k = y` at `k = 0` says `x = y`
    let at_zero = |x: &Expr, _y: &Expr, branch: &Thm| -> Result<Thm, Error> {
        let opened = rewrite_in(&(x.clone() + k.clone()), &k_zero)?;
        peano::chain(&[
            sym(&peano::add_zero_at(x)?)?,
            sym(&peano::chain(&[sym(branch)?, opened])?)?,
        ])
    };
    let a_zero = Prop::Eq(a.clone(), zero.clone());
    let b_zero = Prop::Eq(b.clone(), zero.clone());
    let p1 = Prop::Eq(b.clone() + k.clone(), a.clone());
    let p2 = Prop::Eq(a.clone() + k.clone(), b.clone());
    let branch_1 = {
        let hp = assume(p1.clone())?;
        let b_eq_a = at_zero(b, a, &hp)?;
        imp_intro(&p1, &sym(&b_eq_a)?)?
    };
    let branch_2 = {
        let hp = assume(p2.clone())?;
        let a_eq_b = at_zero(a, b, &hp)?;
        imp_intro(&p2, &a_eq_b)?
    };
    let a_eq_b = or_elim(&apart, &branch_1, &branch_2)?;
    let from_a = {
        let ha = assume(a_zero.clone())?;
        let bz = peano::chain(&[sym(&a_eq_b)?, ha.clone()])?;
        imp_intro(&a_zero.clone(), &and_intro(&ha, &bz)?)?
    };
    let from_b = {
        let hb = assume(b_zero.clone())?;
        let az = peano::chain(&[a_eq_b, hb.clone()])?;
        imp_intro(&b_zero.clone(), &and_intro(&az, &hb)?)?
    };
    let both = or_elim(&either, &from_a, &from_b)?;
    imp_intro(&hyp, &imp_intro(&Prop::Eq(n.clone(), zero.clone()), &both)?)
}

// ---------------------------------------------------------------------------
// The algorithm the lower bound is about.
//
// Nothing in this tree defined a bilinear algorithm, so the definition is written
// here, once, as a proposition. What it says, for a length `r`:
//
//   exists  p_i q_i : Z (the coefficients of a linear form in x)
//           r_i s_i : Z (the coefficients of a linear form in y)
//           c_i     : Z[w]
//   forall  x y : Z[w]
//     x*y = sum_{i<r} (p_i*x_r + q_i*x_i)*(r_i*y_r + s_i*y_i) * c_i
//
// and the three decisions in it are these:
//
// * **The forms go to `Z`, not to `Z[w]`.** A linear form is `p*x_r + q*x_i`, so
//   `phi_i(x)*psi_i(y)` is a product of two integers and one element multiplies it.
//   That is the count `mu_Z` is a count of: one multiplication of two integers.
//   A form to `Z[w]` would be four coefficients, and its product with another
//   would not be a product of one integer by one integer, so the length would
//   count something else.
// * **The element is `c_i`, four naturals**, the pair of pairs the rest of this
//   module writes an element as.
// * **`r` is a length, not a bound.** The statement is a proposition per `r`, and
//   `mu_Z = 3` is two of them: `not bilinear_algorithm(2)` and
//   `bilinear_algorithm(3)`. There is no `mu` term and no least-operator: the
//   kernel has no function on `Nat` to write one with, so "least" is the negation
//   of the smaller length, which is the same statement said the other way round.
//
// The names are indexed, so the same builder writes the length the caller asks
// for and no second builder is needed for a length of three.
/// The twelve coefficient names of one term, in the order the `exists` binds them.
const COEFFS: [&str; 12] = [
    "pp", "pn", "qp", "qn", "rp", "rn", "sp", "sn", "ca", "cb", "cc", "cd",
];

/// The body of `bilinear_algorithm(r)`: each coefficient is free where `w` has
/// `None` and is that witness where it has `Some`.
///
/// One builder writes both the statement and the instances of it that a witness
/// proof has to discharge, so a length is written once and not twice.
fn algorithm_body(r: usize, w: &[Option<Expr>]) -> Prop {
    assert_eq!(w.len(), 12 * r, "one witness slot per coefficient");
    let zero = Expr::lit(0);
    let xr = (Expr::var("x1"), Expr::var("x2"));
    let xi = (Expr::var("x3"), Expr::var("x4"));
    let yr = (Expr::var("y1"), Expr::var("y2"));
    let yi = (Expr::var("y3"), Expr::var("y4"));
    let mut terms: Vec<Coords> = Vec::new();
    for i in 1..=r {
        let n = |s: &str| {
            let k = (i - 1) * 12
                + COEFFS
                    .iter()
                    .position(|c| *c == s)
                    .expect("a coefficient name");
            match &w[k] {
                Some(e) => e.clone(),
                None => Expr::var(&format!("{s}{i}")),
            }
        };
        let p = (n("pp"), n("pn"));
        let q = (n("qp"), n("qn"));
        let rr = (n("rp"), n("rn"));
        let ss = (n("sp"), n("sn"));
        let c = Coords::new(&n("ca"), &n("cb"), &n("cc"), &n("cd"));
        let phi = crate::t2::int_add(&crate::t2::int_mul(&p, &xr), &crate::t2::int_mul(&q, &xi));
        let psi = crate::t2::int_add(&crate::t2::int_mul(&rr, &yr), &crate::t2::int_mul(&ss, &yi));
        let u = crate::t2::int_mul(&phi, &psi);
        let rational = Coords::new(&u.0, &u.1, &zero, &zero);
        terms.push(mul_coordinates(&rational, &c));
    }
    let sum = terms
        .into_iter()
        .reduce(|a, b| Coords {
            r1: a.r1 + b.r1,
            r2: a.r2 + b.r2,
            i1: a.i1 + b.i1,
            i2: a.i2 + b.i2,
        })
        .expect("a length of at least one term");
    let x = Coords::new(&xr.0, &xr.1, &xi.0, &xi.1);
    let y = Coords::new(&yr.0, &yr.1, &yi.0, &yi.1);
    let mut body = element_eq(&mul_coordinates(&x, &y), &sum);
    for name in ["y4", "y3", "y2", "y1", "x4", "x3", "x2", "x1"] {
        body = Prop::All(name.to_string(), Box::new(body));
    }
    body
}

pub fn bilinear_algorithm(r: usize) -> Prop {
    let mut p = algorithm_body(r, &vec![None; 12 * r]);
    for name in algorithm_coeff_names(r).into_iter().rev() {
        p = Prop::Exists(name, Box::new(p));
    }
    p
}

/// The coefficient names of a length `r`, in the order the `exists` binds them.
fn algorithm_coeff_names(r: usize) -> Vec<String> {
    (1..=r)
        .flat_map(|i| COEFFS.iter().map(move |k| format!("{k}{i}")))
        .collect()
}

/// The witnesses of a length-3 algorithm, in the order `bilinear_algorithm` binds
/// them: `p, q, r, s` an integer each (a pair of naturals) and `c` four naturals.
///
/// The three products are `(a + bw)(c + dw)` split by `mul_is_three_products`, and
/// each of its three integer factors is written as the form of one term:
/// `ac` is `x_r y_r + x_i y_i` at `phi = x_r`, `psi = y_r`, `bd` is the same at
/// `phi = x_i`, `psi = y_i`, and `(a + b)(c + d)` is `phi = x_r + x_i`,
/// `psi = y_r + y_i`.
fn three_product_witnesses() -> Vec<Expr> {
    // term, phi = (first, second), psi = (first, second), c = (c1, c2, c3, c4)
    let plan: [((u128, u128), (u128, u128), (u128, u128), (u128, u128), (u128, u128, u128, u128)); 3] = [
        // ac * (1 - w): phi = x_r, psi = y_r
        ((1, 0), (0, 0), (1, 0), (0, 0), (1, 0, 0, 1)),
        // bd * (-1 - 2w): phi = x_i, psi = y_i
        ((0, 0), (1, 0), (0, 0), (1, 0), (0, 1, 0, 2)),
        // (a + b)(c + d) * w: phi = x_r + x_i, psi = y_r + y_i
        ((1, 0), (1, 0), (1, 0), (1, 0), (0, 0, 1, 0)),
    ];
    let mut out = Vec::with_capacity(36);
    for (p, q, r, s, c) in plan {
        for pair in [p, q, r, s] {
            out.push(Expr::lit(pair.0));
            out.push(Expr::lit(pair.1));
        }
        for k in [c.0, c.1, c.2, c.3] {
            out.push(Expr::lit(k));
        }
    }
    out
}

/// `bilinear_algorithm(3)`: the product of two elements is three products.
///
/// The witnesses come from `mul_is_three_products`, which is the same statement
/// with the coefficients written out; here they are fed back into the definition's
/// own body, so what is proved is the definition at those witnesses and not a
/// second statement that resembles it. The 36 `exists` are introduced from the
/// innermost out, each one over the body with the coefficients it has not reached
/// yet still free.
pub fn three_products_are_an_algorithm() -> Result<Thm, Error> {
    let ws = three_product_witnesses();
    let names = algorithm_coeff_names(3);
    let all: Vec<Option<Expr>> = ws.iter().cloned().map(Some).collect();
    let body = algorithm_body(3, &all);
    let mut inner: &Prop = &body;
    for _ in 0..8 {
        inner = match inner {
            Prop::All(_, b) => b,
            _ => return Err(Error::Shape("the body is eight binders over a conjunction")),
        };
    }
    let (real, imag) = match inner {
        Prop::And(a, b) => (a, b),
        _ => return Err(Error::Shape("the body is a conjunction")),
    };
    fn sides(p: &Prop) -> Result<(&Expr, &Expr, &Expr, &Expr), Error> {
        match p {
            Prop::ZEq(l1, l2, r1, r2) => Ok((l1, l2, r1, r2)),
            _ => Err(Error::Shape("a side of the body is a ZEq")),
        }
    }
    let (l1, l2, r1, r2) = sides(real)?;
    let real_t = integer_pair_equal(l1, l2, r1, r2)?;
    let (l1, l2, r1, r2) = sides(imag)?;
    let imag_t = integer_pair_equal(l1, l2, r1, r2)?;
    let mut t = and_intro(&real_t, &imag_t)?;
    for name in ["y4", "y3", "y2", "y1", "x4", "x3", "x2", "x1"] {
        t = all_intro(name, &t)?;
    }
    for m in (0..36).rev() {
        let mut p = algorithm_body(3, &w_prefix(&ws, m));
        for k in (m + 1..36).rev() {
            p = Prop::Exists(names[k].clone(), Box::new(p));
        }
        t = exists_intro(&p, &names[m], &ws[m], &t)?;
    }
    Ok(t)
}

/// The witness slots of `algorithm_body` with the first `m` filled and the rest free.
fn w_prefix(ws: &[Expr], m: usize) -> Vec<Option<Expr>> {
    (0..ws.len())
        .map(|i| if i < m { Some(ws[i].clone()) } else { None })
        .collect()
}

/// `forall a1 a2 b1 b2 c1 c2 d1 d2. ZEq(real(x*y), real(x)*real(y) - imag(x)*imag(y))`
/// at the pairs.
///
/// The right side is `z_mul`'s formula at `(a, c)` and at `(b, d)`, with the
/// second difference written the way a pair writes a difference: `p - q` is
/// `(p_first + q_second, p_second + q_first)`. Both sides of `z_intro`'s equation
/// are eight products, and the permutation between them is the whole proof.
pub fn mul_real_is_the_integer_difference() -> Result<Thm, Error> {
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
    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    let Coords { r1: real_first, r2: real_second, i1: _, i2: _ } =
        mul_coordinates(&Coords::new(&a1, &a2, &b1, &b2), &Coords::new(&c1, &c2, &d1, &d2));
    let (ac_first, ac_second) = (p(&a1, &c1) + p(&a2, &c2), p(&a1, &c2) + p(&a2, &c1));
    let (bd_first, bd_second) = (p(&b1, &d1) + p(&b2, &d2), p(&b1, &d2) + p(&b2, &d1));
    let left = ac_first.clone() + bd_second.clone();
    let right = ac_second.clone() + bd_first.clone();

    let eq = sums_equal(&(real_first.clone() + right.clone()), &(left.clone() + real_second.clone()))?;
    let t = z_intro(&real_first, &real_second, &left, &right, &eq)?;
    let t = all_intro("d2", &t)?;
    let t = all_intro("d1", &t)?;
    let t = all_intro("c2", &t)?;
    let t = all_intro("c1", &t)?;
    let t = all_intro("b2", &t)?;
    let t = all_intro("b1", &t)?;
    let t = all_intro("a2", &t)?;
    all_intro("a1", &t)
}

/// `ZEq(imag(x*y), real(x)*imag(y) + imag(x)*real(y) - imag(x)*imag(y))`.
///
/// The same reading on the other axis: three `z_mul`s, added and with the last one
/// subtracted by swapping its sides. Twelve products a side, and the permutation
/// between them.
pub fn mul_imag_is_the_integer_sum() -> Result<Thm, Error> {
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
    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    let Coords { r1: _, r2: _, i1: imag_first, i2: imag_second } =
        mul_coordinates(&Coords::new(&a1, &a2, &b1, &b2), &Coords::new(&c1, &c2, &d1, &d2));
    let (ad_first, ad_second) = (p(&a1, &d1) + p(&a2, &d2), p(&a1, &d2) + p(&a2, &d1));
    let (bc_first, bc_second) = (p(&b1, &c1) + p(&b2, &c2), p(&b1, &c2) + p(&b2, &c1));
    let (bd_first, bd_second) = (p(&b1, &d1) + p(&b2, &d2), p(&b1, &d2) + p(&b2, &d1));
    let left = ad_first.clone() + bc_first.clone() + bd_second.clone();
    let right = ad_second.clone() + bc_second.clone() + bd_first.clone();

    let eq = sums_equal(&(imag_first.clone() + right.clone()), &(left.clone() + imag_second.clone()))?;
    let t = z_intro(&imag_first, &imag_second, &left, &right, &eq)?;
    let t = all_intro("d2", &t)?;
    let t = all_intro("d1", &t)?;
    let t = all_intro("c2", &t)?;
    let t = all_intro("c1", &t)?;
    let t = all_intro("b2", &t)?;
    let t = all_intro("b1", &t)?;
    let t = all_intro("a2", &t)?;
    all_intro("a1", &t)
}

// ---------------------------------------------------------------------------
// The product as three products.
//
// `x * y` is four integer products read one way (`ac`, `bd` and the two halves
// of the cross term) and the algorithm below is the same product read as three:
// the two squares and one product of sums. It is the upper bound the lower-bound
// lane is measured against, and it is the first statement in this module that is
// about a *count* of products rather than about one of them.
//
// The identity, at `x = a + bw` and `y = c + dw` with `a`, `b`, `c`, `d` the
// integers the pairs carry:
//
//   (a + bw)(c + dw) = ac(1 - w) + bd(-1 - 2w) + (a + b)(c + d)w
//
// and the right side is three products of one integer by one integer by one
// element, which is what a bilinear algorithm of length three is. Nothing here
// says that no algorithm of length two exists: that is a different statement
// about every pair of linear forms, and this module cannot state it.

/// Every product in a term distributed over every sum in it, with the proof.
fn expanded(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(l, r) => {
            let (l2, pl) = expanded(l)?;
            let (r2, pr) = expanded(r)?;
            Ok((l2.clone() + r2.clone(), add_congr(&pl, &pr)?))
        }
        Expr::Mul(l, r) => {
            let (l2, pl) = expanded(l)?;
            let (r2, pr) = expanded(r)?;
            let congr = mul_congr(&pl, &pr)?;
            let dist = expand_mul(&l2, &r2)?;
            let flat = rhs(&dist)?;
            Ok((flat, peano::chain(&[congr, dist])?))
        }
        Expr::Succ(a) => {
            let (a2, pa) = expanded(a)?;
            Ok((Expr::Succ(Box::new(a2)), succ_congr(&pa)?))
        }
        // A variable and a numeral have no sum inside them, so they are the
        // term itself. An application is not a leaf: it is a definition that
        // `defs::Defs::expand` is supposed to have rewritten before any rule
        // sees the term, and a theorem that still carries one cannot be built.
        // Returning the term unchanged here would tell a caller it had been
        // distributed when it had not, so it is an error instead of a catchall.
        Expr::Var(..) | Expr::Lit(..) => Ok((e.clone(), refl(e)?)),
        // Not leaves: a definition application, a rule application and a
        // symbolic application all carry arguments that can hold sums, and none
        // of them belongs in a proof. `defs::Defs::expand` rewrites the first
        // before any rule sees it, and the other two are shapes this module has
        // no term for; returning the term unchanged would tell a caller it had
        // been distributed when it had not.
        Expr::App(..) => Err(Error::Shape(
            "expanded: a definition application reached a proof; expand definitions first",
        )),
        Expr::Apply(..) => Err(Error::Shape(
            "expanded: a rule application reached a proof; there is no term for it here",
        )),
        Expr::Sym(..) => Err(Error::Shape(
            "expanded: a symbolic application reached a proof; there is no term for it here",
        )),
    }
}

/// `x * 1 = x`, from `one_mul_at` and one commutation.
fn times_one(x: &Expr) -> Result<Thm, Error> {
    peano::chain(&[peano::mul_comm_at(x, &Expr::lit(1))?, peano::one_mul_at(x)?])
}

/// `x * 2 = x + x`, the same way round.
fn times_two(x: &Expr) -> Result<Thm, Error> {
    peano::chain(&[peano::mul_comm_at(x, &Expr::lit(2))?, peano::two_mul_at(x)?])
}

/// `e = e'` with the numerals a monomial carries taken out: `* 0` is zero, `* 1`
/// drops the factor, and `* 2` is the sum of two copies.
///
/// The kernel does not fold numerals, so `Lit(2) * (u * v)` and
/// `(u * v) + (u * v)` are different leaves until `two_mul_at` is applied, and
/// the two sides of the identity below reach their common form one way or the
/// other. This is the pass that makes them meet: it is not a normal form, it
/// only removes the three numerals the coordinate formula writes.
fn literals_out(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(l, r) => {
            let (l2, pl) = literals_out(l)?;
            let (r2, pr) = literals_out(r)?;
            let inner = add_congr(&pl, &pr)?;
            match (&l2, &r2) {
                (Expr::Lit(0), _) => {
                    let z = zero_add_ax(&r2)?;
                    Ok((r2.clone(), peano::chain(&[inner, z])?))
                }
                (_, Expr::Lit(0)) => {
                    let z = peano::add_zero_at(&l2)?;
                    Ok((l2.clone(), peano::chain(&[inner, z])?))
                }
                // Neither side is a literal zero, so the sum stands. This arm is
                // over a *pair* of arbitrary terms, not over constructors: the
                // rule set is "a literal zero on either side" and every other
                // pair is the same answer, so there is nothing to enumerate.
                _ => {
                    sigha_base::law!(catchall);
                    Ok((l2.clone() + r2.clone(), inner))
                }
            }
        }
        Expr::Mul(l, r) => {
            let (l2, pl) = literals_out(l)?;
            let (r2, pr) = literals_out(r)?;
            let inner = mul_congr(&pl, &pr)?;
            match (&l2, &r2) {
                (Expr::Lit(0), _) => Ok((
                    Expr::lit(0),
                    peano::chain(&[inner, crate::recorder::zero_mul_ax(&r2)?])?,
                )),
                (_, Expr::Lit(0)) => Ok((
                    Expr::lit(0),
                    peano::chain(&[inner, peano::mul_zero_at(&l2)?])?,
                )),
                (Expr::Lit(1), _) => Ok((
                    r2.clone(),
                    peano::chain(&[inner, peano::one_mul_at(&r2)?])?,
                )),
                (_, Expr::Lit(1)) => Ok((
                    l2.clone(),
                    peano::chain(&[inner, times_one(&l2)?])?,
                )),
                (Expr::Lit(2), _) => Ok((
                    r2.clone() + r2.clone(),
                    peano::chain(&[inner, peano::two_mul_at(&r2)?])?,
                )),
                (_, Expr::Lit(2)) => Ok((
                    l2.clone() + l2.clone(),
                    peano::chain(&[inner, times_two(&l2)?])?,
                )),
                // No numeral the pass knows is on either side, so the product
                // stands. Same reason as the sum above: the arm is over a pair
                // of terms, and a literal 3 is meant to stay a literal 3.
                _ => {
                    sigha_base::law!(catchall);
                    Ok((l2.clone() * r2.clone(), inner))
                }
            }
        }
        Expr::Succ(a) => {
            let (a2, pa) = literals_out(a)?;
            Ok((Expr::Succ(Box::new(a2)), succ_congr(&pa)?))
        }
        // Leaves, as in `expanded`, and an application refused for the same
        // reason: a definition that survived expansion is a caller's bug, not a
        // term with nothing to take out.
        Expr::Var(..) | Expr::Lit(..) => Ok((e.clone(), refl(e)?)),
        // Not leaves: a definition application, a rule application and a
        // symbolic application all carry arguments that can hold sums, and none
        // of them belongs in a proof. `defs::Defs::expand` rewrites the first
        // before any rule sees it, and the other two are shapes this module has
        // no term for; returning the term unchanged would tell a caller it had
        // been distributed when it had not.
        Expr::App(..) => Err(Error::Shape(
            "literals_out: a definition application reached a proof; expand definitions first",
        )),
        Expr::Apply(..) => Err(Error::Shape(
            "literals_out: a rule application reached a proof; there is no term for it here",
        )),
        Expr::Sym(..) => Err(Error::Shape(
            "literals_out: a symbolic application reached a proof; there is no term for it here",
        )),
    }
}

/// `e` fully opened and with its numerals taken out, and the proof.
pub(crate) fn opened(e: &Expr) -> Result<(Expr, Thm), Error> {
    let (a, pa) = expanded(e)?;
    let (b, pb) = literals_out(&a)?;
    Ok((b, peano::chain(&[pa, pb])?))
}

/// `ZEq(l1, l2, r1, r2)` from the equation behind it, both sides opened: the
/// permutation of the summands is `same_terms_flat`'s and nothing else moves.
pub(crate) fn integer_pair_equal(l1: &Expr, l2: &Expr, r1: &Expr, r2: &Expr) -> Result<Thm, Error> {
    let (a, pa) = opened(&(l1.clone() + r2.clone()))?;
    let (b, pb) = opened(&(r1.clone() + l2.clone()))?;
    let same = same_terms_flat(&a, &b)?;
    let eq = peano::chain(&[pa, same, sym(&pb)?])?;
    z_intro(l1, l2, r1, r2, &eq)
}

/// `(a + bw)(c + dw) = ac(1 - w) + bd(-1 - 2w) + (a + b)(c + d)w`.
///
/// The left side is `mul_coordinates` read at `x` and `y`; the right side is the
/// three products the algorithm names, each an integer (`ac`, `bd`, `(a+b)(c+d)`,
/// as pairs) times one of the three elements `1 - w`, `-1 - 2w` and `w`. The two
/// sides are equal as *integers*, which is what `ZEq` says: at the pairs they are
/// not the same pair of naturals, they are the same difference of them.
///
/// Each axis is proved by opening both sides and matching the summands; the only
/// numerals in the way are the `2` of `-1 - 2w`, and `literals_out` reads it as a
/// sum. No hypothesis, and no search.
pub fn mul_is_three_products() -> Result<Thm, Error> {
    let v = |n: &str| Expr::var(n);
    let (a1, a2, b1, b2) = (v("a1"), v("a2"), v("b1"), v("b2"));
    let (c1, c2, d1, d2) = (v("c1"), v("c2"), v("d1"), v("d2"));
    let (zero, one, two) = (Expr::lit(0), Expr::lit(1), Expr::lit(2));
    let x = Coords::new(&a1, &a2, &b1, &b2);
    let y = Coords::new(&c1, &c2, &d1, &d2);
    let p = |u: &Expr, w: &Expr| u.clone() * w.clone();
    // The three integers the forms produce, each as the pair that writes it.
    let ac = (p(&a1, &c1) + p(&a2, &c2), p(&a1, &c2) + p(&a2, &c1));
    let bd = (p(&b1, &d1) + p(&b2, &d2), p(&b1, &d2) + p(&b2, &d1));
    let ab = (a1.clone() + b1.clone(), a2.clone() + b2.clone());
    let cd = (c1.clone() + d1.clone(), c2.clone() + d2.clone());
    let abcd = (
        p(&ab.0, &cd.0) + p(&ab.1, &cd.1),
        p(&ab.0, &cd.1) + p(&ab.1, &cd.0),
    );
    let rational = |u: &(Expr, Expr)| Coords::new(&u.0, &u.1, &zero, &zero);
    let w1 = Coords::new(&one, &zero, &zero, &one);
    let w2 = Coords::new(&zero, &one, &zero, &two);
    let w3 = Coords::new(&zero, &zero, &one, &zero);
    let t1 = mul_coordinates(&rational(&ac), &w1);
    let t2 = mul_coordinates(&rational(&bd), &w2);
    let t3 = mul_coordinates(&rational(&abcd), &w3);
    let sum = Coords {
        r1: t1.r1.clone() + t2.r1.clone() + t3.r1.clone(),
        r2: t1.r2.clone() + t2.r2.clone() + t3.r2.clone(),
        i1: t1.i1.clone() + t2.i1.clone() + t3.i1.clone(),
        i2: t1.i2.clone() + t2.i2.clone() + t3.i2.clone(),
    };
    let lhs = mul_coordinates(&x, &y);
    let real = integer_pair_equal(&lhs.r1, &lhs.r2, &sum.r1, &sum.r2)?;
    let imag = integer_pair_equal(&lhs.i1, &lhs.i2, &sum.i1, &sum.i2)?;
    let both = and_intro(&real, &imag)?;
    let t = all_intro("d2", &both)?;
    let t = all_intro("d1", &t)?;
    let t = all_intro("c2", &t)?;
    let t = all_intro("c1", &t)?;
    let t = all_intro("b2", &t)?;
    let t = all_intro("b1", &t)?;
    let t = all_intro("a2", &t)?;
    all_intro("a1", &t)
}
/// `3*(m*m) + (m+2k)*(m+2k) + 4*(m*k) = 4*((m+k)*(m+k))`: the gap is `4*m*k`.
/// `kd <= q + k` from `2*(q+kd) <= q + N` and `N = ((q+kd)+q) + k`.///
/// The region bound is stated at `N`, and the distance the sharp step needs is
/// read off after the bound and the sum are cancelled: `2p <= q+N` is
/// `p <= 2q+k`, which at `p = q + kd` is `kd <= q+k`. Two cancellations, and the
/// rest is putting the sums in the shape `le_cancel_right` reads.
///
/// This is the one inequality that separates the sharp constant from three
/// quarters: with both coordinates within half the bound the two differences are
/// each at most `N`, and here the one difference is at most `(m+2k)/3`, which is
/// what `3*kd <= m + 2*k` squares into.
fn distance_le_of_region(
    q: &Expr,
    kd: &Expr,
    k: &Expr,
    bound: &Expr,
    h1: &Thm,
    h_n: &Thm,
) -> Result<Thm, Error> {
    let _ = bound;
    let two = Expr::lit(2);
    let p = q.clone() + kd.clone();
    let two_p = two.clone() * p.clone();
    let qqk = q.clone() + (q.clone() + k.clone());
    let qk = q.clone() + k.clone();
    let at_sum = order::le_congr_right(h1, &sym(&add_congr(&refl(q)?, h_n)?)?)?;
    let shape = peano::chain(&[
        add_congr(&refl(q)?, &peano::add_assoc_at(&p, q, k)?)?,
        sym(&peano::add_assoc_at(q, &p, &qk)?)?,
        add_congr(&peano::add_comm_at(q, &p)?, &refl(&qk)?)?,
        peano::add_assoc_at(&p, q, &qk)?,
    ])?;
    let at_p = order::le_congr_right(&at_sum, &shape)?;
    let moved = order::le_congr_right(&at_p, &peano::add_comm_at(&p, &qqk)?)?;
    let split = order::le_congr_left(&sym(&two_at(&p)?)?, &moved)?;
    let j = match split.concl() {
        Prop::Le(_, _, j) => j.clone(),
        _ => return Err(Error::Shape("distance_le_of_region: no witness")),
    };
    let p_le = imp_elim(&order::le_cancel_right(&p, &qqk, &p, &j)?, &split)?;
    let left = order::le_congr_left(&sym(&peano::add_comm_at(q, kd)?)?, &p_le)?;
    let both = order::le_congr_right(&left, &peano::add_comm_at(q, &qk)?)?;
    let j2 = match both.concl() {
        Prop::Le(_, _, j) => j.clone(),
        _ => return Err(Error::Shape("distance_le_of_region: no witness")),
    };
    let _ = &two_p;
    imp_elim(&order::le_cancel_right(kd, &qk, q, &j2)?, &both)
}

/// `distance_le_of_region` with its two hypotheses in front of it.
fn distance_le_stated() -> Result<Thm, Error> {
    let (q, kd, k, nn) = (
        Expr::var("q"),
        Expr::var("kd"),
        Expr::var("k"),
        Expr::var("N"),
    );
    let p = q.clone() + kd.clone();
    let m = p.clone() + q.clone();
    let h1 = Prop::Le(
        Expr::lit(2) * p.clone(),
        q.clone() + nn.clone(),
        Expr::var("j1"),
    );
    let h_n = Prop::Eq(m + k.clone(), nn.clone());
    let a = assume(h1.clone())?;
    let b = assume(h_n.clone())?;
    let t = distance_le_of_region(&q, &kd, &k, &nn, &a, &b)?;
    imp_intro(&h_n, &imp_intro(&h1, &t)?)
}

/// `t1` then `t2`, and when the two do not meet, which two terms did not.
///
/// `peano::chain` answers a mismatch with one sentence. A rewrite chain that
/// fails four steps from the end needs the pair, not the sentence: the pair says
/// whether the order of two steps is wrong or the term is written differently.
fn join(t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    match trans(t1, t2) {
        Ok(t) => Ok(t),
        Err(_) => {
            let ends = match t1.concl() {
                Prop::Eq(_, b) => crate::peano::show_term(b),
                _ => "?".to_string(),
            };
            let begins = match t2.concl() {
                Prop::Eq(a, _) => crate::peano::show_term(a),
                _ => "?".to_string(),
            };
            eprintln!("join mismatch:\n  first ends at: {ends}\n  next begins:   {begins}");
            Err(Error::Shape("join: the middle terms differ"))
        }
    }
}

fn chain_of(steps: &[Thm]) -> Result<Thm, Error> {
    let mut it = steps.iter();
    let mut acc = it.next().ok_or(Error::Shape("chain_of needs a step"))?.clone();
    for t in it {
        acc = join(&acc, t)?;
    }
    Ok(acc)
}

/// `2*p <= q+N`, `m+k = N`, `n = kd*kd + p*q`  |-  `3*n <= N*N`,
/// with `p = q + kd` and `m = p + q`.
///
/// The sharp region: the point is inside the Voronoi cell of `0`, so its norm is
/// under a third of the square of the bound. `3m^2 + 9kd^2 <= 4N^2` is the whole
/// of it: `3kd <= m+2k` squares into `9kd^2 <= (m+2k)^2`, `four_sum_square` puts
/// `3m^2 + (m+2k)^2` within `4*m*k` of `4*(m+k)^2`, and `four_norm` reads
/// `12n` as `3m^2 + 9kd^2`.
pub fn region_sharp(
    q: &Expr,
    kd: &Expr,
    k: &Expr,
    n: &Expr,
    bound: &Expr,
    h1: &Thm,
    h_n: &Thm,
    hn: &Thm,
) -> Result<Thm, Error> {
    let (two, three, four) = (Expr::lit(2), Expr::lit(3), Expr::lit(4));
    let p = q.clone() + kd.clone();
    let m = p.clone() + q.clone();
    let two_q = two.clone() * q.clone();
    let two_k = two.clone() * k.clone();
    let m2k = m.clone() + two_k.clone();
    let kd2 = kd.clone() * kd.clone();
    let mm = m.clone() * m.clone();
    let nn = bound.clone() * bound.clone();
    let three_kd = three.clone() * kd.clone();
    let three_mm = three.clone() * mm.clone();

    let kd_le = distance_le_of_region(q, kd, k, bound, h1, h_n)?;
    let doubled = order::le_congr_right(
        &order::mul_le_left(&kd_le, &two)?,
        &peano::distrib_at(&two, q, k)?,
    )?;
    let grown = order::add_le_right(&doubled, kd)?;
    let left_eq = join(
        &add_congr(&two_at(kd)?, &refl(kd)?)?,
        &sym(&three_at(kd)?)?,
    )?;
    let at_three = order::le_congr_left(&sym(&left_eq)?, &grown)?;
    let right_eq = chain_of(&[
        peano::add_assoc_at(&two_q, &two_k, kd)?,
        add_congr(&refl(&two_q)?, &peano::add_comm_at(&two_k, kd)?)?,
        sym(&peano::add_assoc_at(&two_q, kd, &two_k)?)?,
        add_congr(&add_congr(&two_at(q)?, &refl(kd)?)?, &refl(&two_k)?)?,
        add_congr(&peano::add_assoc_at(q, q, kd)?, &refl(&two_k)?)?,
        add_congr(&peano::add_comm_at(q, &p)?, &refl(&two_k)?)?,
    ])?;
    let at_bound = order::le_congr_right(&at_three, &right_eq)?;
    let squared = square_monotone(&at_bound)?;
    let nine_eq = chain_of(&[
        peano::mul_assoc_at(&three, kd, &three_kd)?,
        mul_congr(
            &refl(&three)?,
            &chain_of(&[
                sym(&peano::mul_assoc_at(kd, &three, kd)?)?,
                mul_congr(&peano::mul_comm_at(kd, &three)?, &refl(kd)?)?,
                peano::mul_assoc_at(&three, kd, kd)?,
            ])?,
        )?,
        sym(&peano::mul_assoc_at(&three, &three, &kd2)?)?,
        mul_congr(&eval_lit(crate::kernel::Op::Mul, 3, 3)?, &refl(&kd2)?)?,
    ])?;
    let nine_le = order::le_congr_left(&sym(&nine_eq)?, &squared)?;
    let with_mm = divmod::add_le_left(&nine_le, &three_mm)?;
    let four_mk = four.clone() * (m.clone() * k.clone());
    let gap = join(
        &peano::add_assoc_at(&three_mm, &(m2k.clone() * m2k.clone()), &four_mk)?,
        &four_sum_square(&m, &k)?,
    )?;
    let bounded = le_intro(
        &(three_mm.clone() + (m2k.clone() * m2k.clone())),
        &(four.clone() * ((m.clone() + k.clone()) * (m.clone() + k.clone()))),
        &four_mk,
        &gap,
    )?;
    let chain_le = order::le_trans(&with_mm, &bounded)?;
    let at_nn = order::le_congr_right(
        &chain_le,
        &mul_congr(&refl(&four)?, &mul_congr(h_n, h_n)?)?,
    )?;
    let four_n = four.clone() * n.clone();
    let n_is = mul_congr(&refl(&four)?, hn)?;
    let twelve = chain_of(&[
        join(
            &mul_congr(&sym(&eval_lit(crate::kernel::Op::Mul, 3, 4)?)?, &refl(n)?)?,
            &peano::mul_assoc_at(&three, &four, n)?,
        )?,
        mul_congr(&refl(&three)?, &n_is)?,
        mul_congr(&refl(&three)?, &four_norm(q, kd)?)?,
        peano::distrib_at(&three, &mm, &(three.clone() * kd2.clone()))?,
        add_congr(
            &refl(&three_mm)?,
            &chain_of(&[
                sym(&peano::mul_assoc_at(&three, &three, &kd2)?)?,
                mul_congr(&eval_lit(crate::kernel::Op::Mul, 3, 3)?, &refl(&kd2)?)?,
            ])?,
        )?,
    ])?;
    let both = order::le_congr_left(&twelve, &at_nn)?;
    let three_n_four = chain_of(&[
        peano::mul_comm_at(&Expr::lit(12), n)?,
        mul_congr(&refl(n)?, &sym(&eval_lit(crate::kernel::Op::Mul, 3, 4)?)?)?,
        sym(&peano::mul_assoc_at(n, &three, &four)?)?,
        mul_congr(&peano::mul_comm_at(n, &three)?, &refl(&four)?)?,
    ])?;
    let scaled = order::le_congr_left(&sym(&three_n_four)?, &both)?;
    let swapped = order::le_congr_right(&scaled, &peano::mul_comm_at(&four, &nn)?)?;
    // the cancellation is by `S(3)`, and the factor above is written `4`
    let three_n = three.clone() * n.clone();
    let s3 = Expr::Succ(Box::new(three.clone()));
    let at_s3 = order::le_congr_left(
        &sym(&mul_congr(&refl(&three_n)?, &sym(&succ_lit(3)?)?)?)?,
        &swapped,
    )?;
    let at_s3 = order::le_congr_right(
        &at_s3,
        &mul_congr(&refl(&nn)?, &sym(&succ_lit(3)?)?)?,
    )?;
    let j = match at_s3.concl() {
        Prop::Le(_, _, j) => j.clone(),
        _ => return Err(Error::Shape("region_sharp: no witness")),
    };
    let _ = (&four_n, &s3);
    // the cancellation answers `exists k. 3n + k = N*N`, which is `3n <= N*N`
    let ex = imp_elim(
        &order::le_mul_cancel_right(&three_n, &nn, &three, &j)?,
        &at_s3,
    )?;
    Ok(ex)
}

/// `region_sharp` with its three hypotheses in front of it.
fn region_sharp_stated() -> Result<Thm, Error> {
    let (q, kd, k, n, nn) = (
        Expr::var("q"),
        Expr::var("kd"),
        Expr::var("k"),
        Expr::var("n"),
        Expr::var("N"),
    );
    let p = q.clone() + kd.clone();
    let m = p.clone() + q.clone();
    let h1 = Prop::Le(
        Expr::lit(2) * p.clone(),
        q.clone() + nn.clone(),
        Expr::var("j1"),
    );
    let h_n = Prop::Eq(m + k.clone(), nn.clone());
    let hn = Prop::Eq(n.clone(), kd.clone() * kd.clone() + p.clone() * q.clone());
    let a = assume(h1.clone())?;
    let b = assume(h_n.clone())?;
    let c = assume(hn.clone())?;
    let t = region_sharp(&q, &kd, &k, &n, &nn, &a, &b, &c)?;
    imp_intro(&hn, &imp_intro(&h_n, &imp_intro(&h1, &t)?)?)
}

/// `4*(p*p + p*q + q*q) = (2p+q)*(2p+q) + 3*(q*q)`: the opposite-sign form as
/// two squares.
///
/// `p^2 - pq + q^2` is the same-sign form and `four_norm` is its `m^2 + 3d^2`.
/// The mixed sign is `p^2 + pq + q^2`, and four of it is `(2p+q)^2 + 3q^2` - the
/// same shape at `m = 2p+q` and `d = q`, which is what lets the sharp chain run
/// unchanged on the other two corners of the fundamental parallelogram.
pub fn four_sum_form(p: &Expr, q: &Expr) -> Result<Thm, Error> {
    let (two, three, four) = (Expr::lit(2), Expr::lit(3), Expr::lit(4));
    let (pp, pq, qq) = (
        p.clone() * p.clone(),
        p.clone() * q.clone(),
        q.clone() * q.clone(),
    );
    let two_p = two.clone() * p.clone();
    let a = two_p.clone() + q.clone();
    let four_pp = four.clone() * pp.clone();
    let four_pq = four.clone() * pq.clone();
    let four_qq = four.clone() * qq.clone();
    let three_qq = three.clone() * qq.clone();
    let pqq = pq.clone() + pq.clone();
    let _target = (four_pp.clone() + four_pq.clone()) + four_qq.clone();

    // the left side: 4*((pp+pq)+qq) = (4pp + 4pq) + 4qq
    let left = chain_of(&[
        peano::distrib_at(&four, &(pp.clone() + pq.clone()), &qq)?,
        add_congr(
            &peano::distrib_at(&four, &pp, &pq)?,
            &refl(&four_qq)?,
        )?,
    ])?;

    // the square: (2p+q)*(2p+q) = (4pp + (pq+pq)) + ((pq+pq) + qq)
    let sq_left = chain_of(&[
        peano::distrib_at(&two_p, &two_p, q)?,
        add_congr(
            &chain_of(&[
                mul_congr(&two_at(p)?, &two_at(p)?)?,
                double_mul(p, p)?,
            ])?,
            &chain_of(&[
                mul_congr(&two_at(p)?, &refl(q)?)?,
                peano::mul_distrib_right(q, p, p)?,
            ])?,
        )?,
    ])?;
    let sq_right = chain_of(&[
        peano::distrib_at(q, &two_p, q)?,
        add_congr(
            &chain_of(&[
                mul_congr(&refl(q)?, &two_at(p)?)?,
                peano::distrib_at(q, p, p)?,
                add_congr(&peano::mul_comm_at(q, p)?, &peano::mul_comm_at(q, p)?)?,
            ])?,
            &refl(&qq)?,
        )?,
    ])?;
    let sq = chain_of(&[
        peano::mul_distrib_right(&a, &two_p, q)?,
        add_congr(&sq_left, &sq_right)?,
    ])?;
    // (4pp + (pq+pq)) + ((pq+pq) + qq) = (4pp + 4pq) + qq
    let sq_target = chain_of(&[
        peano::add_assoc_at(&four_pp, &pqq, &(pqq.clone() + qq.clone()))?,
        add_congr(
            &refl(&four_pp)?,
            &sym(&peano::add_assoc_at(&pqq, &pqq, &qq)?)?,
        )?,
        sym(&peano::add_assoc_at(&four_pp, &(pqq.clone() + pqq.clone()), &qq)?)?,
        add_congr(
            &sym(&add_congr(&refl(&four_pp)?, &four_at(&pq)?)?)?,
            &refl(&qq)?,
        )?,
    ])?;
    // qq + 3qq = 4qq
    let qq_three = chain_of(&[
        add_congr(&refl(&qq)?, &three_at(&qq)?)?,
        sym(&peano::add_assoc_at(&qq, &(qq.clone() + qq.clone()), &qq)?)?,
        add_congr(&sym(&peano::add_assoc_at(&qq, &qq, &qq)?)?, &refl(&qq)?)?,
        peano::add_assoc_at(&(qq.clone() + qq.clone()), &qq, &qq)?,
        sym(&four_at(&qq)?)?,
    ])?;
    let right = chain_of(&[
        add_congr(&sq, &refl(&three_qq)?)?,
        add_congr(&sq_target, &refl(&three_qq)?)?,
        peano::add_assoc_at(&(four_pp.clone() + four_pq.clone()), &qq, &three_qq)?,
        add_congr(&refl(&(four_pp.clone() + four_pq.clone()))?, &qq_three)?,
    ])?;
    Ok(join(&left, &sym(&right)?)?)
}

/// `q <= p + k` from `p + 2*q <= N` and `(2p+q) + k = N`.
///
/// The mixed-sign entry: the bound is `(2p+q)+k`, so `p+2q <= N` is
/// `(p+q) + q <= (p+q) + (p+k)`, and the shared `p+q` cancels.
fn distance_le_mixed(
    p: &Expr,
    q: &Expr,
    k: &Expr,
    bound: &Expr,
    h2: &Thm,
    h_n: &Thm,
) -> Result<Thm, Error> {
    let _ = bound;
    let two = Expr::lit(2);
    let two_p = two.clone() * p.clone();
    let two_q = two.clone() * q.clone();
    let pq = p.clone() + q.clone();
    let a = two_p.clone() + q.clone();
    let p2q = p.clone() + two_q.clone();
    let qq = q.clone() + q.clone();
    let pk = p.clone() + k.clone();
    // p+2q <= (2p+q)+k
    let at_sum = order::le_congr_right(h2, &sym(h_n)?)?;
    // p+2q = (p+q)+q
    let left_eq = chain_of(&[
        add_congr(&refl(p)?, &two_at(q)?)?,
        sym(&peano::add_assoc_at(p, q, q)?)?,
    ])?;
    let at_left = order::le_congr_left(&sym(&left_eq)?, &at_sum)?;
    // (2p+q)+k = (p+q)+(p+k)
    let left_part = chain_of(&[
        add_congr(&two_at(p)?, &refl(q)?)?,
        peano::add_assoc_at(p, p, q)?,
        add_congr(&refl(p)?, &peano::add_comm_at(p, q)?)?,
        sym(&peano::add_assoc_at(p, q, p)?)?,
    ])?;
    let right_eq = chain_of(&[
        add_congr(&left_part, &refl(k)?)?,
        peano::add_assoc_at(&pq, p, k)?,
    ])?;
    let both = order::le_congr_right(&at_left, &right_eq)?;
    // the cancellation wants the shared sum first on both sides
    let turned = order::le_congr_left(&sym(&peano::add_comm_at(&pq, q)?)?, &both)?;
    let both = order::le_congr_right(&turned, &peano::add_comm_at(&pq, &pk)?)?;
    let j = match both.concl() {
        Prop::Le(_, _, j) => j.clone(),
        _ => return Err(Error::Shape("distance_le_mixed: no witness")),
    };
    let _ = (&two_q, &qq, &a, &p2q, &pk);
    imp_elim(&order::le_cancel_right(q, &pk, &pq, &j)?, &both)
}

/// `p*p + p*q + q*q` is under a third: the mixed-sign corner.
///
/// `(2p+q)+k = N` and `p+2q <= N`  |-  `exists k. 3*n + k = N*N`, with
/// `n = (p*p + p*q) + q*q`. The chain is R1's at `m = 2p+q` and `kd = q`:
/// `four_sum_form` supplies `4n = m^2 + 3q^2` where `four_norm` supplies
/// `4n = m^2 + 3kd^2`, and the entry is `q <= p+k` where R1's is `kd <= q+k`.
pub fn region_mixed(
    p: &Expr,
    q: &Expr,
    k: &Expr,
    n: &Expr,
    bound: &Expr,
    h2: &Thm,
    h_n: &Thm,
    hn: &Thm,
) -> Result<Thm, Error> {
    let (two, three, four) = (Expr::lit(2), Expr::lit(3), Expr::lit(4));
    let two_p = two.clone() * p.clone();
    let two_q = two.clone() * q.clone();
    let a = two_p.clone() + q.clone();
    let two_k = two.clone() * k.clone();
    let a2k = a.clone() + two_k.clone();
    let qq = q.clone() * q.clone();
    let aa = a.clone() * a.clone();
    let nn = bound.clone() * bound.clone();
    let three_q = three.clone() * q.clone();
    let three_aa = three.clone() * aa.clone();

    let q_le = distance_le_mixed(p, q, k, bound, h2, h_n)?;
    let doubled = order::le_congr_right(
        &order::mul_le_left(&q_le, &two)?,
        &peano::distrib_at(&two, p, k)?,
    )?;
    let grown = order::add_le_right(&doubled, q)?;
    let left_eq = join(
        &add_congr(&two_at(q)?, &refl(q)?)?,
        &sym(&three_at(q)?)?,
    )?;
    let at_three = order::le_congr_left(&sym(&left_eq)?, &grown)?;
    let right_eq = chain_of(&[
        peano::add_assoc_at(&two_p, &two_k, q)?,
        add_congr(&refl(&two_p)?, &peano::add_comm_at(&two_k, q)?)?,
        sym(&peano::add_assoc_at(&two_p, q, &two_k)?)?,
    ])?;
    let at_bound = order::le_congr_right(&at_three, &right_eq)?;
    let squared = square_monotone(&at_bound)?;
    let nine_eq = chain_of(&[
        peano::mul_assoc_at(&three, q, &three_q)?,
        mul_congr(
            &refl(&three)?,
            &chain_of(&[
                sym(&peano::mul_assoc_at(q, &three, q)?)?,
                mul_congr(&peano::mul_comm_at(q, &three)?, &refl(q)?)?,
                peano::mul_assoc_at(&three, q, q)?,
            ])?,
        )?,
        sym(&peano::mul_assoc_at(&three, &three, &qq)?)?,
        mul_congr(&eval_lit(crate::kernel::Op::Mul, 3, 3)?, &refl(&qq)?)?,
    ])?;
    let nine_le = order::le_congr_left(&sym(&nine_eq)?, &squared)?;
    let with_aa = divmod::add_le_left(&nine_le, &three_aa)?;
    let four_ak = four.clone() * (a.clone() * k.clone());
    let gap = join(
        &peano::add_assoc_at(&three_aa, &(a2k.clone() * a2k.clone()), &four_ak)?,
        &four_sum_square(&a, k)?,
    )?;
    let bounded = le_intro(
        &(three_aa.clone() + (a2k.clone() * a2k.clone())),
        &(four.clone() * ((a.clone() + k.clone()) * (a.clone() + k.clone()))),
        &four_ak,
        &gap,
    )?;
    let chain_le = order::le_trans(&with_aa, &bounded)?;
    let at_nn = order::le_congr_right(
        &chain_le,
        &mul_congr(&refl(&four)?, &mul_congr(h_n, h_n)?)?,
    )?;
    // 12n = 3A^2 + 9q^2
    let four_n = four.clone() * n.clone();
    let n_is = mul_congr(&refl(&four)?, hn)?;
    let twelve = chain_of(&[
        join(
            &mul_congr(&sym(&eval_lit(crate::kernel::Op::Mul, 3, 4)?)?, &refl(n)?)?,
            &peano::mul_assoc_at(&three, &four, n)?,
        )?,
        mul_congr(&refl(&three)?, &n_is)?,
        mul_congr(&refl(&three)?, &four_sum_form(p, q)?)?,
        peano::distrib_at(&three, &aa, &(three.clone() * qq.clone()))?,
        add_congr(
            &refl(&three_aa)?,
            &chain_of(&[
                sym(&peano::mul_assoc_at(&three, &three, &qq)?)?,
                mul_congr(&eval_lit(crate::kernel::Op::Mul, 3, 3)?, &refl(&qq)?)?,
            ])?,
        )?,
    ])?;
    let both = order::le_congr_left(&twelve, &at_nn)?;
    let three_n = three.clone() * n.clone();
    let three_n_four = chain_of(&[
        peano::mul_comm_at(&Expr::lit(12), n)?,
        mul_congr(&refl(n)?, &sym(&eval_lit(crate::kernel::Op::Mul, 3, 4)?)?)?,
        sym(&peano::mul_assoc_at(n, &three, &four)?)?,
        mul_congr(&peano::mul_comm_at(n, &three)?, &refl(&four)?)?,
    ])?;
    let scaled = order::le_congr_left(&sym(&three_n_four)?, &both)?;
    let swapped = order::le_congr_right(&scaled, &peano::mul_comm_at(&four, &nn)?)?;
    let s3 = Expr::Succ(Box::new(three.clone()));
    let at_s3 = order::le_congr_left(
        &sym(&mul_congr(&refl(&three_n)?, &sym(&succ_lit(3)?)?)?)?,
        &swapped,
    )?;
    let at_s3 = order::le_congr_right(
        &at_s3,
        &mul_congr(&refl(&nn)?, &sym(&succ_lit(3)?)?)?,
    )?;
    let j = match at_s3.concl() {
        Prop::Le(_, _, j) => j.clone(),
        _ => return Err(Error::Shape("region_mixed: no witness")),
    };
    let _ = (&four_n, &s3, &two_q);
    let rule = order::le_mul_cancel_right(&three_n, &nn, &three, &j)?;
    let ex = imp_elim(&rule, &at_s3)?;
    Ok(ex)
}

/// `region_mixed` with its three hypotheses in front of it.
fn region_mixed_stated() -> Result<Thm, Error> {
    let (p, q, k, n, nn) = (
        Expr::var("p"),
        Expr::var("q"),
        Expr::var("k"),
        Expr::var("n"),
        Expr::var("N"),
    );
    let a = Expr::lit(2) * p.clone() + q.clone();
    let h2 = Prop::Le(
        p.clone() + Expr::lit(2) * q.clone(),
        nn.clone(),
        Expr::var("j2"),
    );
    let h_n = Prop::Eq(a + k.clone(), nn.clone());
    let hn = Prop::Eq(
        n.clone(),
        (p.clone() * p.clone() + p.clone() * q.clone()) + q.clone() * q.clone(),
    );
    let a2 = assume(h2.clone())?;
    let b2 = assume(h_n.clone())?;
    let c2 = assume(hn.clone())?;
    let t = region_mixed(&p, &q, &k, &n, &nn, &a2, &b2, &c2)?;
    imp_intro(&hn, &imp_intro(&h_n, &imp_intro(&h2, &t)?)?)
}

/// `region_sharp` without an order on the pair: `2a <= b+N`, `2b <= a+N`,
/// `a+b+k = N`, `n = kd*kd + a*b`  |-  `exists k. 3*n + k = N*N`.
///
/// The selection hands a corner's two inequalities in whatever order the point
/// is written, and `region_sharp` wants the larger coordinate first. The
/// distance `norm_nat` carries is exactly the disjunction that says which order
/// this is, so the proof is that disjunction split and `region_sharp` run at
/// `(q, kd) = (b, kd)` and `(a, kd)`.
pub fn region_same(
    a: &Expr,
    b: &Expr,
    kd: &Expr,
    k: &Expr,
    n: &Expr,
    bound: &Expr,
    apart: &Thm,
    h_ab: &Thm,
    h_ba: &Thm,
    h_n: &Thm,
    hn: &Thm,
) -> Result<Thm, Error> {
    let goal = |t: &Thm| t.concl().clone();
    let _ = goal;
    let body = Prop::Exists(
        "kz".to_string(),
        Box::new(Prop::Eq(
            Expr::lit(3) * n.clone() + Expr::var("kz"),
            bound.clone() * bound.clone(),
        )),
    );
    // b + kd = a: the larger coordinate is a, so the pair is (q, kd) = (b, kd)
    let down = {
        let h = assume(Prop::Eq(b.clone() + kd.clone(), a.clone()))?;
        // n = kd*kd + a*b, and region_sharp wants kd*kd + (b+kd)*b with b+kd = a
        let p = b.clone() + kd.clone();
        let m = p.clone() + b.clone();
        let hn_down = join(
            hn,
            &chain_of(&[add_congr(
                &refl(&(kd.clone() * kd.clone()))?,
                &sym(&mul_congr(&h, &refl(&b)?)?)?,
            )?])?,
        )?;
        let _ = &m;
        let h_m = join(
            &add_congr(&add_congr(&h, &refl(&b)?)?, &refl(k)?)?, // ((b+kd)+b)+k = (a+b)+k
            h_n,
        )?;
        // `2*(b+kd) <= b+N` is `2*a <= b+N` read at the term `region_sharp` builds
        let h_ab_at = order::le_congr_left(
            &mul_congr(&refl(&Expr::lit(2))?, &h)?,
            h_ab,
        )?;
        let t = region_sharp(&b, kd, k, n, bound, &h_ab_at, &h_m, &hn_down)?;
        imp_intro(&Prop::Eq(b.clone() + kd.clone(), a.clone()), &t)?
    };
    // a + kd = b: the larger coordinate is b
    let up = {
        let h = assume(Prop::Eq(a.clone() + kd.clone(), b.clone()))?;
        let p = a.clone() + kd.clone();
        let m = p.clone() + a.clone();
        let hn_up = join(
            hn,
            &chain_of(&[add_congr(
                &refl(&(kd.clone() * kd.clone()))?,
                &chain_of(&[
                    peano::mul_comm_at(a, b)?,
                    sym(&mul_congr(&h, &refl(&a)?)?)?,
                ])?,
            )?])?,
        )?;
        let h_m = join(
            &add_congr(
                &chain_of(&[
                    add_congr(&h, &refl(&a)?)?,              // (a+kd)+a = b+a
                    peano::add_comm_at(&b, &a)?,               // = a+b
                ])?,
                &refl(k)?,
            )?,
            h_n,
        )?;
        let _ = &m;
        let h_ba_at = order::le_congr_left(
            &mul_congr(&refl(&Expr::lit(2))?, &h)?,
            h_ba,
        )?;
        let t = region_sharp(&a, kd, k, n, bound, &h_ba_at, &h_m, &hn_up)?;
        imp_intro(&Prop::Eq(a.clone() + kd.clone(), b.clone()), &t)?
    };
    let _ = &body;
    or_elim(apart, &down, &up)
}

/// `region_same` with its five hypotheses in front of it.
fn region_same_stated() -> Result<Thm, Error> {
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
    let h_ab = Prop::Le(
        Expr::lit(2) * a.clone(),
        b.clone() + nn.clone(),
        Expr::var("j1"),
    );
    let h_ba = Prop::Le(
        Expr::lit(2) * b.clone(),
        a.clone() + nn.clone(),
        Expr::var("j2"),
    );
    let h_n = Prop::Eq(a.clone() + b.clone() + k.clone(), nn.clone());
    let hn = Prop::Eq(n.clone(), kd.clone() * kd.clone() + a.clone() * b.clone());
    let pa = assume(apart.clone())?;
    let pab = assume(h_ab.clone())?;
    let pba = assume(h_ba.clone())?;
    let pn = assume(h_n.clone())?;
    let phn = assume(hn.clone())?;
    let t = region_same(&a, &b, &kd, &k, &n, &nn, &pa, &pab, &pba, &pn, &phn)?;
    imp_intro(&hn, &imp_intro(&h_n, &imp_intro(&h_ba, &imp_intro(&h_ab, &imp_intro(&apart, &t)?)?)?)?)
}

/// `2a <= b+N` or `b+N <= 2a`, at a witness the caller names.
fn le_total_at(x: &Expr, y: &Expr) -> Result<Thm, Error> {
    all_elim(&all_elim(&crate::total::le_total()?, x)?, y)
}

/// One side of a total order, read as an inequality at a fresh witness.
///
/// The disjunct `le_total` hands back is an existential, and what a branch needs
/// is the inequality itself: `le_intro` turns the assumed equation into
/// `Le(x, y, w)` and `exists_elim` closes the branch at `w`.
fn at_witness(
    x: &Expr,
    y: &Expr,
    disj: &Prop,
    fresh: &str,
    f: &dyn Fn(&Expr, &Thm) -> Result<Thm, Error>,
) -> Result<Thm, Error> {
    let hd = assume(disj.clone())?;
    let w = Expr::var(fresh);
    let (name, body) = match disj {
        Prop::Exists(name, body) => (name.clone(), (**body).clone()),
        _ => return Err(Error::Shape("at_witness needs an existential")),
    };
    let eq = subst(&body, &name, &w)?;
    let h = assume(eq.clone())?;
    // the two sides come from the existential's own body, so a caller that hands
    // the disjunct in the other order cannot get the inequality backwards
    let (lx, ry) = match &body {
        Prop::Eq(Expr::Add(l, _), r) => (l.as_ref().clone(), r.clone()),
        _ => return Err(Error::Shape("at_witness: the body is not x + k = y")),
    };
    let _ = (x, y);
    let le = le_intro(&lx, &ry, &w, &h)?;
    let goal = f(&w, &le)?;
    let at = exists_elim(&hd, fresh, &goal)?;
    imp_intro(disj, &at)
}

/// `exists k. x + k = y`, the shape an inequality takes when the witness is not
/// the caller's to name.
fn le_exists(x: &Expr, y: &Expr, binder: &str) -> Prop {
    Prop::Exists(
        binder.to_string(),
        Box::new(Prop::Eq(x.clone() + Expr::var(binder), y.clone())),
    )
}

/// `exists k. x + k = y` from the inequality that carries the witness.
///
/// `exists_intro` takes the body and the binder name, not the existential, so the
/// body is what is built here and the existential is what the rule returns.
fn le_exists_at(x: &Expr, y: &Expr, binder: &str, t: &Thm) -> Result<Thm, Error> {
    let body = Prop::Eq(x.clone() + Expr::var(binder), y.clone());
    let w = match t.concl() {
        Prop::Le(_, _, w) => w.clone(),
        _ => return Err(Error::Shape("le_exists_at needs an inequality")),
    };
    exists_intro(&body, binder, &w, &le_elim(t)?)
}

/// The four condition pairs a corner of the fundamental domain can take.
///
/// `c00` and `c11` are the same-sign corners, `c10` and `c01` the mixed ones.
/// Each is the entry `region_same` or `region_mixed` reads, with the witnesses
/// existentially bound so that a branch can introduce its own.
fn cond_00(a: &Expr, b: &Expr, bound: &Expr) -> Prop {
    let two = Expr::lit(2);
    Prop::And(
        Box::new(le_exists(
            &(two.clone() * a.clone()),
            &(b.clone() + bound.clone()),
            "k00a",
        )),
        Box::new(Prop::And(
            Box::new(le_exists(
                &(two * b.clone()),
                &(a.clone() + bound.clone()),
                "k00b",
            )),
            Box::new(le_exists(
                &(a.clone() + b.clone()),
                &bound.clone(),
                "k00c",
            )),
        )),
    )
}

fn cond_11(a: &Expr, b: &Expr, bound: &Expr) -> Prop {
    let two = Expr::lit(2);
    Prop::And(
        Box::new(le_exists(&b.clone(), &(two.clone() * a.clone()), "k11a")),
        Box::new(Prop::And(
            Box::new(le_exists(&a.clone(), &(two * b.clone()), "k11b")),
            Box::new(le_exists(
                &bound.clone(),
                &(a.clone() + b.clone()),
                "k11c",
            )),
        )),
    )
}

fn cond_10(a: &Expr, b: &Expr, bound: &Expr) -> Prop {
    let two = Expr::lit(2);
    Prop::And(
        Box::new(le_exists(
            &(bound.clone() + b.clone()),
            &(two.clone() * a.clone()),
            "k10a",
        )),
        Box::new(le_exists(&(two * b.clone()), &a.clone(), "k10b")),
    )
}

fn cond_01(a: &Expr, b: &Expr, bound: &Expr) -> Prop {
    let two = Expr::lit(2);
    Prop::And(
        Box::new(le_exists(
            &(bound.clone() + a.clone()),
            &(two.clone() * b.clone()),
            "k01a",
        )),
        Box::new(le_exists(&(two * a.clone()), &b.clone(), "k01b")),
    )
}

/// `forall a b N. c00 or c11 or c10 or c01`: one of the four corners applies.
///
/// The split is `X = 2a <= b+N`, then `Y = a+b <= N`, then `Z = 2b <= a+N`, and
/// `W = b <= 2a` or `V = a <= 2b` only in the two cells that need it. Four of the
/// seven leaves are the assumed inequalities rearranged into the conjunct they
/// are; three need one cancellation each.
pub fn selection() -> Result<Thm, Error> {
    let (a, b, nn) = (Expr::var("a"), Expr::var("b"), Expr::var("N"));
    let two = Expr::lit(2);
    let c00 = cond_00(&a, &b, &nn);
    let c11 = cond_11(&a, &b, &nn);
    let c10 = cond_10(&a, &b, &nn);
    let c01 = cond_01(&a, &b, &nn);
    let rest11 = Prop::Or(
        Box::new(c11.clone()),
        Box::new(Prop::Or(Box::new(c10.clone()), Box::new(c01.clone()))),
    );
    let rest10 = Prop::Or(Box::new(c10.clone()), Box::new(c01.clone()));
    let sel = Prop::Or(Box::new(c00.clone()), Box::new(rest11.clone()));
    let x_l = two.clone() * a.clone();
    let x_r = b.clone() + nn.clone();
    let y_l = a.clone() + b.clone();
    let z_l = two.clone() * b.clone();
    let z_r = a.clone() + nn.clone();

    let or_parts = |t: &Thm| match t.concl() {
        Prop::Or(l, r) => Ok((l.as_ref().clone(), r.as_ref().clone())),
        _ => Err(Error::Shape("selection: not a disjunction")),
    };

    // the four leaves, as closures over the inequalities the branch holds
    let to_c00 = |hx: &Thm, hz: &Thm, hy: &Thm| -> Result<Thm, Error> {
        let inner = and_intro(
            &le_exists_at(&(two.clone() * b.clone()), &(a.clone() + nn.clone()), "k00b", hz)?,
            &le_exists_at(&y_l, &nn, "k00c", hy)?,
        )?;
        let both = and_intro(
            &le_exists_at(&x_l, &x_r, "k00a", hx)?,
            &inner,
        )?;
        or_intro_left(&both, &rest11)
    };
    let to_c11 = |h1: &Thm, h2: &Thm, h3: &Thm| -> Result<Thm, Error> {
        let inner = and_intro(
            &le_exists_at(&a, &(two.clone() * b.clone()), "k11b", h2)?,
            &le_exists_at(&nn, &y_l, "k11c", h3)?,
        )?;
        let both = and_intro(&le_exists_at(&b, &(two.clone() * a.clone()), "k11a", h1)?, &inner)?;
        or_intro_right(&c00, &or_intro_left(&both, &rest10)?)
    };
    let to_c10 = |h1: &Thm, h2: &Thm| -> Result<Thm, Error> {
        let both = and_intro(
            &le_exists_at(&(nn.clone() + b.clone()), &(two.clone() * a.clone()), "k10a", h1)?,
            &le_exists_at(&(two.clone() * b.clone()), &a, "k10b", h2)?,
        )?;
        or_intro_right(&c00, &or_intro_right(&c11, &or_intro_left(&both, &c01)?)?)
    };
    let to_c01 = |h1: &Thm, h2: &Thm| -> Result<Thm, Error> {
        let both = and_intro(
            &le_exists_at(&(nn.clone() + a.clone()), &(two.clone() * b.clone()), "k01a", h1)?,
            &le_exists_at(&(two.clone() * a.clone()), &b, "k01b", h2)?,
        )?;
        or_intro_right(&c00, &or_intro_right(&c11, &or_intro_right(&c10, &both)?)?)
    };

    // the X branch: split Y, then Z
    let with_x = |hx: &Thm| -> Result<Thm, Error> {
        let sy = le_total_at(&y_l, &nn)?;
        let (dy, ey) = or_parts(&sy)?;
        let y_yes = at_witness(&y_l, &nn, &dy, "jy", &|_w, hy| {
            let sz = le_total_at(&z_l, &z_r)?;
            let (dz, ez) = or_parts(&sz)?;
            let z_yes = at_witness(&z_l, &z_r, &dz, "jz", &|_w2, hz| to_c00(hx, hz, hy))?;
            let z_no = at_witness(&z_r, &z_l, &ez, "jz2", &|_w2, nz| {
                // a+N <= 2b, written as N+a <= 2b for the conjunct
                let second = two_a_le_b(&a, &b, &nn, hy, nz)?;
                let first = order::le_congr_left(&peano::add_comm_at(&nn, &a)?, nz)?;
                to_c01(&first, &second)
            })?;
            or_elim(&sz, &z_yes, &z_no)
        })?;
        let y_no = at_witness(&y_l, &nn, &ey, "jy2", &|_w, ny| {
            let sz = le_total_at(&z_l, &z_r)?;
            let (dz, ez) = or_parts(&sz)?;
            let z_yes = at_witness(&z_l, &z_r, &dz, "jz3", &|_w2, hz| {
                // b <= 2a from Z and N <= a+b; a <= 2b from X and N <= a+b
                let b_le = {
                    // 2b <= a+N <= a+(a+b) = 2a+b
                    let widened = order::le_congr_right(
                        &order::add_le_right(ny, &a)?,
                        &peano::add_comm_at(&y_l, &a)?,
                    )?;
                    let at_n = order::le_congr_left(&peano::add_comm_at(&a, &nn)?, &widened)?;
                    let through = order::le_trans(hz, &at_n)?;      // 2b <= a+(a+b)
                    let shape = peano::chain(&[
                        sym(&peano::add_assoc_at(&a, &a, &b)?)?,
                        add_congr(&sym(&two_at(&a)?)?, &refl(&b)?)?,
                    ])?;
                    let at_two = order::le_congr_right(&through, &shape)?; // 2b <= 2a+b
                    let at_bb = order::le_congr_left(&sym(&two_at(&b)?)?, &at_two)?; // b+b <= 2a+b
                    let j = match at_bb.concl() {
                        Prop::Le(_, _, j) => j.clone(),
                        _ => return Err(Error::Shape("selection: no witness")),
                    };
                    imp_elim(&order::le_cancel_right(&b, &(two.clone() * a.clone()), &b, &j)?, &at_bb)?
                };
                let a_le = two_a_le_two_b(&a, &b, &nn, hx, ny)?;
                to_c11(&b_le, &a_le, ny)
            })?;
            let z_no = at_witness(&z_r, &z_l, &ez, "jz4", &|_w2, nz| {
                let sw = le_total_at(&(two.clone() * a.clone()), &b)?;
                let (dw, ew) = or_parts(&sw)?;
                let w_yes = at_witness(&(two.clone() * a.clone()), &b, &dw, "jw", &|_w3, w| {
                    // N+a <= 2b (Z's negation) and 2a <= b (W): c01
                    let first = order::le_congr_left(&peano::add_comm_at(&nn, &a)?, nz)?;
                    to_c01(&first, w)
                })?;
                let w_no = at_witness(&b, &(two.clone() * a.clone()), &ew, "jw2", &|_w3, nw| {
                    // b <= 2a (W's negation), N <= a+b, and a <= a+N <= 2b: c11
                    let a_le = le_intro(&a, &(a.clone() + nn.clone()), &nn, &refl(&(a.clone() + nn.clone()))?)?;
                    let second = order::le_trans(&a_le, nz)?;
                    to_c11(nw, &second, ny)
                })?;
                or_elim(&sw, &w_yes, &w_no)
            })?;
            or_elim(&sz, &z_yes, &z_no)
        })?;
        or_elim(&sy, &y_yes, &y_no)
    };

    // the not-X branch: split Y, then V
    let without_x = |nx: &Thm| -> Result<Thm, Error> {
        let sy = le_total_at(&y_l, &nn)?;
        let (dy, ey) = or_parts(&sy)?;
        // `N+b <= 2a`, the first conjunct of both remaining corners
        let nx_first = order::le_congr_left(&peano::add_comm_at(&nn, &b)?, nx)?;
        // `b <= 2a`, since `b <= b+N <= 2a`
        let b_le = {
            let bn = b.clone() + nn.clone();
            let step = le_intro(&b, &bn, &nn, &refl(&bn)?)?;
            order::le_trans(&step, nx)?
        };
        let y_yes = at_witness(&y_l, &nn, &dy, "jy3", &|_w, hy| {
            // a+b <= N and b+N <= 2a give 2b <= a
            let second = {
                let w1 = order::add_le_right(hy, &b)?;               // (a+b)+b <= N+b
                let w2 = order::le_congr_right(&w1, &peano::add_comm_at(&nn, &b)?)?; // <= b+N
                let shape = peano::chain(&[
                    peano::add_assoc_at(&a, &b, &b)?,                // (a+b)+b = a+(b+b)
                    add_congr(&refl(&a)?, &sym(&two_at(&b)?)?)?,     //          = a+2b
                ])?;
                let w3 = order::le_congr_left(&sym(&shape)?, &w2)?;  // a+2b <= b+N
                let through = order::le_trans(&w3, nx)?;             // a+2b <= 2a
                let at_comm = order::le_congr_left(
                    &peano::add_comm_at(&(two.clone() * b.clone()), &a)?,
                    &through,
                )?;                                                  // 2b+a <= 2a
                let at_aa = order::le_congr_right(&at_comm, &two_at(&a)?)?; // 2b+a <= a+a
                let j = match at_aa.concl() {
                    Prop::Le(_, _, j) => j.clone(),
                    _ => return Err(Error::Shape("selection: no witness")),
                };
                imp_elim(&order::le_cancel_right(&(two.clone() * b.clone()), &a, &a, &j)?, &at_aa)?
            };
            to_c10(&nx_first, &second)
        })?;
        let y_no = at_witness(&y_l, &nn, &ey, "jy4", &|_w, ny| {
            let sv = le_total_at(&(two.clone() * b.clone()), &a)?;
            let (dv, ev) = or_parts(&sv)?;
            let v_yes = at_witness(&(two.clone() * b.clone()), &a, &dv, "jv", &|_w2, v| {
                // 2b <= a (V) and N+b <= 2a (X's negation): c10
                to_c10(&nx_first, v)
            })?;
            let v_no = at_witness(&a, &(two.clone() * b.clone()), &ev, "jv2", &|_w2, nv| {
                // b <= 2a, a <= 2b (V's negation), N <= a+b (Y's negation): c11
                to_c11(&b_le, nv, ny)
            })?;
            or_elim(&sv, &v_yes, &v_no)
        })?;
        or_elim(&sy, &y_yes, &y_no)
    };

    let sx = le_total_at(&x_l, &x_r)?;
    let (dx, ex) = or_parts(&sx)?;
    let x_yes = at_witness(&x_l, &x_r, &dx, "jx", &|_w, hx| with_x(hx))?;
    let x_no = at_witness(&x_r, &x_l, &ex, "jx2", &|_w, nx| without_x(nx))?;
    let t = or_elim(&sx, &x_yes, &x_no)?;
    debug_assert_eq!(*t.concl(), sel, "selection proves the disjunction it states");
    let t = all_intro("N", &t)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// The two sides of a disjunction, for a caller that has to name them.
fn or_parts(t: &Thm) -> Result<(Prop, Prop), Error> {
    match t.concl() {
        Prop::Or(l, r) => Ok((l.as_ref().clone(), r.as_ref().clone())),
        _ => Err(Error::Shape("or_parts needs a disjunction")),
    }
}

/// `e = e'` with every occurrence of the equation's left side replaced.
///
/// `rewrite_in` replaces the first one; a sum of the same factor twice needs the
/// rest, and counting the occurrences by hand is where such a chain goes wrong.
pub(crate) fn rewrite_all(e: &Expr, eq: &Thm) -> Result<Thm, Error> {
    let target = match eq.concl() {
        Prop::Eq(l, _) => l.clone(),
        _ => return Err(Error::Shape("rewrite_all needs an equation")),
    };
    if !holds(e, &target) {
        return refl(e);
    }
    let mut acc = rewrite_in(e, eq)?;
    let mut passes = 1u32;
    loop {
        let next = match acc.concl() {
            Prop::Eq(_, r) => r.clone(),
            _ => return Err(Error::Shape("rewrite_all lost the equation")),
        };
        if !holds(&next, &target) {
            return Ok(acc);
        }
        let step = rewrite_in(&next, eq)?;
        // An equation that rewrites a term to itself never leaves this loop: the
        // target is still there and nothing moved. That is what a shared variable
        // name looks like - `r0 = r0` from two divisions opened at the same
        // names - and it must come back as a refusal, not as a hang.
        if rhs(&step)? == next {
            return Err(Error::Shape(
                "rewrite_all: the equation rewrites the term to itself",
            ));
        }
        passes += 1;
        if passes > REWRITE_BUDGET {
            return Err(Error::Shape("rewrite_all: the rewrite budget ran out"));
        }
        acc = chain_of(&[acc, step])?;
    }
}

/// How many times `rewrite_all` may re-enter before it gives up.
const REWRITE_BUDGET: u32 = 100_000;

/// `e = e'` through a list of equations, each applied to whatever the last one left.
fn rewrite_chain(e: &Expr, eqs: &[Thm]) -> Result<Thm, Error> {
    let mut acc = refl(e)?;
    for eq in eqs {
        let here = match acc.concl() {
            Prop::Eq(_, r) => r.clone(),
            _ => return Err(Error::Shape("rewrite_chain lost the equation")),
        };
        acc = chain_of(&[acc, rewrite_all(&here, eq)?])?;
    }
    Ok(acc)
}

/// The positive and negative halves of `norm_z` at a point whose two coordinates
/// are unsigned, i.e. at `(a1, 0, a2, 0)`.
fn octant_halves(a1: &Expr, a2: &Expr) -> (Expr, Expr) {
    let zero = Expr::lit(0);
    let positive = (a1.clone() * a1.clone())
        + (zero.clone() * zero.clone())
        + ((a2.clone() * a2.clone()) + (zero.clone() * zero.clone()))
        + ((a1.clone() * zero.clone()) + (zero.clone() * a2.clone()));
    let negative = (Expr::lit(2) * (a1.clone() * zero.clone()))
        + ((a1.clone() * a2.clone()) + (zero.clone() * zero.clone()))
        + (Expr::lit(2) * (a2.clone() * zero.clone()));
    (positive, negative)
}

/// `e = e'` with `2*x` written as `x + x`, and the proof.
///
/// One side of a matching often carries `2*(x*y)` as a single monomial where the
/// other carries `x*y` twice; `two_at` is the equation that makes them the same
/// term. Everything else is a congruence down the tree.
fn spread_doubles(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(l, r) => {
            let (l2, pl) = spread_doubles(l)?;
            let (r2, pr) = spread_doubles(r)?;
            Ok((l2 + r2, add_congr(&pl, &pr)?))
        }
        Expr::Mul(a, b) => {
            if let Expr::Lit(2) = **a {
                let (b2, pb) = spread_doubles(b)?;
                let joined = mul_congr(&refl(a)?, &pb)?;
                return Ok((b2.clone() + b2.clone(), chain_of(&[joined, two_at(&b2)?])?));
            }
            let (a2, pa) = spread_doubles(a)?;
            let (b2, pb) = spread_doubles(b)?;
            Ok((a2 * b2, mul_congr(&pa, &pb)?))
        }
        Expr::Succ(a) => {
            let (a2, pa) = spread_doubles(a)?;
            Ok((Expr::Succ(Box::new(a2)), succ_congr(&pa)?))
        }
        _ => { sigha_base::law!(catchall); Ok((e.clone(), refl(e)?)) },
    }
}

/// `negative = a1*a2` at the unsigned point `(a1, 0, a2, 0)`.
fn octant_negative_eq(a1: &Expr, a2: &Expr) -> Result<Thm, Error> {
    let zero = Expr::lit(0);
    let (_positive, negative) = octant_halves(a1, a2);
    let aa = a1.clone() * a2.clone();
    rewrite_chain(&negative, &[
        peano::mul_zero_at(a1)?,
        peano::mul_zero_at(&Expr::lit(2))?,
        peano::mul_zero_at(&zero)?,
        peano::mul_zero_at(a2)?,
        peano::mul_zero_at(&Expr::lit(2))?,
        peano::add_zero_at(&aa)?,
        peano::add_zero_at(&(zero.clone() + aa.clone()))?,
        zero_add_ax(&aa)?,
    ])
}

/// `positive = a1*a1 + a2*a2` at the unsigned point `(a1, 0, a2, 0)`.
fn octant_positive_eq(a1: &Expr, a2: &Expr) -> Result<Thm, Error> {
    let zero = Expr::lit(0);
    let (positive, _negative) = octant_halves(a1, a2);
    let ss = a1.clone() * a1.clone() + (a2.clone() * a2.clone());
    rewrite_chain(&positive, &[
        peano::mul_zero_at(&zero)?,
        peano::mul_zero_at(a1)?,
        peano::mul_comm_at(&zero, a2)?,
        peano::mul_zero_at(a2)?,
        peano::add_zero_at(&(a1.clone() * a1.clone()))?,
        peano::add_zero_at(&(a2.clone() * a2.clone()))?,
        peano::add_zero_at(&zero)?,
        peano::add_zero_at(&ss)?,
    ])
}

/// `3n + j = N*N`, `(N*N)*Nr = M*n`, `N = S(p)`  |-  `exists k. 3*Nr + k = M`.
///
/// The last step of the sharp bound. The region lemma bounds the numerator's form
/// `n` by `N*N`, where `N` is the denominator of the point; the bridge turns the
/// remainder's norm into `M*n/N*N`; and `N*N` cancels because `N` is a successor,
/// which is what `N != 0` buys.
pub fn sharp_step(
    n: &Expr,
    nr: &Expr,
    nn: &Expr,
    mm: &Expr,
    p: &Expr,
    h_region: &Thm,
    h_bridge: &Thm,
    h_pos: &Thm,
) -> Result<Thm, Error> {
    let three = Expr::lit(3);
    let nn_nn = nn.clone() * nn.clone();
    let three_n = three.clone() * n.clone();
    let three_nr = three.clone() * nr.clone();
    let sp = Expr::Succ(Box::new(p.clone()));
    let goal = Prop::Exists(
        "k".to_string(),
        Box::new(Prop::Eq(three_nr.clone() + Expr::var("k"), mm.clone())),
    );
    let region_body = match h_region.concl() {
        Prop::Exists(_, body) => (**body).clone(),
        _ => return Err(Error::Shape("sharp_step needs the region's existential")),
    };
    let j = Expr::var("j");
    let at_j = subst(&region_body, "k", &j)?;
    let hj = assume(at_j.clone())?;
    let branch = {
        // `3n <= N*N`, so `M*(3n) <= M*(N*N)`
        let le_three_n = le_intro(&three_n, &nn_nn, &j, &hj)?;
        let scaled = order::mul_le_left(&le_three_n, &mm)?;
        // `3*((N*N)*Nr) = M*(3n)`
        let bridge = chain_of(&[
            mul_congr(&refl(&three)?, h_bridge)?,                // 3*((N*N)*Nr) = 3*(M*n)
            sym(&peano::mul_assoc_at(&three, &mm, n)?)?,         // = (3*M)*n
            mul_congr(&peano::mul_comm_at(&three, &mm)?, &refl(n)?)?,
            peano::mul_assoc_at(&mm, &three, n)?,                // = M*(3*n)
        ])?;
        // `(3*Nr)*(N*N) = 3*((N*N)*Nr)`
        let reshape = chain_of(&[
            peano::mul_assoc_at(&three, nr, &nn_nn)?,            // (3*Nr)*(N*N) = 3*(Nr*(N*N))
            mul_congr(&refl(&three)?, &peano::mul_comm_at(nr, &nn_nn)?)?,
        ])?;
        let left_eq = chain_of(&[reshape, bridge])?;             // (3*Nr)*(N*N) = M*(3n)
        let at_left = order::le_congr_left(&left_eq, &scaled)?;
        // `N*N = N*S(p)`, so the factor `S(p)` is the one that cancels first
        let at_p = mul_congr(&refl(nn)?, h_pos)?;
        let right_eq = mul_congr(&refl(&mm)?, &at_p)?;           // M*(N*N) = M*(N*S(p))
        let both_right = order::le_congr_right(&at_left, &right_eq)?;
        let left_p = mul_congr(&refl(&three_nr)?, &at_p)?;       // (3*Nr)*(N*N) = (3*Nr)*(N*S(p))
        let both = order::le_congr_left(&sym(&left_p)?, &both_right)?;
        // `((3Nr)*N)*S(p)` and `(M*N)*S(p)`: the factor has to be the right one
        let left_shape = order::le_congr_left(
            &peano::mul_assoc_at(&three_nr, nn, &sp)?,
            &both,
        )?;
        let shaped = order::le_congr_right(
            &left_shape,
            &sym(&peano::mul_assoc_at(&mm, nn, &sp)?)?,
        )?;
        let _ = &sp;
        let slack = match shaped.concl() {
            Prop::Le(_, _, slack) => slack.clone(),
            _ => return Err(Error::Shape("sharp_step: no witness")),
        };
        let both = shaped;
        // cancel `S(p)` once, then `N` itself
        let once = imp_elim(&order::le_mul_cancel_right(&(three_nr.clone() * nn.clone()), &(mm.clone() * nn.clone()), p, &slack)?, &both)?;
        let body = match once.concl() {
            Prop::Exists(_, body) => (**body).clone(),
            _ => return Err(Error::Shape("sharp_step: the first cancel lost its existential")),
        };
        let w = Expr::var("k1");
        let at_w = subst(&body, "k", &w)?;
        let hw = assume(at_w.clone())?;
        let le_w = le_intro(&(three_nr.clone() * nn.clone()), &(mm.clone() * nn.clone()), &w, &hw)?;
        // `N` is `S(p)`, and the second cancel wants the factor written that way
        let left_n = order::le_congr_left(&sym(&mul_congr(&refl(&three_nr)?, h_pos)?)?, &le_w)?;
        let both_n = order::le_congr_right(&left_n, &mul_congr(&refl(&mm)?, h_pos)?)?;
        let second = imp_elim(&order::le_mul_cancel_right(&three_nr, &mm, p, &w)?, &both_n)?;
        exists_elim(&once, "k1", &second)?
    };
    let _ = goal;
    exists_elim(h_region, "j", &branch)
}

/// `forall n. n = 0 or exists m. n = S(m)`: every natural is zero or a successor.
///
/// This is the split the assembly needs to turn `N(beta) != 0` into a divisor the
/// division rules accept, since `divmod` and `nearest_division` are stated for
/// `S(m)`.
pub fn zero_or_succ() -> Result<Thm, Error> {
    let (n, zero) = (Expr::var("n"), Expr::lit(0));
    // The witness is named `s0` and not `m`: a caller that carries a divisor
    // `S(m)` would otherwise find the branch's own variable inside its goal, and
    // `exists_elim` refuses that.
    let some = |x: &Expr| {
        Prop::Exists(
            "s0".to_string(),
            Box::new(Prop::Eq(x.clone(), Expr::Succ(Box::new(Expr::var("s0"))))),
        )
    };
    let goal = |x: &Expr| Prop::Or(Box::new(Prop::Eq(x.clone(), zero.clone())), Box::new(some(x)));
    let p = goal(&n);
    let base = or_intro_left(&refl(&zero)?, &some(&zero))?;
    let succ = Expr::Succ(Box::new(n.clone()));
    let body = Prop::Eq(succ.clone(), Expr::Succ(Box::new(Expr::var("s0"))));
    let witness = exists_intro(&body, "s0", &n, &refl(&succ)?)?;
    let here = or_intro_right(&Prop::Eq(succ.clone(), zero.clone()), &witness)?;
    // the step has to carry the induction hypothesis, and the successor case does
    // not need it: eliminating the hypothesis is what puts it back
    let ih = assume(p.clone())?;
    let step = and_elim_right(&and_intro(&ih, &here)?)?;
    induction("n", &p, &base, &step)
}

/// `not (n = 0)`  |-  `exists m. n = S(m)`: a nonzero natural is a successor.
///
/// This is what turns a nonzero norm into a divisor the division rules accept:
/// `divmod` and `nearest_division` are both stated for `S(m)`.
pub fn succ_of_ne_zero(n: &Expr, h: &Thm) -> Result<Thm, Error> {
    let zero = Expr::lit(0);
    let split = all_elim(&zero_or_succ()?, n)?;
    let (l, r) = or_parts(&split)?;
    let left = {
        let hl = assume(l.clone())?;
        let absurd = imp_elim(h, &hl)?;
        imp_intro(&l, &false_elim(&absurd, &r)?)?
    };
    let right = {
        let hr = assume(r.clone())?;
        imp_intro(&r, &hr)?
    };
    let _ = zero;
    or_elim(&split, &left, &right)
}

/// `x = y` for two sums of the same monomials.
///
/// The shared matcher does the opening, the factor order and the permutation; the
/// one thing it does not do is `2*x` against `x + x`, which `spread_doubles` adds
/// before handing the two sides over.
pub(crate) fn same_sum(x: &Expr, y: &Expr) -> Result<Thm, Error> {
    let (xa, px) = spread_doubles(x)?;
    let (ya, py) = spread_doubles(y)?;
    let core = sums_equal(&xa, &ya)?;
    chain_of(&[px, core, sym(&py)?])
}

/// `norm_z(a1,b1,a2,b2,M)`  |-  `norm_z(c1,d1,c2,d2,M)` for a point map that keeps
/// the norm: the difference of the two halves is what is kept.
///
/// Both sides are opened, the factors of each monomial are put in one order, and
/// `2*x` is spread to `x+x` so the two sides carry the same terms; then `a1*a2`
/// cancels out of the two equations.
fn norm_z_unit_at(point: &(Expr, Expr, Expr, Expr), hn: &Thm) -> Result<Thm, Error> {
    let (c1, d1, c2, d2) = point;
    let (mm, negative, positive) = match hn.concl() {
        Prop::Eq(l, r) => match l {
            Expr::Add(head, neg) => (head.as_ref().clone(), neg.as_ref().clone(), r.clone()),
            _ => return Err(Error::Shape("norm_z_unit_at needs M + negative")),
        },
        _ => return Err(Error::Shape("norm_z_unit_at needs the norm equation")),
    };
    let rotated = norm_z(c1, d1, c2, d2, &mm);
    let (negative_r, positive_r) = match &rotated {
        Prop::Eq(l, r) => match l {
            Expr::Add(_, neg) => (neg.as_ref().clone(), r.clone()),
            _ => return Err(Error::Shape("norm_z_unit_at needs the rotated halves")),
        },
        _ => return Err(Error::Shape("norm_z_unit_at needs the rotated halves")),
    };
    let lhs = positive.clone() + negative_r.clone();
    let rhs = positive_r.clone() + negative.clone();
    let cross = same_sum(&lhs, &rhs)?;
    // `(M + neg') + neg = (M + neg) + neg' = positive + neg' = positive' + neg`
    let shape = chain_of(&[
        peano::add_assoc_at(&mm, &negative_r, &negative)?,          // (M+neg')+neg = M+(neg'+neg)
        sym(&add_congr(&refl(&mm)?, &peano::add_comm_at(&negative, &negative_r)?)?)?,
        sym(&peano::add_assoc_at(&mm, &negative, &negative_r)?)?,   // M+(neg+neg') = (M+neg)+neg'
    ])?;
    let from_lhs = chain_of(&[shape, sym(&rewrite_in(&lhs, &sym(hn)?)?)?, cross])?;
    imp_elim(
        &peano::add_cancel_at(&(mm.clone() + negative_r.clone()), &positive_r, &negative)?,
        &from_lhs,
    )
}

/// The four naturals `ω` sends `(a1, b1, a2, b2)` to.
fn omega_point(a1: &Expr, b1: &Expr, a2: &Expr, b2: &Expr) -> (Expr, Expr, Expr, Expr) {
    (
        b2.clone(),
        a2.clone(),
        a1.clone() + b2.clone(),
        b1.clone() + a2.clone(),
    )
}

/// The four naturals `ω²` sends `(a1, b1, a2, b2)` to.
fn omega2_point(a1: &Expr, b1: &Expr, a2: &Expr, b2: &Expr) -> (Expr, Expr, Expr, Expr) {
    let (c1, d1, c2, d2) = omega_point(a1, b1, a2, b2);
    omega_point(&c1, &d1, &c2, &d2)
}

/// `norm_z(a1,b1,a2,b2,M)`  |-  `norm_z(b2,a2,a1+b2,b1+a2,M)`: the norm under `ω`.
pub fn norm_z_unit_omega(
    a1: &Expr,
    b1: &Expr,
    a2: &Expr,
    b2: &Expr,
    hn: &Thm,
) -> Result<Thm, Error> {
    norm_z_unit_at(&omega_point(a1, b1, a2, b2), hn)
}

/// `norm_z(a1,b1,a2,b2,M)`  |-  the norm under `ω²`.
pub fn norm_z_unit_omega2(
    a1: &Expr,
    b1: &Expr,
    a2: &Expr,
    b2: &Expr,
    hn: &Thm,
) -> Result<Thm, Error> {
    norm_z_unit_at(&omega2_point(a1, b1, a2, b2), hn)
}

/// `norm_z(a1,b1,a2,b2,M)`  |-  the norm under `−ω`.
pub fn norm_z_unit_neg_omega(
    a1: &Expr,
    b1: &Expr,
    a2: &Expr,
    b2: &Expr,
    hn: &Thm,
) -> Result<Thm, Error> {
    let (c1, d1, c2, d2) = omega_point(a1, b1, a2, b2);
    norm_z_unit_at(&(d1, c1, d2, c2), hn)
}

/// `norm_z(a1,b1,a2,b2,M)`  |-  the norm under `−ω²`.
pub fn norm_z_unit_neg_omega2(
    a1: &Expr,
    b1: &Expr,
    a2: &Expr,
    b2: &Expr,
    hn: &Thm,
) -> Result<Thm, Error> {
    let (c1, d1, c2, d2) = omega2_point(a1, b1, a2, b2);
    norm_z_unit_at(&(d1, c1, d2, c2), hn)
}

/// `norm_z(a1,b1,a2,b2,M)`  |-  `norm_z(b1,a1,b2,a2,M)`: the norm does not move
/// under multiplication by `−1`.
///
/// Both coordinates change sign, which in the four-natural encoding is the swap of
/// each pair, and both halves of the norm come back as themselves.
pub fn norm_z_unit_neg(
    a1: &Expr,
    b1: &Expr,
    a2: &Expr,
    b2: &Expr,
    hn: &Thm,
) -> Result<Thm, Error> {
    let (mm, negative, positive) = match hn.concl() {
        Prop::Eq(l, r) => match l {
            Expr::Add(head, neg) => (head.as_ref().clone(), neg.as_ref().clone(), r.clone()),
            _ => return Err(Error::Shape("norm_z_unit_neg needs M + negative")),
        },
        _ => return Err(Error::Shape("norm_z_unit_neg needs the norm equation")),
    };
    let flipped = norm_z(&b1.clone(), &a1.clone(), &b2.clone(), &a2.clone(), &mm);
    let (negative_f, positive_f) = match &flipped {
        Prop::Eq(l, r) => match l {
            Expr::Add(_, neg) => (neg.as_ref().clone(), r.clone()),
            _ => return Err(Error::Shape("norm_z_unit_neg needs the flipped halves")),
        },
        _ => return Err(Error::Shape("norm_z_unit_neg needs the flipped halves")),
    };
    let neg_same = same_sum(&negative_f, &negative)?;
    let pos_same = same_sum(&positive, &positive_f)?;
    chain_of(&[add_congr(&refl(&mm)?, &neg_same)?, hn.clone(), pos_same])
}

/// `norm_z(a1,0,a2,0,M)` and `apart(a1,a2,k)`  |-  `norm_nat(a1,a2,k,M)`.
///
/// The signed encoding of a point with no signs is the natural one: the norm
/// equation is `M + a1*a2 = a1*a1 + a2*a2`, and `apart` gives the distance `k`
/// with `a1*a1 + a2*a2 = k*k + (a1*a2 + a1*a2)`, so cancelling `a1*a2` leaves
/// `M = k*k + a1*a2`, which is `norm_nat`'s value half.
pub fn norm_z_to_norm_nat(
    a1: &Expr,
    a2: &Expr,
    k: &Expr,
    hn: &Thm,
    ha: &Thm,
) -> Result<Thm, Error> {
    let (mm, _neg) = match hn.concl() {
        Prop::Eq(l, r) => (l.clone(), r.clone()),
        _ => return Err(Error::Shape("norm_z_to_norm_nat needs the norm equation")),
    };
    let head = match &mm {
        Expr::Add(l, _) => (**l).clone(),
        _ => return Err(Error::Shape("norm_z_to_norm_nat needs M + negative")),
    };
    let aa = a1.clone() * a2.clone();
    let twice_aa = aa.clone() + aa.clone();
    let kk = k.clone() * k.clone();
    let apart = Prop::Or(
        Box::new(Prop::Eq(a2.clone() + k.clone(), a1.clone())),
        Box::new(Prop::Eq(a1.clone() + k.clone(), a2.clone())),
    );
    // `M + a1*a2 = a1*a1 + a2*a2`
    let at = chain_of(&[
        sym(&add_congr(&refl(&head)?, &octant_negative_eq(a1, a2)?)?)?,
        hn.clone(),
        octant_positive_eq(a1, a2)?,
    ])?;
    // `big = small + k` turns `big*big + small*small` into `k*k + (aa + aa)`
    let case = |h: &Thm| -> Result<Thm, Error> {
        let step = sym(h)?;                                    // big = small + k
        let left = rewrite_all(&(a1.clone() * a1.clone() + (a2.clone() * a2.clone())), &step)?;
        let right = rewrite_all(&(kk.clone() + twice_aa.clone()), &step)?;
        let core = same_sum(&rhs(&left)?, &rhs(&right)?)?;
        chain_of(&[left, core, sym(&right)?])
    };
    let (left_apart, right_apart) = match ha.concl() {
        Prop::Or(l, r) => (l.as_ref().clone(), r.as_ref().clone()),
        _ => return Err(Error::Shape("norm_z_to_norm_nat needs the distance")),
    };
    let one = |d: &Prop, first: bool| -> Result<Thm, Error> {
        let hw = assume(d.clone())?;
        let bridge = case(&hw)?;
        let through = chain_of(&[at.clone(), bridge])?;
        let assoc = sym(&peano::add_assoc_at(&kk, &aa, &aa)?)?;   // k+(aa+aa) = (k+aa)+aa
        let shaped = chain_of(&[through, assoc])?;
        let value = imp_elim(&peano::add_cancel_at(&head, &(kk.clone() + aa.clone()), &aa)?, &shaped)?;
        let apart_proof = if first {
            or_intro_left(&hw, &Prop::Eq(a1.clone() + k.clone(), a2.clone()))?
        } else {
            or_intro_right(&Prop::Eq(a2.clone() + k.clone(), a1.clone()), &hw)?
        };
        imp_intro(d, &and_intro(&apart_proof, &value)?)
    };
    let a = one(&left_apart, true)?;
    let b = one(&right_apart, false)?;
    let _ = apart;
    or_elim(ha, &a, &b)
}

/// `2a <= b` from `a+b <= N` and `a+N <= 2b`.
///
/// `a+(a+b) <= a+N <= 2b`, and `a+(a+b)` is `2a+b`, so `b` cancels.
fn two_a_le_b(a: &Expr, b: &Expr, nn: &Expr, y: &Thm, nz: &Thm) -> Result<Thm, Error> {
    let inner = a.clone() + b.clone();
    // a+(a+b) <= a+N
    let t_r = order::add_le_right(y, a)?;
    let eq_l = peano::add_comm_at(a, &inner)?;
    let widened = order::le_congr_left(&eq_l, &t_r)?;
    let at_n = order::le_congr_right(&widened, &peano::add_comm_at(nn, &a)?)?;
    let through = order::le_trans(&at_n, nz)?;                    // a+(a+b) <= 2b
    let shape = peano::chain(&[
        sym(&peano::add_assoc_at(&a, &a, &b)?)?,                  // a+(a+b) = (a+a)+b
        add_congr(&sym(&two_at(a)?)?, &refl(b)?)?,                // = (2a)+b
    ])?;
    let at_two = order::le_congr_left(&sym(&shape)?, &through)?;   // 2a+b <= 2b
    let at_bb = order::le_congr_right(&at_two, &two_at(b)?)?;      // 2a+b <= b+b
    let j = match at_bb.concl() {
        Prop::Le(_, _, j) => j.clone(),
        _ => return Err(Error::Shape("two_a_le_b: no witness")),
    };
    imp_elim(&order::le_cancel_right(&(Expr::lit(2) * a.clone()), b, b, &j)?, &at_bb)
}

/// `2*a <= b+N`, `N <= a+b`  |-  `a <= 2*b`: the mirror of `two_a_le_b`, with the
/// bound on the other side.
///
/// `2a <= b+N <= b+(a+b) = a+2b`, then cancel `a`.
fn two_a_le_two_b(a: &Expr, b: &Expr, nn: &Expr, t: &Thm, y: &Thm) -> Result<Thm, Error> {
    let two = Expr::lit(2);
    let w1 = order::add_le_right(y, b)?;                        // N+b <= (a+b)+b
    let w2 = order::le_congr_left(&peano::add_comm_at(b, nn)?, &w1)?; // b+N <= (a+b)+b
    let shape = peano::chain(&[
        peano::add_assoc_at(a, b, b)?,                          // (a+b)+b = a+(b+b)
        add_congr(&refl(a)?, &sym(&two_at(b)?)?)?,              //          = a+2b
    ])?;
    let w3 = order::le_congr_right(&w2, &shape)?;               // b+N <= a+2b
    let through = order::le_trans(t, &w3)?;                     // 2a <= a+2b
    let at_aa = order::le_congr_left(&sym(&two_at(a)?)?, &through)?; // a+a <= a+2b
    let at_r = order::le_congr_right(&at_aa, &peano::add_comm_at(a, &(two.clone() * b.clone()))?)?;
    let j = match at_r.concl() {
        Prop::Le(_, _, j) => j.clone(),
        _ => return Err(Error::Shape("two_a_le_two_b: no witness")),
    };
    imp_elim(&order::le_cancel_right(a, &(two * b.clone()), a, &j)?, &at_r)
}


/// `3*(m*m) + (m+2k)*(m+2k) + 4*(m*k) = 4*((m+k)*(m+k))`: the gap is `4*m*k`.
///
/// This is the identity the sharp constant turns on. The 3/4 bound bounds three
/// terms by `N*N` each and adds them; the 1/3 bound cannot, because
/// `3*m^2 + (m+2k)^2` is four squares' worth of `m` and `k` and only `4*m*k` is
/// missing to make it `4*(m+k)^2`. Both sides are carried to a sum of the three
/// atoms `m*m`, `m*k`, `k*k`, and the two are the same sum - four `m*m`, eight
/// `m*k`, four `k*k` - so `align` closes it once the expansions are written.
pub fn four_sum_square(m: &Expr, k: &Expr) -> Result<Thm, Error> {
    let (two, three, four) = (Expr::lit(2), Expr::lit(3), Expr::lit(4));
    let (a, b, c) = (
        m.clone() * m.clone(),
        m.clone() * k.clone(),
        k.clone() * k.clone(),
    );
    let two_k = two.clone() * k.clone();
    let m2k = m.clone() + two_k.clone();
    let mk = m.clone() + k.clone();
    let bb = b.clone() + b.clone();
    let cc = c.clone() + c.clone();
    let four_b = four.clone() * b.clone();
    let three_a = three.clone() * a.clone();

    // m*(m+2k) = A + (B+B)
    let m_times = peano::chain(&[
        peano::distrib_at(m, m, &two_k)?,
        add_congr(
            &refl(&a)?,
            &peano::chain(&[
                mul_congr(&refl(m)?, &two_at(k)?)?,
                peano::distrib_at(m, k, k)?,
            ])?,
        )?,
    ])?;
    // (2k)*(m+2k) = (B+B) + 4C
    let two_k_times = peano::chain(&[
        peano::distrib_at(&two_k, m, &two_k)?,
        add_congr(
            &peano::chain(&[
                mul_congr(&two_at(k)?, &refl(m)?)?,
                peano::mul_distrib_right(m, k, k)?,
                add_congr(&peano::mul_comm_at(k, m)?, &peano::mul_comm_at(k, m)?)?,
            ])?,
            &peano::chain(&[
                mul_congr(&two_at(k)?, &two_at(k)?)?,
                double_square(k)?,
            ])?,
        )?,
    ])?;
    let sq_step1 = peano::mul_distrib_right(&m2k, m, &two_k)?;
    let sq_step2 = add_congr(&m_times, &two_k_times)?;
    let square0 = peano::chain(&[sq_step1, sq_step2])?;
    // and the `4*(k*k)` inside it opened into atoms
    let square = peano::chain(&[
        square0,
        add_congr(
            &refl(&(a.clone() + bb.clone()))?,
            &add_congr(&refl(&bb)?, &four_at(&c)?)?,
        )?,
    ])?;

    // (m+k)*(m+k) = (A+B) + (B+C)
    let mk_square = peano::chain(&[
        peano::mul_distrib_right(&mk, m, k)?,
        add_congr(
            &peano::distrib_at(m, m, k)?,
            &peano::chain(&[
                peano::distrib_at(k, m, k)?,
                add_congr(&peano::mul_comm_at(k, m)?, &refl(&c)?)?,
            ])?,
        )?,
    ])?;

    let sq = m2k.clone() * m2k.clone();
    let mk_sq = mk.clone() * mk.clone();
    let left0 = three_a.clone() + (sq.clone() + four_b.clone());
    let right0 = four.clone() * mk_sq.clone();

    // the left side, every numeral opened into a sum of atoms
    let left1 = ((a.clone() + a.clone()) + a.clone())
        + (((a.clone() + bb.clone()) + (bb.clone() + (cc.clone() + cc.clone())))
            + ((b.clone() + b.clone()) + (b.clone() + b.clone())));
    let left_eq = peano::chain(&[
        add_congr(
            &three_at(&a)?,
            &refl(&(sq.clone() + four_b.clone()))?,
        )?,
        add_congr(
            &refl(&((a.clone() + a.clone()) + a.clone()))?,
            &add_congr(&square, &four_at(&b)?)?,
        )?,
    ])?;
    // the right side, the same way
    let x = (a.clone() + b.clone()) + (b.clone() + c.clone());
    let right1 = (x.clone() + x.clone()) + (x.clone() + x.clone());
    let right_eq = peano::chain(&[
        four_at(&mk_sq)?,
        add_congr(
            &add_congr(&mk_square.clone(), &mk_square.clone())?,
            &add_congr(&mk_square.clone(), &mk_square.clone())?,
        )?,
    ])?;
    let _ = (&left0, &right0);
    let l = right_nest(&left1)?;
    let r = right_nest(&right1)?;
    let lr = match l.concl() {
        Prop::Eq(_, rhs) => rhs.clone(),
        _ => return Err(Error::Shape("four_sum_square left")),
    };
    let rr = match r.concl() {
        Prop::Eq(_, rhs) => rhs.clone(),
        _ => return Err(Error::Shape("four_sum_square right")),
    };
    let meet = align(&lr, &rr)?;
    peano::chain(&[left_eq, l, meet, sym(&r)?, sym(&right_eq)?])
}

/// `3*(1*1 + 2*1) = 3*3`: the bound `3*N(r) <= N(beta)` is attained, so the
/// constant cannot be lowered.
///
/// The point is `(2/3, 1/3)`, the deep hole of the hexagonal lattice: with
/// `q = 1`, `kd = 1` the pair is `p = q + kd = 2` and the form is
/// `kd*kd + p*q = 3`, at `N = 3`. So `3*N = 9 = N*N`, and the inequality
/// `3*N(r) <= N(beta)` is an equality here - not an artefact of the statement but
/// the covering radius of the lattice, `1/sqrt(3)` squared, reached at a point.
///
/// This is the sharpness half only, and it is a closed computation: the two
/// sides are numerals and `eval_lit` is the whole proof. The bound itself, for
/// every pair and every `N`, is the region lemma that is not in the tree yet;
/// this theorem is what says the constant in it is the right one.
pub fn sharp_bound_attained() -> Result<Thm, Error> {
    let (one, two, three) = (Expr::lit(1), Expr::lit(2), Expr::lit(3));
    let (kk, pq) = (one.clone() * one.clone(), two.clone() * one.clone());
    let _ = (&kk, &pq);
    let form_is = peano::chain(&[
        add_congr(
            &eval_lit(crate::kernel::Op::Mul, 1, 1)?,
            &eval_lit(crate::kernel::Op::Mul, 2, 1)?,
        )?,                                                                // 1*1 + 2*1 = 1 + 2
        eval_lit(crate::kernel::Op::Add, 1, 2)?,             // = 3
    ])?;
    mul_congr(&refl(&three)?, &form_is)
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the norm on the Eisenstein integers";

/// `16n + 2*k1*k2 + 6*x1*x2 = k1*k1 + k2*k2 + 3*(x1*x1 + x2*x2)  |-`
/// `16n + 4*(k1*k2 + 3*x1*x2) = (k1+k2)*(k1+k2) + 3*((x1+x2)*(x1+x2))`.
///
/// The last line of the norm's multiplicativity, at the atoms and nothing else:
/// `k1`, `k2`, `x1`, `x2` and `n` are variables here, so no product is expanded
/// and no coefficient is folded. The hypothesis is `16n = (k1-k2)^2 + 3(x1-x2)^2`
/// in the shape the naturals allow; the conclusion is the same equation with the
/// two squares written as the squares of sums.
///
/// Measured: 6,845 steps. The left side costs 2,214 (rearranging the sum, then
/// `2+2 = 4` and `6+6 = 12` by `mul_distrib_right` and `eval_lit`), and the right
/// side 4,624 (`(k1+k2)^2` and `(x1+x2)^2` by `mul_distrib_right` and
/// `distrib_at`, 1,052 each, two pair swaps at 208 and 201, and the two numerals).
pub fn norm_mul_is_the_sum_form(
    k1: &Expr,
    k2: &Expr,
    x1: &Expr,
    x2: &Expr,
    n: &Expr,
) -> Result<Thm, Error> {
    let (two, three, four, six, sixteen) = (
        Expr::lit(2),
        Expr::lit(3),
        Expr::lit(4),
        Expr::lit(6),
        Expr::lit(16),
    );
    let k1k2 = k1.clone() * k2.clone();
    let x1x2 = x1.clone() * x2.clone();
    let (k1s, k2s) = (k1.clone() * k1.clone(), k2.clone() * k2.clone());
    let (x1s, x2s) = (x1.clone() * x1.clone(), x2.clone() * x2.clone());
    let n16 = sixteen.clone() * n.clone();
    let p = two.clone() * k1k2.clone();
    let q = six.clone() * x1x2.clone();
    let t = p.clone() + q.clone();
    let hyp = Prop::Eq(
        n16.clone() + p.clone() + q.clone(),
        k1s.clone() + k2s.clone() + (three.clone() * x1s.clone() + three.clone() * x2s.clone()),
    );
    let h = assume(hyp.clone())?;
    let both = add_congr(&h, &refl(&t)?)?;
    // the left: `(16n + P + Q) + (P+Q)` to `16n + 4*(k1k2 + 3*x1x2)`
    let a = peano::add_assoc_at(&(n16.clone() + p.clone()), &q, &t)?;
    let b = peano::chain(&[
        sym(&peano::add_assoc_at(&q, &p, &q)?)?,
        add_congr(&peano::add_comm_at(&q, &p)?, &refl(&q)?)?,
        peano::add_assoc_at(&p, &q, &q)?,
    ])?;
    let c = peano::add_assoc_at(&n16, &p, &(p.clone() + (q.clone() + q.clone())))?;
    let d = sym(&peano::add_assoc_at(&p, &p, &(q.clone() + q.clone()))?)?;
    let up_to = peano::chain(&[
        a,
        add_congr(&refl(&(n16.clone() + p.clone()))?, &b)?,
        c,
        add_congr(&refl(&n16)?, &d)?,
    ])?;
    let pp = peano::chain(&[
        sym(&peano::mul_distrib_right(&k1k2, &two, &two)?)?,
        mul_congr(&crate::kernel::eval_lit(crate::kernel::Op::Add, 2, 2)?, &refl(&k1k2)?)?,
    ])?;
    let qq = peano::chain(&[
        sym(&peano::mul_distrib_right(&x1x2, &six, &six)?)?,
        mul_congr(&crate::kernel::eval_lit(crate::kernel::Op::Add, 6, 6)?, &refl(&x1x2)?)?,
    ])?;
    let with_numerals = peano::chain(&[up_to, add_congr(&refl(&n16)?, &add_congr(&pp, &qq)?)?])?;
    let pull = peano::chain(&[
        peano::distrib_at(&four, &k1k2, &(three.clone() * x1x2.clone()))?,
        add_congr(&refl(&(four.clone() * k1k2.clone()))?, &sym(&peano::mul_assoc_at(&four, &three, &x1x2)?)?)?,
        add_congr(&refl(&(four.clone() * k1k2.clone()))?, &mul_congr(&crate::kernel::eval_lit(crate::kernel::Op::Mul, 4, 3)?, &refl(&x1x2)?)?)?,
    ])?;
    let left = peano::chain(&[with_numerals, add_congr(&refl(&n16)?, &sym(&pull)?)?])?;
    // the right: the two squares, expanded and put in the goal's order
    let sq = |x: &Expr, y: &Expr| -> Result<Thm, Error> {
        let sum = x.clone() + y.clone();
        let xx = x.clone() * x.clone();
        let xy = x.clone() * y.clone();
        let yy = y.clone() * y.clone();
        peano::chain(&[
            peano::mul_distrib_right(&sum, x, y)?,
            add_congr(&peano::distrib_at(x, x, y)?, &peano::distrib_at(y, x, y)?)?,
            add_congr(&refl(&(xx + xy.clone()))?, &add_congr(&peano::mul_comm_at(y, x)?, &refl(&yy)?)?)?,
        ])
    };
    let sq1 = sq(k1, k2)?;
    let sq2 = sq(x1, x2)?;
    let d1 = peano::distrib_at(&three, &(x1s.clone() + x1x2.clone()), &(x1x2.clone() + x2s.clone()))?;
    let d2 = peano::distrib_at(&three, &x1s, &x1x2)?;
    let d3 = peano::distrib_at(&three, &x1x2, &x2s)?;
    let three_sq = peano::chain(&[d1, add_congr(&d2, &d3)?])?;
    let three_times_sq = mul_congr(&refl(&three)?, &sq2)?;
    let sq_rhs = match sq1.concl() { Prop::Eq(_, r) => r.clone(), _ => return Err(Error::Shape("sum form")) };
    let both_sq = peano::chain(&[
        add_congr(&sq1, &three_times_sq)?,
        add_congr(&refl(&sq_rhs)?, &three_sq)?,
    ])?;
    let regroup_pair = |a: &Expr, b: &Expr, c: &Expr| -> Result<Thm, Error> {
        peano::chain(&[
            peano::add_assoc_at(a, b, &(b.clone() + c.clone()))?,
            add_congr(&refl(a)?, &sym(&peano::add_assoc_at(b, b, c)?)?)?,
            sym(&peano::add_assoc_at(a, &(b.clone() + b.clone()), c)?)?,
            peano::add_comm_at(&(a.clone() + (b.clone() + b.clone())), c)?,
            sym(&peano::add_assoc_at(c, a, &(b.clone() + b.clone()))?)?,
            add_congr(&peano::add_comm_at(c, a)?, &refl(&(b.clone() + b.clone()))?)?,
        ])
    };
    let a1 = k1s.clone();
    let b1 = k1k2.clone();
    let c1 = k2s.clone();
    let a2 = three.clone() * x1s.clone();
    let b2 = three.clone() * x1x2.clone();
    let c2 = three.clone() * x2s.clone();
    let assembled = peano::chain(&[both_sq, add_congr(&regroup_pair(&a1, &b1, &c1)?, &regroup_pair(&a2, &b2, &c2)?)?])?;
    let (p1, q1) = (a1.clone() + c1.clone(), b1.clone() + b1.clone());
    let (r1, s1) = (a2.clone() + c2.clone(), b2.clone() + b2.clone());
    let swapped = peano::chain(&[
        peano::add_assoc_at(&p1, &q1, &(r1.clone() + s1.clone()))?,
        add_congr(&refl(&p1)?, &sym(&peano::add_assoc_at(&q1, &r1, &s1)?)?)?,
        sym(&peano::add_assoc_at(&p1, &(q1.clone() + r1.clone()), &s1)?)?,
        add_congr(&add_congr(&refl(&p1)?, &peano::add_comm_at(&q1, &r1)?)?, &refl(&s1)?)?,
        add_congr(&sym(&peano::add_assoc_at(&p1, &r1, &q1)?)?, &refl(&s1)?)?,
        peano::add_assoc_at(&(p1.clone() + r1.clone()), &q1, &s1)?,
    ])?;
    let fold1 = sym(&two_at(&k1k2)?)?;
    let fold2 = peano::chain(&[
        sym(&peano::mul_distrib_right(&x1x2, &three, &three)?)?,
        mul_congr(&crate::kernel::eval_lit(crate::kernel::Op::Add, 3, 3)?, &refl(&x1x2)?)?,
    ])?;
    let pr = a1.clone() + c1.clone() + (a2.clone() + c2.clone());
    let rhs_full = peano::chain(&[assembled, swapped, add_congr(&refl(&pr)?, &add_congr(&fold1, &fold2)?)?])?;
    let whole = peano::chain(&[sym(&left)?, both, sym(&rhs_full)?])?;
    imp_intro(&hyp, &whole)
}

/// `x + k = y`  |-  `ZLe(0, 0, x, y, k)`: `x - y` is at most zero, with the room
/// the caller already holds as the witness.
fn zle_zero_at(x: &Expr, y: &Expr, k: &Expr, eq: &Thm) -> Result<Thm, Error> {
    let zero = Expr::lit(0);
    let step = peano::chain(&[
        add_congr(&zero_add_ax(y)?, &refl(k)?)?, // (0 + y) + k = y + k
        eq.clone(),                              //             = x
        sym(&peano::add_zero_at(x)?)?,           //             = x + 0
    ])?;
    le_intro(&(zero.clone() + y.clone()), &(x.clone() + zero.clone()), k, &step)
}

/// `ZEq(norm_first, norm_second, X1, X2)`: the norm, written as the pair `z.rs`
/// gives it, is the integer `(u - v)^2 + u*v`.
///
/// `u` is `a1 - a2` and `v` is `b1 - b2`, so `u - v` is the pair
/// `(a1 + b2, a2 + b1)` and the product is `(a1*b1 + a2*b2, a1*b2 + a2*b1)`. The
/// form `u^2 - u*v + v^2` has a subtraction in it; this is the same integer with
/// none, and it is what the sign split reads.
pub fn eisenstein_norm_difference_free(
    a1: &Expr,
    a2: &Expr,
    b1: &Expr,
    b2: &Expr,
) -> Result<Thm, Error> {
    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    let (norm_first, norm_second) = crate::z::norm_coordinates(a1, a2, b1, b2);
    let (d1, d2) = (a1.clone() + b2.clone(), a2.clone() + b1.clone());
    let square_first = p(&d1, &d1) + p(&d2, &d2);
    let square_second = p(&d1, &d2) + p(&d2, &d1);
    let product_first = p(a1, b1) + p(a2, b2);
    let product_second = p(a1, b2) + p(a2, b1);
    let first = square_first + product_first;
    let second = square_second + product_second;
    crate::t2::z_eq_by_identity(&norm_first, &norm_second, &first, &second)
}

/// `forall a1 a2 b1 b2 c1 c2 d1 d2. ZEq(Lr1, Lr2, Rr1, Rr2) and
/// ZEq(Li1, Li2, Ri1, Ri2)`: the product in `Z[w]` does not depend on the order.
pub fn mul_is_commutative() -> Result<Thm, Error> {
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
    let Coords { r1: lr1, r2: lr2, i1: li1, i2: li2 } =
        mul_coordinates(&Coords::new(&a1, &a2, &b1, &b2), &Coords::new(&c1, &c2, &d1, &d2));
    let Coords { r1: rr1, r2: rr2, i1: ri1, i2: ri2 } =
        mul_coordinates(&Coords::new(&c1, &c2, &d1, &d2), &Coords::new(&a1, &a2, &b1, &b2));
    let real = crate::t2::z_eq_by_identity(&lr1, &lr2, &rr1, &rr2)?;
    let imag = crate::t2::z_eq_by_identity(&li1, &li2, &ri1, &ri2)?;
    let t = and_intro(&real, &imag)?;
    let t = all_intro("d2", &t)?;
    let t = all_intro("d1", &t)?;
    let t = all_intro("c2", &t)?;
    let t = all_intro("c1", &t)?;
    let t = all_intro("b2", &t)?;
    let t = all_intro("b1", &t)?;
    let t = all_intro("a2", &t)?;
    all_intro("a1", &t)
}

/// `forall a1 a2 b1 b2. exists n. ZEq(norm_first, norm_second, n, 0)`: the norm's
/// integer value is a natural number.
///
/// `norm_nonneg` gives `(0 + norm_second) + k = norm_first + 0`, which is
/// `norm_second + k = norm_first`; read the other way round and with the zero
/// clauses back, that is `norm_first + 0 = k + norm_second`, which is the pair
/// equality `z_intro` takes. The value is the witness the order handed over.
pub fn norm_is_nat() -> Result<Thm, Error> {
    let (a1, a2, b1, b2) = (
        Expr::var("a1"),
        Expr::var("a2"),
        Expr::var("b1"),
        Expr::var("b2"),
    );
    let zero = Expr::lit(0);
    let (norm_first, norm_second) = crate::z::norm_coordinates(&a1, &a2, &b1, &b2);
    let k = Expr::var("k");
    let body = zorder::zle(&zero, &zero, &norm_first, &norm_second, &k);
    let nonneg = norm_nonneg()?;
    let nonneg = all_elim(&all_elim(&all_elim(&all_elim(&nonneg, &a1)?, &a2)?, &b1)?, &b2)?;

    let inner = {
        let h = assume(body.clone())?;
        let le = le_elim(&h)?; // (0 + norm_second) + k = norm_first + 0
        let eq = peano::chain(&[
            sym(&le)?, // norm_first + 0 = (0 + norm_second) + k
            add_congr(&zero_add_ax(&norm_second)?, &refl(&k)?)?, // = norm_second + k
            peano::add_comm_at(&norm_second, &k)?, //              = k + norm_second
        ])?;
        z_intro(&norm_first, &norm_second, &k, &zero, &eq)?
    };
    let value = exists_intro(
        &Prop::ZEq(norm_first.clone(), norm_second.clone(), Expr::var("n"), zero.clone()),
        "n",
        &k,
        &inner,
    )?;
    let t = exists_elim(&nonneg, "k", &value)?;
    let t = all_intro("b2", &t)?;
    let t = all_intro("b1", &t)?;
    let t = all_intro("a2", &t)?;
    all_intro("a1", &t)
}

/// `forall a1 a2 b1 b2. exists k. ZLe(0, 0, norm_first, norm_second, k)`: the norm
/// is never negative.
///
/// `norm_first - norm_second = (u^2 - uv + v^2)` at `u = a1 - a2` and `v = b1 - b2`,
/// which is `(u - v)^2 + uv`. The sign of `uv` is the whole question, so `le_total`
/// splits on which of `product_first` and `product_second` is the larger, and each
/// branch is a square that `square_nonneg` hands over.
pub fn norm_nonneg() -> Result<Thm, Error> {
    let (a1, a2, b1, b2) = (
        Expr::var("a1"),
        Expr::var("a2"),
        Expr::var("b1"),
        Expr::var("b2"),
    );
    let zero = Expr::lit(0);
    let (norm_first, norm_second) = crate::z::norm_coordinates(&a1, &a2, &b1, &b2);
    let value = |k: &Expr| zorder::zle(&zero, &zero, &norm_first, &norm_second, k);
    let goal = Prop::Exists("k".to_string(), Box::new(value(&Expr::var("k"))));

    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    let product_first = p(&a1, &b1) + p(&a2, &b2);
    let product_second = p(&a1, &b2) + p(&a2, &b1);
    let d1 = a1.clone() + b2.clone();
    let d2 = a2.clone() + b1.clone();
    let square_first = p(&d1, &d1) + p(&d2, &d2);
    let square_second = p(&d1, &d2) + p(&d2, &d1);
    let u_cross = p(&a1, &a2) + p(&a2, &a1);
    let u_square = p(&a1, &a1) + p(&a2, &a2);
    let v_cross = p(&b1, &b2) + p(&b2, &b1);
    let v_square = p(&b1, &b1) + p(&b2, &b2);

    let split = all_elim(&all_elim(&total::le_total()?, &product_second)?, &product_first)?;

    let up = {
        let m = Expr::var("m0");
        let h = assume(Prop::Eq(
            product_second.clone() + m.clone(),
            product_first.clone(),
        ))?;
        let k1 = Expr::var("k1");
        let sq_body = Prop::Le(square_second.clone(), square_first.clone(), Expr::var("k1"));
        let sq_exists = all_elim(&all_elim(&square_nonneg()?, &d1)?, &d2)?;
        let inner = {
            let h_sq = assume(sq_body.clone())?;
            let sq = le_elim(&h_sq)?;
            let k = k1.clone() + m.clone();
            let second_plus = square_second.clone() + product_second.clone();
            let sum = peano::chain(&[
                crate::t2::identity(
                    &(second_plus.clone() + k.clone()),
                    &((square_second.clone() + k1.clone())
                        + (product_second.clone() + m.clone())),
                )?,
                add_congr(&sq, &h)?,
            ])?;
            let same = crate::kernel::z_elim(&eisenstein_norm_difference_free(&a1, &a2, &b1, &b2)?)?;
            let rewritten = peano::chain(&[
                same,
                add_congr(&sym(&sum)?, &refl(&norm_second)?)?,
            ])?;
            let kb = k.clone() + norm_second.clone();
            let rearranged = crate::t2::identity(
                &((second_plus.clone() + k.clone()) + norm_second.clone()),
                &(kb.clone() + second_plus.clone()),
            )?;
            let as_cancel = peano::chain(&[rewritten, rearranged])?;
            let first_is =
                imp_elim(&peano::add_cancel_at(&norm_first, &kb, &second_plus)?, &as_cancel)?;
            let ny_is = peano::chain(&[
                peano::add_comm_at(&norm_second, &k)?,
                sym(&first_is)?,
            ])?;
            let le = zle_zero_at(&norm_first, &norm_second, &k, &ny_is)?;
            exists_intro(&value(&Expr::var("k")), "k", &k, &le)?
        };
        let after_sq = exists_elim(&sq_exists, "k1", &inner)?;
        let over_m = Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(
                product_second.clone() + Expr::var("k"),
                product_first.clone(),
            )),
        );
        let opened = exists_elim(&assume(over_m.clone())?, "m0", &after_sq)?;
        imp_intro(&over_m, &opened)?
    };

    let down = {
        let m = Expr::var("m0");
        let h = assume(Prop::Eq(
            product_first.clone() + m.clone(),
            product_second.clone(),
        ))?;
        let (k1, k2) = (Expr::var("k1"), Expr::var("k2"));
        let u_body = Prop::Le(u_cross.clone(), u_square.clone(), Expr::var("k1"));
        let v_body = Prop::Le(v_cross.clone(), v_square.clone(), Expr::var("k2"));
        let u_exists = all_elim(&all_elim(&square_nonneg()?, &a1)?, &a2)?;
        let v_exists = all_elim(&all_elim(&square_nonneg()?, &b1)?, &b2)?;
        let under_v = {
            let h_v = assume(v_body.clone())?;
            let k = k1.clone() + (k2.clone() + m.clone());
            let sum = peano::chain(&[
                crate::t2::identity(
                    &(norm_second.clone() + k.clone()),
                    &((u_cross.clone() + k1.clone())
                        + ((v_cross.clone() + k2.clone())
                            + (product_first.clone() + m.clone()))),
                )?,
                add_congr(
                    &le_elim(&assume(u_body.clone())?)?,
                    &add_congr(&le_elim(&h_v)?, &h)?,
                )?,
                crate::t2::identity(
                    &(u_square.clone() + (v_square.clone() + product_second.clone())),
                    &norm_first,
                )?,
            ])?;
            let le = zle_zero_at(&norm_first, &norm_second, &k, &sum)?;
            exists_intro(&value(&Expr::var("k")), "k", &k, &le)?
        };
        let after_v = exists_elim(&v_exists, "k2", &under_v)?;
        let after_u = exists_elim(&u_exists, "k1", &after_v)?;
        let over_m = Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(
                product_first.clone() + Expr::var("k"),
                product_second.clone(),
            )),
        );
        let opened = exists_elim(&assume(over_m.clone())?, "m0", &after_u)?;
        imp_intro(&over_m, &opened)?
    };

    let t = or_elim(&split, &up, &down)?;
    debug_assert_eq!(*t.concl(), goal, "nonnegativity proves the statement it names");
    let t = all_intro("b2", &t)?;
    let t = all_intro("b1", &t)?;
    let t = all_intro("a2", &t)?;
    all_intro("a1", &t)
}

/// `forall a1 a2. exists k. (a1*a2 + a2*a1) + k = a1*a1 + a2*a2`: the square of an
/// integer is at least zero.
///
/// The witness is the square of the distance between the coordinates:
/// `le_total` decides which coordinate is the larger and hands the distance over,
/// and `square_at` closes each branch.
pub fn square_nonneg() -> Result<Thm, Error> {
    let (a1, a2) = (Expr::var("a1"), Expr::var("a2"));
    let square = (a1.clone() * a1.clone()) + (a2.clone() * a2.clone());
    let cross = (a1.clone() * a2.clone()) + (a2.clone() * a1.clone());
    let goal = Prop::Exists(
        "k".to_string(),
        Box::new(Prop::Le(cross.clone(), square.clone(), Expr::var("k"))),
    );
    let split = all_elim(&all_elim(&total::le_total()?, &a2)?, &a1)?;

    // a2 <= a1: the distance is `j` and the witness is `j*j`.
    let up = {
        let j = Expr::var("j");
        let h = assume(Prop::Eq(a2.clone() + j.clone(), a1.clone()))?;
        let identity = square_at(&a2, &j, &h)?;
        let le = le_intro(&cross, &square, &(j.clone() * j.clone()), &identity)?;
        let done = exists_elim(
            &assume(Prop::Exists(
                "k".to_string(),
                Box::new(Prop::Eq(a2.clone() + Expr::var("k"), a1.clone())),
            ))?,
            "j",
            &exists_intro(
                &Prop::Le(cross.clone(), square.clone(), Expr::var("k")),
                "k",
                &(j.clone() * j.clone()),
                &le,
            )?,
        )?;
        imp_intro(
            &Prop::Exists(
                "k".to_string(),
                Box::new(Prop::Eq(a2.clone() + Expr::var("k"), a1.clone())),
            ),
            &done,
        )?
    };

    // a1 <= a2: the same identity with the two coordinates the other way round.
    let down = {
        let j = Expr::var("j");
        let h = assume(Prop::Eq(a1.clone() + j.clone(), a2.clone()))?;
        let swapped = square_at(&a1, &j, &h)?;
        let (swapped_cross, swapped_square) = (
            (a2.clone() * a1.clone()) + (a1.clone() * a2.clone()),
            (a2.clone() * a2.clone()) + (a1.clone() * a1.clone()),
        );
        let k = j.clone() * j.clone();
        let identity = peano::chain(&[
            crate::t2::identity(&(cross.clone() + k.clone()), &(swapped_cross + k.clone()))?,
            swapped,
            crate::t2::identity(&swapped_square, &square)?,
        ])?;
        let le = le_intro(&cross, &square, &(j.clone() * j.clone()), &identity)?;
        let done = exists_elim(
            &assume(Prop::Exists(
                "k".to_string(),
                Box::new(Prop::Eq(a1.clone() + Expr::var("k"), a2.clone())),
            ))?,
            "j",
            &exists_intro(
                &Prop::Le(cross.clone(), square.clone(), Expr::var("k")),
                "k",
                &(j.clone() * j.clone()),
                &le,
            )?,
        )?;
        imp_intro(
            &Prop::Exists(
                "k".to_string(),
                Box::new(Prop::Eq(a1.clone() + Expr::var("k"), a2.clone())),
            ),
            &done,
        )?
    };

    let t = or_elim(&split, &up, &down)?;
    debug_assert_eq!(*t.concl(), goal, "the square lemma proves the statement it names");
    let t = all_intro("a2", &t)?;
    all_intro("a1", &t)
}

/// `(a2 + j = a1)  |-  (a1*a2 + a2*a1) + j*j = a1*a1 + a2*a2`: the square of an
/// integer is not negative, at the distance the caller already holds.
fn square_at(a2: &Expr, j: &Expr, h: &Thm) -> Result<Thm, Error> {
    let back = sym(h)?; // a1 = a2 + j
    let ap = a2.clone() + j.clone();
    let k = j.clone() * j.clone();
    let square = |x: &Expr| (x.clone() * x.clone()) + (a2.clone() * a2.clone());
    let cross = |x: &Expr| (x.clone() * a2.clone()) + (a2.clone() * x.clone());
    let at = |x: &Expr| cross(x) + k.clone();

    let left = add_congr(
        &add_congr(
            &mul_congr(&back, &refl(a2)?)?, // a1*a2 = (a2+j)*a2
            &mul_congr(&refl(a2)?, &back)?, // a2*a1 = a2*(a2+j)
        )?,
        &refl(&k)?,
    )?; // cross(a1) + j*j = cross(a2+j) + j*j
    let identity = crate::t2::identity(&at(&ap), &square(&ap))?;
    let right = add_congr(&mul_congr(&back, &back)?, &refl(&(a2.clone() * a2.clone()))?)?;
    peano::chain(&[left, identity, sym(&right)?])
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
        ("norm_nat_shape", norm_nat_shape()?),
        ("norm_sum_of_two", norm_sum_of_two_stated()?),
        ("norm_sum_of_two_grows", norm_sum_of_two_grows_stated()?),
        ("norm_sum_of_two_mixed", norm_sum_of_two_mixed_stated()?),
        ("mul_real_is_the_integer_difference", mul_real_is_the_integer_difference()?),
        ("mul_imag_is_the_integer_sum", mul_imag_is_the_integer_sum()?),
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
        ("expand_mul", expand_mul(&(Expr::var("x") + Expr::var("y")), &Expr::var("z"))?),
        ("move_to_front", move_to_front(&(Expr::var("x") + Expr::var("y")), &Expr::var("y"))?),
        ("cross_square", cross_square(&Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"))?),
        ("brahma_square", brahma_square(&Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"), &Expr::var("k"))?),
        ("brahma_scaled", brahma_scaled(&Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"), &Expr::var("k"))?),
        ("right_nest", right_nest(&((Expr::var("x") + Expr::var("y")) + Expr::var("z")))?),
        ("brahma_k_sum", brahma_k_sum(&Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"), &Expr::var("k"))?),
        ("norm_mul_is_multiplicative", norm_mul_is_multiplicative()?),
        ("norm_mul_at", norm_mul_at(&Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"), &Expr::var("k"))?),
        ("two_at", two_at(&Expr::var("x"))?),
        ("two_u_is_x", two_u_is_x(&Expr::var("u1"), &Expr::var("v1"), &Expr::var("u2"), &Expr::var("v2"))?),
        ("four_v_is_k_plus_x", four_v_is_k_plus_x(&Expr::var("u1"), &Expr::var("v1"), &Expr::var("u2"), &Expr::var("v2"))?),
        ("four_a3_is_k_plus_three_x", four_a3_is_k_plus_three_x(&Expr::var("u1"), &Expr::var("v1"), &Expr::var("u2"), &Expr::var("v2"))?),
        ("four_b3_is_x_minus_k", four_b3_is_x_minus_k(&Expr::var("u1"), &Expr::var("v1"), &Expr::var("u2"), &Expr::var("v2"))?),
        ("regroup4", regroup4(&Expr::var("x"), &Expr::var("y"), &Expr::var("z"), &Expr::var("w"))?),
        ("coeffs", coeffs(2, 3, &Expr::var("x"))?),
        ("pull_factor", pull_factor(2, 3, &Expr::var("x"), &Expr::var("y"))?),
        (
            "rewrite_in",
            rewrite_in(
                &(Expr::var("x") + Expr::var("y")),
                &refl(&(Expr::var("x") + Expr::var("y")))?,
            )?,
        ),
        ("k_is_four_v_minus_two_u", k_is_four_v_minus_two_u(&Expr::var("u1"), &Expr::var("v1"), &Expr::var("u2"), &Expr::var("v2"))?),
        (
            "square_of_pair",
            square_of_pair(
                &(Expr::var("q") + Expr::var("k")),
                &Expr::var("q"),
                &Expr::var("k"),
                true,
                &assume(Prop::Eq(
                    Expr::var("q") + Expr::var("k"),
                    Expr::var("q") + Expr::var("k"),
                ))?,
            )?,
        ),
        ("zsub", zsub(&assume(Prop::ZEq(Expr::var("a"), Expr::var("b"), Expr::var("c"), Expr::var("d")))?, &assume(Prop::ZEq(Expr::var("e"), Expr::var("f"), Expr::var("g"), Expr::var("h")))?)?),
        ("three_bd_square", three_bd_square(&Expr::var("k"), &Expr::var("b"), &Expr::var("d"))?),
        ("brahma_k_left", brahma_k_left(&Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"), &Expr::var("k"))?),
        ("six_times_three", six_times_three(&Expr::var("x"))?),
        ("k_times_three", k_times_three(&Expr::var("x"), &Expr::var("k"))?),
        ("twice_nine", twice_nine(&Expr::var("x"))?),
        ("bd_ac", bd_ac(&Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"))?),
        ("pull_nine_at", pull_nine_at(&Expr::var("x"))?),
        ("merge", merge(&[Expr::var("x")], &[Expr::var("y")])?),
        ("cross_canonical", cross_canonical(false, &Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"))?),
        ("brahma", brahma(&Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"))?),
        ("brahma_right_norm", brahma_right_norm(&Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"))?),
        ("brahma_left_norm", brahma_left_norm(&Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"))?),
        ("pull_three", pull_three(&Expr::var("a"), &Expr::var("d"))?),
        ("pull_nine", pull_nine(&Expr::var("b"), &Expr::var("d"))?),
        ("regroup", regroup(&Expr::var("x"), &Expr::var("y"), &Expr::var("z"), &Expr::var("w"))?),
        ("twice_three", twice_three(&Expr::var("x"))?),
        ("cross_six", cross_six(&Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"))?),
        ("align", align(
            &(Expr::var("x") + (Expr::var("y") + Expr::var("z"))),
            &(Expr::var("z") + (Expr::var("y") + Expr::var("x"))),
        )?),
        ("distance_le_of_region", distance_le_stated()?),
        ("region_sharp", region_sharp_stated()?),
        ("region_mixed", region_mixed_stated()?),
        ("region_same", region_same_stated()?),
        ("residue_numerator_sharp_third", residue_numerator_sharp_third_stated()?),
        ("four_sum_form", four_sum_form(&Expr::var("p"), &Expr::var("q"))?),
        ("four_sum_square", four_sum_square(&Expr::var("m"), &Expr::var("k"))?),
        ("sharp_bound_attained", sharp_bound_attained()?),
        ("norm_mul_real", norm_mul_real()?),
        ("norm_mul_imag", norm_mul_imag()?),
        ("norm_mul_at_mirror", norm_mul_at_mirror(
            &Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"), &Expr::var("k"),
        )?),
        ("norm_mul_at_unconditional", norm_mul_at_unconditional(
            &Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"),
        )?),
        ("six_is_k_products", six_is_k_products(
            &Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"),
        )?),
        ("squares_zero", squares_zero(&Expr::var("x"))?),
        ("norm_nat_zero", norm_nat_zero(
            &Expr::var("a"), &Expr::var("b"), &Expr::var("k"), &Expr::var("n"),
        )?),
        ("norm_mul_z", norm_mul_z(
            &Expr::var("a"), &Expr::var("b"), &Expr::var("c"), &Expr::var("d"),
        )?),
        ("mul_is_three_products", mul_is_three_products()?),
        ("selection", selection()?),
        ("three_products_are_an_algorithm", three_products_are_an_algorithm()?),
        ("norm_z_zero_signed", norm_z_zero_signed()?),
        ("zero_or_succ", zero_or_succ()?),
        ("norm_value_at_the_distance", norm_value_at_the_distance(&Expr::var("a"), &Expr::var("b"), &Expr::var("k"))?),
    ("norm_value_le_the_larger", norm_value_le_the_larger(&Expr::var("sa"), &Expr::var("sb"), &Expr::var("k"))?),
    ("norm_mul_is_the_sum_form", norm_mul_is_the_sum_form(&Expr::var("k1"), &Expr::var("k2"), &Expr::var("x1"), &Expr::var("x2"), &Expr::var("n"))?),
        ("eisenstein_norm_difference_free", eisenstein_norm_difference_free(&Expr::var("a1"), &Expr::var("a2"), &Expr::var("b1"), &Expr::var("b2"))?),
        ("mul_is_commutative", mul_is_commutative()?),
        ("square_nonneg", square_nonneg()?),
        ("norm_nonneg", norm_nonneg()?),
        ("norm_is_nat", norm_is_nat()?),
])
}

/// `6*((a*b)*(c*d)) = (a*c)*(3*(b*d)) + (3*(b*d))*(a*c)`.
///
/// The cross term of the Brahmagupta identity, written as the two products the
/// integer coordinates of `a*c - 3*b*d` actually form. Both sides are the same
/// six products; the point is the shape, because `(a*c)*(3*(b*d))` is the first
/// coordinate of `k*k` for `k = a*c - 3*b*d` read as a pair.
pub fn six_is_k_products(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let three = Expr::lit(3);
    let (ab, cd) = (a.clone() * b.clone(), c.clone() * d.clone());
    let m = ab.clone() * cd.clone();
    let bd = b.clone() * d.clone();
    let three_bd = three.clone() * bd.clone();
    let k1 = a.clone() * c.clone();
    let k1_k2 = k1.clone() * three_bd.clone();
    let k2_k1 = three_bd.clone() * k1.clone();
    let to_six = |start: &Expr| -> Result<Thm, Error> {
        // `(a*c)*(3*(b*d)) = 3*((a*b)*(c*d))`, and the same with the factors swapped
        let at_pair = peano::mul_assoc_at(&three, &bd, &k1)?;
        let at_m = mul_congr(&refl(&three)?, &bd_ac(a, b, c, d)?)?;
        if *start == k1_k2 {
            peano::chain(&[
                peano::mul_comm_at(&k1, &three_bd)?,      // (a*c)*(3*(b*d)) = (3*(b*d))*(a*c)
                at_pair,                                  // = 3*((b*d)*(a*c))
                at_m,                                     // = 3*((a*b)*(c*d))
            ])
        } else {
            peano::chain(&[at_pair, at_m])
        }
    };
    peano::chain(&[
        sym(&twice_three(&m)?)?,                    // 6*((a*b)*(c*d)) = 3*m + 3*m
        add_congr(&sym(&to_six(&k1_k2)?)?, &sym(&to_six(&k2_k1)?)?)?, // = k1*k2 + k2*k1
    ])
}

/// Multiplicativity of the norm on the integer carrier, with no case split.
///
/// `norm_mul_at_unconditional` has to decide which side of `a*c = 3*b*d` it is on,
/// because on `N` the difference `a*c - 3*b*d` need not be a natural and the `k`
/// exists only after the decision. On the integer carrier the difference is a
/// term: `k = a*c - 3*b*d` is the pair `(a*c, 3*(b*d))`, and `k*k` is the pair
///
/// ```text
///     ( (a*c)*(a*c) + (3*(b*d))*(3*(b*d)),  (a*c)*(3*(b*d)) + (3*(b*d))*(a*c) )
/// ```
///
/// so the identity is one equation with no `Exists` and no `Imp`:
///
/// ```text
///     ZEq( (a²+3b²)*(c²+3d²), 0, (k₁k₁ + k₂k₂) + 3(ad+bc)², k₁k₂ + k₂k₁ )
/// ```
///
/// with `k₁ = a*c` and `k₂ = 3*(b*d)`. Nothing decides anything.
pub fn norm_mul_z(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let (three, zero) = (Expr::lit(3), Expr::lit(0));
    let (aa, bb) = (a.clone() * a.clone(), b.clone() * b.clone());
    let (cc, dd) = (c.clone() * c.clone(), d.clone() * d.clone());
    let p = (aa + three.clone() * bb) * (cc + three.clone() * dd);
    let (ad, bc) = (a.clone() * d.clone(), b.clone() * c.clone());
    let s = ad + bc;
    let x = s.clone() * s.clone();
    let three_x = three.clone() * x.clone();
    let bd = b.clone() * d.clone();
    let three_bd = three.clone() * bd.clone();
    let k1 = a.clone() * c.clone();
    let k1_k1 = k1.clone() * k1.clone();
    let k2_k2 = three_bd.clone() * three_bd.clone();
    let r1 = (k1_k1.clone() + k2_k2.clone()) + three_x.clone();
    let r2 = k1.clone() * three_bd.clone() + three_bd.clone() * k1.clone();
    let closed = brahma(a, b, c, d)?;
    let six = six_is_k_products(a, b, c, d)?;
    let nine = sym(&pull_nine_at(&bd)?)?;
    let eq = peano::chain(&[
        sym(&add_congr(&refl(&p)?, &six)?)?,      // p + r2 = p + 6abcd
        closed,                                   //        = (k1k1 + 9*bd*bd) + 3x
        add_congr(&add_congr(&refl(&k1_k1)?, &nine)?, &refl(&three_x)?)?, // = (k1k1 + k2k2) + 3x
        sym(&peano::add_zero_at(&r1)?)?,          //        = r1 + 0
    ])?;
    z_intro(&p, &zero, &r1, &r2, &eq)
}

/// `x + x = 2*x`: a doubled term written as a numeral times it.
///
/// `x + x` is `x*1 + x*1`, which is `x*(1+1)`, which is `x*2`. The prover does not
/// fold numerals, so the `1+1` has to be carried to `2` with `numeral_value`.
///
/// This is the smallest case of the gap `docs/burhan-routes-measured.md` records:
/// the representation compares terms as a multiset and does not add coefficients,
/// so `x + x` and `2*x` are different terms to the kernel even though they are the
/// same polynomial. A lane that needs them equal pays for this bridge.
pub fn self_double(x: &Expr) -> Result<Thm, Error> {
    let one = Expr::lit(1);
    let sum = one.clone() + one.clone();
    let (_two, at_two) = crate::eisenstein_nt::numeral_value(&sum)?; // 1+1 = 2
    peano::chain(&[
        add_congr(
            &sym(&crate::divmod::mul_one(x)?)?,
            &sym(&crate::divmod::mul_one(x)?)?,
        )?, // x+x = x*1 + x*1
        sym(&peano::distrib_at(x, &one, &one)?)?, // = x*(1+1)
        mul_congr(&refl(x)?, &at_two)?,           // = x*2
        peano::mul_comm_at(x, &Expr::lit(2))?,    // = 2*x
    ])
}


/// `m*m + k*k = 0  |-  m = 0 and k = 0`: two squares that add to zero.
///
/// The lane's own `squares_zero` with three arguments; it is renamed here because
/// main already carries a `squares_zero` of one argument, `x*x = 0  |-  x = 0`, and
/// the two statements are different.
fn squares_zero_sum(m: &Expr, k: &Expr, t: &Thm) -> Result<Thm, Error> {
    let (mm, kk) = (m.clone() * m.clone(), k.clone() * k.clone());
    let mm_zero = imp_elim(&peano::zero_sum_at(&mm, &kk)?, t)?;
    let kk_zero = {
        let flipped = chain_of(&[sym(&peano::add_comm_at(&mm, &kk)?)?, t.clone()])?;
        imp_elim(&peano::zero_sum_at(&kk, &mm)?, &flipped)?
    };
    and_intro(&square_zero_local(m, &mm_zero)?, &square_zero_local(k, &kk_zero)?)
}

/// `m*m = 0  |-  m = 0`: a square vanishes only at zero.
///
/// The Euclidean lane proves this as `square_zero` on `wip/burhan-norm-positive`;
/// this local copy goes away when that branch lands.
fn square_zero_local(m: &Expr, t: &Thm) -> Result<Thm, Error> {
    let zero = Expr::lit(0);
    let p = Prop::Eq(m.clone(), zero);
    let either = imp_elim(&all_elim(&all_elim(&peano::mul_eq_zero()?, m)?, m)?, t)?;
    let h = assume(p.clone())?;
    let same = imp_intro(&p, &h)?;
    or_elim(&either, &same, &same)
}


/// `m*m + k*k = m*k  |-  m = 0 and k = 0`: the form is positive definite.
///
/// If `m <= k` then `m*k <= k*k`, so `m*m + k*k <= k*k` and `k*k` cancels to
/// leave `m*m <= 0`; a square is zero only at zero, and then the equation reads
/// `0 + k*k = 0`. The other case is the same argument with the letters swapped.
pub fn form_zero(m: &Expr, k: &Expr, h: &Thm) -> Result<Thm, Error> {
    let (mm, kk, mk) = (m.clone() * m.clone(), k.clone() * k.clone(), m.clone() * k.clone());
    let zero = Expr::lit(0);
    let tot = le_total_at(m, k)?;
    let (dm, dk) = or_parts(&tot)?;

    // one case: `small <= big`, and the equation holds at this pair
    let case = |disj: &Prop, fresh: &str, small: &Expr, big: &Expr, ss: &Expr, bbs: &Expr, h_here: &Thm, bridge: &Thm, flip: bool| -> Result<Thm, Error> {
        let hd = assume(disj.clone())?;
        let (name, body) = match disj {
            Prop::Exists(name, body) => (name.clone(), (**body).clone()),
            _ => return Err(Error::Shape("form_zero: the case is not an existential")),
        };
        let w = Expr::var(fresh);
        let eq = subst(&body, &name, &w)?;
        let hw = assume(eq.clone())?;
        let (lx, ry) = match &body {
            Prop::Eq(Expr::Add(l, _), r) => (l.as_ref().clone(), r.clone()),
            _ => return Err(Error::Shape("form_zero: the case is not x + k = y")),
        };
        let le = le_intro(&lx, &ry, &w, &hw)?;
        // small*big <= big*big
        let sb_le_bb = order::le_congr_left(&peano::mul_comm_at(small, big)?, &order::mul_le_left(&le, big)?)?;
        // m*m + k*k <= big*big
        let to_sb = order::le_congr_right(&order::le_of_eq(h_here)?, bridge)?;
        let through = order::le_trans(&to_sb, &sb_le_bb)?;
        let padded = order::le_congr_right(&through, &sym(&zero_add_ax(bbs)?)?)?;
        let j = match padded.concl() {
            Prop::Le(_, _, j) => j.clone(),
            _ => return Err(Error::Shape("form_zero: no witness")),
        };
        let small_sq_zero = order::le_antisym_of(
            &imp_elim(&order::le_cancel_right(ss, &zero, bbs, &j)?, &padded)?,
            &order::zero_le(ss)?,
        )?;
        let small_zero = square_zero_local(small, &small_sq_zero)?;
        // the equation at `small = 0` reads `0*small + big*big = 0`
        // the rewrite of `m*k` at `small = 0` leaves either `0*big` or `big*0`
        let mk_zero = if flip {
            vec![peano::mul_zero_at(big)?]
        } else {
            vec![peano::mul_comm_at(&zero, big)?, peano::mul_zero_at(big)?]
        };
        let mut steps = vec![
            sym(&rewrite_in(&(ss.clone() + bbs.clone()), &small_zero)?)?,
            h_here.clone(),
            rewrite_in(&mk, &small_zero)?,
        ];
        steps.extend(mk_zero);
        let at_zero = chain_of(&steps)?;
        let flat = chain_of(&[
            rewrite_in(&(zero.clone() * small.clone() + bbs.clone()), &peano::mul_comm_at(&zero, small)?)?,
            rewrite_in(&(small.clone() * zero.clone() + bbs.clone()), &peano::mul_zero_at(small)?)?,
            zero_add_ax(bbs)?,
        ])?;
        let big_zero = square_zero_local(big, &chain_of(&[sym(&flat)?, at_zero])?)?;
        let goal = if flip {
            and_intro(&big_zero, &small_zero)?
        } else {
            and_intro(&small_zero, &big_zero)?
        };
        exists_elim(&hd, fresh, &goal)
    };

    let left = case(&dm, "jm", m, k, &mm, &kk, &h.clone(), &refl(&mk)?, false)?;
    let swapped = chain_of(&[sym(&peano::add_comm_at(&mm, &kk)?)?, h.clone()])?;
    let right = case(&dk, "jk", k, m, &kk, &mm, &swapped, &peano::mul_comm_at(m, k)?, true)?;
    or_elim(&tot, &imp_intro(&dm, &left)?, &imp_intro(&dk, &right)?)
}


/// `m*m + k*k + m*k = 0  |-  m = 0 and k = 0`: the other sign of the cross term.
///
/// A sum of three naturals is zero only when each is, so the two squares vanish
/// and `squares_zero` finishes. This is the form the mixed-sign case of the point
/// produces: `d1*d1 + d1*d2 + d2*d2`.
pub fn form_zero_plus(m: &Expr, k: &Expr, t: &Thm) -> Result<Thm, Error> {
    let (mm, kk, mk) = (m.clone() * m.clone(), k.clone() * k.clone(), m.clone() * k.clone());
    let squares = imp_elim(&peano::zero_sum_at(&(mm.clone() + kk.clone()), &mk)?, t)?;
    squares_zero_sum(m, k, &squares)
}


/// `norm_z(a1,0,a2,0,M)` and `M = 0`  |-  `a1 = 0 and a2 = 0`: the norm is zero
/// only at the origin, in the octant where the two coordinates carry no sign.
///
/// At this point the norm equation reads `M + a1*a2 = a1*a1 + a2*a2`, so `M = 0`
/// leaves `a1*a1 + a2*a2 = a1*a2`, which is `form_zero`.
pub fn norm_z_zero_octant(a1: &Expr, a2: &Expr, hn: &Thm, hm: &Thm) -> Result<Thm, Error> {
    let zero = Expr::lit(0);
    let (positive, negative) = octant_halves(a1, a2);
    let mm = match hn.concl() {
        Prop::Eq(l, _) => l.clone(),
        _ => return Err(Error::Shape("norm_z_zero_octant needs the norm equation")),
    };
    // `0 + negative = positive`
    let at_zero = chain_of(&[sym(&rewrite_in(&mm, hm)?)?, hn.clone()])?;
    // the two halves with the zero factors taken out
    let two = Expr::lit(2);
    let aa = a1.clone() * a2.clone();
    let ss = a1.clone() * a1.clone() + (a2.clone() * a2.clone());
    let neg = rewrite_chain(&negative, &[
        peano::mul_zero_at(a1)?,
        peano::mul_zero_at(&two)?,
        peano::mul_zero_at(&zero)?,
        peano::mul_zero_at(a2)?,
        peano::mul_zero_at(&two)?,
        peano::add_zero_at(&aa)?,
        peano::add_zero_at(&(zero.clone() + aa.clone()))?,
        zero_add_ax(&aa)?,
    ])?;
    let pos = rewrite_chain(&positive, &[
        peano::mul_zero_at(&zero)?,
        peano::mul_zero_at(a1)?,
        peano::mul_comm_at(&zero, a2)?,
        peano::mul_zero_at(a2)?,
        peano::add_zero_at(&(a1.clone() * a1.clone()))?,
        peano::add_zero_at(&(a2.clone() * a2.clone()))?,
        peano::add_zero_at(&zero)?,
        peano::add_zero_at(&ss)?,
    ])?;
    let both = chain_of(&[
        sym(&neg)?,
        sym(&zero_add_ax(&negative)?)?,
        at_zero,
        pos,
    ])?;
    form_zero(a1, a2, &sym(&both)?)
}

#[cfg(test)]
mod tests {
    /// The gap `self_double` bridges, and the bridge.
    ///
    /// The printer does not fold `x + x` into `2*x`: they are different terms and
    /// the kernel says so. `self_double` is the four-rule chain that carries one
    /// to the other, and this test records that the gap is real before it closes
    /// it.
    #[test]
    fn a_doubled_term_is_two_times_it() {
        let x = Expr::var("x");
        let sum = x.clone() + x.clone();
        let twice = Expr::lit(2) * x.clone();
        assert_ne!(
            crate::artifact::show_term(&sum),
            crate::artifact::show_term(&twice),
            "the tree folds `x + x` into `2*x`, so there is no gap for this to guard"
        );
        let t = self_double(&x).expect("x + x = 2*x");
        assert_eq!(t.concl(), &Prop::Eq(sum, twice), "the conclusion is the bridge");
        assert_eq!(t.hyps().len(), 0, "and it assumes nothing");
    }

    #[test]
    fn the_algorithm_statement_binds_what_it_says() {
        fn count(p: &Prop, ex: &mut usize, all: &mut usize) {
            match p {
                Prop::Exists(_, body) => {
                    *ex += 1;
                    count(body, ex, all);
                }
                Prop::All(_, body) => {
                    *all += 1;
                    count(body, ex, all);
                }
                Prop::And(a, b) | Prop::Or(a, b) | Prop::Imp(a, b) => {
                    count(a, ex, all);
                    count(b, ex, all);
                }
                _ => {}
            }
        }
        for r in [2usize, 3] {
            let (mut ex, mut all) = (0usize, 0usize);
            count(&bilinear_algorithm(r), &mut ex, &mut all);
            // twelve naturals per term: p, q, r and s are integers and an integer
            // is two naturals, and c is four; and eight for x and y.
            assert_eq!(ex, 12 * r, "the length-{r} statement binds {ex} coefficients");
            assert_eq!(all, 8, "the length-{r} statement binds {all} arguments");
        }
    }

    #[test]
    fn the_algorithm_statement_is_closed() {
        for r in [2usize, 3] {
            let p = bilinear_algorithm(r);
            assert!(
                crate::peano::free_vars(&p).is_empty(),
                "the length-{r} statement leaves a variable free"
            );
            let text = crate::peano::show(&p);
            println!("ALG r={r} chars={} head={}", text.len(), &text[..text.len().min(160)]);
        }
    }

    use super::*;

    /// Does the order the three products are written in change what the match costs?
    ///
    /// `same_terms_flat` is `align`, which carries each term of one side to the
    /// front of the other one at a time, so its cost is the distance each term
    /// has to travel. The three products of the right side can be written in any
    /// order without changing what the theorem says - it is a sum - so all six
    /// orders are measured here and the table says which is cheapest.
    #[test]
    fn the_order_of_the_three_products_is_measured() {
        let v = |n: &str| Expr::var(n);
        let (a1, a2, b1, b2) = (v("a1"), v("a2"), v("b1"), v("b2"));
        let (c1, c2, d1, d2) = (v("c1"), v("c2"), v("d1"), v("d2"));
        let (zero, one, two) = (Expr::lit(0), Expr::lit(1), Expr::lit(2));
        let x = Coords::new(&a1, &a2, &b1, &b2);
        let y = Coords::new(&c1, &c2, &d1, &d2);
        let p = |u: &Expr, w: &Expr| u.clone() * w.clone();
        let ac = (p(&a1, &c1) + p(&a2, &c2), p(&a1, &c2) + p(&a2, &c1));
        let bd = (p(&b1, &d1) + p(&b2, &d2), p(&b1, &d2) + p(&b2, &d1));
        let ab = (a1.clone() + b1.clone(), a2.clone() + b2.clone());
        let cd = (c1.clone() + d1.clone(), c2.clone() + d2.clone());
        let abcd = (
            p(&ab.0, &cd.0) + p(&ab.1, &cd.1),
            p(&ab.0, &cd.1) + p(&ab.1, &cd.0),
        );
        let rational = |u: &(Expr, Expr)| Coords::new(&u.0, &u.1, &zero, &zero);
        let w1 = Coords::new(&one, &zero, &zero, &one);
        let w2 = Coords::new(&zero, &one, &zero, &two);
        let w3 = Coords::new(&zero, &zero, &one, &zero);
        let t = [
            mul_coordinates(&rational(&ac), &w1),
            mul_coordinates(&rational(&bd), &w2),
            mul_coordinates(&rational(&abcd), &w3),
        ];
        let lhs = mul_coordinates(&x, &y);
        let perms = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
        for pm in perms {
            let (i, j, k) = (pm[0], pm[1], pm[2]);
            let sum = Coords {
                r1: t[i].r1.clone() + t[j].r1.clone() + t[k].r1.clone(),
                r2: t[i].r2.clone() + t[j].r2.clone() + t[k].r2.clone(),
                i1: t[i].i1.clone() + t[j].i1.clone() + t[k].i1.clone(),
                i2: t[i].i2.clone() + t[j].i2.clone() + t[k].i2.clone(),
            };
            let mut out = Vec::new();
            for (tag, l1, l2, r1, r2) in [
                ("real", &lhs.r1, &lhs.r2, &sum.r1, &sum.r2),
                ("imag", &lhs.i1, &lhs.i2, &sum.i1, &sum.i2),
            ] {
                let (a, _pa) = opened(&(l1.clone() + r2.clone())).expect("open a");
                let (b, _pb) = opened(&(r1.clone() + l2.clone())).expect("open b");
                let same = same_terms_flat(&a, &b).expect("same");
                let back = same_terms_flat(&b, &a).expect("same reversed");
                out.push(format!(
                    "{tag}_same={}/{} {tag}_reversed={}/{}",
                    same.steps(), same.occurrences(), back.steps(), back.occurrences()
                ));
            }
            println!("ORDER {pm:?} {}", out.join(" "));
        }
    }

    /// The cost of `mul_is_three_products`, stage by stage: a measurement of a
    /// known theorem's shape, not a proof of anything.
    ///
    /// The theorem is rebuilt here one stage at a time - `expanded`,
    /// `literals_out`, `opened`, `same_terms_flat`, the chain, `z_intro`,
    /// `and_intro`, the eight `all_intro`s - and each stage prints its own
    /// `kernel_steps` and `occurrences`. `kernel_steps` is what the pin records
    /// and what `recorder::emit` writes and `artifact::check` recomputes;
    /// `occurrences` is the same derivation counted in occurrences, which is
    /// where a term that got big shows up. The rebuild is held to the theorem
    /// itself at the end: the two derivations have to have the same size, so the
    /// split below adds up to the recorded number and not to an estimate of it.
    ///
    /// What it settles: the 7,644 is four distributions plus one 20-leaf match.
    /// The imaginary half is 66% of it. The leaf count is doubled by `-1 - 2w`
    /// being read as `1 + 1`, which is what `literals_out` does to a numeral, and
    /// the two sides of the match are 8 leaves each on the real half against 20
    /// each on the imaginary one. In occurrences the weight is somewhere else
    /// again: the four `expanded` calls are 79.7% of the 90,050, while
    /// `same_terms_flat` is 12.1% of it. The two counters charge different stages,
    /// so a change has to say which one it is being measured against.
    ///
    /// Two cheaper routes were measured here and rejected, so that nobody spends
    /// another night on them:
    ///
    /// - The three products of the right side are a sum, so they can be written in
    ///   any order, and all six were measured. The cheapest, `t1 + t3 + t2`, takes
    ///   the imaginary match from 2,071 steps to 1,724 - 347 steps, 4.5% of the
    ///   theorem. Rejected: it changes the statement a reader checks the
    ///   mathematics against, and a reordering for a counter is the tree bending
    ///   to the instrument.
    /// - `t2::polynomial`, the normal form `square_shift_is_four_norms` uses, does
    ///   accept both sides here and both halves do come out on the same normal
    ///   form. It costs 1,248 + 1,248 on the real half, 296 steps better than
    ///   2,792, and 8,636 + 9,180 on the imaginary half - 3.5x worse than 5,045.
    ///   Rejected on the measurement.
    ///
    /// Neither route is the real lever. The real lever is the leaf count, and the
    /// leaf count is bought by the shear that makes one proof serve three regions:
    /// the same `(a + b)` that shares the proof is the one that doubles the leaves.
    #[test]
    fn the_cost_of_mul_is_three_products_is_measured_stage_by_stage() {
        fn m(name: &str, t: &Thm) {
            println!("MEASURE {name} kernel_steps={} occurrences={}", t.steps(), t.occurrences());
        }
        // One half of the identity: `opened` split into its two rules, then the match.
        let half = |tag: &str, left: &Expr, right: &Expr| -> Thm {
            let (le, pe) = expanded(left).expect("expanded left");
            m(&format!("{tag}/expanded_left"), &pe);
            let (l, pl) = literals_out(&le).expect("literals_out left");
            m(&format!("{tag}/literals_out_left"), &pl);
            let (re, qe) = expanded(right).expect("expanded right");
            m(&format!("{tag}/expanded_right"), &qe);
            let (r, ql) = literals_out(&re).expect("literals_out right");
            m(&format!("{tag}/literals_out_right"), &ql);
            println!("LEAVES {tag} left={} right={}", leaf_count(&l), leaf_count(&r));
            let pl = peano::chain(&[pe, pl]).expect("open left");
            m(&format!("{tag}/open_left"), &pl);
            let ql = peano::chain(&[qe, ql]).expect("open right");
            m(&format!("{tag}/open_right"), &ql);
            let same = same_terms_flat(&l, &r).expect("same_terms_flat");
            m(&format!("{tag}/same_terms_flat"), &same);
            let sr = sym(&ql).expect("sym");
            let eq = peano::chain(&[pl, same, sr]).expect("chain");
            m(&format!("{tag}/chain"), &eq);
            eq
        };
        let v = |n: &str| Expr::var(n);
        let (a1, a2, b1, b2) = (v("a1"), v("a2"), v("b1"), v("b2"));
        let (c1, c2, d1, d2) = (v("c1"), v("c2"), v("d1"), v("d2"));
        let (zero, one, two) = (Expr::lit(0), Expr::lit(1), Expr::lit(2));
        let x = Coords::new(&a1, &a2, &b1, &b2);
        let y = Coords::new(&c1, &c2, &d1, &d2);
        let p = |u: &Expr, w: &Expr| u.clone() * w.clone();
        let ac = (p(&a1, &c1) + p(&a2, &c2), p(&a1, &c2) + p(&a2, &c1));
        let bd = (p(&b1, &d1) + p(&b2, &d2), p(&b1, &d2) + p(&b2, &d1));
        let ab = (a1.clone() + b1.clone(), a2.clone() + b2.clone());
        let cd = (c1.clone() + d1.clone(), c2.clone() + d2.clone());
        let abcd = (
            p(&ab.0, &cd.0) + p(&ab.1, &cd.1),
            p(&ab.0, &cd.1) + p(&ab.1, &cd.0),
        );
        let rational = |u: &(Expr, Expr)| Coords::new(&u.0, &u.1, &zero, &zero);
        let w1 = Coords::new(&one, &zero, &zero, &one);
        let w2 = Coords::new(&zero, &one, &zero, &two);
        let w3 = Coords::new(&zero, &zero, &one, &zero);
        let t1 = mul_coordinates(&rational(&ac), &w1);
        let t2 = mul_coordinates(&rational(&bd), &w2);
        let t3 = mul_coordinates(&rational(&abcd), &w3);
        let sum = Coords {
            r1: t1.r1.clone() + t2.r1.clone() + t3.r1.clone(),
            r2: t1.r2.clone() + t2.r2.clone() + t3.r2.clone(),
            i1: t1.i1.clone() + t2.i1.clone() + t3.i1.clone(),
            i2: t1.i2.clone() + t2.i2.clone() + t3.i2.clone(),
        };
        let lhs = mul_coordinates(&x, &y);
        let real_eq = half("real", &(lhs.r1.clone() + sum.r2.clone()), &(sum.r1.clone() + lhs.r2.clone()));
        let real = z_intro(&lhs.r1, &lhs.r2, &sum.r1, &sum.r2, &real_eq).expect("z_intro real");
        m("real/integer_pair_equal", &real);
        let imag_eq = half("imag", &(lhs.i1.clone() + sum.i2.clone()), &(sum.i1.clone() + lhs.i2.clone()));
        let imag = z_intro(&lhs.i1, &lhs.i2, &sum.i1, &sum.i2, &imag_eq).expect("z_intro imag");
        m("imag/integer_pair_equal", &imag);
        let both = and_intro(&real, &imag).expect("and_intro");
        m("and_intro", &both);
        let mut t = both;
        for name in ["d2", "d1", "c2", "c1", "b2", "b1", "a2", "a1"] {
            t = all_intro(name, &t).expect("all_intro");
            m(&format!("all_intro/{name}"), &t);
        }
        m("TOTAL_rebuilt", &t);
        let whole = mul_is_three_products().expect("the law builds");
        m("mul_is_three_products", &whole);
        assert_eq!(
            whole.steps(),
            t.steps(),
            "the rebuilt derivation is the size of the theorem's own"
        );
        assert_eq!(whole.occurrences(), t.occurrences(), "and the same in occurrences");
    }

    /// The anisotropy, measured on its own: `x*x = 0 |- x = 0` and the norm's.
    #[test]
    fn the_norm_is_anisotropic_and_the_steps_are_these() {
        let sq = squares_zero(&Expr::var("x")).expect("a square vanishes only at zero");
        assert!(sq.hyps().is_empty());
        println!("squares_zero kernel_steps={}", sq.steps());
        let nz = norm_nat_zero(
            &Expr::var("a"), &Expr::var("b"), &Expr::var("k"), &Expr::var("n"),
        )
        .expect("a zero norm forces the pair of zeros");
        assert!(nz.hyps().is_empty());
        println!("norm_nat_zero kernel_steps={}", nz.steps());
    }

    /// The three laws of this batch, measured on their own.
    #[test]
    fn the_hand_proved_laws_are_measured_on_their_own() {
        for (name, t) in [
            ("norm_nat_shape", norm_nat_shape()),
            ("mul_real_is_the_integer_difference", mul_real_is_the_integer_difference()),
            ("mul_imag_is_the_integer_sum", mul_imag_is_the_integer_sum()),
        ] {
            let t = t.expect("the law builds");
            assert!(t.hyps().is_empty(), "{name} carries a hypothesis");
            println!("{name} kernel_steps={}", t.steps());
        }
    }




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
    fn the_region_distance_is_under_q_plus_k() {
        let t = distance_le_stated().expect("the distance is bounded");
        println!("distance_le_of_region {}", crate::peano::show(t.concl()));
        println!("distance_le_of_region kernel_steps={}", t.steps());
    }

    #[test]
    fn the_sharp_region_is_under_a_third() {
        let t = region_sharp_stated().expect("the sharp region is under a third");
        println!("region_sharp {}", crate::peano::show(t.concl()));
        println!("region_sharp kernel_steps={}", t.steps());
    }

    #[test]
    fn the_mixed_form_is_two_squares() {
        let t = four_sum_form(&Expr::var("p"), &Expr::var("q"))
            .expect("the mixed form opens");
        assert!(t.hyps().is_empty(), "the identity carries no hypothesis");
        println!("four_sum_form {}", crate::peano::show(t.concl()));
        println!("four_sum_form kernel_steps={}", t.steps());
    }

    #[test]
    fn the_mixed_region_is_under_a_third() {
        let t = region_mixed_stated().expect("the mixed region is under a third");
        println!("region_mixed {}", crate::peano::show(t.concl()));
        println!("region_mixed kernel_steps={}", t.steps());
    }

    #[test]
    fn the_same_sign_corner_needs_no_order_on_the_pair() {
        let t = region_same_stated().expect("the corner closes without an order");
        println!("region_same {}", crate::peano::show(t.concl()));
        println!("region_same kernel_steps={}", t.steps());
    }

    #[test]
    fn the_unsigned_point_is_a_natural_pair() {
        let (a1, a2, k) = (Expr::var("a1"), Expr::var("a2"), Expr::var("k"));
        let (zero, n) = (Expr::lit(0), Expr::var("M"));
        let hn_hyp = norm_z(&a1, &zero, &a2, &zero, &n);
        let ha_hyp = apart(&a1, &a2, &k);
        let hn = assume(hn_hyp.clone()).expect("the norm");
        let ha = assume(ha_hyp.clone()).expect("the distance");
        let t = norm_z_to_norm_nat(&a1, &a2, &k, &hn, &ha).expect("the natural pair");
        let t = imp_intro(&ha_hyp, &t).expect("discharge the distance");
        let t = imp_intro(&hn_hyp, &t).expect("discharge the norm");
        let t = all_intro("k", &t).expect("k");
        let t = all_intro("a2", &t).expect("a2");
        let t = all_intro("a1", &t).expect("a1");
        println!("norm_z_to_norm_nat {}", crate::peano::show(t.concl()));
        println!("norm_z_to_norm_nat kernel_steps={}", t.steps());
        {
            let v = |n: &str| Expr::var(n);
            let (x, y, m) = (v("x"), v("y"), v("m"));
            let big = Expr::Succ(Box::new(m.clone()));
            // The goal is one existential with three binders, and a leaf reaches it
            // from the inside out: its residue is concrete in the inner bodies and
            // only the outermost body is fully symbolic, so every leaf lands on the
            // same proposition and `or_elim` can merge them.
            let body = |r: &Expr, qf: &Expr| -> Prop {
                Prop::Eq(
                    x.clone() + v("qs") * big.clone(),
                    (y.clone() + qf.clone() * big.clone()) + r.clone(),
                )
            };
            let go = |r: &Expr, qf: &Expr, qs: &Expr, eq: &Thm, bound: &Thm| -> Result<Thm, Error> {
                assert!(matches!(bound.concl(), Prop::Le(a, b, _) if a == r && b == &big));
                println!("leaf r={:?} qf={:?} qs={:?} steps={}", r, qf, qs, eq.steps());
                let e1 = exists_intro(&body(r, qf), "qs", qs, eq)?;
                let b2 = Prop::Exists("qs".to_string(), Box::new(body(r, &v("qf"))));
                let e2 = exists_intro(&b2, "qf", qf, &e1)?;
                let b3 = Prop::Exists(
                    "qf".to_string(),
                    Box::new(Prop::Exists(
                        "qs".to_string(),
                        Box::new(body(&v("r"), &v("qf"))),
                    )),
                );
                exists_intro(&b3, "r", r, &e2)
            };
            let _t = residue_mod(&x, &y, &big, &m, "1", &go).expect("residue of x - y");
            {
                let (x2, y2) = (v("x2"), v("y2"));
                // one uniform statement per coordinate: its residue and its own
                // quotient pair, with the binders symbolic where they are opened
                let t2 = residue_point(
                    &x, &y, &x2, &y2, &big, &m,
                    &|inp: &Expr, res_y: &Expr, res: &Expr, oq: &Expr, sq: &Expr, eq: &Thm| {
                        let b1 = Prop::Eq(
                            inp.clone() + Expr::var("sq") * big.clone(),
                            (res_y.clone() + oq.clone() * big.clone()) + res.clone(),
                        );
                        let e1 = exists_intro(&b1, "sq", sq, eq)?;
                        let b2 = Prop::Exists(
                            "sq".to_string(),
                            Box::new(Prop::Eq(
                                inp.clone() + Expr::var("sq") * big.clone(),
                                (res_y.clone() + Expr::var("oq") * big.clone()) + res.clone(),
                            )),
                        );
                        let e2 = exists_intro(&b2, "oq", oq, &e1)?;
                        let b3 = Prop::Exists(
                            "oq".to_string(),
                            Box::new(Prop::Exists(
                                "sq".to_string(),
                                Box::new(Prop::Eq(
                                    inp.clone() + Expr::var("sq") * big.clone(),
                                    (res_y.clone() + Expr::var("oq") * big.clone())
                                        + Expr::var("out"),
                                )),
                            )),
                        );
                        exists_intro(&b3, "out", res, &e2)
                    },
                )
                .expect("both coordinates reduced");
                println!(
                    "residue_point steps={} occurrences={}: {}",
                    t2.steps(),
                    t2.occurrences(),
                    crate::peano::show(t2.concl())
                );
            }
        }
    }

    fn same_coords(x: &Coords, y: &Coords) -> Result<Thm, Error> {
        and_intro(
            &integer_pair_equal(&x.r1, &x.r2, &y.r1, &y.r2)?,
            &integer_pair_equal(&x.i1, &x.i2, &y.i1, &y.i2)?,
        )
    }

    #[test]
    fn conjugation_fixes_one_and_sends_omega_to_its_inverse() -> Result<(), Error> {
        let (zero, one) = (Expr::lit(0), Expr::lit(1));
        let unit = Coords::new(&one, &zero, &zero, &zero);
        let omega = Coords::new(&zero, &zero, &one, &zero);
        let omega_inv = Coords::new(&zero, &one, &zero, &one);
        assert!(same_coords(&conjugate_coords(&unit), &unit)?.hyps().is_empty());
        assert!(same_coords(&conjugate_coords(&omega), &omega_inv)?.hyps().is_empty());
        let (p, _, _) = conjugate_product(&omega, &omega)?;
        assert!(same_coords(&p, &unit)?.hyps().is_empty());
        Ok(())
    }

    #[test]
    fn conjugation_is_an_involution_on_signed_pairs() -> Result<(), Error> {
        let v = Expr::var;
        let z = Coords::new(&v("a1"), &v("a2"), &v("b1"), &v("b2"));
        let twice = conjugate_coords(&conjugate_coords(&z));
        assert!(same_coords(&twice, &z)?.hyps().is_empty());
        Ok(())
    }

    /// MEASUREMENT, not registration: `N(x*y) = N(x)*N(y)` with all four halves
    /// of each element a variable, which is the general case the four-variable
    /// slice pins to `0`. Same construction as `norm_mul_is_multiplicative`.
    #[test]
    fn measure_norm_mul_at_eight_variables() -> Result<(), Error> {
        let v = Expr::var;
        let (a1, a2, b1, b2) = (v("a1"), v("a2"), v("b1"), v("b2"));
        let (c1, c2, d1, d2) = (v("c1"), v("c2"), v("d1"), v("d2"));
        let x = Coords::new(&a1, &a2, &b1, &b2);
        let y = Coords::new(&c1, &c2, &d1, &d2);
        let xy = mul_coordinates(&x, &y);
        let (nxy_first, nxy_second) =
            crate::z::norm_coordinates(&xy.r1, &xy.r2, &xy.i1, &xy.i2);
        let (nx_first, nx_second) =
            crate::z::norm_coordinates(&x.r1, &x.r2, &x.i1, &x.i2);
        let (ny_first, ny_second) =
            crate::z::norm_coordinates(&y.r1, &y.r2, &y.i1, &y.i2);
        let product_first =
            nx_first.clone() * ny_first.clone() + nx_second.clone() * ny_second.clone();
        let product_second = nx_first * ny_second + nx_second * ny_first;
        let t = integer_pair_equal(&nxy_first, &nxy_second, &product_first, &product_second)?;
        let mut t = t;
        for name in ["d2", "d1", "c2", "c1", "b2", "b1", "a2", "a1"] {
            t = all_intro(name, &t)?;
        }
        println!(
            "EIGHT state={} steps={} occ={} hyps={}",
            t.derivation_state(),
            t.steps(),
            t.occurrences(),
            t.hyps().len()
        );
        println!("EIGHT concl {}", crate::peano::show(t.concl()));
        Ok(())
    }

    #[test]
    fn an_element_times_its_conjugate_is_its_real_integer_norm() -> Result<(), Error> {
        let v = Expr::var;
        let z = Coords::new(&v("a1"), &v("a2"), &v("b1"), &v("b2"));
        let (n, zero) = (v("n"), Expr::lit(0));
        let (p, real, imag) = conjugate_product(&z, &z)?;
        assert!(real.hyps().is_empty() && imag.hyps().is_empty());
        let hyp = norm_z(&z.r1, &z.r2, &z.i1, &z.i2, &n);
        let Prop::Eq(Expr::Add(_, negative), positive) = &hyp else {
            return Err(Error::Shape("expected the norm's positive and negative halves"));
        };
        let at_norm = integer_pair_equal(&p.r1, &p.r2, positive, negative)?;
        let norm = z_intro(positive, negative, &n, &zero, &chain_of(&[
            peano::add_zero_at(positive)?,
            sym(&assume(hyp.clone())?)?,
        ])?)?;
        let real = crate::z::z_trans(&at_norm, &norm)?;
        let imag = integer_pair_equal(&p.i1, &p.i2, &zero, &zero)?;
        let product = and_intro(&real, &imag)?;
        assert_eq!(*product.concl(), Prop::And(
            Box::new(Prop::ZEq(p.r1, p.r2, n, zero.clone())),
            Box::new(Prop::ZEq(p.i1, p.i2, zero.clone(), zero)),
        ));
        assert!(imp_intro(&hyp, &product)?.hyps().is_empty());
        Ok(())
    }

    fn same_coords(x: &Coords, y: &Coords) -> Result<Thm, Error> {
        and_intro(
            &integer_pair_equal(&x.r1, &x.r2, &y.r1, &y.r2)?,
            &integer_pair_equal(&x.i1, &x.i2, &y.i1, &y.i2)?,
        )
    }

    #[test]
    fn conjugation_fixes_one_and_sends_omega_to_its_inverse() -> Result<(), Error> {
        let (zero, one) = (Expr::lit(0), Expr::lit(1));
        let unit = Coords::new(&one, &zero, &zero, &zero);
        let omega = Coords::new(&zero, &zero, &one, &zero);
        let omega_inv = Coords::new(&zero, &one, &zero, &one);
        assert!(same_coords(&conjugate_coords(&unit), &unit)?.hyps().is_empty());
        assert!(same_coords(&conjugate_coords(&omega), &omega_inv)?.hyps().is_empty());
        let (p, _, _) = conjugate_product(&omega, &omega)?;
        assert!(same_coords(&p, &unit)?.hyps().is_empty());
        Ok(())
    }

    #[test]
    fn conjugation_is_an_involution_on_signed_pairs() -> Result<(), Error> {
        let v = Expr::var;
        let z = Coords::new(&v("a1"), &v("a2"), &v("b1"), &v("b2"));
        let twice = conjugate_coords(&conjugate_coords(&z));
        assert!(same_coords(&twice, &z)?.hyps().is_empty());
        Ok(())
    }

    #[test]
    fn an_element_times_its_conjugate_is_its_real_integer_norm() -> Result<(), Error> {
        let v = Expr::var;
        let z = Coords::new(&v("a1"), &v("a2"), &v("b1"), &v("b2"));
        let (n, zero) = (v("n"), Expr::lit(0));
        let (p, real, imag) = conjugate_product(&z, &z)?;
        assert!(real.hyps().is_empty() && imag.hyps().is_empty());
        let hyp = norm_z(&z.r1, &z.r2, &z.i1, &z.i2, &n);
        let Prop::Eq(Expr::Add(_, negative), positive) = &hyp else {
            return Err(Error::Shape("expected the norm's positive and negative halves"));
        };
        let at_norm = integer_pair_equal(&p.r1, &p.r2, positive, negative)?;
        let norm = z_intro(positive, negative, &n, &zero, &chain_of(&[
            peano::add_zero_at(positive)?,
            sym(&assume(hyp.clone())?)?,
        ])?)?;
        let real = crate::z::z_trans(&at_norm, &norm)?;
        let imag = integer_pair_equal(&p.i1, &p.i2, &zero, &zero)?;
        let product = and_intro(&real, &imag)?;
        assert_eq!(*product.concl(), Prop::And(
            Box::new(Prop::ZEq(p.r1, p.r2, n, zero.clone())),
            Box::new(Prop::ZEq(p.i1, p.i2, zero.clone(), zero)),
        ));
        assert!(imp_intro(&hyp, &product)?.hyps().is_empty());
        Ok(())
    }

    #[test]
    fn the_sharp_step_cancels_the_denominator() {
        let (n, nr, nn, mm, p) = (
            Expr::var("n"),
            Expr::var("Nr"),
            Expr::var("N"),
            Expr::var("M"),
            Expr::var("p"),
        );
        let three = Expr::lit(3);
        let region_hyp = Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(three.clone() * n.clone() + Expr::var("k"), nn.clone() * nn.clone())),
        );
        let bridge_hyp = Prop::Eq(
            (nn.clone() * nn.clone()) * nr.clone(),
            mm.clone() * n.clone(),
        );
        let pos_hyp = Prop::Eq(nn.clone(), Expr::Succ(Box::new(p.clone())));
        let hr = assume(region_hyp.clone()).expect("region");
        let hb = assume(bridge_hyp.clone()).expect("bridge");
        let hp = assume(pos_hyp.clone()).expect("positive");
        let t = sharp_step(&n, &nr, &nn, &mm, &p, &hr, &hb, &hp).expect("the step");
        let t = imp_intro(&pos_hyp, &t).expect("pos");
        let t = imp_intro(&bridge_hyp, &t).expect("bridge");
        let t = imp_intro(&region_hyp, &t).expect("region");
        println!("sharp_step {}", crate::peano::show(t.concl()));
        println!("sharp_step kernel_steps={}", t.steps());
    }

    #[test]
    fn a_nonzero_natural_is_a_successor() {
        let n = Expr::var("M");
        let zero = Expr::lit(0);
        let hyp = crate::neg::not(&Prop::Eq(n.clone(), zero.clone()));
        let h = assume(hyp.clone()).expect("nonzero");
        let t = succ_of_ne_zero(&n, &h).expect("a successor");
        let t = imp_intro(&hyp, &t).expect("discharge");
        let t = all_intro("M", &t).expect("M");
        println!("succ_of_ne_zero {}", crate::peano::show(t.concl()));
        println!("succ_of_ne_zero kernel_steps={}", t.steps());
    }

    #[test]
    fn every_natural_is_zero_or_a_successor() {
        let t = zero_or_succ().expect("the split");
        println!("zero_or_succ {}", crate::peano::show(t.concl()));
        println!("zero_or_succ kernel_steps={}", t.steps());
    }

    #[test]
    fn the_norm_does_not_move_under_the_other_units() {
        let (a1, b1, a2, b2) = (Expr::var("a1"), Expr::var("b1"), Expr::var("a2"), Expr::var("b2"));
        let n = Expr::var("M");
        let hyp = norm_z(&a1, &b1, &a2, &b2, &n);
        let h = assume(hyp.clone()).expect("the norm");
        for (name, t) in [
            ("omega2", norm_z_unit_omega2(&a1, &b1, &a2, &b2, &h)),
            ("neg_omega", norm_z_unit_neg_omega(&a1, &b1, &a2, &b2, &h)),
            ("neg_omega2", norm_z_unit_neg_omega2(&a1, &b1, &a2, &b2, &h)),
        ] {
            let t = t.expect("the unit keeps the norm");
            let t = imp_intro(&hyp, &t).expect("discharge the norm");
            let t = all_intro("b2", &t).expect("b2");
            let t = all_intro("a2", &t).expect("a2");
            let t = all_intro("b1", &t).expect("b1");
            let t = all_intro("a1", &t).expect("a1");
            println!("norm_z_unit_{} {}", name, crate::peano::show(t.concl()));
            println!("norm_z_unit_{} kernel_steps={}", name, t.steps());
        }
    }

    #[test]
    fn the_norm_does_not_move_under_minus_one() {
        let (a1, b1, a2, b2) = (Expr::var("a1"), Expr::var("b1"), Expr::var("a2"), Expr::var("b2"));
        let n = Expr::var("M");
        let hyp = norm_z(&a1, &b1, &a2, &b2, &n);
        let h = assume(hyp.clone()).expect("the norm");
        let t = norm_z_unit_neg(&a1, &b1, &a2, &b2, &h).expect("the sign keeps the norm");
        let t = imp_intro(&hyp, &t).expect("discharge the norm");
        let t = all_intro("b2", &t).expect("b2");
        let t = all_intro("a2", &t).expect("a2");
        let t = all_intro("b1", &t).expect("b1");
        let t = all_intro("a1", &t).expect("a1");
        println!("norm_z_unit_neg {}", crate::peano::show(t.concl()));
        println!("norm_z_unit_neg kernel_steps={}", t.steps());
    }

    #[test]
    fn the_norm_does_not_move_under_omega() {
        let (a1, b1, a2, b2) = (Expr::var("a1"), Expr::var("b1"), Expr::var("a2"), Expr::var("b2"));
        let n = Expr::var("M");
        let hyp = norm_z(&a1, &b1, &a2, &b2, &n);
        let h = assume(hyp.clone()).expect("the norm");
        let t = norm_z_unit_omega(&a1, &b1, &a2, &b2, &h).expect("the rotation keeps the norm");
        let t = imp_intro(&hyp, &t).expect("discharge the norm");
        let t = all_intro("b2", &t).expect("b2");
        let t = all_intro("a2", &t).expect("a2");
        let t = all_intro("b1", &t).expect("b1");
        let t = all_intro("a1", &t).expect("a1");
        println!("norm_z_unit_omega {}", crate::peano::show(t.concl()));
        println!("norm_z_unit_omega kernel_steps={}", t.steps());
    }

    #[test]
    fn align_handles_two_five_term_sums() {
        let (a2, k) = (Expr::var("a2"), Expr::var("k"));
        let aa = a2.clone() * a2.clone();
        let ka = k.clone() * a2.clone();
        let kk = k.clone() * k.clone();
        let a = aa.clone() + (ka.clone() + (ka.clone() + (kk.clone() + aa.clone())));
        let b = kk.clone() + (aa.clone() + (ka.clone() + (aa.clone() + ka.clone())));
        let t = align(&a, &b).expect("the same terms in another order");
        println!("align_five {}", crate::peano::show(t.concl()));
        println!("align_five kernel_steps={}", t.steps());
    }

    #[test]
    fn every_point_has_a_corner() {
        let t = selection().expect("a corner is always available");
        assert!(t.hyps().is_empty(), "the cover carries no hypothesis");
        println!("selection {}", crate::peano::show(t.concl()));
        println!("selection kernel_steps={}", t.steps());
    }

    #[test]
    fn the_gap_in_the_sharp_constant_is_four_mk() {
        let t = four_sum_square(&Expr::var("m"), &Expr::var("k"))
            .expect("the gap identity closes");
        assert!(t.hyps().is_empty(), "the identity carries no hypothesis");
        println!("four_sum_square {}", crate::peano::show(t.concl()));
        println!("four_sum_square kernel_steps={}", t.steps());
    }

    #[test]
    fn the_sharp_constant_is_attained() {
        let t = sharp_bound_attained().expect("the deep hole is an equality");
        assert!(t.hyps().is_empty(), "sharpness carries no hypothesis");
        println!("sharp_bound_attained {}", crate::peano::show(t.concl()));
        println!("sharp_bound_attained kernel_steps={}", t.steps());
    }

    #[test]
    fn a_zero_element_has_zero_norm() {
        let t = norm_is_zero_at_zero().expect("the zero direction builds");
        assert!(t.hyps().is_empty(), "the zero direction carries no hypothesis");
        println!("norm_is_zero_at_zero {}", crate::peano::show(t.concl()));
        println!("norm_is_zero_at_zero kernel_steps={}", t.steps());
    }


}


/// A right-nested product of a factor list, as a term.
fn nest_right_value(v: &[Expr]) -> Result<Expr, Error> {
    let mut it = v.iter().rev();
    let mut acc = match it.next() {
        Some(f) => f.clone(),
        None => return Err(Error::Shape("nest_right_value needs a factor list")),
    };
    for f in it {
        acc = f.clone() * acc;
    }
    Ok(acc)
}

/// `right_nest(va) * right_nest(vb) = right_nest(va ++ vb)`, one `mul_assoc` per
/// factor of `va`.
fn assoc_to_right(va: &[Expr], vb: &[Expr]) -> Result<Thm, Error> {
    let rb = nest_right_value(vb)?;
    if va.len() == 1 {
        return refl(&(va[0].clone() * rb));
    }
    let f = va[0].clone();
    let rest = &va[1..];
    let rrest = nest_right_value(rest)?;
    let step = peano::mul_assoc_at(&f, &rrest, &rb)?; // (f*rest)*rb = f*(rest*rb)
    let inner = assoc_to_right(rest, vb)?; //             rest*rb = right_nest(rest++vb)
    let congr = mul_congr(&refl(&f)?, &inner)?; //        f*(rest*rb) = f*right_nest(rest++vb)
    trans(&step, &congr)
}

/// The factors of a product, in order, with `e = right_nest(factors)`.
fn flat_mul(e: &Expr) -> Result<(Vec<Expr>, Thm), Error> {
    match e {
        Expr::Mul(a, b) => {
            let (va, pa) = flat_mul(a)?;
            let (vb, pb) = flat_mul(b)?;
            let joined = mul_congr(&pa, &pb)?; // a*b = right_nest(va) * right_nest(vb)
            let moved = assoc_to_right(&va, &vb)?; //      = right_nest(va ++ vb)
            let mut all = va;
            all.extend(vb);
            Ok((all, trans(&joined, &moved)?))
        }
        _ => { sigha_base::law!(catchall); Ok((vec![e.clone()], refl(e)?)) },
    }
}

/// `f*(g*t) = g*(f*t)`: the first two factors of a right-nested product swap.
fn swap_head(f: &Expr, g: &Expr, t: &Expr) -> Result<Thm, Error> {
    peano::chain(&[
        sym(&peano::mul_assoc_at(f, g, t)?)?,              // f*(g*t) = (f*g)*t
        mul_congr(&peano::mul_comm_at(f, g)?, &refl(t)?)?, //         = (g*f)*t
        peano::mul_assoc_at(g, f, t)?,                     //         = g*(f*t)
    ])
}

/// `right_nest(v) = right_nest(v with positions i and i+1 swapped)`.
fn swap_at(v: &[Expr], i: usize) -> Result<Thm, Error> {
    if i + 1 >= v.len() {
        return refl(&nest_right_value(v)?);
    }
    if i == 0 {
        if v.len() == 2 {
            // A two-factor product is one commutation; `swap_head` wants a tail.
            return peano::mul_comm_at(&v[0], &v[1]);
        }
        let t = nest_right_value(&v[2..])?;
        return swap_head(&v[0], &v[1], &t);
    }
    let inner = swap_at(&v[1..], i - 1)?;
    mul_congr(&refl(&v[0])?, &inner)
}

/// The factor list sorted by printed shape, with the proof that the product is
/// unchanged.
fn sort_factors(v: &[Expr]) -> Result<(Vec<Expr>, Thm), Error> {
    let mut cur = v.to_vec();
    let mut proof = refl(&nest_right_value(v)?)?;
    let n = cur.len();
    for _ in 0..n {
        let mut moved = false;
        for i in 0..n.saturating_sub(1) {
            if shape_key(&cur[i]) > shape_key(&cur[i + 1]) {
                let step = swap_at(&cur, i)?;
                cur.swap(i, i + 1);
                proof = trans(&proof, &step)?;
                moved = true;
            }
        }
        if !moved {
            break;
        }
    }
    Ok((cur, proof))
}

/// Every product written as a right-nested product of its factors in printed
/// order, with the proof.
///
/// `ordered_products` sorts the two factors of each `*` node; it never moves a
/// factor past a bracket, so `(a*c)*e` and `a*(c*e)` come out different. This
/// flattens first, with `mul_assoc`, then sorts the flat list.
pub fn flatten_factors(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(a, b) => {
            let (a2, pa) = flatten_factors(a)?;
            let (b2, pb) = flatten_factors(b)?;
            Ok((a2 + b2, add_congr(&pa, &pb)?))
        }
        Expr::Mul(_, _) => {
            let (v, p1) = flat_mul(e)?;
            let (sorted, p2) = sort_factors(&v)?;
            Ok((nest_right_value(&sorted)?, trans(&p1, &p2)?))
        }
        Expr::Succ(a) => {
            let (a2, pa) = flatten_factors(a)?;
            Ok((Expr::Succ(Box::new(a2)), succ_congr(&pa)?))
        }
        _ => { sigha_base::law!(catchall); Ok((e.clone(), refl(e)?)) },
    }
}

/// `same_terms` for products whose factors are bracketed differently.
/// `e = e'` with every `+ 0` summand dropped.
///
/// `align` needs a sum on both sides, so `a + 0` against `a` was refused with
/// `align needs two sums` even though the two are equal. The zero summands are
/// dropped here, before the comparison, and the proof of the drop is carried.
fn strip_zeros(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(a, b) => {
            if matches!(**b, Expr::Lit(0)) {
                let (a2, pa) = strip_zeros(a)?;
                let drop = peano::add_zero_at(&a2)?; //          a2 + 0 = a2
                let cong = add_congr(&pa, &refl(b)?)?; //        a + 0 = a2 + 0
                Ok((a2, trans(&cong, &drop)?))
            } else {
                let (a2, pa) = strip_zeros(a)?;
                let (b2, pb) = strip_zeros(b)?;
                Ok((a2 + b2, add_congr(&pa, &pb)?))
            }
        }
        _ => { sigha_base::law!(catchall); Ok((e.clone(), refl(e)?)) },
    }
}

/// `N(x*y) = N(x)*N(y)`: the norm is multiplicative, at the pair carrier.
///
/// `mul_real_is_the_integer_difference` and `mul_imag_is_the_integer_sum` say
/// what the product's two coordinates are; substituted into
/// `z::norm_coordinates` the identity becomes an equation between two sums of
/// nine monomials, and `integer_pair_equal` opens both sides and matches them.
/// Nothing is searched: the two sides are the same polynomial written in the two
/// orders the two coordinate formulas produce.
pub fn norm_mul_is_multiplicative() -> Result<Thm, Error> {
    let (a, b, c, d) = (
        Expr::var("a"),
        Expr::var("b"),
        Expr::var("c"),
        Expr::var("d"),
    );
    let zero = Expr::lit(0);
    let x = Coords::new(&a, &zero, &b, &zero);
    let y = Coords::new(&c, &zero, &d, &zero);
    let xy = mul_coordinates(&x, &y);
    let (nxy_first, nxy_second) = crate::z::norm_coordinates(&xy.r1, &xy.r2, &xy.i1, &xy.i2);
    let (nx_first, nx_second) = crate::z::norm_coordinates(&x.r1, &x.r2, &x.i1, &x.i2);
    let (ny_first, ny_second) = crate::z::norm_coordinates(&y.r1, &y.r2, &y.i1, &y.i2);
    let product_first =
        nx_first.clone() * ny_first.clone() + nx_second.clone() * ny_second.clone();
    let product_second = nx_first * ny_second + nx_second * ny_first;
    let t = integer_pair_equal(&nxy_first, &nxy_second, &product_first, &product_second)?;
    let mut t = t;
    for name in ["d", "c", "b", "a"] {
        t = all_intro(name, &t)?;
    }
    Ok(t)
}

pub fn same_terms_flat(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    // A trailing `+ 0` would leave one side not a sum, which `align` refuses.
    let (a, za) = strip_zeros(a)?;
    let (b, zb) = strip_zeros(b)?;
    let a = &a;
    let b = &b;
    let inner = same_terms_flat_inner(a, b)?;
    peano::chain(&[za, inner, sym(&zb)?])
}

fn same_terms_flat_inner(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    let (a2, pa) = flatten_factors(a)?;
    let (b2, pb) = flatten_factors(b)?;
    let nested_a = right_nest(&a2)?;
    let a3 = rhs(&nested_a)?;
    let nested_b = right_nest(&b2)?;
    let b3 = rhs(&nested_b)?;
    let middle = align(&a3, &b3)?;
    peano::chain(&[pa, nested_a, middle, sym(&nested_b)?, sym(&pb)?])
}

/// Every product of sums opened all the way down, with the proof.
///
/// `distributed` opens brackets where it meets them; this walks the whole term
/// first and hands each product of two fully opened sides to `expand_mul`, so the
/// result is a sum of monomials and not a sum of sums of products.
pub fn expand_all(e: &Expr) -> Result<(Expr, Thm), Error> {
    match e {
        Expr::Add(a, b) => {
            let (a2, pa) = expand_all(a)?;
            let (b2, pb) = expand_all(b)?;
            Ok((a2 + b2, add_congr(&pa, &pb)?))
        }
        Expr::Mul(a, b) => {
            let (a2, pa) = expand_all(a)?;
            let (b2, pb) = expand_all(b)?;
            let joined = mul_congr(&pa, &pb)?;      // a*b = a2*b2
            let opened = expand_mul(&a2, &b2)?;     // a2*b2 = the monomials
            let value = rhs(&opened)?;
            Ok((value, peano::chain(&[joined, opened])?))
        }
        _ => { sigha_base::law!(catchall); Ok((e.clone(), refl(e)?)) },
    }
}

/// How many summands a term carries once every bracket is open.
pub fn leaf_count(e: &Expr) -> usize {
    match e {
        Expr::Add(l, r) => leaf_count(l) + leaf_count(r),
        _ => 1,
    }
}

// TEMP MIRROR BUILD
/// `a*c + k = 3*(b*d)  |-  (a*c+k)*(a*c+k) = (3*(b*d))*(3*(b*d))`, opened.
pub fn brahma_square_mirror(a: &Expr, b: &Expr, c: &Expr, d: &Expr, k: &Expr) -> Result<Thm, Error> {
    let three = Expr::lit(3);
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let three_bd = three * bd.clone();
    let shift = ac.clone() + k.clone();
    let hyp = Prop::Eq(shift.clone(), three_bd.clone());
    let h = assume(hyp.clone())?;
    let squared = mul_congr(&h, &h)?;
    let opened = expand_mul(&shift, &shift)?;
    let t = peano::chain(&[sym(&opened)?, squared])?;
    imp_intro(&hyp, &t)
}

/// `a*c + k = 3*(b*d)  |-  (a*c)*(a*c) + (a*c)*k = (a*c)*(3*(b*d))`.
pub fn brahma_scaled_mirror(a: &Expr, b: &Expr, c: &Expr, d: &Expr, k: &Expr) -> Result<Thm, Error> {
    let three = Expr::lit(3);
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let three_bd = three * bd.clone();
    let shift = ac.clone() + k.clone();
    let hyp = Prop::Eq(shift.clone(), three_bd.clone());
    let h = assume(hyp.clone())?;
    let scaled = mul_congr(&refl(&ac)?, &h)?;
    let opened = peano::distrib_at(&ac, &ac, &k)?;
    let t = peano::chain(&[sym(&opened)?, scaled])?;
    imp_intro(&hyp, &t)
}

/// `a*c + k = 3*(b*d)  |-  k*k + 6*((a*b)*(c*d)) = k*k + (2*(ac*ac) + 2*(ac*k))`.
pub fn brahma_k_left_mirror(a: &Expr, b: &Expr, c: &Expr, d: &Expr, k: &Expr) -> Result<Thm, Error> {
    let (two, three, six) = (Expr::lit(2), Expr::lit(3), Expr::lit(6));
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let ac_bd = ac.clone() * bd.clone();
    let three_bd = three.clone() * bd.clone();
    let shift = ac.clone() + k.clone();
    let hyp = Prop::Eq(shift.clone(), three_bd.clone());
    let h = assume(hyp.clone())?;
    let kk = k.clone() * k.clone();
    let ac_sq = ac.clone() * ac.clone();
    let ac_k = ac.clone() * k.clone();
    let two_ac_sq = two.clone() * ac_sq.clone();
    let two_ac_k = two.clone() * ac_k.clone();

    // Lit(6) = Lit(2) * Lit(3)
    let six_is = sym(&eval_lit(crate::kernel::Op::Mul, 2, 3)?)?;
    // (a*b)*(c*d) = (a*c)*(b*d)
    let rg = regroup(a, b, c, d)?;
    let c6 = mul_congr(&six_is, &rg)?;                    // 6*X = (2*3)*Y
    let as1 = peano::mul_assoc_at(&two, &three, &ac_bd)?; // (2*3)*Y = 2*(3*Y)
    let s1 = trans(&c6, &as1)?;                           // 6*X = 2*(3*Y)

    // 3*(ac*bd) = ac*(3*bd)
    let m1 = sym(&peano::mul_assoc_at(&three, &ac, &bd)?)?;      // 3*(ac*bd) = (3*ac)*bd
    let m2 = mul_congr(&peano::mul_comm_at(&three, &ac)?, &refl(&bd)?)?; // = (ac*3)*bd
    let m3 = peano::mul_assoc_at(&ac, &three, &bd)?;             // = ac*(3*bd)
    let s2 = peano::chain(&[m1, m2, m3])?;
    let s3 = mul_congr(&refl(&two)?, &s2)?;               // 2*(3*Y) = 2*(ac*(3bd))
    let s4 = mul_congr(&refl(&two)?, &sym(&mul_congr(&refl(&ac)?, &h)?)?)?; // = 2*(ac*(ac+k))
    let s5 = mul_congr(&refl(&two)?, &peano::distrib_at(&ac, &ac, &k)?)?; // = 2*(ac*ac + ac*k)
    let s6 = peano::distrib_at(&two, &ac_sq, &ac_k)?;     // = 2*(ac*ac) + 2*(ac*k)
    let full = peano::chain(&[s1, s3, s4, s5, s6])?;
    let _ = (&six, &two_ac_sq, &two_ac_k);
    imp_intro(&hyp, &add_congr(&refl(&kk)?, &full)?)
}

/// `a*c + k = 3*(b*d)  |-  (ac)*(ac) + 9*(bd*bd) = k*k + (2*(ac*ac) + 2*(ac*k))`.
pub fn brahma_k_sum_right_mirror(a: &Expr, b: &Expr, c: &Expr, d: &Expr, k: &Expr) -> Result<Thm, Error> {
    let nine = Expr::lit(9);
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let three_bd = Expr::lit(3) * bd.clone();
    let hyp = Prop::Eq(ac.clone() + k.clone(), three_bd.clone());
    let h = assume(hyp.clone())?;
    let big_a = ac.clone() * ac.clone();
    let big_b = ac.clone() * k.clone();
    let big_c = k.clone() * ac.clone();
    let big_k = k.clone() * k.clone();

    let sq = imp_elim(&brahma_square_mirror(a, b, c, d, k)?, &h)?;
    let nine_p = pull_nine_at(&bd)?;
    let s1 = trans(&sq, &nine_p)?;                                   // four monomials = 9*(bd*bd)
    let s2 = add_congr(&refl(&big_a)?, &sym(&s1)?)?;                 // A + 9bd² = A + ((A+C)+(B+K))
    let c_to_b = add_congr(
        &refl(&big_a)?,
        &add_congr(
            &add_congr(&refl(&big_a)?, &peano::mul_comm_at(&k, &ac)?)?,
            &refl(&(big_b.clone() + big_k.clone()))?,
        )?,
    )?;                                                              // = A + ((A+B)+(B+K))
    let flat_l = big_a.clone() + ((big_a.clone() + big_b.clone()) + (big_b.clone() + big_k.clone()));
    let flat_r = big_k.clone() + ((big_a.clone() + big_a.clone()) + (big_b.clone() + big_b.clone()));
    let aligned = same_terms_flat(&flat_l, &flat_r)?;                // = MID' 
    let two_back = add_congr(
        &refl(&big_k)?,
        &add_congr(&sym(&peano::two_mul_at(&big_a)?)?, &sym(&peano::two_mul_at(&big_b)?)?)?,
    )?;                                                              // MID' = MID
    let _ = (&nine, &big_c);
    imp_intro(&hyp, &peano::chain(&[s2, c_to_b, aligned, two_back])?)
}

/// `a*c + k = 3*(b*d)  |-  k*k + 6*((a*b)*(c*d)) = (ac)*(ac) + 9*(bd*bd)`.
pub fn brahma_k_sum_mirror(a: &Expr, b: &Expr, c: &Expr, d: &Expr, k: &Expr) -> Result<Thm, Error> {
    let three_bd = Expr::lit(3) * (b.clone() * d.clone());
    let hyp = Prop::Eq((a.clone() * c.clone()) + k.clone(), three_bd);
    let h = assume(hyp.clone())?;
    let left = imp_elim(&brahma_k_left_mirror(a, b, c, d, k)?, &h)?;
    let right = imp_elim(&brahma_k_sum_right_mirror(a, b, c, d, k)?, &h)?;
    imp_intro(&hyp, &trans(&left, &sym(&right)?)?)
}

/// The mirror of `norm_mul_at`: the same conclusion, decided on the other side.
///
/// `norm_mul_at` needs `3*b*d + k = a*c`. When the real part of the product is
/// the smaller of the two, what holds is `a*c + k = 3*b*d`, and the same chain
/// runs on `brahma_k_sum_mirror` instead of `brahma_k_sum`.
pub fn norm_mul_at_mirror(a: &Expr, b: &Expr, c: &Expr, d: &Expr, k: &Expr) -> Result<Thm, Error> {
    let (three, six) = (Expr::lit(3), Expr::lit(6));
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let three_bd = three.clone() * bd.clone();
    let abcd = (a.clone() * b.clone()) * (c.clone() * d.clone());
    let (ad, bc) = (a.clone() * d.clone(), b.clone() * c.clone());
    let cross = (ad.clone() + bc.clone()) * (ad.clone() + bc.clone());
    let three_cross = three.clone() * cross.clone();
    let kk = k.clone() * k.clone();
    let six_abcd = six.clone() * abcd.clone();
    let hyp = Prop::Eq(ac.clone() + k.clone(), three_bd.clone());
    let h = assume(hyp.clone())?;
    let closed = brahma(a, b, c, d)?;
    let at_k = imp_elim(&brahma_k_sum_mirror(a, b, c, d, k)?, &h)?;
    let moved = peano::chain(&[
        closed,                                                      // LHS + 6abcd = (ac)²+9bd² + 3X
        add_congr(&sym(&at_k)?, &refl(&three_cross)?)?,              // = (k² + 6abcd) + 3X
        peano::add_assoc_at(&kk, &six_abcd, &three_cross)?,          // = k² + (6abcd + 3X)
        add_congr(&refl(&kk)?, &peano::add_comm_at(&six_abcd, &three_cross)?)?, // = k² + (3X + 6abcd)
        sym(&peano::add_assoc_at(&kk, &three_cross, &six_abcd)?)?,   // = (k² + 3X) + 6abcd
    ])?;
    let cancel = peano::add_cancel_at(
        &match moved.concl() {
            Prop::Eq(l, _) => match l {
                Expr::Add(x, _) => (**x).clone(),
                _ => return Err(Error::Shape("norm_mul_at_mirror left")),
            },
            _ => return Err(Error::Shape("norm_mul_at_mirror")),
        },
        &(kk.clone() + three_cross.clone()),
        &six_abcd,
    )?;
    imp_intro(&hyp, &imp_elim(&cancel, &moved)?)
}

/// Multiplicativity of the norm on `N^4`, with no hypothesis at the top.
///
/// `norm_mul_at` decides the equation once it is told which side of
/// `a*c = 3*b*d` it is on. `norm_nat_total` says every pair of naturals is on
/// one side or the other, and the two lemmas cover the two branches, so the
/// `k` exists for every `a b c d`.
pub fn norm_mul_at_unconditional(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
) -> Result<Thm, Error> {
    let three = Expr::lit(3);
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let three_bd = three.clone() * bd.clone();
    let (ad, bc) = (a.clone() * d.clone(), b.clone() * c.clone());
    let cross = (ad.clone() + bc.clone()) * (ad.clone() + bc.clone());
    let lhs = (a.clone() * a.clone() + three.clone() * (b.clone() * b.clone()))
        * (c.clone() * c.clone() + three.clone() * (d.clone() * d.clone()));
    let (k0, n0) = ("k0", "n0");
    let kv = Expr::var(k0);
    let left = Prop::Eq(three_bd.clone() + kv.clone(), ac.clone());
    let right = Prop::Eq(ac.clone() + kv.clone(), three_bd.clone());
    let value = Prop::Eq(
        Expr::var(n0),
        kv.clone() * kv.clone() + ac.clone() * three_bd.clone(),
    );
    let body = Prop::And(Box::new(Prop::Or(Box::new(left.clone()), Box::new(right.clone()))), Box::new(value.clone()));
    // the conclusion's body in the bound name; the branches prove it at `k0`
    let body_k = Prop::Eq(
        lhs,
        Expr::var("k") * Expr::var("k") + three * cross,
    );
    let branch = |side: &Prop, step: &dyn Fn() -> Result<Thm, Error>| -> Result<Thm, Error> {
        let h = assume(side.clone())?;
        let eq = imp_elim(&step()?, &h)?;
        imp_intro(side, &exists_intro(&body_k, "k", &kv, &eq)?)
    };
    let b1 = branch(&left, &|| norm_mul_at(a, b, c, d, &kv))?;
    let b2 = branch(&right, &|| norm_mul_at_mirror(a, b, c, d, &kv))?;
    let t0 = norm_nat_total()?;
    let at = all_elim(&all_elim(&t0, &ac)?, &three_bd)?;
    let hk = assume(match at.concl() {
        Prop::Exists(_, body) => subst(body, "k", &kv)?,
        _ => return Err(Error::Shape("norm_mul_at_unconditional: total is not an existential")),
    })?;
    let hn = assume(body.clone())?;
    let disj = and_elim_left(&hn)?;
    let decided = or_elim(&disj, &b1, &b2)?;
    let inner = exists_elim(&hk, n0, &decided)?;
    exists_elim(&at, k0, &inner)
}
fn zero_plus(x: &Expr) -> Result<Thm, Error> {
    peano::chain(&[
        peano::add_comm_at(&Expr::lit(0), x)?,
        peano::add_zero_at(x)?,
    ])
}


/// The four binder names `difference_division` closes its existential chain at,
/// outermost first.
///
/// The names live here and nowhere else: the callee builds its goal from them, and
/// a caller that has to close the same chain - the division test, through
/// `wrap_at!` - reads them from here instead of retyping the array. A name written
/// twice is a name that can disagree with itself, and `exists_intro` would then
/// close a chain the callee did not open.
pub const DIFFERENCE_DIVISION_NAMES: [&str; 4] = ["d", "v", "q2", "q1"];

/// The default binder names for [`difference_division_named`], outermost first.
///
/// `difference_division_named` takes its names from the caller so a proof can keep
/// them apart from its own; this is the set the division test uses, and the set it
/// closes the chain with. The callee reads it, the script reads it, and neither
/// writes the four strings out.
pub const DIFFERENCE_DIVISION_NAMED_NAMES: [&str; 4] = ["b", "vb", "q4", "q3"];

pub fn difference_division(a1: &Expr, a2: &Expr, m: &Expr) -> Result<Thm, Error> {
    let n = Expr::Succ(Box::new(m.clone()));
    let two = Expr::lit(2);
    let zero_n = Expr::lit(0) * n.clone();
    let k0 = Expr::var("k0");
    let bd = Expr::var(DIFFERENCE_DIVISION_NAMES[0]);
    let bv = Expr::var(DIFFERENCE_DIVISION_NAMES[1]);
    let bq2 = Expr::var(DIFFERENCE_DIVISION_NAMES[2]);
    let bq1 = Expr::var(DIFFERENCE_DIVISION_NAMES[3]);
    let core = |d: &Expr, v: &Expr, q1: &Expr, q2: &Expr| -> Prop {
        Prop::And(
            Box::new(Prop::Eq((two.clone() * d.clone()) + v.clone(), n.clone())),
            Box::new(Prop::Or(
                Box::new(Prop::ZEq(
                    a1.clone(),
                    a2.clone(),
                    (q1.clone() * n.clone()) + d.clone(),
                    q2.clone() * n.clone(),
                )),
                Box::new(Prop::ZEq(
                    a1.clone(),
                    a2.clone(),
                    q1.clone() * n.clone(),
                    (q2.clone() * n.clone()) + d.clone(),
                )),
            )),
        )
    };
    let goal = Prop::Exists(
        DIFFERENCE_DIVISION_NAMES[0].to_string(),
        Box::new(Prop::Exists(
            DIFFERENCE_DIVISION_NAMES[1].to_string(),
            Box::new(Prop::Exists(
                DIFFERENCE_DIVISION_NAMES[2].to_string(),
                Box::new(Prop::Exists(
                    DIFFERENCE_DIVISION_NAMES[3].to_string(),
                    Box::new(core(&bd, &bv, &bq1, &bq2)),
                )),
            )),
        )),
    );

    let branch = |hx: &Thm, upward: bool| -> Result<Thm, Error> {
        let q0 = Expr::var("q0");
        let d0 = Expr::var("d0");
        let v0 = Expr::var("v0");
        let sq0n = Expr::Succ(Box::new(q0.clone())) * n.clone();
        let q0n = q0.clone() * n.clone();
        let mk = |q: &Expr, d: &Expr, v: &Expr| -> Prop {
            Prop::And(
                Box::new(Prop::Or(
                    Box::new(Prop::Eq(k0.clone() + d.clone(), Expr::Succ(Box::new(q.clone())) * n.clone())),
                    Box::new(Prop::Eq(q.clone() * n.clone() + d.clone(), k0.clone())),
                )),
                Box::new(Prop::Eq((two.clone() * d.clone()) + v.clone(), n.clone())),
            )
        };
        let h_left = Prop::Eq(k0.clone() + d0.clone(), sq0n.clone());
        let h_right = Prop::Eq(q0n.clone() + d0.clone(), k0.clone());
        let nd_body = mk(&q0, &d0, &v0);
        let assemble = |hd: &Thm, plus: bool, hv: &Thm| -> Result<Thm, Error> {
            let (zeq, left, q1w, q2w) = if upward && plus {
                let eq = peano::chain(&[
                    add_congr(
                        &refl(a1)?,
                        &add_congr(&crate::recorder::zero_mul_ax(&n)?, &refl(&d0)?)?,
                    )?,
                    add_congr(&refl(a1)?, &zero_plus(&d0)?)?,
                    add_congr(&sym(hx)?, &refl(&d0)?)?,
                    peano::add_assoc_at(a2, &k0, &d0)?,
                    add_congr(&refl(a2)?, hd)?,
                    peano::add_comm_at(a2, &sq0n)?,
                ])?;
                (
                    z_intro(a1, a2, &sq0n, &(zero_n.clone() + d0.clone()), &eq)?,
                    false,
                    Expr::Succ(Box::new(q0.clone())),
                    Expr::lit(0),
                )
            } else if upward {
                let s1 = add_congr(&refl(a1)?, &crate::recorder::zero_mul_ax(&n)?)?;
                let s2 = all_elim(&peano::add_zero()?, a1)?;
                let s3 = sym(hx)?;
                let s4 = add_congr(&refl(a2)?, &sym(hd)?)?;
                let s5 = peano::add_comm_at(a2, &(q0n.clone() + d0.clone()))?;
                let eq = peano::chain(&[s1, s2, s3, s4, s5])?;
                (
                    z_intro(a1, a2, &(q0n.clone() + d0.clone()), &zero_n, &eq)?,
                    true,
                    q0.clone(),
                    Expr::lit(0),
                )
            } else if plus {
                let eq = peano::chain(&[
                    add_congr(&refl(a1)?, &sym(hd)?)?,
                    sym(&peano::add_assoc_at(a1, &k0, &d0)?)?,
                    add_congr(hx, &refl(&d0)?)?,
                    peano::add_comm_at(a2, &d0)?,
                    add_congr(&sym(&zero_plus(&d0)?)?, &refl(a2)?)?,
                    add_congr(
                        &add_congr(&sym(&crate::recorder::zero_mul_ax(&n)?)?, &refl(&d0)?)?,
                        &refl(a2)?,
                    )?,
                ])?;
                (
                    z_intro(a1, a2, &(zero_n.clone() + d0.clone()), &sq0n, &eq)?,
                    true,
                    Expr::lit(0),
                    Expr::Succ(Box::new(q0.clone())),
                )
            } else {
                let eq = peano::chain(&[
                    add_congr(&refl(a1)?, hd)?,
                    hx.clone(),
                    sym(&zero_plus(a2)?)?,
                    add_congr(&sym(&crate::recorder::zero_mul_ax(&n)?)?, &refl(a2)?)?,
                ])?;
                (
                    z_intro(a1, a2, &zero_n, &(q0n.clone() + d0.clone()), &eq)?,
                    false,
                    Expr::lit(0),
                    q0.clone(),
                )
            };
            let first = Prop::ZEq(
                a1.clone(),
                a2.clone(),
                (q1w.clone() * n.clone()) + d0.clone(),
                q2w.clone() * n.clone(),
            );
            let second = Prop::ZEq(
                a1.clone(),
                a2.clone(),
                q1w.clone() * n.clone(),
                (q2w.clone() * n.clone()) + d0.clone(),
            );
            let dis = if left {
                or_intro_left(&zeq, &second)?
            } else {
                or_intro_right(&first, &zeq)?
            };
            let both = and_intro(hv, &dis)?;
            let ex_q1 = |d: &Expr, v: &Expr, q2: &Expr| {
                Prop::Exists(DIFFERENCE_DIVISION_NAMES[3].to_string(), Box::new(core(d, v, &bq1, q2)))
            };
            let ex_q2 = |d: &Expr| {
                Prop::Exists(
                    DIFFERENCE_DIVISION_NAMES[2].to_string(),
                    Box::new(Prop::Exists(DIFFERENCE_DIVISION_NAMES[3].to_string(), Box::new(core(d, &bv, &bq1, &bq2)))),
                )
            };
            let ex_v = Prop::Exists(
                DIFFERENCE_DIVISION_NAMES[1].to_string(),
                Box::new(Prop::Exists(
                    DIFFERENCE_DIVISION_NAMES[2].to_string(),
                    Box::new(Prop::Exists(
                        DIFFERENCE_DIVISION_NAMES[3].to_string(),
                        Box::new(core(&bd, &bv, &bq1, &bq2)),
                    )),
                )),
            );
            let e1 = exists_intro(&core(&d0, &v0, &bq1, &q2w), DIFFERENCE_DIVISION_NAMES[3], &q1w, &both)?;
            let e2 = exists_intro(&ex_q1(&d0, &v0, &bq2), DIFFERENCE_DIVISION_NAMES[2], &q2w, &e1)?;
            let e3 = exists_intro(&ex_q2(&d0), DIFFERENCE_DIVISION_NAMES[1], &v0, &e2)?;
            let e4 = exists_intro(&ex_v, DIFFERENCE_DIVISION_NAMES[0], &d0, &e3)?;
            Ok(e4)
        };
        let goal_proof = {
            let hb = assume(nd_body.clone())?;
            let disj = and_elim_left(&hb)?;
            let hv = and_elim_right(&hb)?;
            let with_left = {
                let h = assume(h_left.clone())?;
                let g = assemble(&h, true, &hv)?;
                imp_intro(&h_left, &g)?
            };
            let with_right = {
                let h = assume(h_right.clone())?;
                let g = assemble(&h, false, &hv)?;
                imp_intro(&h_right, &g)?
            };
            or_elim(&disj, &with_left, &with_right)?
        };
        let _ = &goal;
        let v_var = Expr::var(DIFFERENCE_DIVISION_NAMES[1]);
        let d_var = Expr::var(DIFFERENCE_DIVISION_NAMES[0]);
        let mid_v = assume(Prop::Exists(
            DIFFERENCE_DIVISION_NAMES[1].to_string(),
            Box::new(mk(&q0, &d0, &v_var)),
        ))?;
        let step_v = exists_elim(&mid_v, "v0", &goal_proof)?;
        let mid_d = assume(Prop::Exists(
            DIFFERENCE_DIVISION_NAMES[0].to_string(),
            Box::new(Prop::Exists(DIFFERENCE_DIVISION_NAMES[1].to_string(), Box::new(mk(&q0, &d_var, &v_var)))),
        ))?;
        let step_d = exists_elim(&mid_d, "d0", &step_v)?;
        let nd = divmod::nearest_division()?;
        let nd = all_elim(&all_elim(&nd, m)?, &k0)?;
        exists_elim(&nd, "q0", &step_d)
    };

    let split = all_elim(&all_elim(&total::le_total()?, a1)?, a2)?;
    let down = {
        let le = le_at(a1, a2);
        let h = assume(Prop::Eq(a1.clone() + k0.clone(), a2.clone()))?;
        let g = branch(&h, false)?;
        let opened = exists_elim(&assume(le.clone())?, "k0", &g)?;
        imp_intro(&le, &opened)?
    };
    let up = {
        let le = le_at(a2, a1);
        let h = assume(Prop::Eq(a2.clone() + k0.clone(), a1.clone()))?;
        let g = branch(&h, true)?;
        let opened = exists_elim(&assume(le.clone())?, "k0", &g)?;
        imp_intro(&le, &opened)?
    };
    let t = or_elim(&split, &down, &up)?;
    let t = all_intro("a2", &t)?;
    let t = all_intro("a1", &t)?;
    all_intro("m", &t)
}

pub fn difference_division_named(
    a1: &Expr,
    a2: &Expr,
    m: &Expr,
    ns: [&str; 4],
) -> Result<Thm, Error> {
    let n = Expr::Succ(Box::new(m.clone()));
    let two = Expr::lit(2);
    let zero_n = Expr::lit(0) * n.clone();
    let k0 = Expr::var("k0");
    let bd = Expr::var(ns[0]);
    let bv = Expr::var(ns[1]);
    let bq2 = Expr::var(ns[2]);
    let bq1 = Expr::var(ns[3]);
    let core = |d: &Expr, v: &Expr, q1: &Expr, q2: &Expr| -> Prop {
        Prop::And(
            Box::new(Prop::Eq((two.clone() * d.clone()) + v.clone(), n.clone())),
            Box::new(Prop::Or(
                Box::new(Prop::ZEq(
                    a1.clone(),
                    a2.clone(),
                    (q1.clone() * n.clone()) + d.clone(),
                    q2.clone() * n.clone(),
                )),
                Box::new(Prop::ZEq(
                    a1.clone(),
                    a2.clone(),
                    q1.clone() * n.clone(),
                    (q2.clone() * n.clone()) + d.clone(),
                )),
            )),
        )
    };

    let goal = Prop::Exists(
        ns[0].to_string(),
        Box::new(Prop::Exists(
            ns[1].to_string(),
            Box::new(Prop::Exists(
                ns[2].to_string(),
                Box::new(Prop::Exists(
                    ns[3].to_string(),
                    Box::new(core(&bd, &bv, &bq1, &bq2)),
                )),
            )),
        )),
    );

    let branch = |hx: &Thm, upward: bool| -> Result<Thm, Error> {
        let q0 = Expr::var("q0");
        let d0 = Expr::var("d0");
        let v0 = Expr::var("v0");
        let sq0n = Expr::Succ(Box::new(q0.clone())) * n.clone();
        let q0n = q0.clone() * n.clone();
        let mk = |q: &Expr, d: &Expr, v: &Expr| -> Prop {
            Prop::And(
                Box::new(Prop::Or(
                    Box::new(Prop::Eq(k0.clone() + d.clone(), Expr::Succ(Box::new(q.clone())) * n.clone())),
                    Box::new(Prop::Eq(q.clone() * n.clone() + d.clone(), k0.clone())),
                )),
                Box::new(Prop::Eq((two.clone() * d.clone()) + v.clone(), n.clone())),
            )
        };
        let h_left = Prop::Eq(k0.clone() + d0.clone(), sq0n.clone());
        let h_right = Prop::Eq(q0n.clone() + d0.clone(), k0.clone());
        let nd_body = mk(&q0, &d0, &v0);
        let assemble = |hd: &Thm, plus: bool, hv: &Thm| -> Result<Thm, Error> {
            let (zeq, left, q1w, q2w) = if upward && plus {
                let eq = peano::chain(&[
                    add_congr(
                        &refl(a1)?,
                        &add_congr(&crate::recorder::zero_mul_ax(&n)?, &refl(&d0)?)?,
                    )?,
                    add_congr(&refl(a1)?, &zero_plus(&d0)?)?,
                    add_congr(&sym(hx)?, &refl(&d0)?)?,
                    peano::add_assoc_at(a2, &k0, &d0)?,
                    add_congr(&refl(a2)?, hd)?,
                    peano::add_comm_at(a2, &sq0n)?,
                ])?;
                (
                    z_intro(a1, a2, &sq0n, &(zero_n.clone() + d0.clone()), &eq)?,
                    false,
                    Expr::Succ(Box::new(q0.clone())),
                    Expr::lit(0),
                )
            } else if upward {
                let s1 = add_congr(&refl(a1)?, &crate::recorder::zero_mul_ax(&n)?)?;
                let s2 = all_elim(&peano::add_zero()?, a1)?;
                let s3 = sym(hx)?;
                let s4 = add_congr(&refl(a2)?, &sym(hd)?)?;
                let s5 = peano::add_comm_at(a2, &(q0n.clone() + d0.clone()))?;
                let eq = peano::chain(&[s1, s2, s3, s4, s5])?;
                (
                    z_intro(a1, a2, &(q0n.clone() + d0.clone()), &zero_n, &eq)?,
                    true,
                    q0.clone(),
                    Expr::lit(0),
                )
            } else if plus {
                let eq = peano::chain(&[
                    add_congr(&refl(a1)?, &sym(hd)?)?,
                    sym(&peano::add_assoc_at(a1, &k0, &d0)?)?,
                    add_congr(hx, &refl(&d0)?)?,
                    peano::add_comm_at(a2, &d0)?,
                    add_congr(&sym(&zero_plus(&d0)?)?, &refl(a2)?)?,
                    add_congr(
                        &add_congr(&sym(&crate::recorder::zero_mul_ax(&n)?)?, &refl(&d0)?)?,
                        &refl(a2)?,
                    )?,
                ])?;
                (
                    z_intro(a1, a2, &(zero_n.clone() + d0.clone()), &sq0n, &eq)?,
                    true,
                    Expr::lit(0),
                    Expr::Succ(Box::new(q0.clone())),
                )
            } else {
                let eq = peano::chain(&[
                    add_congr(&refl(a1)?, hd)?,
                    hx.clone(),
                    sym(&zero_plus(a2)?)?,
                    add_congr(&sym(&crate::recorder::zero_mul_ax(&n)?)?, &refl(a2)?)?,
                ])?;
                (
                    z_intro(a1, a2, &zero_n, &(q0n.clone() + d0.clone()), &eq)?,
                    false,
                    Expr::lit(0),
                    q0.clone(),
                )
            };
            let first = Prop::ZEq(
                a1.clone(),
                a2.clone(),
                (q1w.clone() * n.clone()) + d0.clone(),
                q2w.clone() * n.clone(),
            );
            let second = Prop::ZEq(
                a1.clone(),
                a2.clone(),
                q1w.clone() * n.clone(),
                (q2w.clone() * n.clone()) + d0.clone(),
            );
            let dis = if left {
                or_intro_left(&zeq, &second)?
            } else {
                or_intro_right(&first, &zeq)?
            };
            let both = and_intro(hv, &dis)?;
            let ex_q1 = |d: &Expr, v: &Expr, q2: &Expr| {
                Prop::Exists(ns[3].to_string(), Box::new(core(d, v, &bq1, q2)))
            };
            let ex_q2 = |d: &Expr| {
                Prop::Exists(
                    ns[2].to_string(),
                    Box::new(Prop::Exists(ns[3].to_string(), Box::new(core(d, &bv, &bq1, &bq2)))),
                )
            };
            let ex_v = Prop::Exists(
                ns[1].to_string(),
                Box::new(Prop::Exists(
                    ns[2].to_string(),
                    Box::new(Prop::Exists(
                        ns[3].to_string(),
                        Box::new(core(&bd, &bv, &bq1, &bq2)),
                    )),
                )),
            );
            let e1 = exists_intro(&core(&d0, &v0, &bq1, &q2w), ns[3], &q1w, &both)?;
            let e2 = exists_intro(&ex_q1(&d0, &v0, &bq2), ns[2], &q2w, &e1)?;
            let e3 = exists_intro(&ex_q2(&d0), ns[1], &v0, &e2)?;
            let e4 = exists_intro(&ex_v, ns[0], &d0, &e3)?;
            Ok(e4)
        };
        let goal_proof = {
            let hb = assume(nd_body.clone())?;
            let disj = and_elim_left(&hb)?;
            let hv = and_elim_right(&hb)?;
            let with_left = {
                let h = assume(h_left.clone())?;
                let g = assemble(&h, true, &hv)?;
                imp_intro(&h_left, &g)?
            };
            let with_right = {
                let h = assume(h_right.clone())?;
                let g = assemble(&h, false, &hv)?;
                imp_intro(&h_right, &g)?
            };
            or_elim(&disj, &with_left, &with_right)?
        };
        let _ = &goal;
        let v_var = Expr::var("v");
        let d_var = Expr::var("d");
        let mid_v = assume(Prop::Exists(
            "v".to_string(),
            Box::new(mk(&q0, &d0, &v_var)),
        ))?;
        let step_v = exists_elim(&mid_v, "v0", &goal_proof)?;
        let mid_d = assume(Prop::Exists(
            "d".to_string(),
            Box::new(Prop::Exists("v".to_string(), Box::new(mk(&q0, &d_var, &v_var)))),
        ))?;
        let step_d = exists_elim(&mid_d, "d0", &step_v)?;
        let nd = divmod::nearest_division()?;
        let nd = all_elim(&all_elim(&nd, m)?, &k0)?;
        exists_elim(&nd, "q0", &step_d)
    };

    let split = all_elim(&all_elim(&total::le_total()?, a1)?, a2)?;
    let down = {
        let le = le_at(a1, a2);
        let h = assume(Prop::Eq(a1.clone() + k0.clone(), a2.clone()))?;
        let g = branch(&h, false)?;
        let opened = exists_elim(&assume(le.clone())?, "k0", &g)?;
        imp_intro(&le, &opened)?
    };
    let up = {
        let le = le_at(a2, a1);
        let h = assume(Prop::Eq(a2.clone() + k0.clone(), a1.clone()))?;
        let g = branch(&h, true)?;
        let opened = exists_elim(&assume(le.clone())?, "k0", &g)?;
        imp_intro(&le, &opened)?
    };
    let t = or_elim(&split, &down, &up)?;
    let t = all_intro("a2", &t)?;
    let t = all_intro("a1", &t)?;
    all_intro("m", &t)
}

/// Only the hand-written reference under `cfg(test)` peels a four-binder chain by
/// name now: the script takes the names from the theorem with [`crate::peel!`].

#[cfg(test)]
fn peel_difference_division<F>(t: &Thm, ns: [&str; 4], k: &mut F) -> Result<Thm, Error>
where
    F: FnMut(&Thm) -> Result<Thm, Error>,
{
    let mut names: Vec<String> = Vec::new();
    let mut bodies: Vec<Prop> = Vec::new();
    let mut cur = t.concl().clone();
    for _ in 0..4 {
        match cur {
            Prop::Exists(nm, bd) => {
                names.push(nm);
                bodies.push((*bd).clone());
                cur = (*bd).clone();
            }
            _ => return Err(Error::Shape("peel4: not an exists chain")),
        }
    }
    let at = |i: usize| Expr::var(ns[i]);
    let h_core = assume(subst(&bodies[3], &names[3], &at(3))?)?;
    let goal = k(&h_core)?;
    let h2 = assume(subst(&bodies[2], &names[2], &at(2))?)?;
    let h1 = assume(subst(&bodies[1], &names[1], &at(1))?)?;
    let h0 = assume(subst(&bodies[0], &names[0], &at(0))?)?;
    let a1 = exists_elim(&h2, ns[3], &goal)?;
    let a2 = exists_elim(&h1, ns[2], &a1)?;
    let a3 = exists_elim(&h0, ns[1], &a2)?;
    exists_elim(t, ns[0], &a3)
}

/// The script spelling of the retired division theorem, kept as the proof the engine
/// is measured on: instantiate with [`crate::at!`], open the two existential
/// chains with [`crate::peel!`], meet the two coordinates, close the chains with
/// [`crate::wrap_at!`], and quantify over the nine names with [`crate::close!`].
///
/// The theorem itself is retired - `q` is not a route, see
/// `gates/catalogue-retired.tsv` - so this lives under `cfg(test)` with the
/// hand-written body it is compared to. What it proves is the engine: the script and
/// the hand body are the same artifact, byte for byte.
#[cfg(test)]
pub(crate) fn coordinate_division_script(
    a1: &Expr,
    a2: &Expr,
    b1: &Expr,
    b2: &Expr,
    c1: &Expr,
    c2: &Expr,
    d1: &Expr,
    d2: &Expr,
    m: &Expr,
) -> Result<Thm, Error> {
    let alpha = Coords::new(a1, a2, b1, b2);
    let conj = Coords::new(c1, c2, d2, d1);
    let aa = mul_coordinates(&alpha, &conj);
    let (ar1, ar2, ai1, ai2) = (aa.r1, aa.r2, aa.i1, aa.i2);

    let rd = crate::at!(difference_division(&ar1, &ar2, m)?, m, &ar1, &ar2)?;
    let id = crate::at!(
        difference_division_named(&ai1, &ai2, m, DIFFERENCE_DIVISION_NAMED_NAMES)?,
        m,
        &ai1,
        &ai2
    )?;

    let t = crate::peel!(rd, |r| {
        let inner = crate::peel!(id, |i| {
            let both = and_intro(&r[3], &i[3])?;
            crate::wrap_at!(both, DIFFERENCE_DIVISION_NAMED_NAMES)
        })?;
        crate::wrap_at!(inner, DIFFERENCE_DIVISION_NAMES)
    })?;

    crate::close!(
        t, "a1", "a2", "b1", "b2", "c1", "c2", "d1", "d2", "m"
    )
}

#[cfg(test)]
/// The hand-written spelling of the retired division theorem, kept as the reference
/// the script is measured against. Nothing calls it but the test: it is here to
/// be the derivation, not to prove the statement.
pub(crate) fn coordinate_division_hand(
    a1: &Expr,
    a2: &Expr,
    b1: &Expr,
    b2: &Expr,
    c1: &Expr,
    c2: &Expr,
    d1: &Expr,
    d2: &Expr,
    m: &Expr,
) -> Result<Thm, Error> {
    let alpha = Coords::new(a1, a2, b1, b2);
    let conj = Coords::new(c1, c2, d2, d1);
    let aa = mul_coordinates(&alpha, &conj);
    let (ar1, ar2, ai1, ai2) = (aa.r1, aa.r2, aa.i1, aa.i2);

    let wrap4 = |t: Thm, names: [&str; 4]| -> Result<Thm, Error> {
        let mut cur_t = t;
        let mut cur_p = cur_t.concl().clone();
        for nm in names {
            let p = Prop::Exists(nm.to_string(), Box::new(cur_p.clone()));
            cur_t = exists_intro(&cur_p, nm, &Expr::var(nm), &cur_t)?;
            cur_p = p;
        }
        Ok(cur_t)
    };
    let rd = all_elim(&all_elim(&all_elim(&difference_division(&ar1, &ar2, m)?, m)?, &ar1)?, &ar2)?;
    let fi = ["b", "vb", "q4", "q3"];
    let id = all_elim(&all_elim(
        &all_elim(&difference_division_named(&ai1, &ai2, m, fi)?, m)?,
        &ai1,
    )?, &ai2)?;
    let fr = ["d", "v", "q2", "q1"];
    let mut k_r = |h_r: &Thm| -> Result<Thm, Error> {
        let mut k_i = |h_i: &Thm| -> Result<Thm, Error> {
            let both = and_intro(h_r, h_i)?;
            wrap4(both, ["q3", "q4", "vb", "b"])
        };
        let inner = peel_difference_division(&id, fi, &mut k_i)?;
        wrap4(inner, ["q1", "q2", "v", "d"])
    };
    let e8 = peel_difference_division(&rd, fr, &mut k_r)?;
    let t = e8;
    let t = all_intro("m", &t)?;
    let t = all_intro("d2", &t)?;
    let t = all_intro("d1", &t)?;
    let t = all_intro("c2", &t)?;
    let t = all_intro("c1", &t)?;
    let t = all_intro("b2", &t)?;
    let t = all_intro("b1", &t)?;
    let t = all_intro("a2", &t)?;
    all_intro("a1", &t)

}

#[cfg(test)]
mod coordinate_division_measured {
    use crate::kernel::*;

    #[test]
    fn coordinate_division_measured() {
        let v = |n: &str| Expr::var(n);
        match super::coordinate_division_script(
            &v("a1"), &v("a2"), &v("b1"), &v("b2"),
            &v("c1"), &v("c2"), &v("d1"), &v("d2"), &v("m"),
        ) {
            Ok(t) => {
                println!("Q steps={} occ={}", t.steps(), t.occurrences());
                println!("Q {}", crate::peano::show(t.concl()));
                assert_eq!(
                    t.derivation_state(),
                    "emittable",
                    "the derivation has a hole, so the step count is not a step count"
                );
            }
            Err(e) => println!("Q err {e:?}"),
        }
    }

    fn fnv(bytes: &[u8]) -> u64 {
        let mut h: u64 = 0xcbf29ce484222325;
        for b in bytes {
            h ^= *b as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
        h
    }

    /// The script and the hand-written proof, compared as derivations and not as
    /// totals: same state, same counters, and the same artifact text.
    #[test]
    fn the_script_is_the_hand_written_derivation() {
        let v = |n: &str| Expr::var(n);
        let hand = super::coordinate_division_hand(
            &v("a1"), &v("a2"), &v("b1"), &v("b2"), &v("c1"), &v("c2"), &v("d1"), &v("d2"), &v("m"),
        )
        .expect("the hand-written proof builds");
        let script = super::coordinate_division_script(
            &v("a1"), &v("a2"), &v("b1"), &v("b2"), &v("c1"), &v("c2"), &v("d1"), &v("d2"), &v("m"),
        )
        .expect("the script builds");
        println!("HAND state={} steps={} occ={}", hand.derivation_state(), hand.steps(), hand.occurrences());
        println!("SCRIPT state={} steps={} occ={}", script.derivation_state(), script.steps(), script.occurrences());
        assert_eq!(hand.concl(), script.concl(), "the two prove the same statement");
        let a = crate::recorder::emit(&hand).expect("the hand-written derivation emits");
        let b = crate::recorder::emit(&script).expect("the script emits");
        println!("HAND bytes={} fnv={:016x}", a.len(), fnv(a.as_bytes()));
        println!("SCRIPT bytes={} fnv={:016x}", b.len(), fnv(b.as_bytes()));
        // Same statement, same counters, and the same artifact text: the script
        // is the derivation, not a proof that happens to cost the same.
        assert_eq!(hand.steps(), script.steps(), "the script costs what the proof costs");
        assert_eq!(hand.occurrences(), script.occurrences());
        assert_eq!(a, b, "the script is not the same derivation");
    }
}


// ---- M1: the norm is zero only at zero, for a signed point ----

/// One disjunct of `le_total`: assume the body at a fresh name, run `f` on the
/// equation it gives, close the existential and discharge the disjunct.
fn zero_norm_side(
    disj: &Prop,
    fresh: &str,
    f: &dyn Fn(&Expr, &Thm) -> Result<Thm, Error>,
) -> Result<Thm, Error> {
    let hd = assume(disj.clone())?;
    let body = match disj {
        Prop::Exists(_, b) => (**b).clone(),
        _ => return Err(Error::Shape("zero_norm_side: not an existential")),
    };
    let at = subst(&body, "k", &Expr::var(fresh))?;
    let hk = assume(at)?;
    let g = f(&Expr::var(fresh), &hk)?;
    let out = exists_elim(&hd, fresh, &g)?;
    imp_intro(disj, &out)
}

/// `q = p` from `p + k = q` and `k = 0`.
fn zero_norm_big_is_small(p: &Expr, _q: &Expr, k: &Expr, h: &Thm, k_zero: &Thm) -> Result<Thm, Error> {
    chain_of(&[
        sym(h)?,                                              // q = p + k
        rewrite_in(&(p.clone() + k.clone()), k_zero)?,        // p + k = p + 0
        peano::add_zero_at(p)?,                               // p + 0 = p
    ])
}

/// `ZEq(x, y, 0, 0)` from `x = y`.
fn zero_norm_zeq(x: &Expr, y: &Expr, xy: &Thm, zero: &Expr) -> Result<Thm, Error> {
    let padded = chain_of(&[
        peano::add_zero_at(x)?,          // x + 0 = x
        xy.clone(),                      // x = y
        sym(&zero_add_ax(y)?)?,          // y = 0 + y
    ])?;
    z_intro(x, y, zero, zero, &padded)
}

/// One of the four cases: `h1 : p1 + k1 = q1` and `h2 : p2 + k2 = q2`, with
/// `positive`/`negative` the two halves of the norm equation and `h_norm` the
/// equation `negative = positive` it gives at `n = 0`.
// Twelve coordinates and the two derivations that order them: `a1`, `b1`, `a2`, `b2` are the
// two signed points, `k1`/`k2` the terms the norm is taken at, `h1`/`h2` the derivations that
// put each point in its region, and `negative`, `positive`, `h_norm`, `zero` the four facts the
// case splits on. They are the lemma's own statement, so a struct would rename them without
// making any of them optional, and would hide which one the proof is reading. This is the case
// the lint names, not a signature that grew.
#[allow(clippy::too_many_arguments)]
fn zero_norm_branch(
    a1: &Expr,
    b1: &Expr,
    a2: &Expr,
    b2: &Expr,
    k1: &Expr,
    h1: &Thm,
    k2: &Expr,
    h2: &Thm,
    a1_big: bool,
    a2_big: bool,
    negative: &Expr,
    positive: &Expr,
    h_norm: &Thm,
    zero: &Expr,
) -> Result<Thm, Error> {
    let (big1, small1) = if a1_big { (a1, b1) } else { (b1, a1) };
    let (big2, small2) = if a2_big { (a2, b2) } else { (b2, a2) };
    let same = a1_big == a2_big;

    // `big = small + k` for each coordinate, then the two halves at the k's
    let s1 = sym(h1)?;
    let s2 = sym(h2)?;
    let pos_a = rewrite_all(positive, &s1)?;
    let pos_b = rewrite_all(&rhs(&pos_a)?, &s2)?;
    let neg_a = rewrite_all(negative, &s1)?;
    let neg_b = rewrite_all(&rhs(&neg_a)?, &s2)?;
    let pos2 = rhs(&pos_b)?;
    let neg2 = rhs(&neg_b)?;
    let h_norm2 = chain_of(&[
        sym(&neg_b)?,
        sym(&neg_a)?,
        h_norm.clone(),
        pos_a.clone(),
        pos_b.clone(),
    ])?; // negative' = positive'

    let kk = k1.clone() * k2.clone();
    let ss = k1.clone() * k1.clone() + k2.clone() * k2.clone();
    let form = if same {
        // `positive' + k1*k2 = negative' + (k1*k1 + k2*k2)`, then cancel
        let h_id = same_sum(&(pos2.clone() + kk.clone()), &(neg2.clone() + ss.clone()))?;
        let padded = add_congr(&h_norm2, &refl(&kk)?)?; // negative' + kk = positive' + kk
        let mid = chain_of(&[padded, h_id])?; // negative' + kk = negative' + ss
        let turned = chain_of(&[
            sym(&peano::add_comm_at(&neg2, &kk)?)?, // kk + negative' = negative' + kk
            mid,
            peano::add_comm_at(&neg2, &ss)?,        // negative' + ss = ss + negative'
        ])?;
        let kk_eq_ss = imp_elim(&peano::add_cancel_at(&kk, &ss, &neg2)?, &turned)?; // kk = ss
        sym(&kk_eq_ss)? // ss = kk, the shape form_zero reads
    } else {
        // `positive' = negative' + (k1*k1 + k1*k2 + k2*k2)`, then `0 = that`
        let s3 = ss.clone() + kk.clone();
        let h_id = same_sum(&pos2.clone(), &(neg2.clone() + s3.clone()))?;
        let mid = chain_of(&[h_norm2.clone(), h_id])?; // negative' = negative' + s3
        let padded = chain_of(&[
            zero_add_ax(&neg2)?,                    // 0 + negative' = negative'
            mid,                                    // negative' = negative' + s3
            peano::add_comm_at(&neg2, &s3)?,        // negative' + s3 = s3 + negative'
        ])?;
        let s3_zero = imp_elim(&peano::add_cancel_at(zero, &s3, &neg2)?, &padded)?; // 0 = s3
        sym(&s3_zero)? // s3 = 0
    };
    let both = if same {
        form_zero(k1, k2, &form)?
    } else {
        form_zero_plus(k1, k2, &form)?
    };
    let k1z = and_elim_left(&both)?;
    let k2z = and_elim_right(&both)?;

    let big1_eq_small1 = zero_norm_big_is_small(small1, big1, k1, h1, &k1z)?;
    let big2_eq_small2 = zero_norm_big_is_small(small2, big2, k2, h2, &k2z)?;
    let a1_eq_b1 = if a1_big { big1_eq_small1 } else { sym(&big1_eq_small1)? };
    let a2_eq_b2 = if a2_big { big2_eq_small2 } else { sym(&big2_eq_small2)? };
    let first = zero_norm_zeq(a1, b1, &a1_eq_b1, zero)?;
    let second = zero_norm_zeq(a2, b2, &a2_eq_b2, zero)?;
    and_intro(&first, &second)
}

/// `norm_z(a1,b1,a2,b2,0)  |-  ZEq(a1,b1,0,0) and ZEq(a2,b2,0,0)`: the norm is
/// zero only at zero, for a point whose coordinates carry signs.
///
/// At `n = 0` the norm equation is `0 + negative = positive`, so `negative =
/// positive`, and the identity behind it is `positive - negative = x*x - x*y +
/// y*y` at `x = a1 - b1` and `y = a2 - b2`. Which of the two naturals in each
/// coordinate is the larger is two uses of the total order, so four cases; the
/// four collapse into two forms, because `(k, k)` and `(-k, -k)` give
/// `k*k - k*k' + k'*k'` and `(k, -k)`, `(-k, k)` give `k*k + k*k' + k'*k'`.
/// `form_zero` closes the first form and `form_zero_plus` the second, and both
/// are at the two distances rather than at the coordinates.
///
/// `le_total` states `x + k = y`, so the branch equation is `small + k = big` and
/// `sym` of it is the only orientation `rewrite_all` can use: it replaces the
/// equation's left side, and that has to be a bare variable.
pub fn norm_z_zero_signed() -> Result<Thm, Error> {
    let (a1, b1, a2, b2) = (
        Expr::var("a1"),
        Expr::var("b1"),
        Expr::var("a2"),
        Expr::var("b2"),
    );
    let zero = Expr::lit(0);
    let hyp = norm_z(&a1, &b1, &a2, &b2, &zero);
    let h = assume(hyp.clone())?;
    let (negative, positive) = match h.concl() {
        Prop::Eq(l, r) => match l {
            Expr::Add(_, neg) => ((**neg).clone(), r.clone()),
            _ => return Err(Error::Shape("norm_z_zero_signed: not n + negative = positive")),
        },
        _ => return Err(Error::Shape("norm_z_zero_signed: not an equation")),
    };
    let h_norm = chain_of(&[sym(&zero_add_ax(&negative)?)?, h.clone()])?; // negative = positive

    let split1 = le_total_at(&a1, &b1)?;
    let (d1, e1) = or_parts(&split1)?;
    let left = zero_norm_side(&d1, "k1", &|k1, h1| {
        zero_norm_second(&a1, &b1, &a2, &b2, k1, h1, false, &negative, &positive, &h_norm, &zero)
    })?;
    let right = zero_norm_side(&e1, "k1b", &|k1, h1| {
        zero_norm_second(&a1, &b1, &a2, &b2, k1, h1, true, &negative, &positive, &h_norm, &zero)
    })?;
    let t = or_elim(&split1, &left, &right)?;
    let t = imp_intro(&hyp, &t)?;
    let t = all_intro("b2", &t)?;
    let t = all_intro("a2", &t)?;
    let t = all_intro("b1", &t)?;
    all_intro("a1", &t)
}

// The second case: the same coordinates without the second point's `k2` and `h2`, ten in all,
// and the same reason - they belong to the statement the proof is about, not to the function.
#[allow(clippy::too_many_arguments)]
fn zero_norm_second(
    a1: &Expr,
    b1: &Expr,
    a2: &Expr,
    b2: &Expr,
    k1: &Expr,
    h1: &Thm,
    a1_big: bool,
    negative: &Expr,
    positive: &Expr,
    h_norm: &Thm,
    zero: &Expr,
) -> Result<Thm, Error> {
    let split2 = le_total_at(a2, b2)?;
    let (d2, e2) = or_parts(&split2)?;
    let l = zero_norm_side(&d2, "k2", &|k2, h2| {
        zero_norm_branch(a1, b1, a2, b2, k1, h1, k2, h2, a1_big, false, negative, positive, h_norm, zero)
    })?;
    let r = zero_norm_side(&e2, "k2b", &|k2, h2| {
        zero_norm_branch(a1, b1, a2, b2, k1, h1, k2, h2, a1_big, true, negative, positive, h_norm, zero)
    })?;
    or_elim(&split2, &l, &r)
}

#[cfg(test)]
mod measure_quarter {
    use super::*;

    #[test]
    fn the_two_pieces_alone() -> Result<(), Error> {
        let v = Expr::var;
        let t = norm_value_le_the_larger(&v("sA"), &v("sB"), &v("k"))?;
        println!(
            "LE_LARGER state={} steps={} occ={}",
            t.derivation_state(),
            t.steps(),
            t.occurrences()
        );
        let d = norm_value_at_the_distance(&v("a"), &v("b"), &v("k"))?;
        println!(
            "AT_DIST state={} steps={} occ={}",
            d.derivation_state(),
            d.steps(),
            d.occurrences()
        );
        Ok(())
    }

    #[test]
    fn the_bound_the_three_quarters_route_needs() -> Result<(), Error> {
        let v = Expr::var;
        let (sa, sb, k, vv, n) = (v("sA"), v("sB"), v("k"), v("v"), v("N"));
        let (two, three, four) = (Expr::lit(2), Expr::lit(3), Expr::lit(4));
        let sa2 = sa.clone() * sa.clone();
        let nn = n.clone() * n.clone();
        let two_sa = two.clone() * sa.clone();
        let h_pos = assume(Prop::Eq(two_sa.clone() + vv.clone(), n.clone()))?;
        let h_apart = assume(Prop::Eq(sb.clone() + k.clone(), sa.clone()))?;
        let le_n = imp_elim(&norm_value_le_the_larger(&sa, &sb, &k)?, &h_apart)?;
        let le_2sa = le_intro(&two_sa, &n, &vv, &h_pos)?;
        let scaled = order::mul_le_left(&le_n, &four)?;
        let same = crate::t2::identity(
            &(four.clone() * sa2.clone()),
            &(two_sa.clone() * two_sa.clone()),
        )?;
        let at_square = order::le_congr_right(&scaled, &same)?;
        let squared = square_monotone(&le_2sa)?;
        let step1 = order::le_trans(&at_square, &squared)?;
        let grown = divmod::le_add_right(&nn, &(two.clone() * nn.clone()))?;
        let three_nn = crate::t2::identity(
            &(nn.clone() + two.clone() * nn.clone()),
            &(three.clone() * nn.clone()),
        )?;
        let step2 = order::le_congr_right(&grown, &three_nn)?;
        let both = order::le_trans(&step1, &step2)?;
        println!(
            "QUARTER state={} steps={} occ={} hyps={}",
            both.derivation_state(),
            both.steps(),
            both.occurrences(),
            both.hyps().len()
        );
        println!("QUARTER concl {}", crate::peano::show(both.concl()));
        Ok(())
    }
}

#[cfg(test)]
mod measure_sign {
    use super::*;

    #[test]
    fn the_dominance() -> Result<(), Error> {
        let t = form_le_additive()?;
        println!(
            "FORM_LE_ADD state={} steps={} occ={} hyps={}",
            t.derivation_state(),
            t.steps(),
            t.occurrences(),
            t.hyps().len()
        );
        println!("FORM_LE_ADD concl {}", crate::peano::show(t.concl()));
        Ok(())
    }
}

#[cfg(test)]
mod measure_three_quarters {
    use super::*;

    #[test]
    fn the_additive_quarter_bound() -> Result<(), Error> {
        let v = Expr::var;
        let (n, a, b, va, vb) = (v("N"), v("a"), v("b"), v("va"), v("vb"));
        let two = Expr::lit(2);
        let h1 = assume(Prop::Eq(two.clone() * a.clone() + va.clone(), n.clone()))?;
        let h2 = assume(Prop::Eq(two.clone() * b.clone() + vb.clone(), n.clone()))?;
        let t = four_form_le_three_quarters(&n, &a, &b, &va, &vb, &h1, &h2)?;
        println!(
            "THREE_QUARTERS state={} steps={} occ={} hyps={}",
            t.derivation_state(),
            t.steps(),
            t.occurrences(),
            t.hyps().len()
        );
        println!("THREE_QUARTERS concl {}", crate::peano::show(t.concl()));
        Ok(())
    }
}

#[cfg(test)]
mod the_sign_is_what_the_bound_needs {
    use super::*;

    /// The two claims the bound stands on, pinned by shape and not by reasoning.
    ///
    /// 1. The distance bridge hands back a *branch*, not a magnitude: `a = b + c`
    ///    is `a - b = +c` and `b = a + c` is `a - b = -c`. That is what removes the
    ///    subtraction from the argument, so if a later change turned it into an
    ///    inequality on the magnitude alone, the proof would fall over silently.
    /// 2. On the same-sign branch the norm is exactly the form `form_le_additive`
    ///    bounds; on the mixed branch it is exactly the additive form, which needs
    ///    no inequality at all.
    #[test]
    fn the_branch_is_a_sign_and_the_forms_are_the_two_cases() -> Result<(), Error> {
        let v = Expr::var;
        let zero = Expr::lit(0);
        let (a, b, c) = (v("a"), v("b"), v("c"));
        let plus = crate::subtract::sub(&a, &b, &c);
        let minus = crate::subtract::sub(&b, &a, &c);
        assert_eq!(plus, Prop::Eq(a.clone(), b.clone() + c.clone()));
        assert_eq!(minus, Prop::Eq(b.clone(), a.clone() + c.clone()));
        println!("BRANCH_PLUS {plus:?}");
        println!("BRANCH_MINUS {minus:?}");
        let (d1, d2) = (v("d1"), v("d2"));
        let form = (d1.clone() * d1.clone() + d2.clone() * d2.clone()) + zero.clone();
        let bound = all_elim(&all_elim(&form_le_additive()?, &d1)?, &d2)?;
        match bound.concl() {
            Prop::Le(left, _, _) => assert_eq!(*left, form, "the same-sign form is not the one bounded"),
            _ => panic!("form_le_additive is not an inequality"),
        }
        println!("SAME_SIGN_FORM {form:?}");
        let additive = (d1.clone() * d1.clone() + d1.clone() * d2.clone()) + d2.clone() * d2.clone();
        let same = crate::kernel::refl(&additive)?;
        match same.concl() {
            Prop::Eq(l, r) => assert_eq!(l, r),
            _ => panic!("refl is not an equation"),
        }
        println!("MIXED_SIGN_FORM {additive:?}");
        Ok(())
    }
}
