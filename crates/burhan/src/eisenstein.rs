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

/// `forall b k. k*k + (b + k)*b = (b + k)*k + b*b`: the norm has two shapes and
/// they are the same number.
///
/// The left side is `(a − b)² + ab` at `a = b + k`, the right side is
/// `a*(a − b) + b²` at the same `a`. Both are the same polynomial in `b` and `k`,
/// so the prover's normal form closes it: no hypothesis, no case, no search.
pub fn norm_nat_shape() -> Result<Thm, Error> {
    let (b, k) = (Expr::var("b"), Expr::var("k"));
    let a = b.clone() + k.clone();
    let left = (k.clone() * k.clone()) + (a.clone() * b.clone());
    let right = (a.clone() * k.clone()) + (b.clone() * b.clone());
    let eq = prove::sum_equal(&left, &right)?;
    let t = all_intro("k", &eq)?;
    all_intro("b", &t)
}

/// `ZEq(norm_first, norm_second, X1, X2)`: the norm, written as the pair `z.rs`
/// gives it, is the integer `(u − v)² + u*v`.
///
/// `u` is `a1 - a2` and `v` is `b1 - b2`, so `u - v` is the pair
/// `(a1 + b2, a2 + b1)` and the product is `(a1*b1 + a2*b2, a1*b2 + a2*b1)`. The
/// form `u² − u*v + v²` has a subtraction in it; this is the same integer with
/// none, and it is what the sign split reads: the square is never negative, so
/// the whole thing is when the product is.
///
/// The two sides of `z_intro`'s equation are the same ten products in a different
/// order, so the normal form closes it with no hypothesis and no case.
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
    let eq = prove::sum_equal(
        &(norm_first.clone() + second.clone()),
        &(first.clone() + norm_second.clone()),
    )?;
    z_intro(&norm_first, &norm_second, &first, &second, &eq)
}

/// `(a2 + j = a1)  |-  (a1*a2 + a2*a1) + j*j = a1*a1 + a2*a2`: the square of an
/// integer is not negative, at the distance the caller already holds.
///
/// `h` says `a1` is `a2` plus the distance, so every `a1` in the statement is
/// rewritten to `a2 + j` with `mul_congr` on the equation - the shape
/// `cancel_given_sum` uses, and the only way to put a hypothesis inside a
/// product - and the identity that is left is `(x + y)*y + y*(x + y) + j*j =
/// (x + y)*(x + y) + y*y` at `x = a2`, a polynomial the normal form closes.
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
    let identity = prove::sum_equal(&at(&ap), &square(&ap))?;
    let right = add_congr(&mul_congr(&back, &back)?, &refl(&(a2.clone() * a2.clone()))?)?;
    peano::chain(&[left, identity, sym(&right)?])
}

/// `forall a1 a2. exists k. (a1*a2 + a2*a1) + k = a1*a1 + a2*a2`: the square of an
/// integer is at least zero.
///
/// The witness is the square of the distance between the coordinates, which is
/// what `a1*a1 + a2*a2 - 2*a1*a2` is: `le_total` decides which coordinate is the
/// larger and hands the distance over, and the identity above closes each branch.
/// No rule is added and nothing is assumed.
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

    // a1 <= a2: the same identity with the two coordinates the other way round,
    // and the two sides of the goal are the same polynomial in either order.
    let down = {
        let j = Expr::var("j");
        let h = assume(Prop::Eq(a1.clone() + j.clone(), a2.clone()))?;
        // at the base `a1` the lemma states `(a2*a1 + a1*a2) + j*j = a2*a2 + a1*a1`,
        // which is the goal's equation with the products in the other order; the
        // two orderings are the same polynomial, so `sum_equal` carries it across
        let swapped = square_at(&a1, &j, &h)?;
        let (swapped_cross, swapped_square) = (
            (a2.clone() * a1.clone()) + (a1.clone() * a2.clone()),
            (a2.clone() * a2.clone()) + (a1.clone() * a1.clone()),
        );
        let k = j.clone() * j.clone();
        let identity = peano::chain(&[
            prove::sum_equal(&(cross.clone() + k.clone()), &(swapped_cross + k.clone()))?,
            swapped,
            prove::sum_equal(&swapped_square, &square)?,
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

/// `forall a1 a2 b1 b2. exists k. ZLe(0, 0, norm_first, norm_second, k)`: the norm
/// of an integer of `Z[w]` is not negative.
///
/// The two cases are the sign of the product `u*v`, where `u = a1 - a2` and
/// `v = b1 - b2` are the coordinates of the element and the product is the pair
/// `(a1*b1 + a2*b2, a1*b2 + a2*b1)`:
///
/// - `u*v >= 0`: the norm is `(u - v)² + u*v`, two nonnegative integers, and
///   `eisenstein_norm_difference_free` says that is the norm's own pair.
/// - `u*v <= 0`: the norm is `u² + v² + (-(u*v))`, three nonnegative integers, and
///   this time the sum is the norm's pair term for term.
///
/// `square_nonneg` gives the two squares their witnesses and `z_le_neg` reads the
/// negated product off the order. Nothing is assumed and no case is on a numeral.
pub fn norm_nonneg() -> Result<Thm, Error> {
    let (a1, a2, b1, b2) = (
        Expr::var("a1"),
        Expr::var("a2"),
        Expr::var("b1"),
        Expr::var("b2"),
    );
    let zero = Expr::lit(0);
    let (norm_first, norm_second) = crate::z::norm_coordinates(&a1, &a2, &b1, &b2);
    let value = |k: &Expr| crate::zorder::zle(&zero, &zero, &norm_first, &norm_second, k);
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
                prove::sum_equal(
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
            let rearranged = prove::sum_equal(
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
                prove::sum_equal(
                    &(norm_second.clone() + k.clone()),
                    &((u_cross.clone() + k1.clone())
                        + ((v_cross.clone() + k2.clone())
                            + (product_first.clone() + m.clone()))),
                )?,
                add_congr(
                    &le_elim(&assume(u_body.clone())?)?,
                    &add_congr(&le_elim(&h_v)?, &h)?,
                )?,
                prove::sum_equal(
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

/// `forall a1 a2 b1 b2. exists n. ZEq(norm_first, norm_second, n, 0)`: the norm's
/// integer value is a natural number.
///
/// `norm_nonneg` gives `(0 + norm_second) + k = norm_first + 0`, which is
/// `norm_second + k = norm_first`; read the other way round and with the zero
/// clauses back, that is `norm_first + 0 = k + norm_second`, which is the pair
/// equality `z_intro` takes. So the value is the same witness the order handed
/// over, and nothing is chosen here.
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
    let body = crate::zorder::zle(&zero, &zero, &norm_first, &norm_second, &k);
    let nonneg = norm_nonneg()?;
    let nonneg = all_elim(&all_elim(&all_elim(&all_elim(&nonneg, &a1)?, &a2)?, &b1)?, &b2)?;

    let inner = {
        let h = assume(body.clone())?;
        let le = le_elim(&h)?; // (0 + norm_second) + k = norm_first + 0
        let eq = peano::chain(&[
            sym(&le)?,                                       // norm_first + 0 = (0 + norm_second) + k
            add_congr(&zero_add_ax(&norm_second)?, &refl(&k)?)?, //   = norm_second + k
            peano::add_comm_at(&norm_second, &k)?,           //            = k + norm_second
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

/// The four coordinates of an element of `Z[w]`: `(r1 - r2) + (i1 - i2)w`.
///
/// The kernel states an integer as a pair of naturals, so an element is two pairs
/// and every coordinate formula reads all four. This is the one place they travel
/// together, so a formula takes two of these instead of eight naturals.
#[derive(Clone)]
pub(crate) struct Coords {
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

/// `forall a1 a2 b1 b2 c1 c2 d1 d2. ZEq(Lr1, Lr2, Rr1, Rr2) and
/// ZEq(Li1, Li2, Ri1, Ri2)`: addition in `Z[w]` does not depend on the order.
///
/// Each coordinate is a sum of two naturals on either side, so each axis is one
/// `sum_equal` at degree one.
pub fn add_is_commutative() -> Result<Thm, Error> {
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
    let Coords { r1: lr1, r2: lr2, i1: li1, i2: li2 } = add_coordinates(&Coords::new(&a1, &a2, &b1, &b2), &Coords::new(&c1, &c2, &d1, &d2));
    let Coords { r1: rr1, r2: rr2, i1: ri1, i2: ri2 } = add_coordinates(&Coords::new(&c1, &c2, &d1, &d2), &Coords::new(&a1, &a2, &b1, &b2));

    let real_eq =
        prove::sum_equal(&(lr1.clone() + rr2.clone()), &(rr1.clone() + lr2.clone()))?;
    let zeq_real = z_intro(&lr1, &lr2, &rr1, &rr2, &real_eq)?;
    let imag_eq =
        prove::sum_equal(&(li1.clone() + ri2.clone()), &(ri1.clone() + li2.clone()))?;
    let zeq_imag = z_intro(&li1, &li2, &ri1, &ri2, &imag_eq)?;

    let t = and_intro(&zeq_real, &zeq_imag)?;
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

/// `ZEq(real(x*y), real(x)*real(y) - imag(x)*imag(y))` at the pairs.
///
/// The right side is `z_mul`'s formula at `(a, c)` and at `(b, d)`, with the
/// second difference written the way a pair writes a difference: `p - q` is
/// `(p_first + q_second, p_second + q_first)`. `mul_coordinates` already has
/// exactly those bounds, so this is one `sum_equal` at degree two, and what it
/// buys is the shape `z_mul_assoc`, `z_mul_comm` and `distrib` work on: the
/// regrouping of a product of three elements happens at the integers.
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
    let (ac_first, ac_second) = (
        p(&a1, &c1) + p(&a2, &c2),
        p(&a1, &c2) + p(&a2, &c1),
    );
    let (bd_first, bd_second) = (
        p(&b1, &d1) + p(&b2, &d2),
        p(&b1, &d2) + p(&b2, &d1),
    );
    let left = ac_first.clone() + bd_second.clone();
    let right = ac_second.clone() + bd_first.clone();

    let eq = prove::sum_equal(&(real_first.clone() + right.clone()), &(left.clone() + real_second.clone()))?;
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
/// The same reading on the other axis: three `z_mul`s, added and with the last
/// one subtracted by swapping its sides. One `sum_equal` at degree two, for the
/// same reason as the real axis.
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
    let (ad_first, ad_second) = (
        p(&a1, &d1) + p(&a2, &d2),
        p(&a1, &d2) + p(&a2, &d1),
    );
    let (bc_first, bc_second) = (
        p(&b1, &c1) + p(&b2, &c2),
        p(&b1, &c2) + p(&b2, &c1),
    );
    let (bd_first, bd_second) = (
        p(&b1, &d1) + p(&b2, &d2),
        p(&b1, &d2) + p(&b2, &d1),
    );
    let left = ad_first.clone() + bc_first.clone() + bd_second.clone();
    let right = ad_second.clone() + bc_second.clone() + bd_first.clone();

    let eq = prove::sum_equal(&(imag_first.clone() + right.clone()), &(left.clone() + imag_second.clone()))?;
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

/// `forall a1 a2 b1 b2 c1 c2 d1 d2. ZEq(Lr1, Lr2, Rr1, Rr2) and
/// ZEq(Li1, Li2, Ri1, Ri2)`: the product in `Z[w]` does not depend on the order.
///
/// `ac - bd` and `ca - db` are the same integer, and so are `ad + bc - bd` and
/// `cb + da - db`; each axis is one `sum_equal` at degree two, and no case split
/// is involved.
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

    let real_eq =
        prove::sum_equal(&(lr1.clone() + rr2.clone()), &(rr1.clone() + lr2.clone()))?;
    let zeq_real = z_intro(&lr1, &lr2, &rr1, &rr2, &real_eq)?;
    let imag_eq =
        prove::sum_equal(&(li1.clone() + ri2.clone()), &(ri1.clone() + li2.clone()))?;
    let zeq_imag = z_intro(&li1, &li2, &ri1, &ri2, &imag_eq)?;

    let t = and_intro(&zeq_real, &zeq_imag)?;
    let t = all_intro("d2", &t)?;
    let t = all_intro("d1", &t)?;
    let t = all_intro("c2", &t)?;
    let t = all_intro("c1", &t)?;
    let t = all_intro("b2", &t)?;
    let t = all_intro("b1", &t)?;
    let t = all_intro("a2", &t)?;
    all_intro("a1", &t)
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

/// `forall a1 a2 b1 b2 c1 c2 d1 d2. ZEq(R1, R2, S1, S2) and ZEq(W1, W2, T1, T2)`:
/// the conjugate of a product is the product of the conjugates.
///
/// `conj(x*y)` has the coordinates `((A + D, B + C), (D, C))` - the conjugate of
/// `(real, imag)` is `(real - imag, -imag)` - and `conj(x) * conj(y)` is
/// `z_mul` at the conjugates. Both are the same integer on each axis, which is one
/// `sum_equal` per axis: the identity is degree two in the eight coordinates, so
/// it stays well inside the prover's normal form where the degree-four
/// multiplicativity identity does not.
pub fn conj_is_multiplicative() -> Result<Thm, Error> {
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
    // The product `x*y` at the pairs: real `a*c - b*d`, w-part `a*d + b*c - b*d`.
    let (a, b, c, d) = (
        (a1.clone(), a2.clone()),
        (b1.clone(), b2.clone()),
        (c1.clone(), c2.clone()),
        (d1.clone(), d2.clone()),
    );
    let pair = |x: (&Expr, &Expr), y: (&Expr, &Expr)| -> (Expr, Expr) {
        (
            p(x.0, y.0) + p(x.1, y.1),
            p(x.0, y.1) + p(x.1, y.0),
        )
    };
    let ac = pair((&a.0, &a.1), (&c.0, &c.1));
    let bd = pair((&b.0, &b.1), (&d.0, &d.1));
    let ad = pair((&a.0, &a.1), (&d.0, &d.1));
    let bc = pair((&b.0, &b.1), (&c.0, &c.1));
    let real_first = ac.0.clone() + bd.1.clone();
    let real_second = ac.1.clone() + bd.0.clone();
    let imag_first = ad.0.clone() + bc.0.clone() + bd.1.clone();
    let imag_second = ad.1.clone() + bc.1.clone() + bd.0.clone();
    // `conj(x*y)` at the pairs: `(real - imag, -imag)`.
    let conj_first = real_first.clone() + imag_second.clone();
    let conj_second = real_second.clone() + imag_first.clone();
    let Coords { r1, r2, i1: w1, i2: w2 } = conj_product_coordinates(&Coords::new(&a1, &a2, &b1, &b2), &Coords::new(&c1, &c2, &d1, &d2));

    let real_eq = prove::sum_equal(&(conj_first.clone() + r2.clone()), &(r1.clone() + conj_second.clone()))?;
    let zeq_real = z_intro(&conj_first, &conj_second, &r1, &r2, &real_eq)?;
    // `-imag` is `imag`'s two sides swapped.
    let imag_eq = prove::sum_equal(&(imag_second.clone() + w2.clone()), &(w1.clone() + imag_first.clone()))?;
    let zeq_imag = z_intro(&imag_second, &imag_first, &w1, &w2, &imag_eq)?;

    let t = and_intro(&zeq_real, &zeq_imag)?;
    let t = all_intro("d2", &t)?;
    let t = all_intro("d1", &t)?;
    let t = all_intro("c2", &t)?;
    let t = all_intro("c1", &t)?;
    let t = all_intro("b2", &t)?;
    let t = all_intro("b1", &t)?;
    let t = all_intro("a2", &t)?;
    all_intro("a1", &t)
}

/// `forall a1 a2 b1 b2. ((ZEq(a1, a2, 0, 0) and ZEq(b1, b2, 0, 0)) -> False) ->
/// (ZEq(nx, ny, 0, 0) -> False)`: a nonzero element has a nonzero norm.
///
/// The contrapositive of `norm_zero_only_at_zero`, and with `norm_nonneg` the
/// whole of the norm's positivity: never negative, and zero only at zero. Nothing
/// is proved twice - the one `imp_elim` carries the whole zero direction, and the
/// rest is the two arrows the negation is.
pub fn norm_is_nonzero_of_not_zero() -> Result<Thm, Error> {
    let (a1, a2, b1, b2) = (
        Expr::var("a1"),
        Expr::var("a2"),
        Expr::var("b1"),
        Expr::var("b2"),
    );
    let zero = Expr::lit(0);
    let (nx, ny) = crate::z::norm_coordinates(&a1, &a2, &b1, &b2);
    let zeq_a = Prop::ZEq(a1.clone(), a2.clone(), zero.clone(), zero.clone());
    let zeq_b = Prop::ZEq(b1.clone(), b2.clone(), zero.clone(), zero.clone());
    let both = Prop::And(Box::new(zeq_a), Box::new(zeq_b));
    let element_is_zero = Prop::Imp(Box::new(both), Box::new(Prop::False));
    let norm_is_zero = Prop::ZEq(nx.clone(), ny.clone(), zero.clone(), zero.clone());

    let h_element = assume(element_is_zero.clone())?;
    let h_norm = assume(norm_is_zero.clone())?;
    let zero_direction = all_elim(
        &all_elim(
            &all_elim(&all_elim(&norm_zero_only_at_zero()?, &a1)?, &a2)?,
            &b1,
        )?,
        &b2,
    )?;
    let both_zero = imp_elim(&zero_direction, &h_norm)?;
    let absurd = imp_elim(&h_element, &both_zero)?;
    let t = imp_intro(&norm_is_zero, &absurd)?;
    let t = imp_intro(&element_is_zero, &t)?;
    let t = all_intro("b2", &t)?;
    let t = all_intro("b1", &t)?;
    let t = all_intro("a2", &t)?;
    all_intro("a1", &t)
}

/// `forall a1 a2 b1 b2. ZEq(nx, ny, 0, 0) -> (ZEq(a1, a2, 0, 0) and
/// ZEq(b1, b2, 0, 0))`: an element has norm zero only when both coordinates are
/// zero.
///
/// The hypothesis is `nx = ny`, and `eisenstein_norm_difference_free` reads that
/// as `second = first`. The rest is the same sign split `norm_nonneg` makes, and
/// in each case the norm's witness is an explicit sum of witnesses:
/// `k1 + m` where `k1` is `square_nonneg`'s and `m` the order's, or
/// `k1 + (k2 + m)` with one witness per coordinate. The norm being zero makes
/// that sum zero, `zero_sum_at` splits it, and each piece zero is one pair
/// product being zero - which `zorder::z_mul_eq_zero` turns into a factor.
///
/// In the `u*v >= 0` case the product gives one coordinate zero and the square
/// `(u - v)` gives `u = v`, so both are zero; in the other case each coordinate
/// comes out of its own square and the product is not needed.
pub fn norm_zero_only_at_zero() -> Result<Thm, Error> {
    let (a1, a2, b1, b2) = (
        Expr::var("a1"),
        Expr::var("a2"),
        Expr::var("b1"),
        Expr::var("b2"),
    );
    let zero = Expr::lit(0);
    let (nx, ny) = crate::z::norm_coordinates(&a1, &a2, &b1, &b2);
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
    let second_a = square_second.clone() + product_second.clone();
    let first = square_first.clone() + product_first.clone();
    let zeq_a = Prop::ZEq(a1.clone(), a2.clone(), zero.clone(), zero.clone());
    let zeq_b = Prop::ZEq(b1.clone(), b2.clone(), zero.clone(), zero.clone());
    let both = Prop::And(Box::new(zeq_a.clone()), Box::new(zeq_b.clone()));
    let hyp = Prop::ZEq(nx.clone(), ny.clone(), zero.clone(), zero.clone());

    // `ZEq(x, y, 0, 0)` from the plain equation `x = y`.
    let zeq_of = |x: &Expr, y: &Expr, eq: &Thm| -> Result<Thm, Error> {
        let bridge = peano::chain(&[
            peano::add_zero_at(x)?,
            eq.clone(),
            sym(&zero_add_ax(y)?)?,
        ])?;
        z_intro(x, y, &zero, &zero, &bridge)
    };
    // The disjunction a pair product being zero gives, and the same disjunction
    // where both sides are the same pair (a square).
    let product_split = |x1: &Expr, x2: &Expr, y1: &Expr, y2: &Expr, h: &Thm| -> Result<Thm, Error> {
        let lemma = all_elim(
            &all_elim(&all_elim(&all_elim(&crate::zorder::z_mul_eq_zero()?, x1)?, x2)?, y1)?,
            y2,
        )?;
        imp_elim(&lemma, h)
    };

    let body = {
        let h = assume(hyp.clone())?;
        let eq_nx_ny = peano::chain(&[
            sym(&peano::add_zero_at(&nx)?)?,
            z_elim(&h)?,
            zero_add_ax(&ny)?,
        ])?;
        let diff = z_elim(&eisenstein_norm_difference_free(&a1, &a2, &b1, &b2)?)?;
        let lhs = add_congr(&eq_nx_ny, &refl(&second_a)?)?;
        let ny_second = peano::chain(&[sym(&lhs)?, diff])?;
        let second_ny = peano::chain(&[peano::add_comm_at(&second_a, &ny)?, ny_second])?;
        let second_first =
            imp_elim(&peano::add_cancel_at(&second_a, &first, &ny)?, &second_ny)?;

        // The zero of the norm's witness: `left + k = right` with `left = right`.
        let witness_is_zero =
            |k: &Expr, left: &Expr, left_is_right: &Thm, sum: &Thm| -> Result<Thm, Error> {
                let sk = peano::chain(&[sum.clone(), sym(left_is_right)?])?;
                let sk0 = peano::chain(&[sk, sym(&peano::add_zero_at(left)?)?])?;
                let as_cancel = peano::chain(&[
                    sym(&peano::add_comm_at(left, k)?)?,
                    sk0,
                    peano::add_comm_at(left, &zero)?,
                ])?;
                imp_elim(&peano::add_cancel_at(k, &zero, left)?, &as_cancel)
            };

        let split =
            all_elim(&all_elim(&total::le_total()?, &product_second)?, &product_first)?;

        // `u*v >= 0`: the norm is `(u-v)^2 + u*v`, and its witness is `k1 + m`.
        let up = {
            let over = Prop::Exists(
                "k".to_string(),
                Box::new(Prop::Eq(
                    product_second.clone() + Expr::var("k"),
                    product_first.clone(),
                )),
            );
            let m = Expr::var("m0");
            let h_m = assume(Prop::Eq(
                product_second.clone() + m.clone(),
                product_first.clone(),
            ))?;
            let k1 = Expr::var("k1");
            let sq_body = Prop::Le(square_second.clone(), square_first.clone(), k1.clone());
            let sq_exists = all_elim(&all_elim(&square_nonneg()?, &d1)?, &d2)?;
            let inner = {
                let h_sq = assume(sq_body.clone())?;
                let sq = le_elim(&h_sq)?;
                let k = k1.clone() + m.clone();
                let sum = peano::chain(&[
                    prove::sum_equal(
                        &(second_a.clone() + k.clone()),
                        &((square_second.clone() + k1.clone())
                            + (product_second.clone() + m.clone())),
                    )?,
                    add_congr(&sq, &h_m)?,
                ])?;
                        let k_zero = witness_is_zero(&k, &second_a, &second_first, &sum)?;
                let k1_zero = imp_elim(&peano::zero_sum_at(&k1, &m)?, &k_zero)?;
                let m_first = sym(&peano::chain(&[
                    sym(&k_zero)?,
                    peano::add_comm_at(&k1, &m)?,
                ])?)?; // m + k1 = 0
                let m_zero = imp_elim(&peano::zero_sum_at(&m, &k1)?, &m_first)?;

                // `(u - v)` squared is zero, so `u = v`.
                let square_eq = peano::chain(&[
                    sym(&sq)?,
                    add_congr(&refl(&square_second)?, &k1_zero)?,
                    peano::add_zero_at(&square_second)?,
                ])?;
                let zeq_sq = zeq_of(&square_first, &square_second, &square_eq)?;
                let disj_sq = product_split(&d1, &d2, &d1, &d2, &zeq_sq)?;
                let u_eq_v = {
                    let branch = |h_pair: &Thm| -> Result<Thm, Error> {
                        let d_eq = peano::chain(&[
                            sym(&peano::add_zero_at(&d1)?)?,
                            z_elim(h_pair)?,
                            zero_add_ax(&d2)?,
                        ])?;
                        let eq = peano::chain(&[d_eq, peano::add_comm_at(&a2, &b1)?])?;
                        z_intro(&a1, &a2, &b1, &b2, &eq)
                    };
                    let left = {
                        let assumed = assume(Prop::ZEq(
                            d1.clone(),
                            d2.clone(),
                            zero.clone(),
                            zero.clone(),
                        ))?;
                        let reached = branch(&assumed)?;
                        imp_intro(
                            &Prop::ZEq(d1.clone(), d2.clone(), zero.clone(), zero.clone()),
                            &reached,
                        )?
                    };
                    let right = {
                        let assumed = assume(Prop::ZEq(
                            d1.clone(),
                            d2.clone(),
                            zero.clone(),
                            zero.clone(),
                        ))?;
                        let reached = branch(&assumed)?;
                        imp_intro(
                            &Prop::ZEq(d1.clone(), d2.clone(), zero.clone(), zero.clone()),
                            &reached,
                        )?
                    };
                    or_elim(&disj_sq, &left, &right)?
                };

                        // `u*v = 0`, so one coordinate is zero, and `u = v` makes both.
                let product_eq = peano::chain(&[
                    sym(&h_m)?,
                    add_congr(&refl(&product_second)?, &m_zero)?,
                    peano::add_zero_at(&product_second)?,
                ])?;
                let zeq_p = zeq_of(&product_first, &product_second, &product_eq)?;
                let disj_p = product_split(&a1, &a2, &b1, &b2, &zeq_p)?;
                let u_branch = {
                    let assumed = assume(zeq_a.clone())?;
                    let v_is_zero = crate::z::z_trans(&crate::z::z_sym(&u_eq_v)?, &assumed)?;
                    let t = and_intro(&assumed, &v_is_zero)?;
                    imp_intro(&zeq_a, &t)?
                };
                let v_branch = {
                    let assumed = assume(zeq_b.clone())?;
                    let u_is_zero = crate::z::z_trans(&u_eq_v, &assumed)?;
                    let t = and_intro(&u_is_zero, &assumed)?;
                    imp_intro(&zeq_b, &t)?
                };
                let t = or_elim(&disj_p, &u_branch, &v_branch)?;
                exists_elim(&sq_exists, "k1", &t)?
            };
            let opened = exists_elim(&assume(over.clone())?, "m0", &inner)?;
            imp_intro(&over, &opened)?
        };

        // `u*v <= 0`: the norm is `u^2 + v^2 + (-(u*v))`, three squares' worth,
        // and its witness is `k1 + (k2 + m)`.
        let down = {
            let over = Prop::Exists(
                "k".to_string(),
                Box::new(Prop::Eq(
                    product_first.clone() + Expr::var("k"),
                    product_second.clone(),
                )),
            );
            let m = Expr::var("m0");
            let h_m = assume(Prop::Eq(
                product_first.clone() + m.clone(),
                product_second.clone(),
            ))?;
            let k1 = Expr::var("k1");
            let k2 = Expr::var("k2");
            let u_body = Prop::Le(u_cross.clone(), u_square.clone(), k1.clone());
            let v_body = Prop::Le(v_cross.clone(), v_square.clone(), k2.clone());
            let u_exists = all_elim(&all_elim(&square_nonneg()?, &a1)?, &a2)?;
            let v_exists = all_elim(&all_elim(&square_nonneg()?, &b1)?, &b2)?;
            let under_v = {
                let h_v = assume(v_body.clone())?;
                let k = k1.clone() + (k2.clone() + m.clone());
                let sum = peano::chain(&[
                    prove::sum_equal(
                        &(ny.clone() + k.clone()),
                        &((u_cross.clone() + k1.clone())
                            + ((v_cross.clone() + k2.clone())
                                + (product_first.clone() + m.clone()))),
                    )?,
                    add_congr(
                        &le_elim(&assume(u_body.clone())?)?,
                        &add_congr(&le_elim(&h_v)?, &h_m)?,
                    )?,
                    prove::sum_equal(
                        &(u_square.clone() + (v_square.clone() + product_second.clone())),
                        &nx,
                    )?,
                ])?;
                let ny_is_nx = sym(&eq_nx_ny)?;
                let k_zero = witness_is_zero(&k, &ny, &ny_is_nx, &sum)?;
                let k1_zero = imp_elim(&peano::zero_sum_at(&k1, &(k2.clone() + m.clone()))?, &k_zero)?;
                let k2m_first = sym(&peano::chain(&[
                    sym(&k_zero)?,
                    peano::add_comm_at(&k1, &(k2.clone() + m.clone()))?,
                ])?)?; // (k2 + m) + k1 = 0
                let k2m_zero = imp_elim(
                    &peano::zero_sum_at(&(k2.clone() + m.clone()), &k1)?,
                    &k2m_first,
                )?;
                let k2_zero = imp_elim(&peano::zero_sum_at(&k2, &m)?, &k2m_zero)?;

                // Each coordinate is zero out of its own square.
                let coordinate_zero = |cross: &Expr, square: &Expr, k: &Expr, k_is_zero: &Thm, x1: &Expr, x2: &Expr| -> Result<Thm, Error> {
                    let eq = peano::chain(&[
                        sym(&le_elim(&assume(Prop::Le(cross.clone(), square.clone(), k.clone()))?)?)?,
                        add_congr(&refl(cross)?, k_is_zero)?,
                        peano::add_zero_at(cross)?,
                    ])?;
                    let zeq = zeq_of(square, cross, &eq)?;
                    let disj = product_split(x1, x2, x1, x2, &zeq)?;
                    let target = Prop::ZEq(x1.clone(), x2.clone(), zero.clone(), zero.clone());
                    let left = imp_intro(&target, &assume(target.clone())?)?;
                    let right = imp_intro(&target, &assume(target.clone())?)?;
                    or_elim(&disj, &left, &right)
                };
                let u_is_zero = coordinate_zero(&u_cross, &u_square, &k1, &k1_zero, &a1, &a2)?;
                let v_is_zero = coordinate_zero(&v_cross, &v_square, &k2, &k2_zero, &b1, &b2)?;
                let t = and_intro(&u_is_zero, &v_is_zero)?;
                exists_elim(&v_exists, "k2", &t)?
            };
            let after_v = exists_elim(&u_exists, "k1", &under_v)?;
            let opened = exists_elim(&assume(over.clone())?, "m0", &after_v)?;
            imp_intro(&over, &opened)?
        };

        let t = or_elim(&split, &up, &down)?;
        debug_assert_eq!(*t.concl(), both, "the zero direction proves what it names");
        imp_intro(&hyp, &t)?
    };

    let t = all_intro("b2", &body)?;
    let t = all_intro("b1", &t)?;
    let t = all_intro("a2", &t)?;
    all_intro("a1", &t)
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

/// One axis of an element equality, as `ZEq(left_first, left_second,
/// right_first, right_second)`.
///
/// The kernel states an integer equality as `a + d = c + b`. Each of the four
/// polynomials has its numerals put away first, and then the two sides of the
/// equation are the same sum of monomials, which is `sum_equal`.
pub(crate) fn axis_equal(left: (&Expr, &Expr), right: (&Expr, &Expr)) -> Result<Thm, Error> {
    let (left_first, left_first_proof) = reduce_numerals(left.0)?;
    let (left_second, left_second_proof) = reduce_numerals(left.1)?;
    let (right_first, right_first_proof) = reduce_numerals(right.0)?;
    let (right_second, right_second_proof) = reduce_numerals(right.1)?;
    let start = add_congr(&left_first_proof, &right_second_proof)?;
    let middle = prove::sum_equal(
        &(left_first + right_second),
        &(right_first + left_second),
    )?;
    let end = sym(&add_congr(&right_first_proof, &left_second_proof)?)?;
    let eq = crate::kernel::trans(&crate::kernel::trans(&start, &middle)?, &end)?;
    z_intro(left.0, left.1, right.0, right.1, &eq)
}

/// `x = y` in `Z[w]`, from the two axes.
pub(crate) fn element_intro(left: &Coords, right: &Coords) -> Result<Thm, Error> {
    let real = axis_equal((&left.r1, &left.r2), (&right.r1, &right.r2))?;
    let imag = axis_equal((&left.i1, &left.i2), (&right.i1, &right.i2))?;
    let t = and_intro(&real, &imag)?;
    if *t.concl() != element_eq(left, right) {
        return Err(Error::Mismatch(
            "element_intro: the pair of axes is not the equality it is named",
        ));
    }
    Ok(t)
}

/// A theorem instantiated at one term per binder, outermost first.
fn eliminate(t: &Thm, args: &[Expr]) -> Result<Thm, Error> {
    let mut out = t.clone();
    for arg in args {
        out = crate::kernel::all_elim(&out, arg)?;
    }
    Ok(out)
}

/// `forall x y z. (x + y)*z = x*z + y*z`, as a scheme.
///
/// The law is proved once at variables and instantiated by `all_elim` afterwards,
/// and here that is not a convenience: the identity is a polynomial of degree two,
/// and at a term that is itself a product it is degree three or four, which is a
/// normal form `ring` may refuse. A caller that instantiates the scheme pays
/// nothing for the terms it passes.
fn distrib_right_all() -> Result<Thm, Error> {
    let (x, y, z) = (named(&X_NAMES), named(&Y_NAMES), named(&Z_NAMES));
    let sum = add_coordinates(&x, &y);
    let left = mul_coordinates(&sum, &z);
    let right = add_coordinates(&mul_coordinates(&x, &z), &mul_coordinates(&y, &z));
    let mut t = element_intro(&left, &right)?;
    for name in X_NAMES.iter().chain(Y_NAMES.iter()).chain(Z_NAMES.iter()).rev() {
        t = all_intro(name, &t)?;
    }
    Ok(t)
}

/// `(x + y)*z = x*z + y*z` at three given elements.
fn distrib_right_at(x: &Coords, y: &Coords, z: &Coords) -> Result<Thm, Error> {
    eliminate(
        &distrib_right_all()?,
        &[
            x.r1.clone(), x.r2.clone(), x.i1.clone(), x.i2.clone(),
            y.r1.clone(), y.r2.clone(), y.i1.clone(), y.i2.clone(),
            z.r1.clone(), z.r2.clone(), z.i1.clone(), z.i2.clone(),
        ],
    )
}

/// `x*(y + z) = x*y + x*z` in `Z[w]`: the product distributes over a sum on its
/// right.
///
/// This is the law the tree did not have: `z_mul_distrib` distributes at the
/// integers, `peano::distrib` at the naturals, and the element had no addition
/// at all until `add_coordinates` named one. Both sides are the same sum of
/// eight products per axis, so no induction is involved.
pub(crate) fn mul_distrib_over_add(x: &Coords, y: &Coords, z: &Coords) -> Result<Thm, Error> {
    let sum = add_coordinates(y, z);
    let left = mul_coordinates(x, &sum);
    let right = add_coordinates(&mul_coordinates(x, y), &mul_coordinates(x, z));
    element_intro(&left, &right)
}

/// `(x + y)*z = x*z + y*z` in `Z[w]`: the product distributes over a sum on its
/// left.
///
/// The other argument, and the one an induction over a coordinate needs: a
/// coordinate grows by one element at a time, so the step always has a sum on
/// the left of a product.
pub(crate) fn mul_distrib_right_over_add(x: &Coords, y: &Coords, z: &Coords) -> Result<Thm, Error> {
    let sum = add_coordinates(x, y);
    let left = mul_coordinates(&sum, z);
    let right = add_coordinates(&mul_coordinates(x, z), &mul_coordinates(y, z));
    element_intro(&left, &right)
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

/// `(x*y)*z = x*(y*z)` when `x` is one of the four unit coordinates and `y`, `z`
/// are any elements.
///
/// This is the base of the induction below: `x` is a literal, so both sides are
/// polynomials of degree two in the eight coordinates of `y` and `z`, and the
/// two axes are one `sum_equal` each. Nothing is assumed and no case is split:
/// the eight triples a trilinear argument checks are these four, with `y` and
/// `z` still general, and the induction carries the rest.
pub(crate) fn mul_is_associative_at_a_unit(index: usize) -> Result<Thm, Error> {
    let x = unit(index);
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
    let y = Coords::new(&c1, &c2, &d1, &d2);
    let z = Coords::new(&e1, &e2, &f1, &f2);
    let left = mul_coordinates(&mul_coordinates(&x, &y), &z);
    let right = mul_coordinates(&x, &mul_coordinates(&y, &z));
    let t = element_intro(&left, &right)?;
    let t = all_intro("f2", &t)?;
    let t = all_intro("f1", &t)?;
    let t = all_intro("e2", &t)?;
    let t = all_intro("e1", &t)?;
    let t = all_intro("d2", &t)?;
    let t = all_intro("d1", &t)?;
    let t = all_intro("c2", &t)?;
    all_intro("c1", &t)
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
        (
            "eisenstein_norm_difference_free",
            eisenstein_norm_difference_free(&a1, &a2, &b1, &b2)?,
        ),
        ("norm_nat_shape", norm_nat_shape()?),
        ("square_nonneg", square_nonneg()?),
        ("norm_nonneg", norm_nonneg()?),
        ("norm_is_nat", norm_is_nat()?),
        ("add_is_commutative", add_is_commutative()?),
        ("mul_real_is_associative", mul_real_is_associative()?),
        (
            "mul_real_is_the_integer_difference",
            mul_real_is_the_integer_difference()?,
        ),
        ("mul_imag_is_the_integer_sum", mul_imag_is_the_integer_sum()?),
        ("mul_is_commutative", mul_is_commutative()?),
        ("conj_is_multiplicative", conj_is_multiplicative()?),
        ("norm_is_nonzero_of_not_zero", norm_is_nonzero_of_not_zero()?),
        ("norm_zero_only_at_zero", norm_zero_only_at_zero()?),
        ("norm_is_zero_at_zero", norm_is_zero_at_zero()?),
        ("norm_nat_total", norm_nat_total()?),
        ("norm_nat_swap", norm_nat_swap()?),
        ("norm_nat_distance", norm_nat_distance()?),
        ("norm_nat_unique", norm_nat_unique()?),
        ("mul_distrib_over_add", mul_distrib_over_add(&coords("a"), &coords("c"), &coords("e"))?),
        (
            "mul_distrib_right_over_add",
            mul_distrib_right_over_add(&coords("a"), &coords("c"), &coords("e"))?,
        ),
        ("mul_is_associative_at_a_unit", mul_is_associative_at_a_unit(0)?),
        ("distrib_right_all", distrib_right_all()?),
        (
            "distrib_right_at",
            distrib_right_at(&named(&X_NAMES), &named(&Y_NAMES), &named(&Z_NAMES))?,
        ),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_product_distributes_over_a_sum_of_elements() {
        let (a1, a2, b1, b2) = (Expr::var("a1"), Expr::var("a2"), Expr::var("b1"), Expr::var("b2"));
        let (c1, c2, d1, d2) = (Expr::var("c1"), Expr::var("c2"), Expr::var("d1"), Expr::var("d2"));
        let (e1, e2, f1, f2) = (Expr::var("e1"), Expr::var("e2"), Expr::var("f1"), Expr::var("f2"));
        let x = Coords::new(&a1, &a2, &b1, &b2);
        let y = Coords::new(&c1, &c2, &d1, &d2);
        let z = Coords::new(&e1, &e2, &f1, &f2);
        let right = mul_distrib_over_add(&x, &y, &z).expect("the product distributes on the right");
        assert!(right.hyps().is_empty(), "right distribution carries no hypothesis");
        println!("mul_distrib_over_add kernel_steps={}", right.steps());
        println!("mul_distrib_over_add {}", crate::peano::show(right.concl()));
        let left = mul_distrib_right_over_add(&x, &y, &z).expect("the product distributes on the left");
        assert!(left.hyps().is_empty(), "left distribution carries no hypothesis");
        println!("mul_distrib_right_over_add kernel_steps={}", left.steps());
        println!("mul_distrib_right_over_add {}", crate::peano::show(left.concl()));
    }

    #[test]
    fn a_product_is_associative_at_each_of_the_four_unit_coordinates() {
        for index in 0..4 {
            let t = mul_is_associative_at_a_unit(index).expect("the unit case builds");
            assert!(t.hyps().is_empty(), "a unit case carries no hypothesis");
            println!("mul_is_associative_at_a_unit[{index}] kernel_steps={}", t.steps());
            println!("mul_is_associative_at_a_unit[{index}] {}", crate::peano::show(t.concl()));
        }
    }

    #[test]
    fn the_two_shapes_of_the_norm_are_the_same_number() {
        let t = norm_nat_shape().expect("the two shapes agree");
        assert!(t.hyps().is_empty(), "the identity carries no hypothesis");
        println!("norm_nat_shape {}", crate::peano::show(t.concl()));
        println!("norm_nat_shape kernel_steps={}", t.steps());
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
    fn the_norm_is_the_square_of_the_difference_plus_the_product() {
        let (a1, a2, b1, b2) = (
            Expr::var("a1"),
            Expr::var("a2"),
            Expr::var("b1"),
            Expr::var("b2"),
        );
        let t = eisenstein_norm_difference_free(&a1, &a2, &b1, &b2).expect("the identity builds");
        assert!(t.hyps().is_empty(), "the identity carries no hypothesis");
        println!("eisenstein_norm_difference_free {}", crate::peano::show(t.concl()));
        println!("eisenstein_norm_difference_free kernel_steps={}", t.steps());
    }

    #[test]
    fn the_square_of_an_integer_is_not_negative() {
        let t = square_nonneg().expect("the square lemma builds");
        assert!(t.hyps().is_empty(), "the square lemma carries no hypothesis");
        println!("square_nonneg {}", crate::peano::show(t.concl()));
        println!("square_nonneg kernel_steps={}", t.steps());
    }


    #[test]
    fn addition_in_z_omega_does_not_depend_on_the_order() {
        let t = add_is_commutative().expect("addition commutativity builds");
        assert!(t.hyps().is_empty(), "addition commutativity carries no hypothesis");
        println!("add_is_commutative {}", crate::peano::show(t.concl()));
        println!("add_is_commutative kernel_steps={}", t.steps());
    }

    #[test]
    fn a_coordinate_of_a_product_is_an_integer_expression() {
        let real = mul_real_is_the_integer_difference().expect("the real axis builds");
        assert!(real.hyps().is_empty(), "the real axis carries no hypothesis");
        println!("mul_real_is_the_integer_difference {}", crate::peano::show(real.concl()));
        println!("mul_real_is_the_integer_difference kernel_steps={}", real.steps());
        let imag = mul_imag_is_the_integer_sum().expect("the imaginary axis builds");
        assert!(imag.hyps().is_empty(), "the imaginary axis carries no hypothesis");
        println!("mul_imag_is_the_integer_sum {}", crate::peano::show(imag.concl()));
        println!("mul_imag_is_the_integer_sum kernel_steps={}", imag.steps());
    }

    #[test]
    fn the_real_coordinate_of_a_product_is_associative() {
        let t = mul_real_is_associative().expect("the real axis builds");
        assert!(t.hyps().is_empty(), "the real axis carries no hypothesis");
        println!("mul_real_is_associative kernel_steps={}", t.steps());
        println!("mul_real_is_associative {}", crate::peano::show(t.concl()));
    }

    #[test]
    fn the_product_does_not_depend_on_the_order() {
        let t = mul_is_commutative().expect("commutativity builds");
        assert!(t.hyps().is_empty(), "commutativity carries no hypothesis");
        println!("mul_is_commutative {}", crate::peano::show(t.concl()));
        println!("mul_is_commutative kernel_steps={}", t.steps());
    }

    #[test]
    fn the_conjugate_of_a_product_is_the_product_of_conjugates() {
        let t = conj_is_multiplicative().expect("the conjugate lemma builds");
        assert!(t.hyps().is_empty(), "the conjugate lemma carries no hypothesis");
        println!("conj_is_multiplicative {}", crate::peano::show(t.concl()));
        println!("conj_is_multiplicative kernel_steps={}", t.steps());
    }

    #[test]
    fn a_nonzero_element_has_a_nonzero_norm() {
        let t = norm_is_nonzero_of_not_zero().expect("the positivity statement builds");
        assert!(t.hyps().is_empty(), "the positivity statement carries no hypothesis");
        println!("norm_is_nonzero_of_not_zero {}", crate::peano::show(t.concl()));
        println!("norm_is_nonzero_of_not_zero kernel_steps={}", t.steps());
    }

    #[test]
    fn only_a_zero_element_has_zero_norm() {
        let t = norm_zero_only_at_zero().expect("the zero direction builds");
        assert!(t.hyps().is_empty(), "the zero direction carries no hypothesis");
        println!("norm_zero_only_at_zero {}", crate::peano::show(t.concl()));
        println!("norm_zero_only_at_zero kernel_steps={}", t.steps());
    }

    #[test]
    fn a_zero_element_has_zero_norm() {
        let t = norm_is_zero_at_zero().expect("the zero direction builds");
        assert!(t.hyps().is_empty(), "the zero direction carries no hypothesis");
        println!("norm_is_zero_at_zero {}", crate::peano::show(t.concl()));
        println!("norm_is_zero_at_zero kernel_steps={}", t.steps());
    }

    #[test]
    fn the_norm_is_not_negative() {
        let t = norm_nonneg().expect("the norm is not negative");
        assert!(t.hyps().is_empty(), "nonnegativity carries no hypothesis");
        println!("norm_nonneg {}", crate::peano::show(t.concl()));
        println!("norm_nonneg kernel_steps={}", t.steps());
    }

    #[test]
    fn the_norm_has_a_natural_value() {
        let t = norm_is_nat().expect("the value is a natural number");
        assert!(t.hyps().is_empty(), "the natural value carries no hypothesis");
        println!("norm_is_nat {}", crate::peano::show(t.concl()));
        println!("norm_is_nat kernel_steps={}", t.steps());
    }
}
