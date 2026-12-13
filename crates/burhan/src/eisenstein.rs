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
    sym, z_intro, zero_add_ax, Error, Expr, Prop, Thm,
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

#[cfg(test)]
mod tests {
    use super::*;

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
