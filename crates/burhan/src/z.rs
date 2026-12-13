//! Integers as pairs of naturals.
//!
//! `a - b` is the pair `(a, b)`, and two pairs are the same integer exactly when
//! `a + d = c + b`. The kernel owns that meaning (`Prop::ZEq` with `z_intro` and
//! `z_elim`); this module is the arithmetic on top of it, and every step here is
//! a lemma the kernel already proves.
//!
//! What is here: reflexivity, symmetry, addition of two integers, and
//! transitivity - so two integer equalities compose. `z_trans` is what
//! cancellation was proved for: `x + d = y + d  |-  x = y` is an induction
//! whose statement is an implication, the kernel can state one (`Prop::Imp`,
//! `imp_intro`, `imp_elim`), and `peano::add_cancel` proves it. The rest of the
//! composition is `+`'s own laws: associativity and commutativity carry
//! `(a + f) + d` and `(e + b) + d` out of the two premises, and cancellation
//! drops the `d`.

use crate::kernel::{
    Error,
    Expr,
    Prop,
    Thm,
    add_congr,
    and_intro,
    assume,
    imp_elim,
    imp_intro,
    lit_ne,
    refl,
    sym,
    z_elim,
    z_intro,
    zero_add_ax,
};
use crate::peano;

/// The four terms of an integer equality.
fn parts(t: &Thm) -> Result<(Expr, Expr, Expr, Expr), Error> {
    match t.concl() {
        Prop::ZEq(a, b, c, d) => Ok((a.clone(), b.clone(), c.clone(), d.clone())),
        _ => Err(Error::Shape("expected an equality of two integers")),
    }
}

/// `ZEq(a, b, a, b)`: a pair is the integer it is.
pub fn z_refl(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    let eq = refl(&(a.clone() + b.clone()))?; // a + b = a + b
    z_intro(a, b, a, b, &eq)
}

/// `ZEq(a, b, c, d)  |-  ZEq(c, d, a, b)`: the same integer equality, reversed.
pub fn z_sym(t: &Thm) -> Result<Thm, Error> {
    let (a, b, c, d) = parts(t)?;
    let eq = z_elim(t)?; // a + d = c + b
    let eq = sym(&eq)?; // c + b = a + d
    z_intro(&c, &d, &a, &b, &eq)
}

/// `ZEq(a + c, b + d, c + a, d + b)`: the sum of two integers does not depend on
/// the order they are written in.
///
/// An integer is the pair `(x, y)` for `x - y`, and the sum of two of them is
/// the pair whose sides are added: `(a, b) + (c, d) = (a + c, b + d)`. Writing
/// the same sum the other way round is `(c + a, d + b)`, and the two pairs are
/// the same integer because both sides of `z_intro`'s equation are the same
/// natural number: `+` commutes twice, once inside each sum.
pub fn z_add_comm(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let (ac, bd) = (a.clone() + c.clone(), b.clone() + d.clone());
    let eq = peano::chain(&[
        add_congr(&refl(&ac)?, &peano::add_comm_at(d, b)?)?, // (a+c)+(d+b) = (a+c)+(b+d)
        add_congr(&peano::add_comm_at(a, c)?, &refl(&bd)?)?, //              = (c+a)+(b+d)
    ])?;
    z_intro(&ac, &bd, &(c.clone() + a.clone()), &(d.clone() + b.clone()), &eq)
}

/// `ZEq((a+c)+e, (b+d)+f, a+(c+e), b+(d+f))`: adding three integers does not
/// depend on how the sum is bracketed.
///
/// The two bracketings are the same integer because both sides of `z_intro`'s
/// equation are the same natural number: `(a+c)+e` and `a+(c+e)` are equal by
/// associativity, and so are `(b+d)+f` and `b+(d+f)`. The chain carries the left
/// side up to `a + (c + (e + ...))`, where the only thing left to do is `+`'s
/// own associativity on each coordinate.
pub fn z_add_assoc(a: &Expr, b: &Expr, c: &Expr, d: &Expr, e: &Expr, f: &Expr) -> Result<Thm, Error> {
    let (ac, bd) = (a.clone() + c.clone(), b.clone() + d.clone());
    let (ace, bdf) = (ac.clone() + e.clone(), bd.clone() + f.clone());
    let (c_e, d_f) = (c.clone() + e.clone(), d.clone() + f.clone());
    let (b_df, bd_f) = (b.clone() + d_f.clone(), bd.clone() + f.clone());
    let inner = e.clone() + b_df.clone(); // e + (b + (d + f))
    let steps = [
        // ((a+c)+e) + (b+(d+f)) = (a+c) + (e + (b+(d+f)))
        peano::add_assoc_at(&ac, e, &b_df)?,
        // (a+c) + (...) = a + (c + (...))
        peano::add_assoc_at(a, &c.clone(), &inner)?,
        // inside: e + (b+(d+f)) = e + ((b+d)+f)
        add_congr(
            &refl(a)?,
            &add_congr(
                &refl(&c.clone())?,
                &add_congr(&refl(&e.clone())?, &sym(&peano::add_assoc_at(&b.clone(), &d.clone(), &f.clone())?)?)?,
            )?,
        )?,
        // a + (c + (e + Y)) = a + ((c+e) + Y)
        add_congr(&refl(a)?, &sym(&peano::add_assoc_at(&c.clone(), &e.clone(), &bd_f)?)?)?,
        // a + ((c+e) + Y) = (a+(c+e)) + Y
        sym(&peano::add_assoc_at(a, &c_e, &bd_f)?)?,
    ];
    let eq = peano::chain(&steps)?;
    z_intro(&ace, &bdf, &(a.clone() + c_e), &(b.clone() + d_f), &eq)
}

/// `ZEq(a+c, b+d, e+c, f+d)  |-  ZEq(a, b, e, f)`: an integer cancels out of a
/// sum.
///
/// The hypothesis is `(a+c) + (f+d) = (e+c) + (b+d)`, and `add4_at` interchanges
/// each side into the shape `(a+f) + (c+d)`, which is the shape `add_cancel_at`
/// needs. Dropping the `c+d` leaves `a + f = e + b`, which is `ZEq(a, b, e, f)`.
pub fn z_cancel_right(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
    e: &Expr,
    f: &Expr,
) -> Result<Thm, Error> {
    let (ac, bd) = (a.clone() + c.clone(), b.clone() + d.clone());
    let (ec, fd) = (e.clone() + c.clone(), f.clone() + d.clone());
    let hyp = Prop::ZEq(ac, bd, ec, fd);
    let h = assume(hyp.clone())?;
    let eq = z_elim(&h)?; // (a+c)+(f+d) = (e+c)+(b+d)
    let left = peano::add4_at(a, c, f, d)?; // (a+c)+(f+d) = (a+f)+(c+d)
    let right = peano::add4_at(e, c, b, d)?; // (e+c)+(b+d) = (e+b)+(c+d)
    let to = peano::chain(&[sym(&left)?, eq, right])?; // (a+f)+(c+d) = (e+b)+(c+d)
    let (af, eb, cd) = (a.clone() + f.clone(), e.clone() + b.clone(), c.clone() + d.clone());
    let cancel = peano::add_cancel_at(&af, &eb, &cd)?;
    let wanted = imp_elim(&cancel, &to)?; // a + f = e + b
    let z = z_intro(a, b, e, f, &wanted)?;
    imp_intro(&hyp, &z)
}

/// `ZEq(a, 0, c, 0)  |-  a = c`: writing a natural as an integer loses nothing.
///
/// The integer `n` is the pair `(n, 0)`, so `ZEq(a, 0, c, 0)` is
/// `a + 0 = c + 0`, and `+`'s own zero clause gives `a = c` from it. No axiom and
/// no induction.
pub fn z_injective(a: &Expr, c: &Expr) -> Result<Thm, Error> {
    let zero = Expr::lit(0);
    let hyp = Prop::ZEq(a.clone(), zero.clone(), c.clone(), zero.clone());
    let h = assume(hyp.clone())?;
    let eq = z_elim(&h)?; // a + 0 = c + 0
    let left = peano::add_zero_at(a)?; // a + 0 = a
    let right = peano::add_zero_at(c)?; // c + 0 = c
    let to = peano::chain(&[sym(&left)?, eq, right])?; // a = c
    imp_intro(&hyp, &to)
}

/// `ZEq(1, 2, 0, 0)  |-  False`: the integer `1 - 2` is not the integer `0 - 0`.
///
/// The two integers differ in what `ZEq` says they mean: `1 + 0 = 0 + 2`. `+`'s
/// zero clause gives `1 = 2` from that, and `lit_ne` refuses it, so the pair
/// `(1, 2)` is not the integer `(0, 0)`. No axiom beyond the two the kernel
/// already lists, and no induction.
pub fn z_distinct() -> Result<Thm, Error> {
    let (one, two, zero) = (Expr::lit(1), Expr::lit(2), Expr::lit(0));
    let hyp = Prop::ZEq(one.clone(), two.clone(), zero.clone(), zero.clone());
    let h = assume(hyp.clone())?;
    let eq = z_elim(&h)?; // 1 + 0 = 0 + 2
    let left = peano::add_zero_at(&one)?; // 1 + 0 = 1
    let right = zero_add_ax(&two)?; // 0 + 2 = 2
    let same = peano::chain(&[sym(&left)?, eq, right])?; // 1 = 2
    let no = lit_ne(&same)?; // False
    imp_intro(&hyp, &no)
}

/// `ZEq(a, b, c, d)` and `ZEq(e, f, g, h)` give
/// `ZEq(a + e, b + f, c + g, d + h)`: the sum of two differences is the
/// difference of the sums.
///
/// The two eliminations give `a + d = c + b` and `e + h = g + f`, `add_congr`
/// adds them, and `peano::add4_at` interchanges each side back into the shape
/// `z_intro` wants.
pub fn z_add_congr(t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    let (a, b, c, d) = parts(t1)?;
    let (e, f, g, h) = parts(t2)?;
    let left = z_elim(t1)?; // a + d = c + b
    let right = z_elim(t2)?; // e + h = g + f
    let eq = peano::chain(&[
        peano::add4_at(&a, &e, &d, &h)?,             // (a+e)+(d+h) = (a+d)+(e+h)
        add_congr(&left, &right)?,                   //             = (c+b)+(g+f)
        sym(&peano::add4_at(&c, &g, &b, &f)?)?,      //             = (c+g)+(b+f)
    ])?;
    z_intro(&(a + e), &(b + f), &(c + g), &(d + h), &eq)
}

/// `ZEq((p + q)*r, p*r + q*r)` at the pairs: the product distributes over a sum.
///
/// `z_mul_distrib` states the law for the element-level shape; this is the same
/// law with the sum on the left and nothing else in it, which is what a chain over
/// three factors needs when it splits `(p + q)` apart. Degree two in six
/// coordinates, one `same_sum`.
pub fn z_mul_add(
    a1: &Expr,
    a2: &Expr,
    b1: &Expr,
    b2: &Expr,
    c1: &Expr,
    c2: &Expr,
) -> Result<Thm, Error> {
    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    let (d1, d2) = (a1.clone() + b1.clone(), a2.clone() + b2.clone());
    let left = p(&d1, c1) + p(&d2, c2);
    let right = p(&d1, c2) + p(&d2, c1);
    let first = p(a1, c1) + p(a2, c2);
    let second = p(b1, c1) + p(b2, c2);
    let third = p(a1, c2) + p(a2, c1);
    let fourth = p(b1, c2) + p(b2, c1);
    let other_left = first + second;
    let other_right = third + fourth;
    let eq = same_sum(&(left.clone() + other_right.clone()), &(other_left.clone() + right.clone()))?;
    z_intro(&left, &right, &other_left, &other_right, &eq)
}

/// `ZEq((p - q)*r, p*r - q*r)` at the pairs: the product distributes over a
/// difference.
///
/// `z_mul_distrib` is the same law for a sum, and a difference is a sum with the
/// second integer's sides swapped, so the two coordinates are the same eight
/// products in a different order: one `same_sum`, degree two, no hypothesis.
pub fn z_mul_sub(
    a1: &Expr,
    a2: &Expr,
    b1: &Expr,
    b2: &Expr,
    c1: &Expr,
    c2: &Expr,
) -> Result<Thm, Error> {
    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    // `(a - b)` is the pair `(a1 + b2, a2 + b1)`.
    let (d1, d2) = (a1.clone() + b2.clone(), a2.clone() + b1.clone());
    let left = p(&d1, c1) + p(&d2, c2);
    let right = p(&d1, c2) + p(&d2, c1);
    let first = p(a1, c1) + p(a2, c2);
    let second = p(b1, c2) + p(b2, c1);
    let third = p(a1, c2) + p(a2, c1);
    let fourth = p(b1, c1) + p(b2, c2);
    let other_left = first + second;
    let other_right = third + fourth;
    let eq = same_sum(&(left.clone() + other_right.clone()), &(other_left.clone() + right.clone()))?;
    z_intro(&left, &right, &other_left, &other_right, &eq)
}

/// `ZEq(a*c + b*d, a*d + b*c, a*c + b*d, a*d + b*c)`: the product of the
/// integers `(a, b)` and `(c, d)` is the pair `(a*c + b*d, a*d + b*c)`.
///
/// This is the formula and nothing else, `z_refl` at the product's own two
/// coordinates, and it is written down because the formula is the thing every
/// later lemma names: the identity below, the norm, the ring. What has to be
/// proved is that it does not depend on the representative, and that is
/// `z_mul_congr`.
pub fn z_mul(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let left = (a.clone() * c.clone()) + (b.clone() * d.clone());
    let right = (a.clone() * d.clone()) + (b.clone() * c.clone());
    z_refl(&left, &right)
}

/// `ZEq(a*1 + b*0, a*0 + b*1, a, b)`: the product with the integer `1` is the
/// integer itself.
///
/// The product's own coordinates are `a*1 + b*0` and `a*0 + b*1`, which are `a`
/// and `b` by `mul_one`, `mul_zero` and the two zero clauses of `+`. So the
/// formula names the identity it should, and the first check on it is that the
/// pair it produces for `(a, b) * (1, 0)` is the pair `(a, b)`.
pub fn z_mul_one(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    let (one, zero) = (Expr::lit(1), Expr::lit(0));
    let left = (a.clone() * one.clone()) + (b.clone() * zero.clone());
    let right = (a.clone() * zero.clone()) + (b.clone() * one.clone());
    let at_left = peano::chain(&[
        add_congr(
            &crate::divmod::mul_one(a)?,
            &peano::mul_zero_at(b)?,
        )?,
        peano::add_zero_at(a)?,
    ])?;
    let at_right = peano::chain(&[
        add_congr(
            &peano::mul_zero_at(a)?,
            &crate::divmod::mul_one(b)?,
        )?,
        zero_add_ax(b)?,
    ])?;
    let eq = peano::chain(&[
        add_congr(&at_left, &refl(b)?)?,
        sym(&add_congr(&refl(a)?, &at_right)?)?,
    ])?;
    z_intro(&left, &right, a, b, &eq)
}

/// `ZEq(a*0 + b*0, a*0 + b*0, 0, 0)`: the product with the integer `0` is the
/// integer zero.
///
/// Both of the product's coordinates are `a*0 + b*0`, which is `0` by the two
/// zero clauses of `*` and the zero clause of `+`. A pair `(t, t)` is the integer
/// zero for every `t`, so the statement is true before the reduction; the
/// reduction is what says the formula produced the zero itself, and not a pair
/// that only cancels to it.
pub fn z_mul_zero(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    let zero = Expr::lit(0);
    let left = (a.clone() * zero.clone()) + (b.clone() * zero.clone());
    let right = (a.clone() * zero.clone()) + (b.clone() * zero.clone());
    let to_zero = peano::chain(&[
        add_congr(&peano::mul_zero_at(a)?, &peano::mul_zero_at(b)?)?, // a*0 + b*0 = 0 + 0
        zero_add_ax(&zero)?,                                          //             = 0
    ])?;
    // `z_intro` wants `left + 0 = 0 + right`, and both coordinates are `0`.
    let eq = peano::chain(&[
        peano::add_zero_at(&left)?,        // (a*0 + b*0) + 0 = a*0 + b*0
        to_zero.clone(),                   //                 = 0
        sym(&to_zero)?,                    //                 = a*0 + b*0
        sym(&zero_add_ax(&right)?)?,       //                 = 0 + (a*0 + b*0)
    ])?;
    z_intro(&left, &right, &zero, &zero, &eq)
}

/// `ZEq(a*0 + b*1, a*1 + b*0, b, a)`: the product with the integer `-1` swaps the
/// pair's two sides.
///
/// The pair `(a, b)` is `a - b`, so the integer `-1` is the pair `(0, 1)`, and
/// multiplying by it must give `b - a`: the negation. The formula's two
/// coordinates are `a*0 + b*1` and `a*1 + b*0`, which are `b` and `a` by
/// `mul_zero`, `mul_one` and the zero clauses of `+`. This is the sign the whole
/// module is for: a product that did not swap the sides here would be a product
/// that reads `a - b` as `a + b`.
pub fn z_mul_neg(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    let (one, zero) = (Expr::lit(1), Expr::lit(0));
    let left = (a.clone() * zero.clone()) + (b.clone() * one.clone());
    let right = (a.clone() * one.clone()) + (b.clone() * zero.clone());
    let at_left = peano::chain(&[
        add_congr(&peano::mul_zero_at(a)?, &crate::divmod::mul_one(b)?)?, // a*0 + b*1 = 0 + b
        zero_add_ax(b)?,                                                  //             = b
    ])?;
    let at_right = peano::chain(&[
        add_congr(&crate::divmod::mul_one(a)?, &peano::mul_zero_at(b)?)?, // a*1 + b*0 = a + 0
        peano::add_zero_at(a)?,                                           //             = a
    ])?;
    // `z_intro` wants `left + a = b + right`.
    let eq = peano::chain(&[
        add_congr(&at_left, &refl(a)?)?,         // (a*0 + b*1) + a = b + a
        sym(&add_congr(&refl(b)?, &at_right)?)?, // b + a = b + (a*1 + b*0)
    ])?;
    z_intro(&left, &right, b, a, &eq)
}

/// `x + y = z + w` times `k` on the right, with the products distributed:
/// `x*k + y*k = z*k + w*k`.
///
/// `mul_congr` carries the equation through the product and `mul_distrib_right`
/// opens both sides of it: one distribution at each end and the equation in the
/// middle.
fn scaled_right(eq: &Thm, k: &Expr, x: &Expr, y: &Expr, z: &Expr, w: &Expr) -> Result<Thm, Error> {
    peano::chain(&[
        sym(&peano::mul_distrib_right(k, x, y)?)?, // (x+y)*k = x*k + y*k
        crate::kernel::mul_congr(eq, &refl(k)?)?,  //          = (z+w)*k
        peano::mul_distrib_right(k, z, w)?,        //          = z*k + w*k
    ])
}

/// `x + y = z + w` times `k` on the left, with the products distributed:
/// `k*x + k*y = k*z + k*w`.
fn scaled_left(eq: &Thm, k: &Expr, x: &Expr, y: &Expr, z: &Expr, w: &Expr) -> Result<Thm, Error> {
    peano::chain(&[
        sym(&peano::distrib_at(k, x, y)?)?,       // k*(x+y) = k*x + k*y
        crate::kernel::mul_congr(&refl(k)?, eq)?, //         = k*(z+w)
        peano::distrib_at(k, z, w)?,              //         = k*z + k*w
    ])
}

/// `from = to` when the two terms are the same sum in another order.
///
/// The prover's normal form reads `+` and `*` over named terms into one canonical
/// sum of monomials, so two sides that are the same sum land on the same term and
/// the proof is the two normalising proofs joined at the middle. There is no
/// search here and no hypothesis: a term that is not the same sum is `Mismatch`.
fn same_sum(from: &Expr, to: &Expr) -> Result<Thm, Error> {
    crate::ring::same_sum(from, to)
}

/// `ZEq(a, b, c, d)` and `ZEq(e, f, g, h)` give
/// `ZEq(a*e + b*f, a*f + b*e, c*g + d*h, c*h + d*g)`: the product of two integers
/// does not depend on the representative either one is written in.
///
/// This is the lemma the formula needed. `z_mul` names the pair
/// `(a*e + b*f, a*f + b*e)` and says nothing about whether another pair for the
/// same integer gives another product; without this, `z_mul` would be a formula
/// that agrees with multiplication on the pairs someone happened to write down.
///
/// The two hypotheses are `a + d = c + b` and `e + h = g + f`. Neither can be used
/// as it stands, because the goal has products of them, so each is multiplied out
/// first: `(a+d)*e = (c+b)*e`, `(a+d)*f = (c+b)*f`, `c*(e+h) = c*(g+f)` and
/// `d*(e+h) = d*(g+f)`, four equations between sums of two products.
///
/// `z_intro` wants `(a*e + b*f) + (c*h + d*g) = (c*g + d*h) + (a*f + b*e)`, and
/// the two sides do not meet on their own: no pair of the goal's eight products
/// appears in a hypothesis. Adding the one product `d*e` to both sides puts a pair
/// in reach of each hypothesis, and four rewrites take the left side to the right
/// one:
///
/// ```text
///   (a*e + b*f) + (c*h + d*g) + d*e
/// = (c*e + b*e) + (c*h + d*g) + b*f     the first equation at `e`
/// = (c*e + b*e) + (c*g + c*f) + b*f     the second equation at `c`
/// = (c*e + b*e) + (c*g + a*f) + d*f     the first equation at `f`, reversed
/// = (b*e + d*h) + (c*g + a*f) + d*e     the second equation at `d`, reversed
/// ```
///
/// The right side plus `d*e` is the last line, so `add_cancel_at` drops `d*e` from
/// both sides. Each line is written as `(pair) + rest`, which is the shape
/// `add_congr` lifts a two-term equation through, and the four moves between one
/// line and the next are `same_sum`: a rearrangement with no hypothesis and no
/// search. The theorem carries the two integer equalities and nothing else.
pub fn z_mul_congr(t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    let (a, b, c, d) = parts(t1)?;
    let (e, f, g, h) = parts(t2)?;
    let first = z_elim(t1)?; // a + d = c + b
    let second = z_elim(t2)?; // e + h = g + f

    let by_e = scaled_right(&first, &e, &a, &d, &c, &b)?; // a*e + d*e = c*e + b*e
    let by_f = scaled_right(&first, &f, &a, &d, &c, &b)?; // a*f + d*f = c*f + b*f
    let by_c = scaled_left(&second, &c, &e, &h, &g, &f)?; // c*e + c*h = c*g + c*f
    let by_d = scaled_left(&second, &d, &e, &h, &g, &f)?; // d*e + d*h = d*g + d*f

    let (ae, bf, ch, dg) = (
        a.clone() * e.clone(),
        b.clone() * f.clone(),
        c.clone() * h.clone(),
        d.clone() * g.clone(),
    );
    let (ce, be, cf, af, df, dh) = (
        c.clone() * e.clone(),
        b.clone() * e.clone(),
        c.clone() * f.clone(),
        a.clone() * f.clone(),
        d.clone() * f.clone(),
        d.clone() * h.clone(),
    );
    let (cg, de) = (c.clone() * g.clone(), d.clone() * e.clone());

    let left = (ae.clone() + bf.clone()) + (ch.clone() + dg.clone());
    let right = (cg.clone() + dh.clone()) + (af.clone() + be.clone());

    // The five lines, each `(pair) + rest`, and the four moves between them.
    let line_1 = (ae.clone() + de.clone()) + (bf.clone() + (ch.clone() + dg.clone()));
    let line_2 = (ce.clone() + be.clone()) + (bf.clone() + (ch.clone() + dg.clone()));
    let line_3 = (ce.clone() + ch.clone()) + (be.clone() + (bf.clone() + dg.clone()));
    let line_4 = (cg.clone() + cf.clone()) + (be.clone() + (bf.clone() + dg.clone()));
    let line_5 = (cf.clone() + bf.clone()) + (be.clone() + (cg.clone() + dg.clone()));
    let line_6 = (af.clone() + df.clone()) + (be.clone() + (cg.clone() + dg.clone()));
    let line_7 = (dg.clone() + df.clone()) + (be.clone() + (cg.clone() + af.clone()));
    let line_8 = (de.clone() + dh.clone()) + (be.clone() + (cg.clone() + af.clone()));

    let steps = [
        same_sum(&(left.clone() + de.clone()), &line_1)?, // the sum plus the carrier
        add_congr(&by_e, &refl(&(bf.clone() + (ch.clone() + dg.clone())))?)?,
        same_sum(&line_2, &line_3)?,
        add_congr(&by_c, &refl(&(be.clone() + (bf.clone() + dg.clone())))?)?,
        same_sum(&line_4, &line_5)?,
        add_congr(&sym(&by_f)?, &refl(&(be.clone() + (cg.clone() + dg.clone())))?)?,
        same_sum(&line_6, &line_7)?,
        add_congr(&sym(&by_d)?, &refl(&(be.clone() + (cg.clone() + af.clone())))?)?,
        same_sum(&line_8, &(right.clone() + de.clone()))?,
    ];
    let with_carrier = peano::chain(&steps)?; // left + d*e = right + d*e

    let cancel = peano::add_cancel_at(&left, &right, &de)?;
    let eq = imp_elim(&cancel, &with_carrier)?;
    z_intro(
        &(a.clone() * e.clone() + b.clone() * f.clone()),
        &(a.clone() * f.clone() + b.clone() * e.clone()),
        &(c.clone() * g.clone() + d.clone() * h.clone()),
        &(c.clone() * h.clone() + d.clone() * g.clone()),
        &eq,
    )
}

/// `ZEq(a, b, c, d)` and `ZEq(c, d, e, f)` give `ZEq(a, b, e, f)`: the
/// composition of two integer equalities.
///
/// The two eliminations give `a + d = c + b` and `c + f = e + d`. Adding `f` to
/// the first and `b` to the second puts both sides in the shape `_ + d`, which
/// is what `add_cancel_at` needs: `(a + f) + d = (e + b) + d` gives
/// `a + f = e + b`, which is `ZEq(a, b, e, f)`.
///
/// The middle integers have to be the same pair on both sides. Two equalities
/// that do not meet say nothing about each other, and composing them anyway
/// would be the same defect as `trans` accepting two equations whose middle
/// terms differ.
pub fn z_trans(t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    let (a, b, c, d) = parts(t1)?; // ZEq(a, b, c, d)
    let (a2, b2, e, f) = parts(t2)?; // ZEq(a2, b2, e, f)
    if c != a2 || d != b2 {
        return Err(Error::Mismatch("z_trans: the middle integers differ"));
    }

    let left = z_elim(t1)?; // a + d = c + b
    let right = z_elim(t2)?; // c + f = e + d

    let steps = [
        peano::add_assoc_at(&a, &f, &d)?, // (a+f)+d = a+(f+d)
        add_congr(&refl(&a)?, &peano::add_comm_at(&f, &d)?)?, // a+(f+d) = a+(d+f)
        sym(&peano::add_assoc_at(&a, &d, &f)?)?, // a+(d+f) = (a+d)+f
        add_congr(&left, &refl(&f)?)?, // (a+d)+f = (c+b)+f
        peano::add_assoc_at(&c, &b, &f)?, // (c+b)+f = c+(b+f)
        add_congr(&refl(&c)?, &peano::add_comm_at(&b, &f)?)?, // c+(b+f) = c+(f+b)
        sym(&peano::add_assoc_at(&c, &f, &b)?)?, // c+(f+b) = (c+f)+b
        add_congr(&right, &refl(&b)?)?, // (c+f)+b = (e+d)+b
        peano::add_assoc_at(&e, &d, &b)?, // (e+d)+b = e+(d+b)
        add_congr(&refl(&e)?, &peano::add_comm_at(&d, &b)?)?, // e+(d+b) = e+(b+d)
        sym(&peano::add_assoc_at(&e, &b, &d)?)?, // e+(b+d) = (e+b)+d
    ];
    let with_d = peano::chain(&steps)?; // (a+f)+d = (e+b)+d

    let cancel = peano::add_cancel_at(&(a.clone() + f.clone()), &(e.clone() + b.clone()), &d)?;
    let eq = imp_elim(&cancel, &with_d)?; // a + f = e + b
    z_intro(&a, &b, &e, &f, &eq)
}

/// `ZEq(a*c + b*d, a*d + b*c, c*a + d*b, c*b + d*a)`: the product of two integers
/// does not depend on the order they are written in.
///
/// `(a, b) * (c, d)` has the coordinates `a*c + b*d` and `a*d + b*c`, and
/// `(c, d) * (a, b)` has `c*a + d*b` and `c*b + d*a`. The two are the same integer
/// because the four products are the same four products: `z_intro` asks for
/// `(a*c + b*d) + (c*b + d*a) = (c*a + d*b) + (a*d + b*c)`, and each side is a
/// permutation of `{a*c, b*d, b*c, a*d}` with the factors of every product
/// swapped. `same_sum` reads both sides into the prover's normal form, which sorts
/// a product's factors and a sum's monomials, so the two sides land on the same
/// term and no hypothesis is needed.
pub fn z_mul_comm(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let left = (a.clone() * c.clone()) + (b.clone() * d.clone());
    let right = (a.clone() * d.clone()) + (b.clone() * c.clone());
    let other_left = (c.clone() * a.clone()) + (d.clone() * b.clone());
    let other_right = (c.clone() * b.clone()) + (d.clone() * a.clone());
    let eq = same_sum(&(left.clone() + other_right.clone()), &(other_left.clone() + right.clone()))?;
    z_intro(&left, &right, &other_left, &other_right, &eq)
}

/// `ZEq(a*(c+e) + b*(d+f), a*(d+f) + b*(c+e), (a*c + b*d) + (a*e + b*f),
/// (a*d + b*c) + (a*f + b*e))`: the product distributes over the sum of two
/// integers.
///
/// The sum `(c, d) + (e, f)` is the pair `(c+e, d+f)`, so the product with
/// `(a, b)` has the coordinates `a*(c+e) + b*(d+f)` and `a*(d+f) + b*(c+e)`; the
/// two products added the other way round have `(a*c + b*d) + (a*e + b*f)` and
/// `(a*d + b*c) + (a*f + b*e)`. Distributing the four products is the whole
/// difference, and `same_sum` does it: the prover's normal form multiplies a sum
/// out, so both sides of `z_intro`'s equation land on the same sum of eight
/// monomials.
pub fn z_mul_distrib(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
    e: &Expr,
    f: &Expr,
) -> Result<Thm, Error> {
    let (ce, df) = (c.clone() + e.clone(), d.clone() + f.clone());
    let left = (a.clone() * ce.clone()) + (b.clone() * df.clone());
    let right = (a.clone() * df.clone()) + (b.clone() * ce.clone());
    let first = (a.clone() * c.clone()) + (b.clone() * d.clone());
    let second = (a.clone() * e.clone()) + (b.clone() * f.clone());
    let third = (a.clone() * d.clone()) + (b.clone() * c.clone());
    let fourth = (a.clone() * f.clone()) + (b.clone() * e.clone());
    let other_left = first + second;
    let other_right = third + fourth;
    let eq = same_sum(&(left.clone() + other_right.clone()), &(other_left.clone() + right.clone()))?;
    z_intro(&left, &right, &other_left, &other_right, &eq)
}

/// `ZEq(a*(c*e + d*f) + b*(c*f + d*e), a*(c*f + d*e) + b*(c*e + d*f),
/// (a*c + b*d)*e + (a*d + b*c)*f, (a*c + b*d)*f + (a*d + b*c)*e)`: the product of
/// three integers does not depend on how it is bracketed.
///
/// The product of `(c, d)` and `(e, f)` is the pair `(c*e + d*f, c*f + d*e)`, and
/// the product with `(a, b)` on its left is the left side's two coordinates; the
/// other bracketing multiplies the first pair first and then `(e, f)`, which is
/// the right side's. Both are the same four products of the three pairs, so the
/// normal form lands both sides of `z_intro`'s equation on one sum of eight
/// monomials. No hypothesis, no induction, and no new rule: the ring's laws are
/// now `z_mul_comm`, `z_mul_assoc`, `z_mul_distrib` and the two constants.
pub fn z_mul_assoc(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    d: &Expr,
    e: &Expr,
    f: &Expr,
) -> Result<Thm, Error> {
    let (ce, df) = (c.clone() * e.clone(), d.clone() * f.clone());
    let (cf, de) = (c.clone() * f.clone(), d.clone() * e.clone());
    let (ac, bd) = (a.clone() * c.clone(), b.clone() * d.clone());
    let (ad, bc) = (a.clone() * d.clone(), b.clone() * c.clone());
    let (right_first, right_second) = (ce + df, cf + de);
    let (left_first, left_second) = (ac + bd, ad + bc);
    let p1 = (a.clone() * right_first.clone()) + (b.clone() * right_second.clone());
    let p2 = (a.clone() * right_second) + (b.clone() * right_first);
    let q1 = (left_first.clone() * e.clone()) + (left_second.clone() * f.clone());
    let q2 = (left_first * f.clone()) + (left_second * e.clone());
    let eq = same_sum(&(p1.clone() + q2.clone()), &(q1.clone() + p2.clone()))?;
    z_intro(&p1, &p2, &q1, &q2, &eq)
}

/// `ZEq(a + b, b + a, 0, 0)`: a pair plus the pair with its sides swapped is the
/// integer zero.
///
/// The integer `(a, b)` is `a - b`, and the pair with the sides swapped is
/// `b - a`, which is its negation. `z_intro` asks for
/// `(a + b) + 0 = 0 + (b + a)`, and that is `+`'s commutativity with its zero
/// clause on each end: the two sides of the sum are the same natural number, which
/// is exactly what "these two integers add to zero" means in the pair
/// representation.
pub fn z_neg(a: &Expr, b: &Expr) -> Result<Thm, Error> {
    let (zero, sum, swapped) = (Expr::lit(0), a.clone() + b.clone(), b.clone() + a.clone());
    let eq = peano::chain(&[
        peano::add_zero_at(&sum)?,           // (a + b) + 0 = a + b
        peano::add_comm_at(a, b)?,           //             = b + a
        sym(&zero_add_ax(&swapped)?)?,       //             = 0 + (b + a)
    ])?;
    z_intro(&sum, &swapped, &zero, &zero, &eq)
}

/// `ZEq(b*c + a*d, b*d + a*c, a*d + b*c, a*c + b*d)`: the product of the negation
/// of an integer with another is the negation of the product.
///
/// `(b, a)` is `-(a, b)`, so its product with `(c, d)` is
/// `(b*c + a*d, b*d + a*c)`; the negation of `(a, b) * (c, d)` is the product's own
/// two coordinates swapped, `(a*d + b*c, a*c + b*d)`. The two are the same integer
/// because each side of `z_intro`'s equation is a permutation of the same four
/// products, so `same_sum` closes it with no hypothesis.
pub fn z_mul_neg_left(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Result<Thm, Error> {
    let left = (b.clone() * c.clone()) + (a.clone() * d.clone());
    let right = (b.clone() * d.clone()) + (a.clone() * c.clone());
    let other_left = (a.clone() * d.clone()) + (b.clone() * c.clone());
    let other_right = (a.clone() * c.clone()) + (b.clone() * d.clone());
    let eq = same_sum(&(left.clone() + other_right.clone()), &(other_left.clone() + right.clone()))?;
    z_intro(&left, &right, &other_left, &other_right, &eq)
}

/// The four coordinates of `(a + b*w) * ((a - b) + (-b)*w)`, as pairs of naturals.
///
/// `a` and `b` are integers, written `(a1, a2)` and `(b1, b2)`, so an element of
/// `Z[w]` is a pair of integers and this is the product of one with its conjugate,
/// expanded by `z_mul` at the four products it needs:
///
/// ```text
///   (a + b*w) * ((a-b) + (-b)*w) = (a*(a-b) - b*(-b)) + (a*(-b) + b*(a-b) - b*(-b))*w
/// ```
///
/// The conjugate of `(a, b)` is `((a1 + b2, a2 + b1), (b2, b1))`: `a - b` adds the
/// second integer's sides to the first's, and `-b` is `b`'s sides swapped. A
/// difference is a sum with the sides swapped, which is what `z_neg` says.
pub(crate) fn conjugate_coordinates(
    a1: &Expr,
    a2: &Expr,
    b1: &Expr,
    b2: &Expr,
) -> (Expr, Expr, Expr, Expr) {
    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    let (a1a1, a2a2) = (p(a1, a1), p(a2, a2));
    let (b1b1, b2b2) = (p(b1, b1), p(b2, b2));
    let (a1b2, a2b1) = (p(a1, b2), p(a2, b1));
    let (a1b1, a2b2) = (p(a1, b1), p(a2, b2));
    let (a1a2, a2a1) = (p(a1, a2), p(a2, a1));
    let (b1b2, b2b1) = (p(b1, b2), p(b2, b1));
    let real_first =
        a1a1.clone() + a1b2.clone() + a2a2.clone() + a2b1.clone() + b1b1.clone() + b2b2.clone();
    let real_second =
        a1a2.clone() + a1b1.clone() + a2a1.clone() + a2b2.clone() + b1b2.clone() + b2b1.clone();
    let imag_first = a1b2.clone()
        + a2b1.clone()
        + a1b1.clone()
        + b1b2.clone()
        + a2b2.clone()
        + b2b1.clone()
        + b1b1.clone()
        + b2b2.clone();
    let imag_second = a1b1.clone()
        + a2b2.clone()
        + a2b1.clone()
        + b1b1.clone()
        + a1b2.clone()
        + b2b2.clone()
        + b1b2.clone()
        + b2b1.clone();
    (real_first, real_second, imag_first, imag_second)
}

/// The norm of `a + b*w`, written as the integer `a*a + b*b - a*b`.
///
/// `a*a` is the pair `(a1*a1 + a2*a2, a1*a2 + a2*a1)`, `b*b` the same at `b`, and
/// `a*b` the pair `(a1*b1 + a2*b2, a1*b2 + a2*b1)`; the sum of the first two minus
/// the third is the pair below, and the subtraction is the third pair's sides
/// swapped and added.
pub(crate) fn norm_coordinates(a1: &Expr, a2: &Expr, b1: &Expr, b2: &Expr) -> (Expr, Expr) {
    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    let (a1a1, a2a2) = (p(a1, a1), p(a2, a2));
    let (b1b1, b2b2) = (p(b1, b1), p(b2, b2));
    let (a1b2, a2b1) = (p(a1, b2), p(a2, b1));
    let (a1b1, a2b2) = (p(a1, b1), p(a2, b2));
    let (a1a2, a2a1) = (p(a1, a2), p(a2, a1));
    let (b1b2, b2b1) = (p(b1, b2), p(b2, b1));
    let first = (a1a1 + a2a2) + ((b1b1 + b2b2) + (a1b2 + a2b1));
    let second = (a1a2 + a2a1) + ((b1b2 + b2b1) + (a1b1 + a2b2));
    (first, second)
}

/// `ZEq(real_first, real_second, norm_first, norm_second)`: the real part of
/// `(a + b*w) * ((a - b) + (-b)*w)` is the norm `a*a + b*b - a*b`.
///
/// The product is written at the coordinates `conjugate_coordinates` gives it and
/// the norm at the coordinates `norm_coordinates` gives it, and the two are the same
/// six products in a different order: the normal form lands both sides of
/// `z_intro`'s equation on one sum and the theorem carries nothing.
pub fn eisenstein_norm_real(a1: &Expr, a2: &Expr, b1: &Expr, b2: &Expr) -> Result<Thm, Error> {
    let (real_first, real_second, _, _) = conjugate_coordinates(a1, a2, b1, b2);
    let (norm_first, norm_second) = norm_coordinates(a1, a2, b1, b2);
    let eq = same_sum(
        &(real_first.clone() + norm_second.clone()),
        &(norm_first.clone() + real_second.clone()),
    )?;
    z_intro(&real_first, &real_second, &norm_first, &norm_second, &eq)
}

/// `ZEq(imag_first, imag_second, 0, 0)`: the `w` part of
/// `(a + b*w) * ((a - b) + (-b)*w)` is zero.
///
/// This is the reason the norm is a natural number and not a signed one: the product
/// with the conjugate lands on the real axis, so `a*a - a*b + b*b` is what the
/// product is and not one of two values. `z_intro` asks for
/// `imag_first + 0 = 0 + imag_second`, the two sides are the same eight products in
/// a different order, and `same_sum` closes it.
pub fn eisenstein_norm_imag(a1: &Expr, a2: &Expr, b1: &Expr, b2: &Expr) -> Result<Thm, Error> {
    let (_, _, imag_first, imag_second) = conjugate_coordinates(a1, a2, b1, b2);
    let zero = Expr::lit(0);
    let eq = peano::chain(&[
        peano::add_zero_at(&imag_first)?,      // imag_first + 0 = imag_first
        same_sum(&imag_first, &imag_second)?,  //              = imag_second
        sym(&zero_add_ax(&imag_second)?)?,     //              = 0 + imag_second
    ])?;
    z_intro(&imag_first, &imag_second, &zero, &zero, &eq)
}

/// `ZEq(norm_first, norm_second, 1, 0)  |-  ZEq(real_first, real_second, 1, 0)`:
/// when the norm is the integer `1`, the product with the conjugate is the integer
/// `1`.
///
/// The hypothesis says the norm is one, `eisenstein_norm_real` says the real part of
/// the product is the norm, and `z_trans` composes them. With
/// `eisenstein_norm_imag`, which needs no hypothesis, the product with the conjugate
/// is `1 + 0*w`: that is the inverse, and the conjugate is the witness. Nothing here
/// assumes the norm is nonnegative: the statement is about the integer the norm is,
/// and a norm that could be `-1` would satisfy it just as well.
pub fn eisenstein_unit(a1: &Expr, a2: &Expr, b1: &Expr, b2: &Expr) -> Result<Thm, Error> {
    let (real_first, real_second, _, _) = conjugate_coordinates(a1, a2, b1, b2);
    let (norm_first, norm_second) = norm_coordinates(a1, a2, b1, b2);
    let one = Expr::lit(1);
    let zero = Expr::lit(0);
    let hyp = Prop::ZEq(norm_first.clone(), norm_second.clone(), one.clone(), zero.clone());
    let h = assume(hyp.clone())?;
    let product = eisenstein_norm_real(a1, a2, b1, b2)?; // the real part is the norm
    let composed = z_trans(&product, &h)?; // the real part is one
    let _ = (&real_first, &real_second);
    imp_intro(&hyp, &composed)
}

/// `N(a + b*w) = 1  |-  (the real part is 1) and (the w part is 0)`: the product
/// with the conjugate is the integer `1` in both coordinates.
///
/// This is the unit theorem stated as a unit: the witness is the conjugate, and what
/// is proved is that the product is one. The real coordinate comes from
/// `eisenstein_unit`, which carries the norm's being one as its hypothesis, and the
/// `w` coordinate from `eisenstein_norm_imag`, which needs nothing; the two are
/// joined with `and_intro` under the same hypothesis, so the theorem's statement is
/// one implication and not two.
pub fn eisenstein_conjugate_is_one(
    a1: &Expr,
    a2: &Expr,
    b1: &Expr,
    b2: &Expr,
) -> Result<Thm, Error> {
    let (real_first, real_second, imag_first, imag_second) = conjugate_coordinates(a1, a2, b1, b2);
    let (norm_first, norm_second) = norm_coordinates(a1, a2, b1, b2);
    let (one, zero) = (Expr::lit(1), Expr::lit(0));
    let hyp = Prop::ZEq(norm_first, norm_second, one.clone(), zero.clone());
    let h = assume(hyp.clone())?;
    let real = eisenstein_unit(a1, a2, b1, b2)?; // N = 1 -> the real part is 1
    let real_at = imp_elim(&real, &h)?; // the real part is 1
    let imag = eisenstein_norm_imag(a1, a2, b1, b2)?; // the w part is 0
    let _ = (&real_first, &real_second, &imag_first, &imag_second);
    let both = and_intro(&real_at, &imag)?;
    imp_intro(&hyp, &both)
}

/// The `w` coefficient of `(a + b*w) * (c + d*w)`, written two ways: with the
/// three products `a*d`, `b*c`, `b*d`, and with `a*c`, `b*d` and `(a+b)*(c+d)`.
///
/// The coefficient is `a*d + b*c - b*d`. The other form is
/// `(a+b)*(c+d) - a*c - b*d`, which is the same integer because
/// `(a+b)*(c+d) = a*c + a*d + b*c + b*d`: Karatsuba's trade, one product of sums
/// for two products of the original coefficients. Both sides are pairs of naturals
/// built from `z_mul`'s formula, and `same_sum` closes the rearrangement of the
/// eight products that each side expands to.
pub fn karatsuba_omega(
    a: (&Expr, &Expr),
    b: (&Expr, &Expr),
    c: (&Expr, &Expr),
    d: (&Expr, &Expr),
) -> Result<Thm, Error> {
    let (a1, a2) = a;
    let (b1, b2) = b;
    let (c1, c2) = c;
    let (d1, d2) = d;
    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    // The pairs `a*c`, `a*d`, `b*c`, `b*d`, and the pair of the sums.
    let (ac1, ac2) = (p(a1, c1) + p(a2, c2), p(a1, c2) + p(a2, c1));
    let (ad1, ad2) = (p(a1, d1) + p(a2, d2), p(a1, d2) + p(a2, d1));
    let (bc1, bc2) = (p(b1, c1) + p(b2, c2), p(b1, c2) + p(b2, c1));
    let (bd1, bd2) = (p(b1, d1) + p(b2, d2), p(b1, d2) + p(b2, d1));
    let (s1, s2) = (a1.clone() + b1.clone(), a2.clone() + b2.clone());
    let (t1, t2) = (c1.clone() + d1.clone(), c2.clone() + d2.clone());
    let (st1, st2) = (p(&s1, &t1) + p(&s2, &t2), p(&s1, &t2) + p(&s2, &t1));
    // a*d + b*c - b*d, with the subtraction taken as a sum with the sides swapped.
    let direct_first = ad1.clone() + bc1.clone() + bd2.clone();
    let direct_second = ad2.clone() + bc2.clone() + bd1.clone();
    // (a+b)*(c+d) - a*c - b*d - b*d, the same way: the coefficient is
    // `ad + bc - bd`, and `ad + bc` is `(a+b)*(c+d) - ac - bd`, so the `bd` that
    // the direct form subtracts once is subtracted twice here. The second `bd` is
    // an addition and not a fourth product.
    let karatsuba_first = st1 + ac2.clone() + bd2.clone() + bd2;
    let karatsuba_second = st2 + ac1.clone() + bd1.clone() + bd1;
    let eq = same_sum(
        &(direct_first.clone() + karatsuba_second.clone()),
        &(karatsuba_first.clone() + direct_second.clone()),
    )?;
    z_intro(
        &direct_first,
        &direct_second,
        &karatsuba_first,
        &karatsuba_second,
        &eq,
    )
}

/// The theorems about integers, in the order a reader wants them.
///
/// Every one of these takes a theorem and gives one back, so none of them has a
/// statement of its own. That is why they were in the tree and in no report
/// until the coverage gate looked for them: the gate could only see theorems
/// with no arguments, and a theorem that is a step in another proof has
/// arguments by construction. The instances below are the closed shape of each
/// one - the variables it is stated at, and the premises it needs assumed - so
/// the report rebuilds them like everything else.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    let (a, b, c, d) = (
        Expr::var("a"),
        Expr::var("b"),
        Expr::var("c"),
        Expr::var("d"),
    );
    let (e, f) = (Expr::var("e"), Expr::var("f"));
    let (g, h) = (Expr::var("g"), Expr::var("h"));
    let first = assume(Prop::ZEq(a.clone(), b.clone(), c.clone(), d.clone()))?;
    let second = assume(Prop::ZEq(c.clone(), d.clone(), e.clone(), f.clone()))?;
    let other = assume(Prop::ZEq(e.clone(), f.clone(), g.clone(), h.clone()))?;
    Ok(vec![
        ("z_refl", z_refl(&a, &b)?),
        ("z_sym", z_sym(&first)?),
        ("z_add_congr", z_add_congr(&first, &other)?),
        ("z_trans", z_trans(&first, &second)?),
        ("z_distinct", z_distinct()?),
    ])
}

// The declarations below use this: the import sits with them so that adding
// a cell moves no theorem down a line.
use crate::cells::{cell, test, theorem};

// ---------------------------------------------------------------------------
// The cells of the `z` row: this is the module that defines the integers.
//
// One `cell!` per column, in the order the matrix prints them. A pull request
// that proves something about `z` edits this block and no other file, which
// is the point: the matrix was one tsv that every theorem pull request edited.
// `cargo xtask matrix --check` refuses a cell declared twice, a malformed one,
// and one the generated page does not carry.
// ---------------------------------------------------------------------------

cell! {
    row: "z",
    column: "commutative",
    state: "proved",
    evidence: [theorem("z_add_comm", "z.rs", 65, "f760f7506c2a2b63"), test("crates/burhan/tests/proofs.rs::integer_addition_does_not_depend_on_the_order")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "associative",
    state: "proved",
    evidence: [theorem("z_add_assoc", "z.rs", 82, "c2b4192286bcf8fb"), test("crates/burhan/tests/proofs.rs::integer_addition_does_not_depend_on_the_bracketing")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "distributive-left",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "a relation does not distribute over an operation",
}

cell! {
    row: "z",
    column: "distributive-right",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "a relation does not distribute over an operation",
}

cell! {
    row: "z",
    column: "identity",
    state: "proved",
    evidence: [theorem("z_refl", "z.rs", 44, "9f1b859492be1eb0")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "cancellation",
    state: "proved",
    evidence: [theorem("z_cancel_right", "z.rs", 116, "d1b9fc0322db5da3"), test("crates/burhan/tests/proofs.rs::an_integer_cancels_out_of_a_sum")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "monotone",
    state: "proved",
    evidence: [theorem("z_le_add", "zorder.rs", 191, "3cfb7cd1d12885d4"), theorem("z_le_scale", "zorder.rs", 231, "7b90c12c10c22d79"), test("crates/burhan/tests/proofs.rs::the_integer_order_survives_addition")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "total",
    state: "proved",
    evidence: [theorem("z_le_total", "zorder.rs", 270, "365342f8fc03db28"), test("crates/burhan/tests/proofs.rs::the_integer_order_is_total")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "distinct",
    state: "proved",
    evidence: [theorem("z_distinct", "z.rs", 161, "d9dde8494ffee8ab"), test("crates/burhan/tests/proofs.rs::two_different_integers_are_different")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "injective",
    state: "proved",
    evidence: [theorem("z_injective", "z.rs", 144, "0c53d29e9c1721ba"), test("crates/burhan/tests/proofs.rs::writing_a_natural_as_an_integer_loses_nothing")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "transport",
    state: "proved",
    evidence: [theorem("z_trans", "z.rs", 205, "4da6c9a8247241cf"), theorem("z_sym", "z.rs", 50, "35620a13bc9e1dd2"), test("crates/burhan/tests/integers.rs::two_integer_equalities_compose"), test("crates/burhan/tests/integers.rs::symmetry_is_reversible")],
    risk: "-",
    shape: "-",
    note: "-",
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_product_distributes_over_a_sum_of_integers() {
        let t = z_mul_add(
            &Expr::var("a1"),
            &Expr::var("a2"),
            &Expr::var("b1"),
            &Expr::var("b2"),
            &Expr::var("c1"),
            &Expr::var("c2"),
        )
        .expect("the sum law builds");
        assert!(t.hyps().is_empty(), "the sum law carries no hypothesis");
        println!("z_mul_add {}", crate::peano::show(t.concl()));
        println!("z_mul_add kernel_steps={}", t.steps());
    }

    #[test]
    fn a_product_distributes_over_a_difference() {
        let t = z_mul_sub(
            &Expr::var("a1"),
            &Expr::var("a2"),
            &Expr::var("b1"),
            &Expr::var("b2"),
            &Expr::var("c1"),
            &Expr::var("c2"),
        )
        .expect("the difference law builds");
        assert!(t.hyps().is_empty(), "the difference law carries no hypothesis");
        println!("z_mul_sub {}", crate::peano::show(t.concl()));
        println!("z_mul_sub kernel_steps={}", t.steps());
    }


    use super::*;

    #[test]
    fn the_product_formula_names_the_identity_it_should() {
        let (a, b) = (Expr::var("za"), Expr::var("zb"));
        let product = z_mul(&a, &b, &Expr::lit(1), &Expr::lit(0)).expect("the formula builds");
        let one = z_mul_one(&a, &b).expect("the identity builds");
        assert!(product.hyps().is_empty(), "the formula carries no hypothesis");
        assert!(one.hyps().is_empty(), "the identity carries no hypothesis");
        println!("z_mul {}", crate::peano::show(product.concl()));
        println!("z_mul kernel_steps={}", product.steps());
        println!("z_mul_one {}", crate::peano::show(one.concl()));
        println!("z_mul_one kernel_steps={}", one.steps());
    }

    #[test]
    fn the_product_with_zero_is_zero_and_with_minus_one_swaps_the_sides() {
        let (a, b) = (Expr::var("za"), Expr::var("zb"));
        let zero = z_mul_zero(&a, &b).expect("the zero product builds");
        let neg = z_mul_neg(&a, &b).expect("the negation builds");
        assert!(zero.hyps().is_empty(), "the zero product carries no hypothesis");
        assert!(neg.hyps().is_empty(), "the negation carries no hypothesis");
        println!("z_mul_zero {}", crate::peano::show(zero.concl()));
        println!("z_mul_zero kernel_steps={}", zero.steps());
        println!("z_mul_neg {}", crate::peano::show(neg.concl()));
        println!("z_mul_neg kernel_steps={}", neg.steps());
    }

    #[test]
    fn the_product_does_not_depend_on_the_representative() {
        let (a, b, c, d) = (Expr::var("za"), Expr::var("zb"), Expr::var("zc"), Expr::var("zd"));
        let (e, f, g, h) = (Expr::var("ze"), Expr::var("zf"), Expr::var("zg"), Expr::var("zh"));
        let first = assume(Prop::ZEq(a, b, c, d)).expect("the first equality is assumed");
        let second = assume(Prop::ZEq(e, f, g, h)).expect("the second equality is assumed");
        let product = z_mul_congr(&first, &second).expect("the product respects the representatives");
        assert_eq!(product.hyps().len(), 2, "the two integer equalities are the whole hypothesis");
        println!("z_mul_congr {}", crate::peano::show(product.concl()));
        println!("z_mul_congr kernel_steps={}", product.steps());
    }

    #[test]
    fn the_product_is_the_same_in_either_order_and_distributes() {
        let (a, b, c, d) = (Expr::var("za"), Expr::var("zb"), Expr::var("zc"), Expr::var("zd"));
        let (e, f) = (Expr::var("ze"), Expr::var("zf"));
        let commuted = z_mul_comm(&a, &b, &c, &d).expect("the product commutes");
        let distributed = z_mul_distrib(&a, &b, &c, &d, &e, &f).expect("the product distributes");
        assert!(commuted.hyps().is_empty(), "commutativity carries no hypothesis");
        assert!(distributed.hyps().is_empty(), "distribution carries no hypothesis");
        println!("z_mul_comm {}", crate::peano::show(commuted.concl()));
        println!("z_mul_comm kernel_steps={}", commuted.steps());
        println!("z_mul_distrib {}", crate::peano::show(distributed.concl()));
        println!("z_mul_distrib kernel_steps={}", distributed.steps());
    }

    #[test]
    fn the_product_does_not_depend_on_the_bracketing() {
        let (a, b, c, d) = (Expr::var("za"), Expr::var("zb"), Expr::var("zc"), Expr::var("zd"));
        let (e, f) = (Expr::var("ze"), Expr::var("zf"));
        let product = z_mul_assoc(&a, &b, &c, &d, &e, &f).expect("the product associates");
        assert!(product.hyps().is_empty(), "associativity carries no hypothesis");
        println!("z_mul_assoc {}", crate::peano::show(product.concl()));
        println!("z_mul_assoc kernel_steps={}", product.steps());
    }

    #[test]
    fn a_pair_and_its_swap_add_to_zero_and_the_product_respects_the_sign() {
        let (a, b, c, d) = (Expr::var("za"), Expr::var("zb"), Expr::var("zc"), Expr::var("zd"));
        let neg = z_neg(&a, &b).expect("the negation builds");
        let scaled = z_mul_neg_left(&a, &b, &c, &d).expect("the product respects the sign");
        assert!(neg.hyps().is_empty(), "the negation carries no hypothesis");
        assert!(scaled.hyps().is_empty(), "the sign carries no hypothesis");
        println!("z_neg {}", crate::peano::show(neg.concl()));
        println!("z_neg kernel_steps={}", neg.steps());
        println!("z_mul_neg_left {}", crate::peano::show(scaled.concl()));
        println!("z_mul_neg_left kernel_steps={}", scaled.steps());
    }

    #[test]
    fn karatsuba_is_the_same_coefficient() {
        let v = |n: &str| Expr::var(n);
        let names = ["ka1", "ka2", "kb1", "kb2", "kc1", "kc2", "kd1", "kd2"];
        let (a1, a2, b1, b2, c1, c2, d1, d2) = (
            v(names[0]), v(names[1]), v(names[2]), v(names[3]),
            v(names[4]), v(names[5]), v(names[6]), v(names[7]),
        );
        let t = karatsuba_omega((&a1, &a2), (&b1, &b2), (&c1, &c2), (&d1, &d2))
            .expect("the trade is an identity");
        assert!(t.hyps().is_empty(), "no hypothesis");
        println!("karatsuba kernel_steps={}", t.steps());
        println!("karatsuba {}", crate::peano::show(t.concl()));
        // The coefficient identity is a polynomial identity, so it is the ring
        // normaliser that proves it: 15,257 kernel applications, against 23,449
        // for the prover's search before `ring::ring_nf` existed. The number is
        // held here so a change that moves it is a failure.
        assert_eq!(t.steps(), 15_257, "karatsuba costs what the report says");
    }

    #[test]
    fn the_product_with_the_conjugate_is_the_norm_on_the_real_axis() {
        let (a1, a2) = (Expr::var("za1"), Expr::var("za2"));
        let (b1, b2) = (Expr::var("zb1"), Expr::var("zb2"));
        let real = eisenstein_norm_real(&a1, &a2, &b1, &b2).expect("the real part is the norm");
        let imag = eisenstein_norm_imag(&a1, &a2, &b1, &b2).expect("the imaginary part is zero");
        assert!(real.hyps().is_empty(), "the real part carries no hypothesis");
        assert!(imag.hyps().is_empty(), "the imaginary part carries no hypothesis");
        println!("eisenstein_norm_real kernel_steps={}", real.steps());
        println!("eisenstein_norm_imag kernel_steps={}", imag.steps());
        println!("imag {}", crate::peano::show(imag.concl()));
        let unit = eisenstein_unit(&a1, &a2, &b1, &b2).expect("the unit statement builds");
        assert!(unit.hyps().is_empty(), "the norm being one is discharged into the statement");
        println!("eisenstein_unit {}", crate::peano::show(unit.concl()));
        println!("eisenstein_unit kernel_steps={}", unit.steps());
        let one = eisenstein_conjugate_is_one(&a1, &a2, &b1, &b2).expect("the unit builds");
        assert!(one.hyps().is_empty(), "the norm being one is discharged into the statement");
        println!("eisenstein_conjugate_is_one {}", crate::peano::show(one.concl()));
        println!("eisenstein_conjugate_is_one kernel_steps={}", one.steps());
    }

    fn peak_kb() -> u128 {
        let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("VmHWM:") {
                return rest
                    .split_whitespace()
                    .next()
                    .and_then(|n| n.parse().ok())
                    .unwrap_or(0);
            }
        }
        0
    }

    /// The architecture question, measured once: a product congruence built from
    /// the level below, against the same statement reached by normal forms.
    #[test]
    fn a_degree_two_product_congruence_costs_what_its_parts_cost() {
        use crate::kernel::{assume, Expr, Prop};
        fn pair(tag: &str) -> (Expr, Expr, Expr, Expr) {
            (
                Expr::Sym(format!("{tag}1"), Vec::new()),
                Expr::Sym(format!("{tag}2"), Vec::new()),
                Expr::Sym(format!("{tag}3"), Vec::new()),
                Expr::Sym(format!("{tag}4"), Vec::new()),
            )
        }
        fn assumed(tag: &str) -> Thm {
            let (a, b, c, d) = pair(tag);
            assume(Prop::ZEq(a, b, c, d)).expect("an integer, assumed")
        }
        let started = std::time::Instant::now();
        // One product at the level below.
        let one = z_mul_congr(&assumed("a"), &assumed("b")).expect("a product of two integers");
        println!(
            "LAYERED degree-1: steps={} peak_kb={}",
            one.steps(),
            peak_kb()
        );
        // The same congruence twice, and the sum of the two products: a degree-two
        // element, proved from the degree-one pieces and nothing else.
        let left = z_mul_congr(&assumed("a"), &assumed("b")).expect("a product");
        let right = z_mul_congr(&assumed("c"), &assumed("d")).expect("a product");
        let two = z_add_congr(&left, &right).expect("a sum of two products");
        println!(
            "LAYERED degree-2: steps={} peak_kb={} seconds={:.3}",
            two.steps(),
            peak_kb(),
            started.elapsed().as_secs_f64()
        );
    }

    /// What a normal form costs as the degree rises, on the same shape: the cost
    /// the layering discipline exists to avoid.
    #[test]
    fn a_normal_form_costs_more_with_every_degree() {
        let started = std::time::Instant::now();
        for degree in 1..=3u32 {
            let mut left = Expr::Lit(0);
            let mut right = Expr::Lit(0);
            for i in 0..degree {
                let a = Expr::Sym(format!("x{i}"), Vec::new());
                let b = Expr::Sym(format!("y{i}"), Vec::new());
                left = left + (a.clone() * b.clone());
                right = right + (b * a);
            }
            let t = same_sum(&left, &right).expect("the same sum");
            println!(
                "NORMAL-FORM degree-{degree}: steps={} peak_kb={} seconds={:.3}",
                t.steps(),
                peak_kb(),
                started.elapsed().as_secs_f64()
            );
        }
    }


    /// Where the normal-form cost actually comes from: the same congruence with the
    /// same shape, once with variables for coordinates and once with products for
    /// coordinates. If the growth is in the monomial count it will not move; if it
    /// is in the nesting of products it will jump by the factor the discipline
    /// quotes.
    #[test]
    fn a_product_congruence_costs_more_when_its_coordinates_are_products() {
        use crate::kernel::{assume, Expr, Prop};
        fn v(tag: &str) -> Expr {
            Expr::Sym(tag.to_string(), Vec::new())
        }
        fn assumed(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Thm {
            assume(Prop::ZEq(a.clone(), b.clone(), c.clone(), d.clone())).expect("an integer")
        }
        // Degree one: the coordinates are variables.
        let started = std::time::Instant::now();
        let flat = z_mul_congr(
            &assumed(&v("a"), &v("b"), &v("c"), &v("d")),
            &assumed(&v("e"), &v("f"), &v("g"), &v("h")),
        )
        .expect("a product of two integers");
        println!(
            "MUL-CONGR variables: steps={} peak_kb={} seconds={:.3}",
            flat.steps(),
            peak_kb(),
            started.elapsed().as_secs_f64()
        );
        // Degree two: the coordinates are themselves products, which is what the
        // level below hands up.
        let started = std::time::Instant::now();
        let nested = z_mul_congr(
            &assumed(&(v("a") * v("p")), &(v("b") * v("q")), &(v("c") * v("r")), &(v("d") * v("s"))),
            &assumed(&(v("e") * v("t")), &(v("f") * v("u")), &(v("g") * v("v")), &(v("h") * v("w"))),
        )
        .expect("a product of two integers whose coordinates are products");
        println!(
            "MUL-CONGR products: steps={} peak_kb={} seconds={:.3}",
            nested.steps(),
            peak_kb(),
            started.elapsed().as_secs_f64()
        );
    }

}

