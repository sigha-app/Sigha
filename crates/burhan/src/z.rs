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

use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::{
    add_congr, assume, imp_elim, imp_intro, lit_ne, mul_congr, refl, sym, z_elim, z_intro,
    zero_add_ax,
};
use crate::peano;








/// The four terms of an integer equality./// The four terms of an integer equality.
fn parts(t: &Thm) -> Result<(Term, Term, Term, Term), Error> {
    match t.concl() {
        Prop::ZEq(a, b, c, d) => Ok((a.clone(), b.clone(), c.clone(), d.clone())),
        _ => Err(Error::Shape("expected an equality of two integers")),
    }
}

/// `ZEq(a, b, a, b)`: a pair is the integer it is.
pub fn z_refl(a: &Term, b: &Term) -> Result<Thm, Error> {
    let eq = refl(nat_env(), &(a.clone() + b.clone()))?; // a + b = a + b
    z_intro(a, b, a, b, &eq)
}

/// `ZEq(a, b, c, d)  |-  ZEq(c, d, a, b)`: the same integer equality, reversed.
pub fn z_sym(t: &Thm) -> Result<Thm, Error> {
    let (a, b, c, d) = parts(t)?;
    let eq = z_elim(t)?; // a + d = c + b
    let eq = sym(nat_env(), &eq)?; // c + b = a + d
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
pub fn z_add_comm(a: &Term, b: &Term, c: &Term, d: &Term) -> Result<Thm, Error> {
    let (ac, bd) = (a.clone() + c.clone(), b.clone() + d.clone());
    let eq = peano::chain(&[
        add_congr(nat_env(), &refl(nat_env(), &ac)?, &peano::add_comm_at(d, b)?)?, // (a+c)+(d+b) = (a+c)+(b+d)
        add_congr(nat_env(), &peano::add_comm_at(a, c)?, &refl(nat_env(), &bd)?)?, //              = (c+a)+(b+d)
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
pub fn z_add_assoc(a: &Term, b: &Term, c: &Term, d: &Term, e: &Term, f: &Term) -> Result<Thm, Error> {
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
        add_congr(nat_env(), 
            &refl(nat_env(), a)?,
            &add_congr(nat_env(), 
                &refl(nat_env(), &c.clone())?,
                &add_congr(nat_env(), &refl(nat_env(), &e.clone())?, &sym(nat_env(), &peano::add_assoc_at(&b.clone(), &d.clone(), &f.clone())?)?)?,
            )?,
        )?,
        // a + (c + (e + Y)) = a + ((c+e) + Y)
        add_congr(nat_env(), &refl(nat_env(), a)?, &sym(nat_env(), &peano::add_assoc_at(&c.clone(), &e.clone(), &bd_f)?)?)?,
        // a + ((c+e) + Y) = (a+(c+e)) + Y
        sym(nat_env(), &peano::add_assoc_at(a, &c_e, &bd_f)?)?,
    ];
    let eq = peano::chain(&steps)?;
    z_intro(&ace, &bdf, &(a.clone() + c_e), &(b.clone() + d_f), &eq)
}

/// `ZEq(a + 0, b + 0, a, b)`: adding zero to an integer leaves it alone.
///
/// The pair `(a, b)` plus the pair `(0, 0)` is `(a + 0, b + 0)`, and the claim is
/// that it is the same integer as `(a, b)`, which by `z_intro` is
/// `(a + 0) + b = a + (b + 0)`. Both sides are the same sum with a zero in it, so
/// `add_zero_at` drops one zero on each side and the two meet at `a + b`.
pub fn z_add_zero(a: &Term, b: &Term) -> Result<Thm, Error> {
    let zero = Term::lit(0);
    let (a0, b0) = (a.clone() + zero.clone(), b.clone() + zero.clone());
    let left = add_congr(nat_env(), &peano::add_zero_at(a)?, &refl(nat_env(), b)?)?; // (a+0) + b = a + b
    let right = add_congr(nat_env(), &refl(nat_env(), a)?, &peano::add_zero_at(b)?)?; // a + (b+0) = a + b
    let eq = peano::chain(&[left, sym(nat_env(), &right)?])?;
    z_intro(&a0, &b0, a, b, &eq)
}

/// `ZEq(a+c, b+d, e+c, f+d)  |-  ZEq(a, b, e, f)`: an integer cancels out of a
/// sum.
///
/// The hypothesis is `(a+c) + (f+d) = (e+c) + (b+d)`, and `add4_at` interchanges
/// each side into the shape `(a+f) + (c+d)`, which is the shape `add_cancel_at`
/// needs. Dropping the `c+d` leaves `a + f = e + b`, which is `ZEq(a, b, e, f)`.
pub fn z_cancel_right(
    a: &Term,
    b: &Term,
    c: &Term,
    d: &Term,
    e: &Term,
    f: &Term,
) -> Result<Thm, Error> {
    let (ac, bd) = (a.clone() + c.clone(), b.clone() + d.clone());
    let (ec, fd) = (e.clone() + c.clone(), f.clone() + d.clone());
    let hyp = Prop::ZEq(ac, bd, ec, fd);
    let h = assume(nat_env(), hyp.clone())?;
    let eq = z_elim(&h)?; // (a+c)+(f+d) = (e+c)+(b+d)
    let left = peano::add4_at(a, c, f, d)?; // (a+c)+(f+d) = (a+f)+(c+d)
    let right = peano::add4_at(e, c, b, d)?; // (e+c)+(b+d) = (e+b)+(c+d)
    let to = peano::chain(&[sym(nat_env(), &left)?, eq, right])?; // (a+f)+(c+d) = (e+b)+(c+d)
    let (af, eb, cd) = (a.clone() + f.clone(), e.clone() + b.clone(), c.clone() + d.clone());
    let cancel = peano::add_cancel_at(&af, &eb, &cd)?;
    let wanted = imp_elim(nat_env(), &cancel, &to)?; // a + f = e + b
    let z = z_intro(a, b, e, f, &wanted)?;
    imp_intro(nat_env(), &hyp, &z)
}

/// `ZEq(a, 0, c, 0)  |-  a = c`: writing a natural as an integer loses nothing.
///
/// The integer `n` is the pair `(n, 0)`, so `ZEq(a, 0, c, 0)` is
/// `a + 0 = c + 0`, and `+`'s own zero clause gives `a = c` from it. No axiom and
/// no induction.
pub fn z_injective(a: &Term, c: &Term) -> Result<Thm, Error> {
    let zero = Term::lit(0);
    let hyp = Prop::ZEq(a.clone(), zero.clone(), c.clone(), zero.clone());
    let h = assume(nat_env(), hyp.clone())?;
    let eq = z_elim(&h)?; // a + 0 = c + 0
    let left = peano::add_zero_at(a)?; // a + 0 = a
    let right = peano::add_zero_at(c)?; // c + 0 = c
    let to = peano::chain(&[sym(nat_env(), &left)?, eq, right])?; // a = c
    imp_intro(nat_env(), &hyp, &to)
}

/// `ZEq(1, 2, 0, 0)  |-  False`: the integer `1 - 2` is not the integer `0 - 0`.
///
/// The two integers differ in what `ZEq` says they mean: `1 + 0 = 0 + 2`. `+`'s
/// zero clause gives `1 = 2` from that, and `lit_ne` refuses it, so the pair
/// `(1, 2)` is not the integer `(0, 0)`. No axiom beyond the two the kernel
/// already lists, and no induction.
pub fn z_distinct() -> Result<Thm, Error> {
    let (one, two, zero) = (Term::lit(1), Term::lit(2), Term::lit(0));
    let hyp = Prop::ZEq(one.clone(), two.clone(), zero.clone(), zero.clone());
    let h = assume(nat_env(), hyp.clone())?;
    let eq = z_elim(&h)?; // 1 + 0 = 0 + 2
    let left = peano::add_zero_at(&one)?; // 1 + 0 = 1
    let right = zero_add_ax(&two)?; // 0 + 2 = 2
    let same = peano::chain(&[sym(nat_env(), &left)?, eq, right])?; // 1 = 2
    let no = lit_ne(&same)?; // False
    imp_intro(nat_env(), &hyp, &no)
}

/// `ZEq((a1+b1)*c1 + (a2+b2)*c2, (a1+b1)*c2 + (a2+b2)*c1,
///      (a1*c1 + a2*c2) + (b1*c1 + b2*c2), (a1*c2 + a2*c1) + (b1*c2 + b2*c1))`:
/// the product of a sum is the sum of the products, on both coordinates.
///
/// Four `distrib_right` instances put each product in its sum of two, and then
/// the two sides are the same eight monomials paired differently: `add4_at` pairs
/// `a1*c1` with `a2*c2` on one side and with `b1*c1` on the other, and the same on
/// the second four. There is no normal form and no search: every step names the
/// permutation it performs.
pub fn z_mul_add(
    a1: &Term,
    a2: &Term,
    b1: &Term,
    b2: &Term,
    c1: &Term,
    c2: &Term,
) -> Result<Thm, Error> {
    let p = |x: &Term, y: &Term| x.clone() * y.clone();
    let (d1, d2) = (a1.clone() + b1.clone(), a2.clone() + b2.clone());
    let left = p(&d1, c1) + p(&d2, c2);
    let right = p(&d1, c2) + p(&d2, c1);

    let x1 = p(a1, c1);
    let x2 = p(b1, c1);
    let x3 = p(a2, c2);
    let x4 = p(b2, c2);
    let q1 = p(a1, c2);
    let q2 = p(a2, c1);
    let q3 = p(b1, c2);
    let q4 = p(b2, c1);

    let first = x1.clone() + x3.clone();
    let second = x2.clone() + x4.clone();
    let third = q1.clone() + q2.clone();
    let fourth = q3.clone() + q4.clone();
    let other_left = first.clone() + second.clone();
    let other_right = third.clone() + fourth.clone();

    let a_side = (x1.clone() + x2.clone()) + (x3.clone() + x4.clone());
    let d_side = (q1.clone() + q3.clone()) + (q2.clone() + q4.clone());

    // `(x+y)*z = x*z + y*z`, written out at each of the four products. It is not
    // a named helper because the index counts a function that builds a theorem
    // and the matrix cannot fingerprint a private one: a helper here would move
    // the `unregistered` pin for a chain of three rules.
    let d11 = peano::chain(&[
        peano::mul_comm_at(&(a1.clone() + b1.clone()), c1)?,
        peano::distrib_at(c1, a1, b1)?,
        add_congr(nat_env(), &peano::mul_comm_at(c1, a1)?, &peano::mul_comm_at(c1, b1)?)?,
    ])?;
    let d22 = peano::chain(&[
        peano::mul_comm_at(&(a2.clone() + b2.clone()), c2)?,
        peano::distrib_at(c2, a2, b2)?,
        add_congr(nat_env(), &peano::mul_comm_at(c2, a2)?, &peano::mul_comm_at(c2, b2)?)?,
    ])?;
    let d12 = peano::chain(&[
        peano::mul_comm_at(&(a1.clone() + b1.clone()), c2)?,
        peano::distrib_at(c2, a1, b1)?,
        add_congr(nat_env(), &peano::mul_comm_at(c2, a1)?, &peano::mul_comm_at(c2, b1)?)?,
    ])?;
    let d21 = peano::chain(&[
        peano::mul_comm_at(&(a2.clone() + b2.clone()), c1)?,
        peano::distrib_at(c1, a2, b2)?,
        add_congr(nat_env(), &peano::mul_comm_at(c1, a2)?, &peano::mul_comm_at(c1, b2)?)?,
    ])?;

    // left = A: each factor of the sum distributes
    let left_eq = add_congr(nat_env(), &d11, &d22)?;
    // right = D
    let right_eq = add_congr(nat_env(), &d12, &d21)?;

    // left + other_right = A + B
    let step1 = add_congr(nat_env(), &left_eq, &refl(nat_env(), &other_right)?)?;
    // A + B = C + D: the same eight monomials, paired the other way
    let step2 = add_congr(nat_env(), 
        &peano::add4_at(&x1, &x2, &x3, &x4)?,
        &peano::add4_at(&q1, &q2, &q3, &q4)?,
    )?;
    // C + D = other_left + right
    let step3 = sym(nat_env(), &add_congr(nat_env(), 
        &refl(nat_env(), &other_left)?,
        &right_eq,
    )?)?;

    let _ = (&a_side, &d_side);
    let eq = peano::chain(&[step1, step2, step3])?;
    z_intro(&left, &right, &other_left, &other_right, &eq)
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
        add_congr(nat_env(), &left, &right)?,                   //             = (c+b)+(g+f)
        sym(nat_env(), &peano::add4_at(&c, &g, &b, &f)?)?,      //             = (c+g)+(b+f)
    ])?;
    z_intro(&(a + e), &(b + f), &(c + g), &(d + h), &eq)
}



/// `ZEq(a*c + b*d, a*d + b*c, a*c + b*d, a*d + b*c)`: the product of the
/// integers `(a, b)` and `(c, d)` is the pair `(a*c + b*d, a*d + b*c)`.
///
/// This is the formula and nothing else, `z_refl` at the product's own two
/// coordinates, and it is written down because the formula is the thing every
/// later lemma names: the identity below, the norm, the ring. What has to be
/// proved is that it does not depend on the representative, and that is
/// `z_mul_congr`.
pub fn z_mul(a: &Term, b: &Term, c: &Term, d: &Term) -> Result<Thm, Error> {
    let left = (a.clone() * c.clone()) + (b.clone() * d.clone());
    let right = (a.clone() * d.clone()) + (b.clone() * c.clone());
    z_refl(&left, &right)
}

/// `ZEq(a, b, c, d)` and `ZEq(e, f, g, h)` give `ZEq(a*e + b*f, a*d + b*c,
/// c*g + d*h, c*h + d*g)`: the product does not depend on the representative.
///
/// The two hypotheses are multiplied by the other integer's coordinates, which
/// gives four equations whose sides are exactly the product's eight
/// coordinates, and the carrier `d*e` is added to both sides so that the four
/// equations can be laid in one chain. The chain runs through five lines; the
/// five moves between them are `tmp_move_a` and the four `tmp_move*`, each a
/// structural permutation of the same sum rather than a re-derivation of it.
/// `add_cancel_at` then drops the carrier, and `z_intro` reads the result as
/// the integer equality the claim asks for.
pub fn z_mul_congr(t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    let tmp_swap3 = |p: &Term, q: &Term, v: &Term| -> Result<Thm, Error> {

peano::chain(&[
    peano::add_assoc_at(p, q, v)?,
    add_congr(nat_env(), &refl(nat_env(), p)?, &peano::add_comm_at(q, v)?)?,
    sym(nat_env(), &peano::add_assoc_at(p, v, q)?)?,
])

    };
    let tmp_swap_mid = |a: &Term, b: &Term, c: &Term, x: &Term| -> Result<Thm, Error> {

let (_ab, cx, bx, _ac, _acb) = (
    a.clone() + b.clone(),
    c.clone() + x.clone(),
    b.clone() + x.clone(),
    a.clone() + c.clone(),
    (a.clone() + c.clone()) + b.clone(),
);
peano::chain(&[
    peano::add_assoc_at(a, b, &cx)?, // (a+b)+(c+x) = a+(b+(c+x))
    add_congr(nat_env(), &refl(nat_env(), a)?, &sym(nat_env(), &peano::add_assoc_at(b, c, x)?)?)?, // = a+((b+c)+x)
    add_congr(nat_env(), &refl(nat_env(), a)?, &add_congr(nat_env(), &peano::add_comm_at(b, c)?, &refl(nat_env(), x)?)?)?, // = a+((c+b)+x)
    add_congr(nat_env(), &refl(nat_env(), a)?, &peano::add_assoc_at(c, b, x)?)?, // = a+(c+(b+x))
    sym(nat_env(), &peano::add_assoc_at(a, c, &bx)?)?, // = (a+c)+(b+x)
])

    };
    let tmp_move2 = |x: &Term, y: &Term, m: &Term, z: &Term, w: &Term| -> Result<Thm, Error> {

let (mw, ymw) = (m.clone() + w.clone(), y.clone() + (m.clone() + w.clone()));
let inner = |step: Thm| add_congr(nat_env(), &refl(nat_env(), x)?, &step);
peano::chain(&[
    peano::add_assoc_at(x, y, &(m.clone() + (z.clone() + w.clone())))?,
    inner(add_congr(nat_env(), &refl(nat_env(), y)?, &sym(nat_env(), &peano::add_assoc_at(m, z, w)?)?)?)?,
    inner(add_congr(nat_env(), &refl(nat_env(), y)?, &add_congr(nat_env(), &peano::add_comm_at(m, z)?, &refl(nat_env(), w)?)?)?)?,
    inner(add_congr(nat_env(), &refl(nat_env(), y)?, &peano::add_assoc_at(z, m, w)?)?)?,
    inner(sym(nat_env(), &peano::add_assoc_at(y, z, &mw)?)?)?,
    inner(tmp_swap3(y, z, &mw)?)?,
    sym(nat_env(), &peano::add_assoc_at(x, &ymw, z)?)?,
    tmp_swap3(x, &ymw, z)?,
])

    };
    let tmp_move3 = |x: &Term, y: &Term, m: &Term, z: &Term, w: &Term| -> Result<Thm, Error> {

let (mw, _) = (m.clone() + w.clone(), y.clone() + (m.clone() + w.clone()));
let tail = m.clone() + (z.clone() + w.clone());
peano::chain(&[
    // (x+y) -> (y+x)
    add_congr(nat_env(), &peano::add_comm_at(x, y)?, &refl(nat_env(), &tail)?)?,
    // skeleton(y, x, m, z, w): (y+x)+(m+(z+w)) = (y+z)+(x+(m+w))
    tmp_move2(y, x, m, z, w)?,
    // the tail: x+(m+w) -> m+(x+w)
    add_congr(nat_env(), &refl(nat_env(), &(y.clone() + z.clone()))?, &peano::add_comm_at(x, &mw)?)?,
    add_congr(nat_env(), 
        &refl(nat_env(), &(y.clone() + z.clone()))?,
        &peano::add_assoc_at(m, w, x)?,
    )?,
    add_congr(nat_env(), 
        &refl(nat_env(), &(y.clone() + z.clone()))?,
        &add_congr(nat_env(), &refl(nat_env(), m)?, &peano::add_comm_at(w, x)?)?,
    )?,
])

    };
    let tmp_move4 = |x: &Term, y: &Term, m: &Term, z: &Term, w: &Term| -> Result<Thm, Error> {

let pair = |a: &Term, b: &Term| a.clone() + b.clone();
let zx = pair(z, x);
let wm = pair(w, m);
let tail = m.clone() + (y.clone() + w.clone());
peano::chain(&[
    add_congr(nat_env(), 
        &peano::add_comm_at(x, y)?,
        &refl(nat_env(), &(m.clone() + (z.clone() + w.clone())))?,
    )?, // (y+x)+(m+(z+w))
    tmp_move3(y, x, m, z, w)?,                             // (x+z)+(m+(y+w))
    add_congr(nat_env(), &peano::add_comm_at(x, z)?, &refl(nat_env(), &tail)?)?, // (z+x)+(m+(y+w))
    crate::rewrite!(zx.clone() + (m.clone() + (y.clone() + w.clone())), [R, R], peano::add_comm_at(y, w)?)?, // (z+x)+(m+(w+y))
    add_congr(nat_env(), &refl(nat_env(), &zx)?, &sym(nat_env(), &peano::add_assoc_at(m, w, y)?)?)?, // (z+x)+((m+w)+y)
    add_congr(nat_env(), 
        &refl(nat_env(), &zx)?,
        &add_congr(nat_env(), &peano::add_comm_at(m, w)?, &refl(nat_env(), y)?)?,
    )?, // (z+x)+((w+m)+y)
    sym(nat_env(), &peano::add_assoc_at(&zx, &wm, y)?)?, // ((z+x)+(w+m))+y
    add_congr(nat_env(), &peano::add_comm_at(&zx, &wm)?, &refl(nat_env(), y)?)?, // ((w+m)+(z+x))+y
    peano::add_assoc_at(&wm, &zx, y)?,        // (w+m)+((z+x)+y)
    add_congr(nat_env(), &refl(nat_env(), &wm)?, &peano::add_comm_at(&zx, y)?)?, // (w+m)+(y+(z+x))
    tmp_swap_mid(w, m, y, &zx)?,              // (w+y)+(m+(z+x))
])

    };
    let tmp_move5 = |x: &Term, y: &Term, m: &Term, z: &Term, w: &Term| -> Result<Thm, Error> {

// x=de, y=dh, m=be, z=cg, w=af; the claim is ((z+y)+(w+m))+x.
let rest = m.clone() + (z.clone() + w.clone());
peano::chain(&[
    add_congr(nat_env(), &peano::add_comm_at(x, y)?, &refl(nat_env(), &rest)?)?, // (y+x)+(m+(z+w))
    tmp_swap3(y, x, &rest)?,                               // (y+(m+(z+w)))+x
    add_congr(nat_env(), 
        &sym(nat_env(), &peano::add_assoc_at(y, m, &(z.clone() + w.clone()))?)?,
        &refl(nat_env(), x)?,
    )?, // ((y+m)+(z+w))+x
    add_congr(nat_env(), &tmp_swap_mid(y, m, z, w)?, &refl(nat_env(), x)?)?, // ((y+z)+(m+w))+x
    add_congr(nat_env(), 
        &add_congr(nat_env(), &peano::add_comm_at(y, z)?, &peano::add_comm_at(m, w)?)?,
        &refl(nat_env(), x)?,
    )?, // ((z+y)+(w+m))+x
])

    };
    let tmp_move_a = |x: &Term, y: &Term, z: &Term, w: &Term, v: &Term| -> Result<Thm, Error> {

let xv = x.clone() + v.clone();
peano::chain(&[
    add_congr(nat_env(), &tmp_swap_mid(x, y, z, w)?, &refl(nat_env(), v)?)?, // ((x+z)+(y+w))+v
    add_congr(nat_env(), 
        &peano::add_assoc_at(x, z, &(y.clone() + w.clone()))?,
        &refl(nat_env(), v)?,
    )?, // (x+(z+(y+w)))+v
    tmp_swap3(x, &(z.clone() + (y.clone() + w.clone())), v)?, // (x+v)+(z+(y+w))
    add_congr(nat_env(), &refl(nat_env(), &xv)?, &peano::add_comm_at(z, &(y.clone() + w.clone()))?)?, // (x+v)+((y+w)+z)
    add_congr(nat_env(), &refl(nat_env(), &xv)?, &peano::add_assoc_at(y, w, z)?)?, // (x+v)+(y+(w+z))
    add_congr(nat_env(), &refl(nat_env(), &xv)?, &add_congr(nat_env(), &refl(nat_env(), y)?, &peano::add_comm_at(w, z)?)?)?, // (x+v)+(y+(z+w))
])

    };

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
    let _ = (&line_1, &line_2, &line_3, &line_4, &line_5, &line_6, &line_7, &line_8);

    let steps = [
        tmp_move_a(&ae, &bf, &ch, &dg, &de)?, // left+de = line_1
        add_congr(nat_env(), &by_e, &refl(nat_env(), &(bf.clone() + (ch.clone() + dg.clone())))?)?,
        tmp_move2(&ce, &be, &bf, &ch, &dg)?, // line_2 = line_3
        add_congr(nat_env(), &by_c, &refl(nat_env(), &(be.clone() + (bf.clone() + dg.clone())))?)?,
        tmp_move3(&cg, &cf, &be, &bf, &dg)?, // line_4 = line_5
        add_congr(nat_env(), &sym(nat_env(), &by_f)?, &refl(nat_env(), &(be.clone() + (cg.clone() + dg.clone())))?)?,
        tmp_move4(&af, &df, &be, &cg, &dg)?, // line_6 = line_7
        add_congr(nat_env(), &sym(nat_env(), &by_d)?, &refl(nat_env(), &(be.clone() + (cg.clone() + af.clone())))?)?,
        tmp_move5(&de, &dh, &be, &cg, &af)?, // line_8 = right+de
    ];
    let with_carrier = peano::chain(&steps)?; // left + d*e = right + d*e

    let cancel = peano::add_cancel_at(&left, &right, &de)?;
    let eq = imp_elim(nat_env(), &cancel, &with_carrier)?;
    z_intro(
        &(a.clone() * e.clone() + b.clone() * f.clone()),
        &(a.clone() * f.clone() + b.clone() * e.clone()),
        &(c.clone() * g.clone() + d.clone() * h.clone()),
        &(c.clone() * h.clone() + d.clone() * g.clone()),
        &eq,
    )
}

/// `(a - b)*(c - d) = (c - d)*(a - b)`: the product of two integers commutes.
///
/// The product's coordinates are `a*c + b*d` and `a*d + b*c`; read the other way
/// round they are `c*a + d*b` and `c*b + d*a`. The same four products, in another
/// order inside each sum, so nothing is multiplied or expanded: `same_terms`
/// puts the factors in one order and the summands in another, and `z_intro` reads
/// the equation it produces.
pub fn z_mul_comm(a: &Term, b: &Term, c: &Term, d: &Term) -> Result<Thm, Error> {
    let p = |x: &Term, y: &Term| x.clone() * y.clone();
    let (l1, l2) = (p(a, c) + p(b, d), p(a, d) + p(b, c));
    let (r1, r2) = (p(c, a) + p(d, b), p(c, b) + p(d, a));
    let eq = crate::eisenstein::same_terms(&(l1.clone() + r2.clone()), &(r1.clone() + l2.clone()))?;
    z_intro(&l1, &l2, &r1, &r2, &eq)
}

/// `((a - b)*(c - d))*(e - f) = (a - b)*((c - d)*(e - f))`: the product of
/// integers is associative.
///
/// The two sides are the same eight products of three factors, bracketed
/// differently. `expand_all` opens both, and `same_terms_flat` flattens each
/// product to its factors and sorts them - `ordered_products` alone will not do
/// it, because it sorts the two factors of a `*` node and never moves one past a
/// bracket, so `(a*c)*e` and `a*(c*e)` stay different.
pub fn z_mul_assoc(
    a: &Term,
    b: &Term,
    c: &Term,
    d: &Term,
    e: &Term,
    f: &Term,
) -> Result<Thm, Error> {
    let p = |x: &Term, y: &Term| x.clone() * y.clone();
    let first = (p(a, c) + p(b, d), p(a, d) + p(b, c));
    let left = (
        first.0.clone() * e.clone() + first.1.clone() * f.clone(),
        first.0.clone() * f.clone() + first.1.clone() * e.clone(),
    );
    let second = (p(c, e) + p(d, f), p(c, f) + p(d, e));
    let right = (
        p(a, &second.0) + p(b, &second.1),
        p(a, &second.1) + p(b, &second.0),
    );
    let (lv, lp) = crate::eisenstein::expand_all(&(left.0.clone() + right.1.clone()))?;
    let (rv, rp) = crate::eisenstein::expand_all(&(right.0.clone() + left.1.clone()))?;
    let mid = crate::eisenstein::same_terms_flat(&lv, &rv)?;
    let eq = peano::chain(&[lp, mid, sym(nat_env(), &rp)?])?;
    z_intro(&left.0, &left.1, &right.0, &right.1, &eq)
}

/// `ZEq(a*1 + b*0, a*0 + b*1, a, b)`: the product with the integer `1` is the
/// integer itself.
///
/// The product's own coordinates are `a*1 + b*0` and `a*0 + b*1`, which are `a`
/// and `b` by `mul_one`, `mul_zero` and the two zero clauses of `+`. So the
/// formula names the identity it should, and the first check on it is that the
/// pair it produces for `(a, b) * (1, 0)` is the pair `(a, b)`.
pub fn z_mul_one(a: &Term, b: &Term) -> Result<Thm, Error> {
    let (one, zero) = (Term::lit(1), Term::lit(0));
    let left = (a.clone() * one.clone()) + (b.clone() * zero.clone());
    let right = (a.clone() * zero.clone()) + (b.clone() * one.clone());
    let at_left = peano::chain(&[
        add_congr(nat_env(), 
            &crate::divmod::mul_one(a)?,
            &peano::mul_zero_at(b)?,
        )?,
        peano::add_zero_at(a)?,
    ])?;
    let at_right = peano::chain(&[
        add_congr(nat_env(), 
            &peano::mul_zero_at(a)?,
            &crate::divmod::mul_one(b)?,
        )?,
        zero_add_ax(b)?,
    ])?;
    let eq = peano::chain(&[
        add_congr(nat_env(), &at_left, &refl(nat_env(), b)?)?,
        sym(nat_env(), &add_congr(nat_env(), &refl(nat_env(), a)?, &at_right)?)?,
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
pub fn z_mul_zero(a: &Term, b: &Term) -> Result<Thm, Error> {
    let zero = Term::lit(0);
    let left = (a.clone() * zero.clone()) + (b.clone() * zero.clone());
    let right = (a.clone() * zero.clone()) + (b.clone() * zero.clone());
    let to_zero = peano::chain(&[
        add_congr(nat_env(), &peano::mul_zero_at(a)?, &peano::mul_zero_at(b)?)?, // a*0 + b*0 = 0 + 0
        zero_add_ax(&zero)?,                                          //             = 0
    ])?;
    // `z_intro` wants `left + 0 = 0 + right`, and both coordinates are `0`.
    let eq = peano::chain(&[
        peano::add_zero_at(&left)?,        // (a*0 + b*0) + 0 = a*0 + b*0
        to_zero.clone(),                   //                 = 0
        sym(nat_env(), &to_zero)?,                    //                 = a*0 + b*0
        sym(nat_env(), &zero_add_ax(&right)?)?,       //                 = 0 + (a*0 + b*0)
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
pub fn z_mul_neg(a: &Term, b: &Term) -> Result<Thm, Error> {
    let (one, zero) = (Term::lit(1), Term::lit(0));
    let left = (a.clone() * zero.clone()) + (b.clone() * one.clone());
    let right = (a.clone() * one.clone()) + (b.clone() * zero.clone());
    let at_left = peano::chain(&[
        add_congr(nat_env(), &peano::mul_zero_at(a)?, &crate::divmod::mul_one(b)?)?, // a*0 + b*1 = 0 + b
        zero_add_ax(b)?,                                                  //             = b
    ])?;
    let at_right = peano::chain(&[
        add_congr(nat_env(), &crate::divmod::mul_one(a)?, &peano::mul_zero_at(b)?)?, // a*1 + b*0 = a + 0
        peano::add_zero_at(a)?,                                           //             = a
    ])?;
    // `z_intro` wants `left + a = b + right`.
    let eq = peano::chain(&[
        add_congr(nat_env(), &at_left, &refl(nat_env(), a)?)?,         // (a*0 + b*1) + a = b + a
        sym(nat_env(), &add_congr(nat_env(), &refl(nat_env(), b)?, &at_right)?)?, // b + a = b + (a*1 + b*0)
    ])?;
    z_intro(&left, &right, b, a, &eq)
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
        add_congr(nat_env(), &refl(nat_env(), &a)?, &peano::add_comm_at(&f, &d)?)?, // a+(f+d) = a+(d+f)
        sym(nat_env(), &peano::add_assoc_at(&a, &d, &f)?)?, // a+(d+f) = (a+d)+f
        add_congr(nat_env(), &left, &refl(nat_env(), &f)?)?, // (a+d)+f = (c+b)+f
        peano::add_assoc_at(&c, &b, &f)?, // (c+b)+f = c+(b+f)
        add_congr(nat_env(), &refl(nat_env(), &c)?, &peano::add_comm_at(&b, &f)?)?, // c+(b+f) = c+(f+b)
        sym(nat_env(), &peano::add_assoc_at(&c, &f, &b)?)?, // c+(f+b) = (c+f)+b
        add_congr(nat_env(), &right, &refl(nat_env(), &b)?)?, // (c+f)+b = (e+d)+b
        peano::add_assoc_at(&e, &d, &b)?, // (e+d)+b = e+(d+b)
        add_congr(nat_env(), &refl(nat_env(), &e)?, &peano::add_comm_at(&d, &b)?)?, // e+(d+b) = e+(b+d)
        sym(nat_env(), &peano::add_assoc_at(&e, &b, &d)?)?, // e+(b+d) = (e+b)+d
    ];
    let with_d = peano::chain(&steps)?; // (a+f)+d = (e+b)+d

    let cancel = peano::add_cancel_at(&(a.clone() + f.clone()), &(e.clone() + b.clone()), &d)?;
    let eq = imp_elim(nat_env(), &cancel, &with_d)?; // a + f = e + b
    z_intro(&a, &b, &e, &f, &eq)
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
pub fn z_neg(a: &Term, b: &Term) -> Result<Thm, Error> {
    let (zero, sum, swapped) = (Term::lit(0), a.clone() + b.clone(), b.clone() + a.clone());
    let eq = peano::chain(&[
        peano::add_zero_at(&sum)?,           // (a + b) + 0 = a + b
        peano::add_comm_at(a, b)?,           //             = b + a
        sym(nat_env(), &zero_add_ax(&swapped)?)?,       //             = 0 + (b + a)
    ])?;
    z_intro(&sum, &swapped, &zero, &zero, &eq)
}



/// The norm of `a + b*w`, written as the integer `a*a + b*b - a*b`.
///
/// `a*a` is the pair `(a1*a1 + a2*a2, a1*a2 + a2*a1)`, `b*b` the same at `b`, and
/// `a*b` the pair `(a1*b1 + a2*b2, a1*b2 + a2*b1)`; the sum of the first two minus
/// the third is the pair below, and the subtraction is the third pair's sides
/// swapped and added.
pub(crate) fn norm_coordinates(a1: &Term, a2: &Term, b1: &Term, b2: &Term) -> (Term, Term) {
    let p = |x: &Term, y: &Term| x.clone() * y.clone();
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






/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about integers";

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
        Term::var("a"),
        Term::var("b"),
        Term::var("c"),
        Term::var("d"),
    );
    let (e, f) = (Term::var("e"), Term::var("f"));
    let (g, h) = (Term::var("g"), Term::var("h"));
    let first = assume(nat_env(), Prop::ZEq(a.clone(), b.clone(), c.clone(), d.clone()))?;
    let second = assume(nat_env(), Prop::ZEq(c.clone(), d.clone(), e.clone(), f.clone()))?;
    let other = assume(nat_env(), Prop::ZEq(e.clone(), f.clone(), g.clone(), h.clone()))?;
    Ok(vec![
        ("z_refl", z_refl(&a, &b)?),
        ("z_add_zero", z_add_zero(&a, &b)?),
        ("z_sym", z_sym(&first)?),
        ("z_add_congr", z_add_congr(&first, &other)?),
        ("z_trans", z_trans(&first, &second)?),
        ("z_distinct", z_distinct()?),
        ("z_neg", z_neg(&a, &b)?),
        ("z_mul_comm", z_mul_comm(&a, &b, &c, &d)?),
        ("z_mul_assoc", z_mul_assoc(&a, &b, &c, &d, &e, &f)?),
        ("z_mul_one", z_mul_one(&a, &b)?),
        ("z_mul_zero", z_mul_zero(&a, &b)?),
        ("z_mul_neg", z_mul_neg(&a, &b)?),
        ("z_mul_congr", z_mul_congr(&first, &other)?),
        ("z_add_assoc", z_add_assoc(&a, &b, &c, &d, &e, &f)?),
        ("z_cancel_right", z_cancel_right(&a, &b, &c, &d, &e, &f)?),
        ("z_injective", z_injective(&a, &c)?),
        (
            "z_mul_add",
            z_mul_add(
                &Term::var("a1"),
                &Term::var("a2"),
                &Term::var("b1"),
                &Term::var("b2"),
                &Term::var("c1"),
                &Term::var("c2"),
            )?,
        ),
    ])
}

// The declarations below use this: the import sits with them so that adding
// a cell moves no theorem down a line.
use crate::cells::{cell, test, theorem};
use crate::recorder::nat_env;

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
    evidence: [theorem("z_add_comm", "z.rs", 61, "f760f7506c2a2b63"), test("crates/burhan/tests/proofs.rs::integer_addition_does_not_depend_on_the_order")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "associative",
    state: "proved",
    evidence: [theorem("z_add_assoc", "z.rs", 78, "c2b4192286bcf8fb"), test("crates/burhan/tests/proofs.rs::integer_addition_does_not_depend_on_the_bracketing")],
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
    evidence: [theorem("z_refl", "z.rs", 40, "9f1b859492be1eb0")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "cancellation",
    state: "proved",
    evidence: [theorem("z_cancel_right", "z.rs", 127, "d1b9fc0322db5da3"), test("crates/burhan/tests/proofs.rs::an_integer_cancels_out_of_a_sum")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "monotone",
    state: "proved",
    evidence: [theorem("z_le_add", "zorder.rs", 313, "eb23a1b84bdfc7a8"), theorem("z_le_scale", "zorder.rs", 272, "00b9c67490729161"), test("crates/burhan/tests/proofs.rs::the_integer_order_survives_adding_and_scaling")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "total",
    state: "proved",
    evidence: [theorem("z_le_total", "zorder.rs", 211, "365342f8fc03db28"), test("crates/burhan/tests/proofs.rs::the_integer_order_is_total")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "distinct",
    state: "proved",
    evidence: [theorem("z_distinct", "z.rs", 172, "d9dde8494ffee8ab"), test("crates/burhan/tests/proofs.rs::two_different_integers_are_different")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "injective",
    state: "proved",
    evidence: [theorem("z_injective", "z.rs", 155, "0c53d29e9c1721ba"), test("crates/burhan/tests/proofs.rs::writing_a_natural_as_an_integer_loses_nothing")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "z",
    column: "transport",
    state: "proved",
    evidence: [theorem("z_trans", "z.rs", 665, "4da6c9a8247241cf"), theorem("z_sym", "z.rs", 46, "35620a13bc9e1dd2"), test("crates/burhan/tests/integers.rs::two_integer_equalities_compose"), test("crates/burhan/tests/integers.rs::symmetry_is_reversible")],
    risk: "-",
    shape: "-",
    note: "-",
}

#[cfg(test)]
mod tests {



    use super::*;

    #[test]
    fn the_product_formula_names_the_identity_it_should() {
        let (a, b) = (Term::var("za"), Term::var("zb"));
        let product = z_mul(&a, &b, &Term::lit(1), &Term::lit(0)).expect("the formula builds");
        let one = z_mul_one(&a, &b).expect("the identity builds");
        assert!(product.hyps().is_empty(), "the formula carries no hypothesis");
        assert!(one.hyps().is_empty(), "the identity carries no hypothesis");
        println!("z_mul {}", crate::peano::show(product.concl()));
        println!("z_mul kernel_steps={}", product.steps());
        println!("z_mul_one {}", crate::peano::show(one.concl()));
        println!("z_mul_one kernel_steps={}", one.steps());
    }

    #[test]
    fn the_product_does_not_depend_on_the_representative() {
        let (a, b, c, d) = (Term::var("za"), Term::var("zb"), Term::var("zc"), Term::var("zd"));
        let (e, f, g, h) = (Term::var("ze"), Term::var("zf"), Term::var("zg"), Term::var("zh"));
        let first = assume(nat_env(), Prop::ZEq(a, b, c, d)).expect("the first equality is assumed");
        let second = assume(nat_env(), Prop::ZEq(e, f, g, h)).expect("the second equality is assumed");
        let product = z_mul_congr(&first, &second).expect("the product respects the representatives");
        assert_eq!(product.hyps().len(), 2, "the two integer equalities are the whole hypothesis");
        println!("z_mul_congr {}", crate::peano::show(product.concl()));
        println!("z_mul_congr kernel_steps={}", product.steps());
    }

    #[test]
    fn the_product_with_zero_is_zero_and_with_minus_one_swaps_the_sides() {
        let (a, b) = (Term::var("za"), Term::var("zb"));
        let zero = z_mul_zero(&a, &b).expect("the zero product builds");
        let neg = z_mul_neg(&a, &b).expect("the negation builds");
        assert!(zero.hyps().is_empty(), "the zero product carries no hypothesis");
        assert!(neg.hyps().is_empty(), "the negation carries no hypothesis");
        println!("z_mul_zero {}", crate::peano::show(zero.concl()));
        println!("z_mul_zero kernel_steps={}", zero.steps());
        println!("z_mul_neg {}", crate::peano::show(neg.concl()));
        println!("z_mul_neg kernel_steps={}", neg.steps());
    }












}

fn scaled_left(eq: &Thm, k: &Term, x: &Term, y: &Term, z: &Term, w: &Term) -> Result<Thm, Error> {
    peano::chain(&[
        sym(nat_env(), &peano::distrib_at(k, x, y)?)?,       // k*(x+y) = k*x + k*y
        mul_congr(nat_env(), &refl(nat_env(), k)?, eq)?, //         = k*(z+w)
        peano::distrib_at(k, z, w)?,              //         = k*z + k*w
    ])
}

fn scaled_right(eq: &Thm, k: &Term, x: &Term, y: &Term, z: &Term, w: &Term) -> Result<Thm, Error> {
    peano::chain(&[
        sym(nat_env(), &peano::mul_distrib_right(k, x, y)?)?, // (x+y)*k = x*k + y*k
        mul_congr(nat_env(), eq, &refl(nat_env(), k)?)?,  //          = (z+w)*k
        peano::mul_distrib_right(k, z, w)?,        //          = z*k + w*k
    ])
}

#[cfg(test)]
mod script_probe {
    use super::*;

    /// `z_add_comm`, the pair shape: two congruences and `z_intro`.
    #[test]
    fn z_add_comm_as_a_script() -> Result<(), Error> {
        let (a, b, c, d) = (
            Term::var("a"),
            Term::var("b"),
            Term::var("c"),
            Term::var("d"),
        );
        let hand = super::z_add_comm(&a, &b, &c, &d).expect("hand");
        let (ac, bd) = (a.clone() + c.clone(), b.clone() + d.clone());
        let eq = crate::peano::chain(&[
            add_congr(nat_env(), &refl(nat_env(), &ac).expect("refl"), &crate::peano::add_comm_at(&d, &b).expect("ac")).expect("c1"),
            add_congr(nat_env(), &crate::peano::add_comm_at(&a, &c).expect("ac"), &refl(nat_env(), &bd).expect("refl")).expect("c2"),
        ])
        .expect("chain");
        let script = z_intro(&ac, &bd, &(c.clone() + a.clone()), &(d.clone() + b.clone()), &eq).expect("z_intro");
        crate::tactics::report_probe("z_add_comm", &hand, &script);
        Ok(())
    }
}
