//! The law of cosines, in the one place this kernel can state it: distances in
//! `Z[w]`, squared.
//!
//! There is no real number here, no angle, no sine, no root and no division: a
//! term is `0`, `+` and `*` over variables, and an integer is a pair of naturals.
//! What a distance is, then, is the norm of a difference: `|z - w|^2 = N(z - w)`
//! where `N(a + bw) = a^2 - ab + b^2`. That is the whole of the geometry, and the
//! angles are not decoration: they are the arguments of the two elements the
//! difference is taken against.
//!
//! - `w` has argument 120 degrees, so `|a - bw|^2 = a^2 + ab + b^2`, which is
//!   `a^2 + b^2 - 2ab cos(120)` because `cos(120) = -1/2`.
//! - `1 + w` has argument 60 degrees, so `|a - b(1 + w)|^2 = a^2 - ab + b^2`,
//!   the same law at `cos(60) = +1/2`.
//!
//! The general form is `squared_distance_law`: the square of a difference is the
//! two squared lengths less the two mixed terms, and the mixed terms are what a
//! cosine multiplies. At the two special angles they collapse to `+ab` and `-ab`,
//! which is why the two theorems below can be written without a cosine at all.
//!
//! What is **not** here: a right angle. `N(a + bi) = a^2 + b^2` is the norm of the
//! Gaussian integers, a different lattice with its own norm and its own
//! multiplicativity; the tree has no `Z[i]` module, and nothing in this module is
//! a statement about one. `three_four_five_is_a_pythagorean_triple` is the numeral
//! computation `3^2 + 4^2 = 5^2` and is named for what it is.
//!
//! No kernel rule is added and no trusted list moves.

use crate::kernel::{all_intro, eval_lit, sym, trans, z_intro, Error, Expr, Op, Thm};
use crate::prove;

/// An integer: `first - second`.
type Z = (Expr, Expr);

fn zero_z() -> Z {
    (Expr::lit(0), Expr::lit(0))
}

fn z_is_zero(a: &Z) -> bool {
    matches!(a.0, Expr::Lit(0)) && matches!(a.1, Expr::Lit(0))
}

fn numeral(e: &Expr) -> Option<u128> {
    match e {
        Expr::Lit(n) => Some(*n),
        Expr::Succ(a) => Some(numeral(a)?.saturating_add(1)),
        Expr::Add(a, b) => Some(numeral(a)?.saturating_add(numeral(b)?)),
        Expr::Mul(a, b) => {
            // a product with a zero factor is zero even when the other factor is
            // a variable, and `a * 0` is the shape the pair arithmetic produces
            if numeral(a) == Some(0) || numeral(b) == Some(0) {
                return Some(0);
            }
            Some(numeral(a)?.saturating_mul(numeral(b)?))
        }
        _ => {
            // Not a numeral: a variable, an application, a function call. `None`
            // is the answer and not a fallback, and it is what keeps `sum_of`
            // from folding a variable into a literal.
            sigha_base::law!(catchall);
            None
        }
    }
}

fn sum_of(terms: Vec<Expr>) -> Expr {
    // a summand that is the numeral zero adds nothing, and `a * 0` is one of
    // those: leaving it in gives one side a monomial the other does not have
    let kept: Vec<Expr> = terms
        .into_iter()
        .filter(|t| numeral(t) != Some(0))
        .collect();
    if let Some(total) = kept
        .iter()
        .try_fold(0u128, |acc, t| Some(acc.saturating_add(numeral(t)?)))
    {
        return Expr::lit(total);
    }
    let mut iter = kept.into_iter();
    match iter.next() {
        None => Expr::lit(0),
        Some(first) => iter.fold(first, |acc, t| acc + t),
    }
}

fn z_add(a: &Z, b: &Z) -> Z {
    (
        sum_of(vec![a.0.clone(), b.0.clone()]),
        sum_of(vec![a.1.clone(), b.1.clone()]),
    )
}

fn z_neg(a: &Z) -> Z {
    (a.1.clone(), a.0.clone())
}

/// `(a1 - a2) * (c1 - c2)` as the pair `(a1*c1 + a2*c2) - (a1*c2 + a2*c1)`.
fn z_mul(a: &Z, b: &Z) -> Z {
    if z_is_zero(a) || z_is_zero(b) {
        return zero_z();
    }
    let (a1, a2) = (a.0.clone(), a.1.clone());
    let (c1, c2) = (b.0.clone(), b.1.clone());
    (
        sum_of(vec![a1.clone() * c1.clone(), a2.clone() * c2.clone()]),
        sum_of(vec![a1 * c2, a2 * c1]),
    )
}

/// A point of `Z[w]`: `real + imag * w`.
#[derive(Clone)]
pub struct Point {
    pub real: Z,
    pub imag: Z,
}

fn w_add(a: &Point, b: &Point) -> Point {
    Point {
        real: z_add(&a.real, &b.real),
        imag: z_add(&a.imag, &b.imag),
    }
}

fn w_sub(a: &Point, b: &Point) -> Point {
    w_add(
        a,
        &Point {
            real: z_neg(&b.real),
            imag: z_neg(&b.imag),
        },
    )
}

/// The conjugate of `a + bw`, which in `Z[w]` is `(a - b) - bw`: the conjugate of
/// `w` is `w^2 = -1 - w`, not `-w`.
fn w_conj(a: &Point) -> Point {
    Point {
        real: z_add(&a.real, &z_neg(&a.imag)),
        imag: z_neg(&a.imag),
    }
}

/// `(a + bw)(c + dw) = (ac - bd) + (ad + bc - bd)w`, because `w^2 = -1 - w`.
fn w_mul(a: &Point, b: &Point) -> Point {
    let ac = z_mul(&a.real, &b.real);
    let bd = z_mul(&a.imag, &b.imag);
    let ad = z_mul(&a.real, &b.imag);
    let bc = z_mul(&a.imag, &b.real);
    Point {
        real: z_add(&ac, &z_neg(&bd)),
        imag: z_add(&z_add(&ad, &bc), &z_neg(&bd)),
    }
}

/// `N(a + bw) = a^2 - ab + b^2`, as an integer.
fn w_norm(a: &Point) -> Z {
    let aa = z_mul(&a.real, &a.real);
    let ab = z_mul(&a.real, &a.imag);
    let bb = z_mul(&a.imag, &a.imag);
    z_add(&z_add(&aa, &z_neg(&ab)), &bb)
}

fn numeral_pairs_are_equal(a: u128, b: u128, c: u128, d: u128) -> Result<Thm, Error> {
    let left = eval_lit(Op::Add, a, d)?;
    let right = eval_lit(Op::Add, c, b)?;
    trans(&left, &sym(&right)?)
}

/// `left = right` as integers, which the kernel writes `l1 + r2 = r1 + l2`.
pub(crate) fn same_z(left: &Z, right: &Z) -> Result<Thm, Error> {
    let eq = if let (Expr::Lit(a), Expr::Lit(b), Expr::Lit(c), Expr::Lit(d)) =
        (&left.0, &left.1, &right.0, &right.1)
    {
        numeral_pairs_are_equal(*a, *b, *c, *d)?
    } else {
        prove::sum_equal(
            &(left.0.clone() + right.1.clone()),
            &(right.0.clone() + left.1.clone()),
        )?
    };
    z_intro(&left.0, &left.1, &right.0, &right.1, &eq)
}

fn point_vars(tag: &str) -> Point {
    Point {
        real: (Expr::var(&format!("{tag}1")), Expr::var(&format!("{tag}2"))),
        imag: (Expr::var(&format!("{tag}3")), Expr::var(&format!("{tag}4"))),
    }
}

/// `|z - w|^2 + (z*w' + w*z') = |z|^2 + |w|^2`: the square of a difference is the
/// two squared lengths less the two mixed terms.
///
/// This is the law of cosines before an angle is chosen: the mixed terms are what
/// `2|z||w|cos` multiplies, and the two theorems below are this one at the two
/// arguments `Z[w]` has to offer.
pub fn squared_distance_law() -> Result<Thm, Error> {
    let z = point_vars("z");
    let w = point_vars("w");
    let difference = w_sub(&z, &w);
    // the mixed terms are the real part of `z*w' + w*z'`
    let mixed = z_add(
        &w_mul(&z, &w_conj(&w)).real,
        &w_mul(&w, &w_conj(&z)).real,
    );
    let left = z_add(&w_norm(&difference), &mixed);
    let right = z_add(&w_norm(&z), &w_norm(&w));
    let theorem = same_z(&left, &right)?;
    let names = ["z1", "z2", "z3", "z4", "w1", "w2", "w3", "w4"];
    let mut t = theorem;
    for name in names.iter().rev() {
        t = all_intro(name, &t)?;
    }
    Ok(t)
}

/// `|a - bw|^2 = a^2 + ab + b^2`: the law of cosines at 120 degrees, the argument
/// of `w`.
pub fn cosines_at_120() -> Result<Thm, Error> {
    let (a, b) = (Expr::var("a"), Expr::var("b"));
    let point = Point {
        real: (a.clone(), Expr::lit(0)),
        imag: (Expr::lit(0), b.clone()),
    };
    let left = w_norm(&point);
    let right = (
        sum_of(vec![
            a.clone() * a.clone(),
            a.clone() * b.clone(),
            b.clone() * b.clone(),
        ]),
        Expr::lit(0),
    );
    let theorem = same_z(&left, &right)?;
    all_intro("b", &all_intro("a", &theorem)?)
}

/// `|a - b(1 + w)|^2 = a^2 - ab + b^2`: the law of cosines at 60 degrees, the
/// argument of `1 + w`.
pub fn cosines_at_60() -> Result<Thm, Error> {
    let (a, b) = (Expr::var("a"), Expr::var("b"));
    // a - b(1 + w) = (a - b) - bw
    let point = Point {
        real: (a.clone(), b.clone()),
        imag: (Expr::lit(0), b.clone()),
    };
    let left = w_norm(&point);
    let right = (
        sum_of(vec![a.clone() * a.clone(), b.clone() * b.clone()]),
        a.clone() * b.clone(),
    );
    let theorem = same_z(&left, &right)?;
    all_intro("b", &all_intro("a", &theorem)?)
}

/// `3^2 + 4^2 = 5^2`: a numeral computation, and the name says so.
///
/// A right angle is not a statement of this module: `a^2 + b^2` is the norm of the
/// Gaussian integers, a different lattice, and `a^2 + b^2 = c^2` is false for a
/// pair of naturals, so there is no theorem of that shape to write.
pub fn three_four_five_is_a_pythagorean_triple() -> Result<Thm, Error> {
    let total = eval_lit(Op::Add, 9, 16)?;
    let square = eval_lit(Op::Mul, 5, 5)?;
    trans(&total, &sym(&square)?)
}

/// The theorems this module registers.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("squared_distance_law", squared_distance_law()?),
        ("cosines_at_120", cosines_at_120()?),
        ("cosines_at_60", cosines_at_60()?),
        (
            "three_four_five_is_a_pythagorean_triple",
            three_four_five_is_a_pythagorean_triple()?,
        ),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn check_at_numerals() {
        let z = Point { real: (Expr::lit(2), Expr::lit(0)), imag: (Expr::lit(3), Expr::lit(0)) };
        let w = Point { real: (Expr::lit(5), Expr::lit(0)), imag: (Expr::lit(7), Expr::lit(0)) };
        let d = w_sub(&z, &w);
        println!("diffnorm {} {}", crate::peano::show_term(&w_norm(&d).0), crate::peano::show_term(&w_norm(&d).1));
        println!("nz {} {}", crate::peano::show_term(&w_norm(&z).0), crate::peano::show_term(&w_norm(&z).1));
        println!("nw {} {}", crate::peano::show_term(&w_norm(&w).0), crate::peano::show_term(&w_norm(&w).1));
        let zw = w_mul(&z, &w_conj(&w));
        let wz = w_mul(&w, &w_conj(&z));
        println!("zw {} {} wz {} {}", crate::peano::show_term(&zw.real.0), crate::peano::show_term(&zw.real.1), crate::peano::show_term(&wz.real.0), crate::peano::show_term(&wz.real.1));
        let c = w_conj(&w);
        println!("conjw {} {} {} {}", crate::peano::show_term(&c.real.0), crate::peano::show_term(&c.real.1), crate::peano::show_term(&c.imag.0), crate::peano::show_term(&c.imag.1));
    }

    #[test]
    fn dump_120() {
        let (a, b) = (Expr::var("a"), Expr::var("b"));
        let point = Point { real: (a.clone(), Expr::lit(0)), imag: (Expr::lit(0), b.clone()) };
        let left = w_norm(&point);
        println!("L0={} L1={}", crate::peano::show_term(&left.0), crate::peano::show_term(&left.1));
        let right = (sum_of(vec![a.clone() * a.clone(), a.clone() * b.clone(), b.clone() * b.clone()]), Expr::lit(0));
        println!("R0={} R1={}", crate::peano::show_term(&right.0), crate::peano::show_term(&right.1));
        println!("EQ={}", crate::peano::show_term(&(left.0.clone() + right.1.clone())));
        println!("EQ2={}", crate::peano::show_term(&(right.0.clone() + left.1.clone())));
    }

    #[test]
    fn measure_the_law() {
        for (name, t) in derived().expect("the list builds") {
            println!("{name}: steps={} hyps={}", t.steps(), t.hyps().len());
        }
    }
}
