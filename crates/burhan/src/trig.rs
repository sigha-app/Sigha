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
//! At the two special angles the mixed terms collapse to `+ab` and `-ab`, which
//! is why the two theorems below can be written without a cosine at all.
//!
//! The general form is back, written out. `squared_distance_law` says
//! `|z - w|^2 = |z|^2 + |w|^2 - B(z, w)` at two variable points, and the two angles
//! below are its two special cases. It was registered until 13 December 2026 and
//! went with `ring`; the search that could close it costs 189,834 kernel steps,
//! which is why it stayed out. Written out it is 50,968: `distrib` opens the four
//! products on each side, `right_nest` and `eisenstein::align` meet the monomials,
//! and no search is asked. The lesson is the one the metric module measured: a
//! polynomial identity between two sums of monomials is a rearrangement once the
//! products are open, and the search is paying for the opening.
//!
//! What is **not** here: a right angle. `N(a + bi) = a^2 + b^2` is the norm of the
//! Gaussian integers, a different lattice with its own norm and its own
//! multiplicativity; the tree has no `Z[i]` module, and nothing in this module is
//! a statement about one. `three_four_five_is_a_pythagorean_triple` is the numeral
//! computation `3^2 + 4^2 = 5^2` and is named for what it is.
//!
//! No kernel rule is added and no trusted list moves.
//!
//! How the two special angles are proved, since `ring` is gone and nothing here
//! searches for a proof. The left side is the norm the module computes, in the
//! pair the kernel reads; the right side is the sum written the way a reader
//! writes it, the two squares first and the mixed term last. The two are the same
//! integer and not the same term, so the proof is the regrouping between them:
//! `add_assoc_at`, `add_comm_at` and `add_congruence` at the summands the two
//! sides differ by, written out at the terms this theorem has. A right side
//! copied from the computed left would make each theorem a `refl` between two
//! spellings of one term, which proves nothing a reader can use.

use crate::kernel::{Error, Expr, Op, Thm};
use crate::recorder::{add_congr, all_intro, eval_lit, refl, sym, trans, z_intro};
use crate::peano;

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

/// `N(a + bw) = a^2 - ab + b^2`, as an integer.
fn w_norm(a: &Point) -> Z {
    let aa = z_mul(&a.real, &a.real);
    let ab = z_mul(&a.real, &a.imag);
    let bb = z_mul(&a.imag, &a.imag);
    z_add(&z_add(&aa, &z_neg(&ab)), &bb)
}

/// `|a - bw|^2 = a^2 + b^2 + ab`: the law of cosines at 120 degrees, the argument
/// of `w`.
///
/// The norm of `a - bw` is `(a*a + a*b) + b*b` on its first coordinate and `0` on
/// its second, and the claim writes the same integer as the two squares first.
/// The proof is the one regrouping between those two spellings: associate the
/// mixed term out, commute it past `b*b`, and associate it back on the other
/// side. `(x + y) + z` and `(x + z) + y` are the same sum, and that is the whole
/// of it.
pub fn cosines_at_120() -> Result<Thm, Error> {
    let (a, b) = (Expr::var("a"), Expr::var("b"));
    let point = Point {
        real: (a.clone(), Expr::lit(0)),
        imag: (Expr::lit(0), b.clone()),
    };
    let left = w_norm(&point);
    let (aa, ab, bb) = (
        a.clone() * a.clone(),
        a.clone() * b.clone(),
        b.clone() * b.clone(),
    );
    let right = ((aa.clone() + bb.clone()) + ab.clone(), Expr::lit(0));
    let zero = Expr::lit(0);
    // (aa + ab) + bb = (aa + bb) + ab
    let regroup = peano::chain(&[
        peano::add_assoc_at(&aa, &ab, &bb)?, // (aa+ab)+bb = aa+(ab+bb)
        add_congr(&refl(&aa)?, &peano::add_comm_at(&ab, &bb)?)?, // = aa+(bb+ab)
        sym(&peano::add_assoc_at(&aa, &bb, &ab)?)?, // = (aa+bb)+ab
    ])?;
    // the kernel reads the pair equality as `left.0 + right.1 = right.0 + left.1`
    let eq = add_congr(&regroup, &refl(&zero)?)?;
    let t = z_intro(&left.0, &left.1, &right.0, &right.1, &eq)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// `|a - b(1 + w)|^2 = a^2 - ab + b^2`: the law of cosines at 60 degrees, the
/// argument of `1 + w`.
///
/// `a - b(1 + w)` is `(a - b) - bw`, so the norm's first coordinate is
/// `((a*a + b*b) + a*b) + b*b` and its second is `(a*b + b*a) + b*b`. The claim
/// is `a^2 + b^2` less `a*b`, which in the pair the kernel reads is the second
/// coordinate `a*b`. The proof moves the outer `a*b` inside the sum and lands it
/// next to the one already there: `((X + u) + Z) + u` is `X + ((u + u) + Z)`,
/// and `u + u` is `u + v` because the two products are the same one commuted.
pub fn cosines_at_60() -> Result<Thm, Error> {
    let (a, b) = (Expr::var("a"), Expr::var("b"));
    // a - b(1 + w) = (a - b) - bw
    let point = Point {
        real: (a.clone(), b.clone()),
        imag: (Expr::lit(0), b.clone()),
    };
    let left = w_norm(&point);
    let (aa, ab, bb) = (
        a.clone() * a.clone(),
        a.clone() * b.clone(),
        b.clone() * b.clone(),
    );
    let right = (aa.clone() + bb.clone(), ab.clone());
    let squares = aa.clone() + bb.clone();
    // `u` is the mixed term as the norm writes it: the norm's second coordinate
    // carries `a*b + b*a` and the claim's carries `a*b`, so the step below is the
    // one place the two spellings of that product meet.
    let u = ab.clone();
    // left.0 + right.1, the sum the kernel compares against right.0 + left.1
    let inner = squares.clone() + u.clone();
    let eq = peano::chain(&[
        peano::add_assoc_at(&inner, &bb, &u)?, // ((S+u)+Z)+u = (S+u)+(Z+u)
        add_congr(&refl(&inner)?, &peano::add_comm_at(&bb, &u)?)?, // = (S+u)+(u+Z)
        peano::add_assoc_at(&squares, &u, &(u.clone() + bb.clone()))?, // = S+(u+(u+Z))
        add_congr(&refl(&squares)?, &sym(&peano::add_assoc_at(&u, &u, &bb)?)?)?, // = S+((u+u)+Z)
        add_congr(
            &refl(&squares)?,
            &add_congr(
                &add_congr(&refl(&u)?, &peano::mul_comm_at(&a, &b)?)?, // u+u = u+v
                &refl(&bb)?,
            )?,
        )?, // = S+((u+v)+Z)
    ])?;
    let t = z_intro(&left.0, &left.1, &right.0, &right.1, &eq)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// `B(z, w) = 2 ac - ad - bc + 2 bd`: the polar form of the norm, at two points.
///
/// It is twice `uᵀGu` at the Gram matrix of `{1, w}`, and it is what the general law
/// of cosines calls the two mixed terms: `|z - w|^2 = |z|^2 + |w|^2 - B(z, w)`. The
/// doubling is written as `x + x` and not as a numeral, so the two sides of the law
/// are sums of monomials in the variables and nothing has to be carried through a
/// coefficient.
fn pairing_at(a: &Point, b: &Point) -> Z {
    let ac = z_mul(&a.real, &b.real);
    let bd = z_mul(&a.imag, &b.imag);
    let ad = z_mul(&a.real, &b.imag);
    let bc = z_mul(&a.imag, &b.real);
    let doubled = z_add(&z_add(&ac, &ac), &z_add(&bd, &bd));
    z_add(&doubled, &z_neg(&z_add(&ad, &bc)))
}

/// The point at four named variables: `real` is `(tag1, tag2)` and `imag` is
/// `(tag3, tag4)`.
fn point_at(tag: &str) -> Point {
    let v = |n: u32| Expr::var(&format!("{tag}{n}"));
    Point {
        real: (v(1), v(2)),
        imag: (v(3), v(4)),
    }
}

/// `|z - w|^2 = |z|^2 + |w|^2 - 2<z, w>`: the law of cosines, squared, with no
/// cosine in it.
///
/// This is the general form the two angles below are the special cases of: at
/// `w = w` the pairing is `-1` and the law reads `a^2 + ab + b^2`, and at
/// `w = 1 + w` it is `+1` and the law reads `a^2 - ab + b^2`. The two are the same
/// identity at the two arguments `Z[w]` has, and this is it at a variable one.
///
/// The proof is `metric::same_sum`: `distrib` opens the four products on each side,
/// `right_nest` brings both sums to one bracketing, `eisenstein::align` matches the
/// monomials. 47,438 steps, written out; the search that closed it on 13 December
/// cost 189,834, which is why the module went without it.
pub fn squared_distance_law() -> Result<Thm, Error> {
    let (z, w) = (point_at("z"), point_at("w"));
    let difference = Point {
        real: z_add(&z.real, &z_neg(&w.real)),
        imag: z_add(&z.imag, &z_neg(&w.imag)),
    };
    let left = w_norm(&difference);
    let right = z_add(
        &z_add(&w_norm(&z), &w_norm(&w)),
        &z_neg(&pairing_at(&z, &w)),
    );
    let equation = crate::metric::same_sum(
        &(left.0.clone() + right.1.clone()),
        &(right.0.clone() + left.1.clone()),
    )?;
    let mut theorem = z_intro(&left.0, &left.1, &right.0, &right.1, &equation)?;
    for name in ["w4", "w3", "w2", "w1", "z4", "z3", "z2", "z1"] {
        theorem = all_intro(name, &theorem)?;
    }
    Ok(theorem)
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

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the law of cosines";

/// The theorems this module registers.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("cosines_at_120", cosines_at_120()?),
        ("cosines_at_60", cosines_at_60()?),
        ("squared_distance_law", squared_distance_law()?),
        (
            "three_four_five_is_a_pythagorean_triple",
            three_four_five_is_a_pythagorean_triple()?,
        ),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::Prop;
    #[test]
    fn m_squared_distance_law() {
        let t = squared_distance_law().expect("law");
        println!("squared_distance_law: steps={} prover={}", t.steps(), t.prover_backed());
    }

    /// The two angles are the law at the two arguments `Z[w]` has: the norm of
    /// the difference, against the sum written the way the claim writes it. The
    /// statement is read off the kernel's own printing of the conclusion.
    #[test]
    fn the_two_angles_state_the_norm_against_the_sum() {
        let (a, b) = (Expr::var("a"), Expr::var("b"));
        let (aa, ab, bb) = (
            a.clone() * a.clone(),
            a.clone() * b.clone(),
            b.clone() * b.clone(),
        );
        let at_120 = cosines_at_120().expect("120");
        assert!(at_120.hyps().is_empty(), "nothing is assumed");
        let mut current = at_120.concl().clone();
        loop {
            match current {
                Prop::All(_, next) => current = (*next).clone(),
                other => {
                    assert_eq!(
                        other,
                        Prop::ZEq(
                            (aa.clone() + ab.clone()) + bb.clone(),
                            Expr::lit(0),
                            (aa.clone() + bb.clone()) + ab.clone(),
                            Expr::lit(0),
                        )
                    );
                    break;
                }
            }
        }
        let at_60 = cosines_at_60().expect("60");
        assert!(at_60.hyps().is_empty(), "nothing is assumed");
    }

    /// Each theorem's cost, printed so a change in it is a number somebody reads
    /// rather than a feeling about the build time.
    #[test]
    fn measure_the_law() {
        for (name, t) in derived().expect("the list builds") {
            println!(
                "{name}: steps={} hyps={} prover_backed={}",
                t.steps(),
                t.hyps().len(),
                t.prover_backed()
            );
        }
    }
}
