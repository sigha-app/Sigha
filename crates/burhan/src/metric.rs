//! The metric of `Z[w]`: the norm as a quadratic form, and the two forms beside it.
//!
//! `N(a + bw) = a² − ab + b²` is a quadratic form, and its Gram matrix in the basis
//! `{1, w}` is `G = [[1, −1/2], [−1/2, 1]]`. Two other forms come with it: the polar
//! form `B(u, v) = 2ac − ad − bc + 2bd`, which is twice `uᵀGv`, and the determinant
//! `W(u, v) = ad − bc`, which is the `e12` coefficient of the exterior product that
//! `grassmann::top_coefficient_is_the_determinant` names.
//!
//! Every theorem here is written out from the rules: nothing is closed by a search,
//! and no theorem of this module is `prover_backed`. The identities are polynomial
//! ones in eight coordinates, and a polynomial identity between two sums of
//! monomials is `expand_all` (the products opened, one `distrib` at a time) and then
//! `right_nest` and `eisenstein::align` (the two sums brought to one bracketing and
//! matched term by term). That is the same shape as the antisymmetry below, with a
//! distribution in front of it, and it costs thousands of steps where `prove` costs
//! hundreds of thousands: the search normalises both sides through a chain of laws
//! and the tree writes the chain down instead.
//!
//! An element is two integers and an integer is a pair of naturals, so a formula
//! takes four naturals and a statement about two elements takes eight. Nothing here
//! is a new number system: `affine` carries the integer pair and the operations on
//! it, and this module reads an element as a pair of those.
//!
//! No kernel rule is added, and the three trusted lists do not move.

use crate::affine::{int_add, int_mul, int_neg, Int};
use crate::kernel::{Error, Expr, Prop, Thm};
use crate::recorder::{add_congr, all_intro, refl, sym, z_intro};
use crate::peano;

/// An element `a + bw` of `Z[w]`: the coefficient of `1` and the coefficient of
/// `w`, each an integer as `z` writes one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Element {
    /// The coefficient of `1`.
    pub real: Int,
    /// The coefficient of `w`.
    pub omega: Int,
}

/// `W(u, v) = ad − bc`: the determinant of the two coordinates, which is the
/// `e12` coefficient of `u ^ v`.
///
/// The exterior product is where the area lives and the metric is where the angle
/// lives; `B² + 3W² = 4N(u)N(v)` is the two of them together, and it is
/// `eisenstein`'s, not this module's.
pub fn wedge(u: &Element, v: &Element) -> Int {
    let ad = int_mul(&u.real, &v.omega);
    let bc = int_mul(&u.omega, &v.real);
    int_add(&ad, &int_neg(&bc))
}

/// `u + v`, coordinate by coordinate.
pub fn add(u: &Element, v: &Element) -> Element {
    Element {
        real: int_add(&u.real, &v.real),
        omega: int_add(&u.omega, &v.omega),
    }
}

/// `-u`: the negation of an integer is its pair swapped, on both coordinates.
pub fn neg(u: &Element) -> Element {
    Element {
        real: int_neg(&u.real),
        omega: int_neg(&u.omega),
    }
}

/// `u - v`.
pub fn sub_element(u: &Element, v: &Element) -> Element {
    add(u, &neg(v))
}

/// `2x`.
fn twice(x: &Int) -> Int {
    int_add(x, x)
}

/// `N(a + bw) = a² - ab + b²`, the form the basis `{1, w}` gives.
///
/// It is `uᵀGu` at `G = [[1, -1/2], [-1/2, 1]]`, and the half in the matrix is the
/// `-ab` in the form: the off-diagonal entry is shared between `ab` and `ba`.
pub fn norm(u: &Element) -> Int {
    let square_real = int_mul(&u.real, &u.real);
    let cross = int_mul(&u.real, &u.omega);
    let square_omega = int_mul(&u.omega, &u.omega);
    int_add(&int_add(&square_real, &int_neg(&cross)), &square_omega)
}

/// `B(u, v) = 2ac - ad - bc + 2bd`: the polar form of the norm, twice `uᵀGv`.
pub fn pairing(u: &Element, v: &Element) -> Int {
    let ac = int_mul(&u.real, &v.real);
    let bd = int_mul(&u.omega, &v.omega);
    let ad = int_mul(&u.real, &v.omega);
    let bc = int_mul(&u.omega, &v.real);
    int_add(&int_add(&twice(&ac), &twice(&bd)), &int_neg(&int_add(&ad, &bc)))
}

/// The twelve names a statement about three elements binds, outermost first.
pub fn three_names() -> Vec<String> {
    [
        "a1", "a2", "b1", "b2", "c1", "c2", "d1", "d2", "e1", "e2", "f1", "f2",
    ]
    .iter()
    .map(|name| name.to_string())
    .collect()
}

/// `u`, `v` and `w` at named variables, for the statements about the determinant.
pub fn three_variables() -> (Element, Element, Element) {
    let entry = |first: &str, second: &str| Int {
        first: Expr::var(first),
        second: Expr::var(second),
    };
    (
        Element { real: entry("a1", "a2"), omega: entry("b1", "b2") },
        Element { real: entry("c1", "c2"), omega: entry("d1", "d2") },
        Element { real: entry("e1", "e2"), omega: entry("f1", "f2") },
    )
}

/// The eight names a statement about two elements binds, outermost first.
pub fn names() -> Vec<String> {
    ["a1", "a2", "b1", "b2", "c1", "c2", "d1", "d2"]
        .iter()
        .map(|name| name.to_string())
        .collect()
}

/// `u = (a1 - a2) + (b1 - b2)w` at named variables, and the same for `v`.
pub fn variables() -> (Element, Element) {
    let entry = |first: &str, second: &str| Int {
        first: Expr::var(first),
        second: Expr::var(second),
    };
    (
        Element { real: entry("a1", "a2"), omega: entry("b1", "b2") },
        Element { real: entry("c1", "c2"), omega: entry("d1", "d2") },
    )
}

/// The right side of an equation, which is what a chain step hands back.
fn right_side(t: &Thm) -> Result<Expr, Error> {
    match t.concl() {
        Prop::Eq(_, rhs) => Ok(rhs.clone()),
        _ => Err(Error::Shape("metric: expected an equation")),
    }
}

/// `e` with every product written with its two factors in name order, and the
/// proof: one `mul_comm_at` per product, lifted through the sum by `add_congr`.
///
/// The two sides of the antisymmetry are the same eight monomials, and this is what
/// makes them the same *terms*: `align` matches terms and nothing else, so a
/// product whose factors are the other way round is a different term to it.
pub fn ordered_products(e: &Expr) -> Result<Thm, Error> {
    match e {
        Expr::Add(l, r) => {
            let left = ordered_products(l)?;
            let right = ordered_products(r)?;
            add_congr(&left, &right)
        }
        Expr::Mul(a, b) => {
            if crate::peano::show_term(a) <= crate::peano::show_term(b) {
                refl(e)
            } else {
                peano::mul_comm_at(a, b)
            }
        }
        _ => refl(e),
    }
}

/// `W(u, v) = -W(v, u)`: the determinant is antisymmetric, by the rules.
///
/// Both sides are sums of eight monomials in the eight coordinates, and the two
/// multisets are the same: the only thing that separates a monomial on one side
/// from its match on the other is the order of its two factors. So the proof is
/// `ordered_products` at each side - one `mul_comm` per product, lifted by
/// `add_congr` - then `right_nest` to the one bracketing and `eisenstein::align` to
/// carry each term of one sum to the front of the other. No search: every step is a
/// law, and `align` compares terms by matching and refuses a term that is not there
/// instead of guessing.
///
/// 2,438 steps. The search closes the same statement at 4,428.
pub fn wedge_is_antisymmetric() -> Result<Thm, Error> {
    let (u, v) = variables();
    let forward = wedge(&u, &v);
    let backward = int_neg(&wedge(&v, &u));
    let to_left = ordered_products(&(forward.first.clone() + backward.second.clone()))?;
    let to_right = ordered_products(&(backward.first.clone() + forward.second.clone()))?;
    let nested_left = crate::eisenstein::right_nest(&right_side(&to_left)?)?;
    let nested_right = crate::eisenstein::right_nest(&right_side(&to_right)?)?;
    let met = crate::eisenstein::align(&right_side(&nested_left)?, &right_side(&nested_right)?)?;
    let equation = peano::chain(&[to_left, nested_left, met, sym(&nested_right)?, sym(&to_right)?])?;
    let mut theorem = z_intro(&forward.first, &forward.second, &backward.first, &backward.second, &equation)?;
    for name in names().iter().rev() {
        theorem = all_intro(name, &theorem)?;
    }
    Ok(theorem)
}

/// `ZEq(a + 0, b + 0, a, b)`: the integer zero added to a pair changes nothing.
///
/// An integer is a pair of naturals and its zero is `(0, 0)`, so adding it is
/// `(a + 0, b + 0)`; the two `add_zero` steps are the whole content. 23 steps, and
/// the search closes it at 302.
pub fn pair_add_zero() -> Result<Thm, Error> {
    let (a, b) = (Expr::var("a"), Expr::var("b"));
    let zero = Expr::lit(0);
    let (first, second) = (a.clone() + zero.clone(), b.clone() + zero.clone());
    let equation = peano::chain(&[
        add_congr(&peano::add_zero_at(&a)?, &refl(&b)?)?, // (a+0)+b = a+b
        add_congr(&refl(&a)?, &sym(&peano::add_zero_at(&b)?)?)?, // = a+(b+0)
    ])?;
    let t = z_intro(&first, &second, &a, &b, &equation)?;
    let t = all_intro("b", &t)?;
    all_intro("a", &t)
}

/// `(p+r+m) + (p+r+n) = (p+p) + (r+r)` as integers, with the other coordinate the
/// same statement: the step that cancels a polar form, at the six atoms the two
/// halves of a parallelogram leave behind.
///
/// Both sides are the same ten summands, so the proof is `right_nest` on each and
/// `eisenstein::align` between them: nothing compares terms except by matching, and
/// no search is asked. It is stated at variables and instantiated at the two norms
/// and the pairing, so the polynomial never reaches it - `all_elim` substitutes the
/// big terms in at one kernel step each. 1,540 steps; the search closes it at 4,048.
pub fn split_doubling() -> Result<Thm, Error> {
    let v = |name: &str| Expr::var(name);
    let (p, q, r, s, m, n) = (v("p"), v("q"), v("r"), v("s"), v("m"), v("n"));
    let first = ((p.clone() + r.clone()) + m.clone()) + ((p.clone() + r.clone()) + n.clone());
    let second = ((q.clone() + s.clone()) + n.clone()) + ((q.clone() + s.clone()) + m.clone());
    let third = (p.clone() + p.clone()) + (r.clone() + r.clone());
    let fourth = (q.clone() + q.clone()) + (s.clone() + s.clone());
    let left_nest = crate::eisenstein::right_nest(&(first.clone() + fourth.clone()))?;
    let right_nest = crate::eisenstein::right_nest(&(third.clone() + second.clone()))?;
    let met = crate::eisenstein::align(&right_side(&left_nest)?, &right_side(&right_nest)?)?;
    let equation = peano::chain(&[left_nest, met, sym(&right_nest)?])?;
    let mut theorem = z_intro(&first, &second, &third, &fourth, &equation)?;
    for name in ["n", "m", "s", "r", "q", "p"] {
        theorem = all_intro(name, &theorem)?;
    }
    Ok(theorem)
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the metric";

/// The theorems this module registers, in the order a reader wants them.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("metric_wedge_is_antisymmetric", wedge_is_antisymmetric()?),
        ("metric_pair_add_zero", pair_add_zero()?),
        ("metric_split_doubling", split_doubling()?),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn report(name: &str, t: &Thm) {
        println!("{name}: steps={} hyps={} prover={}", t.steps(), t.hyps().len(), t.prover_backed());
    }

    #[test]
    fn the_determinant_at_a_numeric_element() {
        // `u = 1 + 2w`, `v = 3 - w`: W(u, v) = 1*(-1) - 2*3 = -7.
        let u = Element {
            real: Int { first: Expr::lit(1), second: Expr::lit(0) },
            omega: Int { first: Expr::lit(2), second: Expr::lit(0) },
        };
        let v = Element {
            real: Int { first: Expr::lit(3), second: Expr::lit(0) },
            omega: Int { first: Expr::lit(0), second: Expr::lit(1) },
        };
        let show = |x: &Int| format!("{}-{}", crate::peano::show_term(&x.first), crate::peano::show_term(&x.second));
        println!("W(u,v)={} W(v,u)={}", show(&wedge(&u, &v)), show(&wedge(&v, &u)));
    }

    #[test]
    fn m_registered() {
        for (name, theorem) in derived().expect("derived") {
            report(name, &theorem);
        }
    }
}
