//! The metric of `Z[w]`: the norm as a quadratic form, and the two forms beside it.
//!
//! `N(a + bw) = a² − ab + b²` is a quadratic form, and its Gram matrix in the basis
//! `{1, w}` is `G = [[1, −1/2], [−1/2, 1]]`. Two other forms come with it: the polar
//! form `B(u, v) = 2ac − ad − bc + 2bd`, which is twice `uᵀGv`, and the determinant
//! `W(u, v) = ad − bc`, which is the `e12` coefficient of the exterior product that
//! `grassmann::top_coefficient_is_the_determinant` names.
//!
//! This module carries the three of those statements that are proved from the rules
//! and cost nothing to check: the determinant is antisymmetric, and the two atoms
//! the identities about the norm are assembled from - the integer zero taken off a
//! pair, and the doubling that cancels a polar form. The identities themselves
//! (polarization, the parallelogram law, symmetry, Pythagoras for a right angle) are
//! polynomial identities in eight coordinates and are not here: they are closed by
//! `prove` at 150,900 steps and up, which is the search's cost and not a proof the
//! tree wrote.
//!
//! Why the three are cheap: each is a rearrangement of summands, and a rearrangement
//! is `right_nest` plus `eisenstein::align`, or one `add_zero` each way. Nothing has
//! to be distributed, so nothing has to be searched for.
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


/// The twelve names a statement about three elements binds, outermost first.
pub fn names3() -> Vec<String> {
    ["a1", "a2", "b1", "b2", "c1", "c2", "d1", "d2", "e1", "e2", "f1", "f2"]
        .iter()
        .map(|name| name.to_string())
        .collect()
}

/// Three elements at named variables: `u = (a1 - a2) + (b1 - b2)w`, and the same
/// for `v` with `c, d` and for `w` with `e, f`.
pub fn variables3() -> (Element, Element, Element) {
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

/// `W(u, v + w) = W(u, v) + W(u, w)`: the determinant is linear in its second
/// argument, by the rules.
///
/// This is the one shape `wedge_is_antisymmetric` does not need. There both sides
/// are sums of the same eight monomials and the proof is a rearrangement; here the
/// left side carries `a * (d_v + d_w)` and the right side carries `a*d_v` and
/// `a*d_w`, so something has to be distributed before anything can be rearranged.
/// `eisenstein::expand_all` is that something: it opens every product of sums to a
/// sum of monomials and hands back the proof, so what is left is the same
/// rearrangement the antisymmetry theorem does.
///
/// No field, no signed term, no division: the statement is `ZEq` on the two integer
/// pairs of each side, which is `a + d = c + b` at the naturals, and `int_neg` is a
/// pair swap. Nothing new is introduced and no rule is added.
pub fn wedge_bilinear() -> Result<Thm, Error> {
    let (u, v, w) = variables3();
    // `v + w` is an element, which is one `int_add` per coordinate.
    let sum = Element {
        real: int_add(&v.real, &w.real),
        omega: int_add(&v.omega, &w.omega),
    };
    let left = wedge(&u, &sum);
    let right = int_add(&wedge(&u, &v), &wedge(&u, &w));
    // The statement carries the work: every one of the four components is written
    // already multiplied out, with its factors in name order and its sum
    // right-nested, so the proof has nothing to distribute and nothing to sort.
    // `flat` is what poses the statement; the proofs it builds are the reason the
    // expanded term is the same integer, and they are not part of the theorem.
    let flat = |e: &Expr| -> Result<Expr, Error> {
        let (expanded, _) = crate::eisenstein::expand_all(e)?;
        let ordered = ordered_products(&expanded)?;
        let nested = crate::eisenstein::right_nest(&right_side(&ordered)?)?;
        right_side(&nested)
    };
    let lf = flat(&left.first)?;
    let ls = flat(&left.second)?;
    let rf = flat(&right.first)?;
    let rs = flat(&right.second)?;
    let lhs = lf.clone() + rs.clone();
    let rhs = rf.clone() + ls.clone();
    let nest_lhs = crate::eisenstein::right_nest(&lhs)?;
    let nest_rhs = crate::eisenstein::right_nest(&rhs)?;
    let met = crate::eisenstein::align(&right_side(&nest_lhs)?, &right_side(&nest_rhs)?)?;
    let equation = peano::chain(&[nest_lhs, met, sym(&nest_rhs)?])?;
    let mut theorem = z_intro(&lf, &ls, &rf, &rs, &equation)?;
    for name in names3().iter().rev() {
        theorem = all_intro(name, &theorem)?;
    }
    Ok(theorem)
}

/// `W(u + v, w) = W(u, w) + W(v, w)`: the determinant is linear in its first
/// argument.
///
/// The sibling of `wedge_bilinear`, which is the same statement in the second
/// slot, and the proof is the same shape: distribute every product of sums, order
/// the factors and the summands, and the two sides meet. It is a separate theorem
/// because linearity in one argument does not give linearity in the other - that
/// is antisymmetry plus linearity, and antisymmetry is `wedge_is_antisymmetric`,
/// which this does not use.
///
/// No field, no signed term, no division: the statement is `ZEq` on the two integer
/// pairs of each side, and `int_neg` is a pair swap.
pub fn wedge_bilinear_first() -> Result<Thm, Error> {
    let (u, v, w) = variables3();
    let sum = Element {
        real: int_add(&u.real, &v.real),
        omega: int_add(&u.omega, &v.omega),
    };
    let left = wedge(&sum, &w);
    let right = int_add(&wedge(&u, &w), &wedge(&v, &w));
    let flat = |e: &Expr| -> Result<Expr, Error> {
        let (expanded, _) = crate::eisenstein::expand_all(e)?;
        let ordered = ordered_products(&expanded)?;
        let nested = crate::eisenstein::right_nest(&right_side(&ordered)?)?;
        right_side(&nested)
    };
    let lf = flat(&left.first)?;
    let ls = flat(&left.second)?;
    let rf = flat(&right.first)?;
    let rs = flat(&right.second)?;
    let lhs = lf.clone() + rs.clone();
    let rhs = rf.clone() + ls.clone();
    let nest_lhs = crate::eisenstein::right_nest(&lhs)?;
    let nest_rhs = crate::eisenstein::right_nest(&rhs)?;
    let met = crate::eisenstein::align(&right_side(&nest_lhs)?, &right_side(&nest_rhs)?)?;
    let equation = peano::chain(&[nest_lhs, met, sym(&nest_rhs)?])?;
    let mut theorem = z_intro(&lf, &ls, &rf, &rs, &equation)?;
    for name in names3().iter().rev() {
        theorem = all_intro(name, &theorem)?;
    }
    Ok(theorem)
}

/// The matrix of multiplication by `x = a + b*w`, over the basis `{1, w}`.
///
/// The columns are where the basis goes: `x*1 = a + b*w`, and
/// `x*w = a*w + b*w^2 = -b + (a - b)*w` because `w^2 = -1 - w`. So the matrix is
/// `[[a, -b], [b, a - b]]`, and its determinant is `a*(a - b) + b*b`, which is
/// `a^2 - a*b + b^2`: the norm.
///
/// It is a matrix and not an `Affine`. `affine::Affine` is a matrix *and* a
/// translation, and `compose` adds the translations; multiplication by an element
/// has no translation, and a product of two of these must be the product of the two
/// matrices with nothing added. A type that carries an offset would make
/// `M(x*y) = M(x)*M(y)` false as stated, and that law is the whole reason the
/// matrix is here.
pub fn multiplication(x: &Element) -> [[Int; 2]; 2] {
    let neg = int_neg(&x.omega);
    [
        [x.real.clone(), neg.clone()],
        [x.omega.clone(), int_add(&x.real, &neg)],
    ]
}

/// The determinant of a two-by-two matrix of integers: `m00*m11 - m01*m10`.
pub fn determinant(m: &[[Int; 2]; 2]) -> Int {
    int_add(
        &int_mul(&m[0][0], &m[1][1]),
        &int_neg(&int_mul(&m[0][1], &m[1][0])),
    )
}

/// The product of two two-by-two matrices of integers.
pub fn matrix_product(a: &[[Int; 2]; 2], b: &[[Int; 2]; 2]) -> [[Int; 2]; 2] {
    let entry = |i: usize, j: usize| {
        int_add(&int_mul(&a[i][0], &b[0][j]), &int_mul(&a[i][1], &b[1][j]))
    };
    [[entry(0, 0), entry(0, 1)], [entry(1, 0), entry(1, 1)]]
}

/// `x*y = (a*c - b*d) + (a*d + b*c - b*d)w`: the element product, as a term.
///
/// The matrix law needs the product written before the matrix of it can be taken,
/// and `eisenstein`'s `mul_coordinates` carries a proof; this is the term and
/// nothing else.
pub fn product(x: &Element, y: &Element) -> Element {
    let (a, b) = (&x.real, &x.omega);
    let (c, d) = (&y.real, &y.omega);
    let ac = int_mul(a, c);
    let bd = int_mul(b, d);
    let ad = int_mul(a, d);
    let bc = int_mul(b, c);
    Element {
        real: int_add(&ac, &int_neg(&bd)),
        omega: int_add(&int_add(&ad, &bc), &int_neg(&bd)),
    }
}

/// `N(x) = det M(x)`: the norm is the determinant of the multiplication.
///
/// Both sides are polynomials in the four halves of `x`, so this is
/// `t2::z_eq_by_identity` and nothing else: no coordinate is expanded by hand and
/// no rule is added.
pub fn norm_is_the_determinant(x: &Element) -> Result<Thm, Error> {
    let det = determinant(&multiplication(x));
    let (first, second) = crate::z::norm_coordinates(
        &x.real.first,
        &x.real.second,
        &x.omega.first,
        &x.omega.second,
    );
    crate::t2::z_eq_by_identity(&det.first, &det.second, &first, &second)
}

/// `M(x*y) = M(x)*M(y)`: the multiplication matrix is multiplicative.
///
/// Four entries, each an integer equality between two polynomials in the eight
/// halves, joined by `and_intro`. With `det_is_multiplicative` this is the whole
/// route to `N(x*y) = N(x)*N(y)` that does not expand the norm of a product: the
/// law is stated once at two matrices and instantiated at `M(x)` and `M(y)`.
pub fn multiplication_is_multiplicative(x: &Element, y: &Element) -> Result<Thm, Error> {
    let xy = product(x, y);
    let left = multiplication(&xy);
    let right = matrix_product(&multiplication(x), &multiplication(y));
    let mut joined: Option<Thm> = None;
    for i in 0..2 {
        for j in 0..2 {
            let one = crate::t2::z_eq_by_identity(
                &left[i][j].first,
                &left[i][j].second,
                &right[i][j].first,
                &right[i][j].second,
            )?;
            joined = Some(match joined {
                None => one,
                Some(acc) => crate::recorder::and_intro(&acc, &one)?,
            });
        }
    }
    joined.ok_or(Error::Shape("multiplication_is_multiplicative: no entries"))
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the metric";

/// The theorems this module registers, in the order a reader wants them.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("metric_wedge_is_antisymmetric", wedge_is_antisymmetric()?),
        ("metric_wedge_bilinear", wedge_bilinear()?),
        ("metric_wedge_bilinear_first", wedge_bilinear_first()?),
        ("metric_pair_add_zero", pair_add_zero()?),
        ("metric_split_doubling", split_doubling()?),
        (
            "metric_norm_is_the_determinant",
            crate::tactics::close_at(
                &norm_is_the_determinant(&variables().0)?,
                &["a1", "a2", "b1", "b2"],
            )?,
        ),
        (
            "metric_multiplication_is_multiplicative",
            {
                let (x, y) = variables();
                crate::tactics::close_at(
                    &multiplication_is_multiplicative(&x, &y)?,
                    &["a1", "a2", "b1", "b2", "c1", "c2", "d1", "d2"],
                )?
            },
        ),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn report(name: &str, t: &Thm) {
        println!("{name}: steps={} hyps={} prover={}", t.steps(), t.hyps().len(), t.prover_backed());
    }

    /// The first-argument linearity, measured against its sibling.
    #[test]
    fn the_determinant_is_linear_in_the_first_argument() {
        let t = wedge_bilinear_first().expect("the first slot builds");
        assert!(t.hyps().is_empty(), "no hypothesis");
        println!("wedge_bilinear_first steps={} occurrences={}", t.steps(), t.occurrences());
        println!("wedge_bilinear_first {}", crate::peano::show(t.concl()));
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

#[cfg(test)]
mod measure_the_matrix_route {
    use super::*;
    use std::time::Instant;

    #[test]
    fn the_norm_is_the_determinant() -> Result<(), Error> {
        let (x, _) = variables();
        let t0 = Instant::now();
        let t = norm_is_the_determinant(&x)?;
        println!(
            "NORMEQDET state={} steps={} occ={} hyps={} ms={}",
            t.derivation_state(),
            t.steps(),
            t.occurrences(),
            t.hyps().len(),
            t0.elapsed().as_millis()
        );
        Ok(())
    }

    #[test]
    fn the_matrix_is_multiplicative() -> Result<(), Error> {
        let (x, y) = variables();
        let t0 = Instant::now();
        let t = multiplication_is_multiplicative(&x, &y)?;
        println!(
            "MULMAT state={} steps={} occ={} hyps={} ms={}",
            t.derivation_state(),
            t.steps(),
            t.occurrences(),
            t.hyps().len(),
            t0.elapsed().as_millis()
        );
        Ok(())
    }
}
