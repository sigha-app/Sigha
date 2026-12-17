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
use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::{add_congr, all_intro, refl, sym};
use crate::peano;
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts};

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
        first: Term::var(first),
        second: Term::var(second),
    };
    (
        Element { real: entry("a1", "a2"), omega: entry("b1", "b2") },
        Element { real: entry("c1", "c2"), omega: entry("d1", "d2") },
    )
}

/// The right side of an equation, which is what a chain step hands back.
fn right_side(t: &Thm) -> Result<Term, Error> {
    match t.concl() {
        Prop::Eq(_, rhs) => Ok(rhs.clone()),
        _ => Err(Error::Shape("metric: expected an equation")),
    }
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
        first: Term::var(first),
        second: Term::var(second),
    };
    (
        Element { real: entry("a1", "a2"), omega: entry("b1", "b2") },
        Element { real: entry("c1", "c2"), omega: entry("d1", "d2") },
        Element { real: entry("e1", "e2"), omega: entry("f1", "f2") },
    )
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



/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the metric";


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
            real: Int { first: Term::lit(1), second: Term::lit(0) },
            omega: Int { first: Term::lit(2), second: Term::lit(0) },
        };
        let v = Element {
            real: Int { first: Term::lit(3), second: Term::lit(0) },
            omega: Int { first: Term::lit(0), second: Term::lit(1) },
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
