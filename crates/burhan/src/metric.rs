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

use crate::affine::{int_add, int_lit, int_mul, int_neg, Int};
use crate::kernel::{all_elim, assume, imp_intro, Error, Expr, Prop, Thm};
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
pub fn sub(u: &Element, v: &Element) -> Element {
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

/// `e` with every product opened over the sums in it, and the proof.
///
/// A coordinate is a sum of products of sums, so the identity between two
/// coordinates is an identity between two sums of monomials and nothing compares
/// them until the products are open. `eisenstein::expand_mul` opens one product at
/// a time, and the congruence carries it through the sum.
pub fn expand_all(e: &Expr) -> Result<Thm, Error> {
    match e {
        Expr::Add(l, r) => add_congr(&expand_all(l)?, &expand_all(r)?),
        Expr::Mul(a, b) => crate::eisenstein::expand_mul(a, b),
        _ => refl(e),
    }
}

/// `left = right` for two sums of monomials: open the products, right-nest, align.
///
/// This is the whole of how a polynomial identity is proved here without a search:
/// `expand_all` on each side, `right_nest` to the one bracketing, `align` to carry
/// each term of one sum to the front of the other, and `sym` to put the two
/// expansions back on their own sides.
pub fn same_sum(left: &Expr, right: &Expr) -> Result<Thm, Error> {
    if left == right {
        return refl(left);
    }
    let to_left = expand_all(left)?;
    let to_right = expand_all(right)?;
    // A monomial's two factors are the same monomial whichever way round they are
    // written, and `align` matches terms: `ordered_products` is what makes the two
    // sides the same terms and not only the same products.
    let ordered_left = ordered_products(&right_side(&to_left)?)?;
    let ordered_right = ordered_products(&right_side(&to_right)?)?;
    let nested_left = crate::eisenstein::right_nest(&right_side(&ordered_left)?)?;
    let nested_right = crate::eisenstein::right_nest(&right_side(&ordered_right)?)?;
    let met = crate::eisenstein::align(&right_side(&nested_left)?, &right_side(&nested_right)?)?;
    peano::chain(&[
        to_left,
        ordered_left,
        nested_left,
        met,
        sym(&nested_right)?,
        sym(&ordered_right)?,
        sym(&to_right)?,
    ])
}

/// `ZEq(left, right)` from the equation between the two pairs, quantified over
/// `names`. The equation itself is `same_sum`; there is no search anywhere.
pub fn statement(left: &Int, right: &Int, names: &[String]) -> Result<Thm, Error> {
    let equation = same_sum(
        &(left.first.clone() + right.second.clone()),
        &(right.first.clone() + left.second.clone()),
    )?;
    let mut theorem = z_intro(&left.first, &left.second, &right.first, &right.second, &equation)?;
    for name in names.iter().rev() {
        theorem = all_intro(name, &theorem)?;
    }
    Ok(theorem)
}

/// `B(u, v) = N(u + v) - N(u) - N(v)`: the polar identity.
pub fn polarization() -> Result<Thm, Error> {
    let (u, v) = variables();
    let right = int_add(
        &int_add(&norm(&add(&u, &v)), &int_neg(&norm(&u))),
        &int_neg(&norm(&v)),
    );
    statement(&pairing(&u, &v), &right, &names())
}

/// `N(u + v) = N(u) + N(v) + B(u, v)`: the polarization identity read for the norm.
pub fn norm_of_a_sum() -> Result<Thm, Error> {
    let (u, v) = variables();
    let right = int_add(&int_add(&norm(&u), &norm(&v)), &pairing(&u, &v));
    statement(&norm(&add(&u, &v)), &right, &names())
}

/// `N(u - v) = N(u) + N(v) - B(u, v)`: the same identity at `-v`.
pub fn norm_of_a_difference() -> Result<Thm, Error> {
    let (u, v) = variables();
    let right = int_add(&int_add(&norm(&u), &norm(&v)), &int_neg(&pairing(&u, &v)));
    statement(&norm(&sub(&u, &v)), &right, &names())
}

/// `B(u, v) = B(v, u)`: the polar form is symmetric.
pub fn pairing_is_symmetric() -> Result<Thm, Error> {
    let (u, v) = variables();
    statement(&pairing(&u, &v), &pairing(&v, &u), &names())
}

/// `N(u + v) + N(u - v) = 2N(u) + 2N(v)`: the parallelogram law.
pub fn parallelogram() -> Result<Thm, Error> {
    let (u, v) = variables();
    let left = int_add(&norm(&add(&u, &v)), &norm(&sub(&u, &v)));
    let right = int_add(&twice(&norm(&u)), &twice(&norm(&v)));
    statement(&left, &right, &names())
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

/// `B(u, v) = 0  =>  N(u + v) = N(u) + N(v)`: Pythagoras, for a right angle.
///
/// The hypothesis is the integer zero written as a pair, and what it gives is the
/// pairing added to a sum and then taken off again: `N(u+v) = S + B` with `B = 0`
/// is `N(u+v) = S`. The angle itself is not here and cannot be: `cos` and `sin`
/// need the square root this language does not have, and orthogonality is the
/// pairing vanishing rather than an angle being a right angle.
pub fn pythagoras_when_orthogonal() -> Result<Thm, Error> {
    let (u, v) = variables();
    let pairing_uv = pairing(&u, &v);
    let zero = int_lit(0, 0);
    let hypothesis = Prop::ZEq(
        pairing_uv.first.clone(),
        pairing_uv.second.clone(),
        zero.first.clone(),
        zero.second.clone(),
    );
    let assumed = assume(hypothesis.clone())?;
    let mut forward = norm_of_a_sum()?;
    for name in names() {
        forward = all_elim(&forward, &Expr::var(&name))?;
    }
    let sum = int_add(&norm(&u), &norm(&v));
    let reflexive = crate::z::z_refl(&sum.first, &sum.second)?;
    let with_zero = crate::z::z_add_congr(&reflexive, &assumed)?;
    let mut take_zero = pair_add_zero()?;
    take_zero = all_elim(&take_zero, &sum.first)?;
    take_zero = all_elim(&take_zero, &sum.second)?;
    let cancelled = crate::z::z_trans(&with_zero, &take_zero)?;
    let theorem = crate::z::z_trans(&forward, &cancelled)?;
    let mut theorem = imp_intro(&hypothesis, &theorem)?;
    for name in names().iter().rev() {
        theorem = all_intro(name, &theorem)?;
    }
    Ok(theorem)
}

/// `W(u + v, w) = W(u, w) + W(v, w)`: the determinant is additive in the first
/// argument.
///
/// This is what makes `ad - bc` an area and not only a formula: an area is additive
/// over the pieces it is cut into, alternating (which is the antisymmetry below) and
/// normalised (which is the unit cell after this). Those three are the definition of
/// a signed area, and the determinant is the only function with them - so the
/// triangle `0, u, v` has the area the determinant gives it, in units of the
/// fundamental cell, without a `3` or a half ever entering a statement.
///
/// The proof is `same_sum`: four products of sums opened by `distrib`, the eight
/// monomials matched, nothing searched for.
pub fn determinant_is_additive_in_the_first_argument() -> Result<Thm, Error> {
    let (u, v, w) = three_variables();
    let left = wedge(&add(&u, &v), &w);
    let right = int_add(&wedge(&u, &w), &wedge(&v, &w));
    statement(&left, &right, &three_names())
}

/// `W(u, v + w) = W(u, v) + W(u, w)`: the determinant is additive in the second
/// argument.
pub fn determinant_is_additive_in_the_second_argument() -> Result<Thm, Error> {
    let (u, v, w) = three_variables();
    let left = wedge(&u, &add(&v, &w));
    let right = int_add(&wedge(&u, &v), &wedge(&u, &w));
    statement(&left, &right, &three_names())
}

/// `W(1, w) = 1`: the fundamental cell is the unit of area.
///
/// `1` and `w` are the two generators, and the parallelogram they span is the cell
/// the lattice is counted in. Saying its area is `1` is saying the determinant is
/// measured in cells, which is why nothing in this module carries the `sqrt 3 / 2`
/// that turns a cell into a Euclidean area: that factor is a change of unit, and a
/// change of unit is not a theorem.
pub fn unit_cell_is_the_unit_area() -> Result<Thm, Error> {
    let one = Element { real: int_lit(1, 0), omega: int_lit(0, 0) };
    let omega = Element { real: int_lit(0, 0), omega: int_lit(1, 0) };
    statement(&wedge(&one, &omega), &int_lit(1, 0), &[])
}

/// The theorems this module registers, in the order a reader wants them.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("metric_polarization", polarization()?),
        ("metric_norm_of_a_sum", norm_of_a_sum()?),
        ("metric_norm_of_a_difference", norm_of_a_difference()?),
        ("metric_pairing_is_symmetric", pairing_is_symmetric()?),
        ("metric_parallelogram", parallelogram()?),
        ("metric_wedge_is_antisymmetric", wedge_is_antisymmetric()?),
        ("metric_pair_add_zero", pair_add_zero()?),
        ("metric_split_doubling", split_doubling()?),
        ("metric_pythagoras_when_orthogonal", pythagoras_when_orthogonal()?),
        ("metric_determinant_is_additive_in_the_first_argument", determinant_is_additive_in_the_first_argument()?),
        ("metric_determinant_is_additive_in_the_second_argument", determinant_is_additive_in_the_second_argument()?),
        ("metric_unit_cell_is_the_unit_area", unit_cell_is_the_unit_area()?),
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
