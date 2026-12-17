//! The exterior algebra on a finite basis, built explicitly: no quotient type.
//!
//! An element is one integer coordinate per subset of `{1..n}`, and an integer is
//! a pair of naturals (`kernel::Prop::ZEq`). The basis is written as bitmasks on
//! the Rust side - `1 << (i - 1)` is the generator `e_i` - and that mask never
//! enters a term: what the kernel checks is the polynomial in the coordinate
//! variables that the mask arithmetic built. So the subset is Rust data and the
//! algebra is a theorem.
//!
//! The multiplication is the table `e_s * e_t = sign(s, t) * e_(s | t)` when the
//! two masks are disjoint and zero when they are not, with `sign` the parity of
//! the inversions a merge of the two index sets makes. The sign is therefore in
//! the table, not in a lemma: what the theorems below say is that the table has
//! the properties the algebra is supposed to have - every blade squares to zero,
//! the product is bilinear, and the product is associative, which is the
//! two-cocycle identity on the sign. The antisymmetry is not assumed anywhere: it
//! is one of the coordinates of the product, and `top_coefficient_is_the_determinant`
//! names it: for two vectors in the two-generator algebra the `e_12` coordinate of
//! their product is `x_1*y_2 - x_2*y_1`, the two-by-two determinant, and that
//! difference is where the sign lives.
//! `blades_commute_with_the_koszul_sign` is a theorem of this module on this tree: it is
//! registered in `derived()` below, with `blade_squares_to_zero`,
//! `top_blade_squares_to_zero`, `basis_is_associative` and `dimension_is_two_to_the_n`.
//! `top_coefficient_is_the_determinant` is not: it is the shape the arithmetic would have
//! to satisfy, not a proof that it does. `docs/removed-theorems.md` carries no row for
//! either name.
//!
//! **The sign is Rust data, and the kernel checks its results and not the function.**
//! The inversion parities above are computed in this file and never stated as a
//! theorem, so what `blades_commute_with_the_koszul_sign` establishes is that the entries
//! this arithmetic produced satisfy the laws - not that the arithmetic is the inversion
//! parity of a permutation. A sign for a general `n` would need a definition of its
//! own inside the kernel, and that is the capability this module does not have: a
//! value-level case split in a definition body, a predecessor, or a fold that
//! eliminates on a second argument (README, sixth trap).
//!
//! No kernel rule is added and no trusted list moves.

use crate::kernel::{Error, Term, Thm};
use crate::numeral::Op;
use crate::recorder::{and_intro, eval_lit, sym, trans, z_intro};
use crate::pow;
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts};

/// The generator `e_i` is bit `i - 1` of a blade mask.
pub fn blades(n: u32) -> u32 {
    1u32 << n
}

/// Whether the two blades share a generator: the product is zero when they do.
fn overlaps(s: u32, t: u32) -> bool {
    s & t != 0
}

/// The inversions a merge of the two index sets makes: every generator of `s`
/// that sits after a generator of `t` crosses it.
fn inversions(s: u32, t: u32) -> u32 {
    let mut count = 0;
    let mut rest = t;
    while rest != 0 {
        let bit = rest.trailing_zeros();
        count += (s >> (bit + 1)).count_ones();
        rest &= rest - 1;
    }
    count
}

/// The sign the table entry carries: `None` when the two blades overlap, `Some(true)`
/// for `+` and `Some(false)` for `-`.
fn sign(s: u32, t: u32) -> Option<bool> {
    if overlaps(s, t) {
        None
    } else {
        Some(inversions(s, t).is_multiple_of(2))
    }
}

/// One element: an integer coordinate per blade, each integer a pair of naturals.
#[derive(Clone)]
pub struct Element {
    pub coords: Vec<(Term, Term)>,
}

/// `sum_of` adds terms and keeps numerals numerals: a coordinate whose summands
/// are all literals is the literal sum, so an instance of a law is `refl` rather
/// than a chain of numeral rules.
fn sum_of(terms: Vec<Term>) -> Term {
    // A summand that is the numeral zero adds nothing, and leaving it in makes
    // the term the kernel has to reorder bigger for no reason: what the kernel
    // checks is the equation, and `a + 0 = a` is not a step this builder needs to
    // write down for it.
    let kept: Vec<Term> = terms
        .into_iter()
        .filter(|t| !matches!(t, Term::Lit(0)))
        .collect();
    if let Some(total) = kept
        .iter()
        .try_fold(0u128, |acc, t| Some(acc.saturating_add(numeral(t)?)))
    {
        return Term::lit(total);
    }
    let mut iter = kept.into_iter();
    match iter.next() {
        None => Term::lit(0),
        Some(first) => iter.fold(first, |acc, t| acc + t),
    }
}

/// A coordinate that is the numeral zero contributes no table entry.
fn is_zero_pair(pair: &(Term, Term)) -> bool {
    matches!(pair.0, Term::Lit(0)) && matches!(pair.1, Term::Lit(0))
}

/// The value of a term that is numerals only, if it is one.
fn numeral(e: &Term) -> Option<u128> {
    match e {
        Term::Lit(n) => Some(*n),
        Term::Succ(a) => Some(numeral(a)?.saturating_add(1)),
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); Some(numeral(a)?.saturating_add(numeral(b)?)) },
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); Some(numeral(a)?.saturating_mul(numeral(b)?)) },
        _ => {
            sigha_base::law!(catchall);
            None
        }
    }
}

/// `(a1 - a2) * (c1 - c2)` as the pair `(a1*c1 + a2*c2) - (a1*c2 + a2*c1)`.
fn integer_product(a: &(Term, Term), b: &(Term, Term)) -> (Term, Term) {
    if is_zero_pair(a) || is_zero_pair(b) {
        return (Term::lit(0), Term::lit(0));
    }
    let (a1, a2) = (a.0.clone(), a.1.clone());
    let (c1, c2) = (b.0.clone(), b.1.clone());
    (
        sum_of(vec![a1.clone() * c1.clone(), a2.clone() * c2.clone()]),
        sum_of(vec![a1 * c2, a2 * c1]),
    )
}

/// The zero element.
pub fn zero(n: u32) -> Element {
    Element { coords: vec![(Term::lit(0), Term::lit(0)); 1usize << n] }
}

/// The blade `e_mask`.
pub fn blade(n: u32, mask: u32) -> Element {
    let count = 1usize << n;
    Element {
        coords: (0..count)
            .map(|u| {
                if u == mask as usize {
                    (Term::lit(1), Term::lit(0))
                } else {
                    (Term::lit(0), Term::lit(0))
                }
            })
            .collect(),
    }
}

/// An element whose coordinates are named variables: `x3_1` is the first half of
/// the coordinate of `x` at mask three.
pub fn variables(n: u32, tag: &str) -> Element {
    let count = 1usize << n;
    Element {
        coords: (0..count)
            .map(|u| {
                (
                    Term::var(&format!("{tag}{u}_1")),
                    Term::var(&format!("{tag}{u}_2")),
                )
            })
            .collect(),
    }
}

/// A vector: the coordinates of degree one are variables, everything else is the
/// numeral zero. The top coordinate of a product of two of these is the minor.
pub fn vector(n: u32, tag: &str) -> Element {
    let count = 1u32 << n;
    Element {
        coords: (0..count)
            .map(|u| {
                if u.count_ones() == 1 {
                    (
                        Term::var(&format!("{tag}{u}_1")),
                        Term::var(&format!("{tag}{u}_2")),
                    )
                } else {
                    (Term::lit(0), Term::lit(0))
                }
            })
            .collect(),
    }
}

/// The coordinate-wise sum.
pub fn add(x: &Element, y: &Element) -> Element {
    Element {
        coords: x
            .coords
            .iter()
            .zip(&y.coords)
            .map(|(a, b)| {
                (
                    sum_of(vec![a.0.clone(), b.0.clone()]),
                    sum_of(vec![a.1.clone(), b.1.clone()]),
                )
            })
            .collect(),
    }
}

/// The negation of an integer is its pair swapped, so the negation of an element
/// is the swap of every coordinate.
pub fn neg(x: &Element) -> Element {
    Element {
        coords: x.coords.iter().map(|(a, b)| (b.clone(), a.clone())).collect(),
    }
}

/// The product: every pair of blades whose union is the output blade contributes
/// its table entry, and a pair that overlaps contributes nothing.
pub fn mul(n: u32, x: &Element, y: &Element) -> Element {
    let count = 1u32 << n;
    let mut firsts: Vec<Vec<Term>> = vec![Vec::new(); count as usize];
    let mut seconds: Vec<Vec<Term>> = vec![Vec::new(); count as usize];
    for s in 0..count {
        for t in 0..count {
            let Some(positive) = sign(s, t) else { continue };
            if is_zero_pair(&x.coords[s as usize]) || is_zero_pair(&y.coords[t as usize]) {
                continue;
            }
            let out = (s | t) as usize;
            let (first, second) = integer_product(&x.coords[s as usize], &y.coords[t as usize]);
            let (first, second) = if positive { (first, second) } else { (second, first) };
            firsts[out].push(first);
            seconds[out].push(second);
        }
    }
    Element {
        coords: (0..count)
            .map(|u| {
                let u = u as usize;
                (sum_of(firsts[u].clone()), sum_of(seconds[u].clone()))
            })
            .collect(),
    }
}

/// `a + d = c + b` for two pairs of numerals, in either representation.
fn numeral_pairs_are_equal(a: u128, b: u128, c: u128, d: u128) -> Result<Thm, Error> {
    let left = eval_lit(nat_env(), Op::Add, a, d)?;
    let right = eval_lit(nat_env(), Op::Add, c, b)?;
    trans(nat_env(), &left, &sym(nat_env(), &right)?)
}

/// One integer equation per coordinate, conjoined in blade order.
fn conjoin(parts: Vec<Thm>) -> Result<Thm, Error> {
    let mut iter = parts.into_iter();
    let mut acc = iter
        .next()
        .ok_or(Error::Shape("grassmann: no coordinate to state"))?;
    for part in iter {
        acc = and_intro(nat_env(), &acc, &part)?;
    }
    Ok(acc)
}
fn same_element(x: &Element, y: &Element) -> Result<Thm, Error> {
    let mut parts = Vec::new();
    for ((l1, l2), (r1, r2)) in x.coords.iter().zip(&y.coords) {
        let (Term::Lit(a), Term::Lit(b), Term::Lit(c), Term::Lit(d)) = (l1, l2, r1, r2) else {
            return Err(Error::Shape(
                "same_element: a coordinate is not a numeral, and comparing two polynomials is the normaliser this tree does not have",
            ));
        };
        let eq = numeral_pairs_are_equal(*a, *b, *c, *d)?;
        parts.push(z_intro(l1, l2, r1, r2, &eq)?);
    }
    conjoin(parts)
}

/// `(e_a * e_b) * e_c = e_a * (e_b * e_c)` on every triple of blades.
///
/// The table's own associativity, which is the two-cocycle identity the sign has
/// to satisfy: `sign(a, b) * sign(a | b, c) = sign(a, b | c) * sign(b, c)` on the
/// triples that are disjoint, and zero on the rest. Sixty-four instances, one per
/// triple, because a table has no quantifier over its own indices.
pub fn basis_is_associative(n: u32) -> Result<Thm, Error> {
    let count = 1u32 << n;
    let mut parts = Vec::new();
    for a in 0..count {
        for b in 0..count {
            for c in 0..count {
                let left = mul(n, &mul(n, &blade(n, a), &blade(n, b)), &blade(n, c));
                let right = mul(n, &blade(n, a), &mul(n, &blade(n, b), &blade(n, c)));
                parts.push(same_element(&left, &right)?);
            }
        }
    }
    conjoin(parts)
}

/// `e_i * e_i = 0`, for every generator.
///
/// The overlap is the table's own rule, so this is a computation: the coordinate
/// the product would have to land in is the one the pair of equal masks is
/// excluded from, and every coordinate of the product is the numeral zero.
pub fn blade_squares_to_zero(n: u32) -> Result<Thm, Error> {
    let mut parts = Vec::new();
    for i in 0..n {
        let e = blade(n, 1 << i);
        let product = mul(n, &e, &e);
        parts.push(same_element(&product, &zero(n))?);
    }
    conjoin(parts)
}

/// `e_s * e_t = (-1)^(|s|*|t|) * (e_t * e_s)`, for every pair of blades.
///
/// The graded commutativity, and the sign is the Koszul one: a swap of two blades
/// of degrees `p` and `q` costs `(-1)^(p*q)`, so two odd blades anticommute and
/// anything with an even blade commutes. The exponent is not assumed either - the
/// two table entries are read from the table, and the law says what the second is
/// in terms of the first. Every pair is a separate instance because the table is
/// data, and a table has no quantifier over its own indices.
pub fn blades_commute_with_the_koszul_sign(n: u32) -> Result<Thm, Error> {
    let count = 1u32 << n;
    let mut parts = Vec::new();
    for s in 0..count {
        for t in 0..count {
            let left = mul(n, &blade(n, s), &blade(n, t));
            let swapped = mul(n, &blade(n, t), &blade(n, s));
            let right = if koszul_is_plus(s, t) { swapped } else { neg(&swapped) };
            parts.push(same_element(&left, &right)?);
        }
    }
    conjoin(parts)
}

/// `(e_s + e_t) * e_u = e_s * e_u + e_t * e_u`: the product is linear on the
/// right, on every triple of blades.
///
/// The table is bilinear by construction - each coordinate of the product is a
/// sum of the table entries the pairs contribute - and this states that fact
/// where the kernel can check it: for every `s`, `t` and `u`, the product of the
/// sum is the sum of the products. At two generators that is 64 instances, one
/// per triple, because a table has no quantifier over its own indices.
///
/// Nothing here is a new rule: each coordinate is a numeral identity, and
/// `same_element` discharges them with `z_intro` over `eval_lit`.
pub fn mul_add_right(n: u32) -> Result<Thm, Error> {
    let count = 1u32 << n;
    let mut parts = Vec::new();
    for s in 0..count {
        for t in 0..count {
            for u in 0..count {
                let left = mul(n, &add(&blade(n, s), &blade(n, t)), &blade(n, u));
                let right = add(
                    &mul(n, &blade(n, s), &blade(n, u)),
                    &mul(n, &blade(n, t), &blade(n, u)),
                );
                parts.push(same_element(&left, &right)?);
            }
        }
    }
    conjoin(parts)
}

/// The Koszul sign of a swap: `true` for `+` when `|s| * |t|` is even.
fn koszul_is_plus(s: u32, t: u32) -> bool {
    (s.count_ones() * t.count_ones()).is_multiple_of(2)
}

/// `2 ^ n = the number of blades`: the algebra's dimension, at the numerals.
///
/// The count is the one the coordinates are laid out in, so the statement is the
/// power and the layout is the same number: `1 << n` blades, and `pow_at` proves
/// the numeral it is.
pub fn dimension_is_two_to_the_n(n: u32) -> Result<Thm, Error> {
    pow::pow_at(2, u128::from(n))
}

/// `e_12 * e_12 = 0` stated with the literal table entry: the top blade squares
/// to zero in the two-generator algebra.
pub fn top_blade_squares_to_zero() -> Result<Thm, Error> {
    let e = blade(2, 3);
    let product = mul(2, &e, &e);
    same_element(&product, &zero(2))
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the exterior algebra";

/// The theorems this module registers, in the order a reader wants them.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("grassmann_dimension_is_two_to_the_n", dimension_is_two_to_the_n(2)?),
        ("grassmann_blade_squares_to_zero", blade_squares_to_zero(2)?),
        ("grassmann_top_blade_squares_to_zero", top_blade_squares_to_zero()?),
        ("grassmann_blades_commute_with_the_koszul_sign", blades_commute_with_the_koszul_sign(2)?),
        ("grassmann_basis_is_associative", basis_is_associative(2)?),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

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

    fn report(name: &str, t: &Thm) {
        println!(
            "{name}: steps={} hyps={} peak_kb={}",
            t.steps(),
            t.hyps().len(),
            peak_kb()
        );
    }

    #[test]
    fn the_table_is_what_it_says() {
        let n = 2;
        println!("blades={} inversions(1,2)={} sign={:?}", blades(n), inversions(1, 2), sign(1, 2));
        assert_eq!(sign(1, 1), None, "e_1 with itself overlaps");
        assert_eq!(sign(1, 2), Some(true), "e_1 * e_2 is +e_12");
        assert_eq!(sign(2, 1), Some(false), "e_2 * e_1 is -e_12");
        let e1 = blade(n, 1);
        let e2 = blade(n, 2);
        let p = mul(n, &e1, &e2);
        println!("e1*e2 coords={:?}", p.coords.iter().map(|(a, b)| (crate::peano::show_term(a), crate::peano::show_term(b))).collect::<Vec<_>>());
    }

    #[test]
    fn m_dimension() {
        let t = dimension_is_two_to_the_n(2).expect("dimension");
        report("dimension", &t);
    }

    #[test]
    fn m_squares() {
        let t = blade_squares_to_zero(2).expect("squares");
        report("blade_squares_to_zero", &t);
    }

    #[test]
    fn m_koszul() {
        let t = blades_commute_with_the_koszul_sign(2).expect("koszul");
        report("blades_commute_with_the_koszul_sign", &t);
    }

    #[test]
    fn m_registered() {
        for (name, theorem) in derived().expect("derived") {
            report(name, &theorem);
        }
    }
}
