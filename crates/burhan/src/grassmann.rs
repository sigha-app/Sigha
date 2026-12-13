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
//!
//! **The sign is Rust data, and the kernel checks its results and not the function.**
//! The inversion parities above are computed in this file and never stated as a
//! theorem, so what `blades_commute_with_the_koszul_sign` and
//! `top_coefficient_is_the_determinant` establish is that the entries this
//! arithmetic produced satisfy the laws - not that the arithmetic is the inversion
//! parity of a permutation. A sign for a general `n` would need a definition of its
//! own inside the kernel, and that is the capability this module does not have: a
//! value-level case split in a definition body, a predecessor, or a fold that
//! eliminates on a second argument (README, sixth trap).
//!
//! No kernel rule is added and no trusted list moves.

use crate::kernel::{
    all_intro, and_intro, eval_lit, sym, trans, z_intro, Error, Expr, Op, Thm,
};
use crate::{pow, prove};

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
    pub coords: Vec<(Expr, Expr)>,
}

/// `sum_of` adds terms and keeps numerals numerals: a coordinate whose summands
/// are all literals is the literal sum, so an instance of a law is `refl` rather
/// than a chain of numeral rules.
fn sum_of(terms: Vec<Expr>) -> Expr {
    // A summand that is the numeral zero adds nothing, and leaving it in makes
    // the term the kernel has to reorder bigger for no reason: what the kernel
    // checks is the equation, and `a + 0 = a` is not a step this builder needs to
    // write down for it.
    let kept: Vec<Expr> = terms
        .into_iter()
        .filter(|t| !matches!(t, Expr::Lit(0)))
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

/// A coordinate that is the numeral zero contributes no table entry.
fn is_zero_pair(pair: &(Expr, Expr)) -> bool {
    matches!(pair.0, Expr::Lit(0)) && matches!(pair.1, Expr::Lit(0))
}

/// The value of a term that is numerals only, if it is one.
fn numeral(e: &Expr) -> Option<u128> {
    match e {
        Expr::Lit(n) => Some(*n),
        Expr::Succ(a) => Some(numeral(a)?.saturating_add(1)),
        Expr::Add(a, b) => Some(numeral(a)?.saturating_add(numeral(b)?)),
        Expr::Mul(a, b) => Some(numeral(a)?.saturating_mul(numeral(b)?)),
        _ => {
            sigha_base::law!(catchall);
            None
        }
    }
}

/// `(a1 - a2) * (c1 - c2)` as the pair `(a1*c1 + a2*c2) - (a1*c2 + a2*c1)`.
fn integer_product(a: &(Expr, Expr), b: &(Expr, Expr)) -> (Expr, Expr) {
    if is_zero_pair(a) || is_zero_pair(b) {
        return (Expr::lit(0), Expr::lit(0));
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
    Element { coords: vec![(Expr::lit(0), Expr::lit(0)); 1usize << n] }
}

/// The blade `e_mask`.
pub fn blade(n: u32, mask: u32) -> Element {
    let count = 1usize << n;
    Element {
        coords: (0..count)
            .map(|u| {
                if u == mask as usize {
                    (Expr::lit(1), Expr::lit(0))
                } else {
                    (Expr::lit(0), Expr::lit(0))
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
                    Expr::var(&format!("{tag}{u}_1")),
                    Expr::var(&format!("{tag}{u}_2")),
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
                        Expr::var(&format!("{tag}{u}_1")),
                        Expr::var(&format!("{tag}{u}_2")),
                    )
                } else {
                    (Expr::lit(0), Expr::lit(0))
                }
            })
            .collect(),
    }
}

/// The variable names of `variables`, outermost binder first.
fn variable_names(n: u32, tags: &[&str]) -> Vec<String> {
    let count = 1usize << n;
    let mut names = Vec::new();
    for tag in tags {
        for u in 0..count {
            names.push(format!("{tag}{u}_1"));
            names.push(format!("{tag}{u}_2"));
        }
    }
    names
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
    let mut firsts: Vec<Vec<Expr>> = vec![Vec::new(); count as usize];
    let mut seconds: Vec<Vec<Expr>> = vec![Vec::new(); count as usize];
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
    let left = eval_lit(Op::Add, a, d)?;
    let right = eval_lit(Op::Add, c, b)?;
    trans(&left, &sym(&right)?)
}

/// One integer equation per coordinate, conjoined in blade order.
fn conjoin(parts: Vec<Thm>) -> Result<Thm, Error> {
    let mut iter = parts.into_iter();
    let mut acc = iter
        .next()
        .ok_or(Error::Shape("grassmann: no coordinate to state"))?;
    for part in iter {
        acc = and_intro(&acc, &part)?;
    }
    Ok(acc)
}

/// The coordinates of `x` and `y` are the same integer in every blade.
fn same_element(x: &Element, y: &Element) -> Result<Thm, Error> {
    let mut parts = Vec::new();
    for ((l1, l2), (r1, r2)) in x.coords.iter().zip(&y.coords) {
        let eq = if let (Expr::Lit(a), Expr::Lit(b), Expr::Lit(c), Expr::Lit(d)) = (l1, l2, r1, r2) {
            numeral_pairs_are_equal(*a, *b, *c, *d)?
        } else {
            prove::sum_equal(&(l1.clone() + r2.clone()), &(r1.clone() + l2.clone()))?
        };
        parts.push(z_intro(l1, l2, r1, r2, &eq)?);
    }
    conjoin(parts)
}

fn close(theorem: Thm, names: &[String]) -> Result<Thm, Error> {
    let mut t = theorem;
    for name in names.iter().rev() {
        t = all_intro(name, &t)?;
    }
    Ok(t)
}

/// `x * (y + z) = x * y + x * z`, in every coordinate.
///
/// The two sides are the same polynomial written in two orders, so the proof is
/// the normal form at the terms in hand: `prove::sum_equal` on each coordinate,
/// read as the integer equation `ZEq` carries.
pub fn distributes(n: u32) -> Result<Thm, Error> {
    let x = variables(n, "x");
    let y = variables(n, "y");
    let z = variables(n, "z");
    let left = mul(n, &x, &add(&y, &z));
    let right = add(&mul(n, &x, &y), &mul(n, &x, &z));
    let theorem = same_element(&left, &right)?;
    close(theorem, &variable_names(n, &["x", "y", "z"]))
}

/// `x * y + x * z = x * (y + z)`, the same law with the sides the other way.
pub fn distributes_reverse(n: u32) -> Result<Thm, Error> {
    let x = variables(n, "x");
    let y = variables(n, "y");
    let z = variables(n, "z");
    let left = add(&mul(n, &x, &y), &mul(n, &x, &z));
    let right = mul(n, &x, &add(&y, &z));
    let theorem = same_element(&left, &right)?;
    close(theorem, &variable_names(n, &["x", "y", "z"]))
}

/// One coordinate of `x * (y + z) = x * y + x * z`, which is the size of a single
/// link in any per-coordinate construction.
pub fn distributes_coordinate(n: u32, u: usize) -> Result<Thm, Error> {
    let x = variables(n, "x");
    let y = variables(n, "y");
    let z = variables(n, "z");
    let left = mul(n, &x, &add(&y, &z));
    let right = add(&mul(n, &x, &y), &mul(n, &x, &z));
    let (l1, l2) = left.coords[u].clone();
    let (r1, r2) = right.coords[u].clone();
    let eq = prove::sum_equal(&(l1.clone() + r2.clone()), &(r1.clone() + l2.clone()))?;
    let theorem = z_intro(&l1, &l2, &r1, &r2, &eq)?;
    close(theorem, &variable_names(n, &["x", "y", "z"]))
}

/// `(x + y) * z = x * z + y * z`, the same law with the sum on the left.
pub fn distributes_on_the_left(n: u32) -> Result<Thm, Error> {
    let x = variables(n, "x");
    let y = variables(n, "y");
    let z = variables(n, "z");
    let left = mul(n, &add(&x, &y), &z);
    let right = add(&mul(n, &x, &z), &mul(n, &y, &z));
    let theorem = same_element(&left, &right)?;
    close(theorem, &variable_names(n, &["x", "y", "z"]))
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

/// `(x * e_b) * z = x * (e_b * z)`: associativity with a blade in the middle, for
/// every blade `b`.
///
/// The step the bilinear route needs first, and the cheap one of the two: a blade
/// has one nonzero coordinate, so each side is a sum of a few monomials rather
/// than of thirty-six. All four coordinates at once, because they fit.
pub fn assoc_with_a_blade_in_the_middle(n: u32, b: u32) -> Result<Thm, Error> {
    let x = variables(n, "x");
    let z = variables(n, "z");
    let e = blade(n, b);
    let left = mul(n, &mul(n, &x, &e), &z);
    let right = mul(n, &x, &mul(n, &e, &z));
    let theorem = same_element(&left, &right)?;
    close(theorem, &variable_names(n, &["x", "z"]))
}

/// The same with the blade on the left: `(e_b * y) * z = e_b * (y * z)`.
pub fn assoc_with_a_blade_on_the_left(n: u32, b: u32) -> Result<Thm, Error> {
    let y = variables(n, "y");
    let z = variables(n, "z");
    let e = blade(n, b);
    let left = mul(n, &mul(n, &e, &y), &z);
    let right = mul(n, &e, &mul(n, &y, &z));
    let theorem = same_element(&left, &right)?;
    close(theorem, &variable_names(n, &["y", "z"]))
}

/// One coordinate of `(x * y) * z = x * (y * z)`, so the four can be measured
/// and carried one at a time instead of four proof trees alive at once.
pub fn assoc_coordinate(n: u32, u: usize) -> Result<Thm, Error> {
    let x = variables(n, "x");
    let y = variables(n, "y");
    let z = variables(n, "z");
    let left = mul(n, &mul(n, &x, &y), &z);
    let right = mul(n, &x, &mul(n, &y, &z));
    let (l1, l2) = left.coords[u].clone();
    let (r1, r2) = right.coords[u].clone();
    let eq = prove::sum_equal(&(l1.clone() + r2.clone()), &(r1.clone() + l2.clone()))?;
    let theorem = z_intro(&l1, &l2, &r1, &r2, &eq)?;
    close(theorem, &variable_names(n, &["x", "y", "z"]))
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

/// The `e_12` coordinate of a product of two vectors is `x_1*y_2 - x_2*y_1`.
///
/// This is the sign written as the determinant it is: the two table entries that
/// land on `e_12` are `+e_1*e_2` and `-e_2*e_1`, and the coefficient they add up
/// to is the two-by-two minor. Nothing about antisymmetry is assumed to state it;
/// the product's own coordinate is what the right side is compared with.
pub fn top_coefficient_is_the_determinant() -> Result<Thm, Error> {
    let n = 2;
    let x = vector(n, "x");
    let y = vector(n, "y");
    let product = mul(n, &x, &y);
    let (first, second) = product.coords[3].clone();
    // x_1 * y_2 as a pair, and x_2 * y_1 as a pair; the difference is the minor.
    let (p1, p2) = integer_product(&x.coords[1], &y.coords[2]);
    let (q1, q2) = integer_product(&x.coords[2], &y.coords[1]);
    let det_first = sum_of(vec![p1, q2]);
    let det_second = sum_of(vec![p2, q1]);
    // the integer equation `first - second = det_first - det_second`, which the
    // kernel writes as `first + det_second = det_first + second`
    let left = first.clone() + det_second.clone();
    let right = det_first.clone() + second.clone();
    let eq = prove::sum_equal(&left, &right)?;
    let theorem = z_intro(&first, &second, &det_first, &det_second, &eq)?;
    let names = ["x1_1", "x1_2", "x2_1", "x2_2", "y1_1", "y1_2", "y2_1", "y2_2"];
    let mut t = theorem;
    for name in names.iter().rev() {
        t = all_intro(name, &t)?;
    }
    Ok(t)
}

/// `e_12 * e_12 = 0` stated with the literal table entry: the top blade squares
/// to zero in the two-generator algebra.
pub fn top_blade_squares_to_zero() -> Result<Thm, Error> {
    let e = blade(2, 3);
    let product = mul(2, &e, &e);
    same_element(&product, &zero(2))
}

/// The theorems this module registers, in the order a reader wants them.
///
/// `assoc_with_a_blade_in_the_middle` and `assoc_with_a_blade_on_the_left` are
/// proved and measured (25,444 and 27,141 steps at `b = 1`) and are **not**
/// registered here: `cargo xtask catalogue` builds every theorem of every module
/// in one process, and the index crosses this machine's 1,993 MB somewhere above
/// 700,000 kernel steps. Registering the two puts it over and the index stops
/// building, which turns the catalogue red for the whole tree and not for this
/// module. They are in `gates/matrix/unclaimed.tsv` as `pending`, with the rest.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("grassmann_dimension_is_two_to_the_n", dimension_is_two_to_the_n(2)?),
        ("grassmann_blade_squares_to_zero", blade_squares_to_zero(2)?),
        ("grassmann_top_blade_squares_to_zero", top_blade_squares_to_zero()?),
        ("grassmann_blades_commute_with_the_koszul_sign", blades_commute_with_the_koszul_sign(2)?),
        ("grassmann_distributes", distributes(2)?),
        ("grassmann_distributes_reverse", distributes_reverse(2)?),
        ("grassmann_distributes_on_the_left", distributes_on_the_left(2)?),
        ("grassmann_basis_is_associative", basis_is_associative(2)?),
        (
            "grassmann_top_coefficient_is_the_determinant",
            top_coefficient_is_the_determinant()?,
        ),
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
    fn m_distributes() {
        let t = distributes(2).expect("distributes");
        report("distributes", &t);
    }

    #[test]
    fn m_determinant() {
        let t = top_coefficient_is_the_determinant().expect("determinant");
        report("top_coefficient_is_the_determinant", &t);
    }

    #[test]
    fn m_assoc_coordinate() {
        for u in 0..3usize {
            let start = std::time::Instant::now();
            let t = assoc_coordinate(2, u).expect("coordinate");
            println!(
                "assoc_coordinate{u}: steps={} peak_kb={} seconds={}",
                t.steps(),
                peak_kb(),
                start.elapsed().as_secs_f64()
            );
        }
    }

    #[test]
    fn m_reverse_and_top() {
        let t = distributes_reverse(2).expect("distributes reverse");
        report("distributes_reverse", &t);
        let t = top_blade_squares_to_zero().expect("top blade");
        report("top_blade_squares_to_zero", &t);
    }

    /// The top coordinate of associativity. Ignored because it does not fit the
    /// machine this was measured on: the OS kills it at 1,993 MB. On a machine
    /// with 16 GB it is the number that decides whether the expansion route is
    /// the one to take.
    #[test]
    #[ignore = "the top coordinate of associativity needs more than 1,993 MB"]
    fn m_assoc_top() {
        let start = std::time::Instant::now();
        let t = assoc_coordinate(2, 3).expect("the top coordinate");
        report("assoc_coordinate3", &t);
        println!("seconds={}", start.elapsed().as_secs_f64());
    }

    #[test]
    fn m_blade_mid() {
        for b in 0..4u32 {
            let start = std::time::Instant::now();
            let t = assoc_with_a_blade_in_the_middle(2, b).expect("blade middle");
            println!(
                "blade_mid{b}: steps={} peak_kb={} seconds={}",
                t.steps(),
                peak_kb(),
                start.elapsed().as_secs_f64()
            );
        }
    }

    #[test]
    fn m_blade_left() {
        for b in 0..4u32 {
            let start = std::time::Instant::now();
            let t = assoc_with_a_blade_on_the_left(2, b).expect("blade left");
            println!(
                "blade_left{b}: steps={} peak_kb={} seconds={}",
                t.steps(),
                peak_kb(),
                start.elapsed().as_secs_f64()
            );
        }
    }

    #[test]
    fn m_distributes_coordinate() {
        for u in 0..4usize {
            let start = std::time::Instant::now();
            let t = distributes_coordinate(2, u).expect("coordinate");
            println!(
                "distributes_coordinate{u}: steps={} peak_kb={} seconds={}",
                t.steps(),
                peak_kb(),
                start.elapsed().as_secs_f64()
            );
        }
    }

    #[test]
    fn m_registered() {
        for (name, theorem) in derived().expect("derived") {
            report(name, &theorem);
        }
    }
}
