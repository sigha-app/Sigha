//! Gauss reduction for binary quadratic forms of discriminant -3, as arithmetic
//! on the integers this kernel has.
//!
//! A form is `[a, b, c]` and it represents `n` when `n = a x^2 + b x y + c y^2`.
//! Nothing here needs a norm, a cube root or a prime: every step below is an
//! identity between integers, and an integer is a pair of naturals the kernel
//! already checks.
//!
//! The move this module builds is the shear, `(x, y) |-> (x + q y, y)`, which
//! carries `[a, b, c]` to `[a, b + 2 a q, c + b q + a q^2]`. It transports a
//! representing pair - the shifted point represents the same number for the new
//! form - and it has an inverse of the same shape, the shear by `-q`, so a
//! witness pulls back through the chain instead of only forward.
//!
//! What is here is the inverse, and what is measured but not here is the
//! transport itself. The map comparison does close it - the two sides of
//! `a (x + q y)^2 + b (x + q y) y + c y^2 = a x^2 + (b + 2 a q) x y + (c + b q + a q^2) y^2`
//! read as the same map from monomial to coefficient, checked on the built terms -
//! but the proof does not fit: 96 monomials a side, 1,989 and 2,087 adjacent
//! exchanges to put them in one order, and 30 merges. At the measured cost of an
//! exchange on a product that is about a million kernel steps, and the builder is
//! killed on memory before the kernel sees it. The two sides of this identity are
//! products of sums, so the expansion writes them in multiplication order and the
//! sort is what costs; the comparison is not the wall any more, the reordering is.
//!
//! The distributive route was measured on `ea026045` and does not remove that
//! wall: expand both sides with `peano::distrib` and `peano::mul_distrib_right`
//! and the two lists are 96 terms a side, of which 8 are identical as written,
//! folding to 66 distinct monomials a side with 0 coefficient differences. So the
//! polynomial is equal and the writing is not, and `eisenstein::align` - which
//! finds a term by matching it - refuses with `move_to_front needs a sum` because
//! 88 of the 96 terms are written in a different factor order. Distribution is
//! cheap and it is not the work; the order is, and it is the same order the
//! exchanges above were paying for. The four numbers are the clearest statement of
//! the problem: the identity is true and its two sides are two writings of one
//! sum.
//!
//! The reduction theorem this module is for needs `a > 0`. Discriminant `-3`
//! alone does not put a form in the class of `[1, 1, 1]`: `[-1, -1, -1]` has
//! `b^2 - 4 a c = -3` and represents `-(x^2 + x y + y^2)`, which is negative at
//! every pair but `(0, 0)`, so it never represents 1 and is not equivalent to
//! `[1, 1, 1]`. The descent starts from `a > 0` anyway - `3 = 4 a c - b^2 >= 3 a^2`
//! comes from `|b| <= a <= c` - and `[-1, -1, -1]` is the witness that the
//! hypothesis cannot be dropped.
//!
//! Not here either: the discriminant `b^2 - 4 a c`, the rotation
//! `[a, b, c] |-> [c, -b, a]`, the centring choice of `q`, and the descent loop.
//!
//! No kernel rule is added and no trusted list moves.

use crate::kernel::{Error, Term, Thm};
use crate::recorder::all_intro;
use crate::recorder::nat_env;
use crate::term_ops::{mul_parts};
use std::collections::BTreeMap;

/// An integer: `first - second`.
type Z = (Term, Term);

fn zero_z() -> Z {
    (Term::lit(0), Term::lit(0))
}

fn of_nat(n: u128) -> Z {
    (Term::lit(n), Term::lit(0))
}

fn z_is_zero(a: &Z) -> bool {
    matches!(a.0, Term::Lit(0)) && matches!(a.1, Term::Lit(0))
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

/// A term split into its numeral coefficient and the atoms it multiplies.
///
/// The normal form compares a monomial's factor list, so a coefficient left split
/// across two factors is a different monomial: `2 * (2 * x)` and `4 * x` are the
/// same number and were two monomials. Folding here means the two sides of an
/// identity arrive as the same list of monomials more often, which is also the
/// route that costs least.
fn split_term(term: &Term) -> (u128, Vec<Term>) {
    fn walk(term: &Term, coefficient: &mut u128, atoms: &mut Vec<Term>) {
        match term {
            _ if mul_parts(term).is_some() => { let (a, b) = mul_parts(term).unwrap(); 
                walk(a, coefficient, atoms);
                walk(b, coefficient, atoms);
            }
            Term::Lit(n) => *coefficient = coefficient.saturating_mul(*n),
            other => atoms.push(other.clone()),
        }
    }
    let mut coefficient = 1u128;
    let mut atoms = Vec::new();
    walk(term, &mut coefficient, &mut atoms);
    atoms.sort_by_key(|e| format!("{e:?}"));
    (coefficient, atoms)
}

fn monomial(coefficient: u128, atoms: &[Term]) -> Term {
    if atoms.is_empty() {
        return Term::lit(coefficient);
    }
    let mut product = atoms[0].clone();
    for atom in &atoms[1..] {
        product = product * atom.clone();
    }
    if coefficient == 1 {
        product
    } else {
        Term::lit(coefficient) * product
    }
}

/// A sum of terms, with its numerals folded and its like terms added, in key
/// order.
fn sum_of(terms: Vec<Term>) -> Term {
    let mut collected: BTreeMap<String, (u128, Vec<Term>)> = BTreeMap::new();
    for term in terms {
        let (coefficient, atoms) = split_term(&term);
        if coefficient == 0 {
            continue;
        }
        let key: Vec<String> = atoms.iter().map(|e| format!("{e:?}")).collect();
        let entry = collected.entry(key.join("*")).or_insert((0, atoms));
        entry.0 = entry.0.saturating_add(coefficient);
    }
    let kept: Vec<Term> = collected
        .into_values()
        .filter(|(coefficient, _)| *coefficient != 0)
        .map(|(coefficient, atoms)| monomial(coefficient, &atoms))
        .collect();
    if let Some(total) = kept
        .iter()
        .try_fold(0u128, |acc, term| match term {
            Term::Lit(n) => Some(acc.saturating_add(*n)),
            _ => {
                // a term that is not a numeral keeps the sum a sum
                sigha_base::law!(catchall);
                None
            }
        })
    {
        return Term::lit(total);
    }
    let mut iter = kept.into_iter();
    match iter.next() {
        None => Term::lit(0),
        Some(first) => iter.fold(first, |acc, term| acc + term),
    }
}

/// A form `[a, b, c]`: `a x^2 + b x y + c y^2`.
#[derive(Clone)]
pub struct Form {
    pub a: Z,
    pub b: Z,
    pub c: Z,
}

/// `a x^2 + b x y + c y^2`, as an integer.
pub fn evaluate(f: &Form, x: &Z, y: &Z) -> Z {
    let xx = z_mul(&z_mul(&f.a, x), x);
    let xy = z_mul(&z_mul(&f.b, x), y);
    let yy = z_mul(&z_mul(&f.c, y), y);
    z_add(&z_add(&xx, &xy), &yy)
}

/// The shear `(x, y) |-> (x + q y, y)` on the coefficients:
/// `[a, b + 2 a q, c + b q + a q^2]`.
pub fn shear(f: &Form, q: &Z) -> Form {
    let two_a_q = z_mul(&z_mul(&of_nat(2), &f.a), q);
    Form {
        a: f.a.clone(),
        b: z_add(&f.b, &two_a_q),
        c: z_add(&z_add(&f.c, &z_mul(&f.b, q)), &z_mul(&z_mul(&f.a, q), q)),
    }
}

/// The discriminant `b^2 - 4 a c`, as an integer.
///
/// It is the one number the three moves preserve, and it is why they are a
/// reduction and not a rewrite: a form's class is what the moves cannot change.
pub fn disc(f: &Form) -> Z {
    z_add(&z_mul(&f.b, &f.b), &z_neg(&z_mul(&z_mul(&of_nat(4), &f.a), &f.c)))
}

/// The rotation `[a, b, c] |-> [c, -b, a]`: the other move a reduction makes,
/// and the one that trades the first coefficient for the last.
pub fn rotate(f: &Form) -> Form {
    Form { a: f.c.clone(), b: z_neg(&f.b), c: f.a.clone() }
}

/// The twelve naturals the theorems are stated over: `a`, `b`, `c`, `q`, `x`, `y`,
/// each as a pair.
const NAMES: [&str; 12] = [
    "a1", "a2", "b1", "b2", "c1", "c2", "q1", "q2", "x1", "x2", "y1", "y2",
];

fn var(tag: &str) -> Z {
    (Term::var(&format!("{tag}1")), Term::var(&format!("{tag}2")))
}

fn form_vars() -> (Form, Z, Z, Z) {
    let f = Form { a: var("a"), b: var("b"), c: var("c") };
    (f, var("q"), var("x"), var("y"))
}

/// The shear transports a representing pair.
pub fn shear_transports_representation() -> Result<Thm, Error> {
    let (f, q, x, y) = form_vars();
    let shifted = z_add(&x, &z_mul(&q, &y));
    let left = evaluate(&f, &shifted, &y);
    let right = evaluate(&shear(&f, &q), &x, &y);
    let mut theorem = crate::t2::z_eq_by_identity(&left.0, &left.1, &right.0, &right.1)?;
    for name in NAMES.iter().rev() {
        theorem = all_intro(nat_env(), name, &theorem)?;
    }
    Ok(theorem)
}

/// The shear by `-q` undoes the shear by `q`, on the middle coefficient:
/// `(b + 2 a q) + 2 a (-q) = b`.
pub fn shear_inverse_b() -> Result<Thm, Error> {
    let (f, q, _, _) = form_vars();
    let once = shear(&f, &q);
    let back = shear(&once, &z_neg(&q));
    let mut theorem = crate::t2::z_eq_by_identity(&back.b.0, &back.b.1, &f.b.0, &f.b.1)?;
    for name in NAMES.iter().rev() {
        theorem = all_intro(nat_env(), name, &theorem)?;
    }
    Ok(theorem)
}

/// The shear by `-q` undoes the shear by `q`, on the last coefficient:
/// `(c + b q + a q^2) + (b + 2 a q)(-q) + a (-q)^2 = c`.
pub fn shear_inverse_c() -> Result<Thm, Error> {
    let (f, q, _, _) = form_vars();
    let once = shear(&f, &q);
    let back = shear(&once, &z_neg(&q));
    let mut theorem = crate::t2::z_eq_by_identity(&back.c.0, &back.c.1, &f.c.0, &f.c.1)?;
    for name in NAMES.iter().rev() {
        theorem = all_intro(nat_env(), name, &theorem)?;
    }
    Ok(theorem)
}

/// One concrete shear step pulls a witness: `[1, 1, 1]` sheared by `q = 1` is
/// `[1, 3, 3]`, and the point `(x + y, y)` for the old form represents the same
/// number as the point `(x, y)` for the new one.
///
/// This is the general transport with the coefficients named instead of
/// quantified, and it is the shape the reduction actually needs: the descent
/// walks a chain of particular forms, so each step can be paid for on its own
/// numbers instead of once for every form there could be.
pub fn shear_one_pulls_a_witness() -> Result<Thm, Error> {
    let x = var("x");
    let y = var("y");
    let one = of_nat(1);
    let f = Form { a: one.clone(), b: one.clone(), c: one.clone() };
    let sheared = shear(&f, &of_nat(1));
    let shifted = z_add(&x, &z_mul(&of_nat(1), &y));
    let left = evaluate(&f, &shifted, &y);
    let right = evaluate(&sheared, &x, &y);
    let mut theorem = crate::t2::z_eq_by_identity(&left.0, &left.1, &right.0, &right.1)?;
    for name in ["x1", "x2", "y1", "y2"] {
        theorem = all_intro(nat_env(), name, &theorem)?;
    }
    Ok(theorem)
}

/// The same step read backwards: `[1, 3, 3]` sheared by `q = -1` is `[1, 1, 1]`,
/// and the point `(x - y, y)` for the old form represents the same number as the
/// point `(x, y)` for the new one.
///
/// This is the direction the descent walks: it starts on a form with a large
/// middle coefficient and lands on one with a smaller first coefficient.
pub fn shear_inverse_one_pulls_a_witness() -> Result<Thm, Error> {
    let x = var("x");
    let y = var("y");
    let f = Form { a: of_nat(1), b: of_nat(3), c: of_nat(3) };
    let minus_one = z_neg(&of_nat(1));
    let back = shear(&f, &minus_one);
    let shifted = z_add(&x, &z_mul(&minus_one, &y));
    let left = evaluate(&f, &shifted, &y);
    let right = evaluate(&back, &x, &y);
    let mut theorem = crate::t2::z_eq_by_identity(&left.0, &left.1, &right.0, &right.1)?;
    for name in ["x1", "x2", "y1", "y2"] {
        theorem = all_intro(nat_env(), name, &theorem)?;
    }
    Ok(theorem)
}

/// Two steps in a row: `[1, 1, 1]` sheared twice by `q = 1` is `[1, 5, 7]`, and the
/// point `(x + 2y, y)` for the first form represents the same number as the point
/// `(x, y)` for the third.
///
/// The chain is here to measure how the cost of steps adds up. It does not: one
/// step is 31,620 kernel steps and every chain from two steps up is 46,217, because
/// the point moves by `x + n y` and `n` is a numeral, so the two sides have the
/// same shape however many steps the chain has.
pub fn shear_two_pulls_a_witness() -> Result<Thm, Error> {
    let x = var("x");
    let y = var("y");
    let f = Form { a: of_nat(1), b: of_nat(1), c: of_nat(1) };
    let twice = shear(&shear(&f, &of_nat(1)), &of_nat(1));
    let shifted = z_add(&x, &z_mul(&of_nat(2), &y));
    let left = evaluate(&f, &shifted, &y);
    let right = evaluate(&twice, &x, &y);
    let mut theorem = crate::t2::z_eq_by_identity(&left.0, &left.1, &right.0, &right.1)?;
    for name in ["x1", "x2", "y1", "y2"] {
        theorem = all_intro(nat_env(), name, &theorem)?;
    }
    Ok(theorem)
}

/// The shear does not change the discriminant:
/// `(b + 2 a q)^2 - 4 a (c + b q + a q^2) = b^2 - 4 a c`.
pub fn disc_is_preserved_by_the_shear() -> Result<Thm, Error> {
    let (f, q, _, _) = form_vars();
    let mut theorem = crate::t2::z_eq_by_identity(&disc(&shear(&f, &q)).0, &disc(&shear(&f, &q)).1, &disc(&f).0, &disc(&f).1)?;
    for name in NAMES.iter().rev() {
        theorem = all_intro(nat_env(), name, &theorem)?;
    }
    Ok(theorem)
}

/// The rotation does not change the discriminant: `(-b)^2 - 4 c a = b^2 - 4 a c`.
pub fn disc_is_preserved_by_the_rotation() -> Result<Thm, Error> {
    let (f, _, _, _) = form_vars();
    let mut theorem = crate::t2::z_eq_by_identity(&disc(&rotate(&f)).0, &disc(&rotate(&f)).1, &disc(&f).0, &disc(&f).1)?;
    for name in NAMES.iter().rev() {
        theorem = all_intro(nat_env(), name, &theorem)?;
    }
    Ok(theorem)
}

/// The theorems this module registers.
/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the Gaussian shear";

pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        // `shear_transports_representation` is not registered here yet, and the
        // reason has changed: the proof builds today - 237,751 records and
        // 893,659 occurrences, emittable - but it needs more stack than a test
        // thread gets by default, and registering it moves the catalogue pin,
        // which moves only through `cargo xtask catalogue --raise-pin` with a
        // reason. `tests/gauss_transport.rs` measures it with the stack it needs.

        ("shear_inverse_b", shear_inverse_b()?),
        ("shear_inverse_c", shear_inverse_c()?),
        ("shear_one_pulls_a_witness", shear_one_pulls_a_witness()?),
        ("shear_inverse_one_pulls_a_witness", shear_inverse_one_pulls_a_witness()?),
        ("shear_two_pulls_a_witness", shear_two_pulls_a_witness()?),
        ("disc_is_preserved_by_the_shear", disc_is_preserved_by_the_shear()?),
        ("disc_is_preserved_by_the_rotation", disc_is_preserved_by_the_rotation()?),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `[2, 3, 5]` sheared by `1` is `[2, 7, 10]`, and the point `(1, 1)` still
    /// represents what it did.
    #[test]
    fn the_shear_on_a_numeral_form() {
        let f = Form { a: of_nat(2), b: of_nat(3), c: of_nat(5) };
        let sheared = shear(&f, &of_nat(1));
        assert_eq!(sheared.a.0, Term::lit(2));
        assert_eq!(sheared.b.0, Term::lit(7));
        assert_eq!(sheared.c.0, Term::lit(10));
        let (x, y) = (of_nat(1), of_nat(1));
        let shifted = z_add(&x, &z_mul(&of_nat(1), &y));
        // the old form at the shifted point is the sheared form at the old one
        assert_eq!(evaluate(&f, &shifted, &y), evaluate(&sheared, &x, &y));
    }

    /// `[1, 1, 1]` has discriminant `1 - 4 = -3`, the shear keeps it, and the
    /// rotation keeps it too - on a numeral form, where the arithmetic can be
    /// read off.
    #[test]
    fn the_two_moves_keep_the_discriminant() {
        // a pair is `first - second`, and a numeral pair is not reduced, so the
        // test reads the value rather than the shape
        let value = |z: &Z| -> i128 {
            match (&z.0, &z.1) {
                (Term::Lit(a), Term::Lit(b)) => *a as i128 - *b as i128,
                other => panic!("not a numeral pair: {other:?}"),
            }
        };
        let f = Form { a: of_nat(1), b: of_nat(1), c: of_nat(1) };
        assert_eq!(value(&disc(&f)), -3);
        assert_eq!(value(&disc(&shear(&f, &of_nat(3)))), -3);
        assert_eq!(value(&disc(&rotate(&f))), -3);
        // and on a form that is not [1, 1, 1]: 9 - 40 = -31
        let g = Form { a: of_nat(2), b: of_nat(3), c: of_nat(5) };
        assert_eq!(value(&disc(&g)), -31);
        assert_eq!(value(&disc(&shear(&g, &of_nat(1)))), -31);
        assert_eq!(value(&disc(&rotate(&g))), -31);
    }

    /// The concrete step on numerals: `[1, 1, 1]` sheared by `1` is `[1, 3, 3]`,
    /// and `(2, 1)` is the point the old form takes to the new one's `(1, 1)`.
    #[test]
    fn one_shear_step_on_a_named_form() {
        let value = |z: &Z| -> i128 {
            match (&z.0, &z.1) {
                (Term::Lit(a), Term::Lit(b)) => *a as i128 - *b as i128,
                other => panic!("not a numeral pair: {other:?}"),
            }
        };
        let f = Form { a: of_nat(1), b: of_nat(1), c: of_nat(1) };
        let sheared = shear(&f, &of_nat(1));
        assert_eq!(value(&sheared.a), 1);
        assert_eq!(value(&sheared.b), 3);
        assert_eq!(value(&sheared.c), 3);
        assert_eq!(value(&evaluate(&f, &of_nat(2), &of_nat(1))), 7);
        assert_eq!(value(&evaluate(&sheared, &of_nat(1), &of_nat(1))), 7);
    }

    /// `[1, 3, 3]` sheared by `-1` is `[1, 1, 1]`, and the point `(x - y, y)`
    /// still represents what it did: `(0, 1)` on the old form is `3`, and so is
    /// `(1, 1)` on the new one.
    #[test]
    fn the_inverse_step_on_a_named_form() {
        let value = |z: &Z| -> i128 {
            match (&z.0, &z.1) {
                (Term::Lit(a), Term::Lit(b)) => *a as i128 - *b as i128,
                other => panic!("not a numeral pair: {other:?}"),
            }
        };
        let f = Form { a: of_nat(1), b: of_nat(3), c: of_nat(3) };
        let minus_one = z_neg(&of_nat(1));
        let back = shear(&f, &minus_one);
        assert_eq!(back.a.0, Term::lit(1));
        assert_eq!(value(&back.b), 1);
        assert_eq!(value(&back.c), 1);
        let shifted = z_add(&of_nat(1), &z_mul(&minus_one, &of_nat(1)));
        assert_eq!(value(&evaluate(&f, &shifted, &of_nat(1))), 3);
        assert_eq!(value(&evaluate(&back, &of_nat(1), &of_nat(1))), 3);
    }

    /// Two steps: `[1, 1, 1]` sheared by `1` twice is `[1, 5, 7]`, and `(2, 1)` on
    /// the first form is the same number as `(1, 1)` on the third.
    #[test]
    fn the_two_step_chain_on_a_named_form() {
        let f = Form { a: of_nat(1), b: of_nat(1), c: of_nat(1) };
        let twice = shear(&shear(&f, &of_nat(1)), &of_nat(1));
        assert_eq!(twice.a.0, Term::lit(1));
        assert_eq!(twice.b.0, Term::lit(5));
        assert_eq!(twice.c.0, Term::lit(7));
        // (x + 2y, y) at (1, 1) is (3, 1), and `[1, 5, 7]` at (1, 1) is 1 + 5 + 7
        let shifted = z_add(&of_nat(1), &z_mul(&of_nat(2), &of_nat(1)));
        let left = evaluate(&f, &shifted, &of_nat(1));
        let right = evaluate(&twice, &of_nat(1), &of_nat(1));
        assert_eq!(left, right);
        assert_eq!(left.0, Term::lit(13));
    }

    /// The same discriminant is not the same class. `[-1, -1, -1]` has
    /// `b^2 - 4 a c = 1 - 4 = -3`, the discriminant of `[1, 1, 1]`, and it
    /// represents `-(x^2 + x y + y^2)`: negative at every pair but `(0, 0)`, so
    /// it never represents 1 and cannot be equivalent to a form that does. The
    /// reduction theorem therefore carries `a > 0`, and this is the witness
    /// that the hypothesis cannot be dropped.
    #[test]
    fn the_negative_form_has_the_same_discriminant_and_never_reaches_one() {
        let minus_one = || (Term::lit(0), Term::lit(1));
        let neg = Form { a: minus_one(), b: minus_one(), c: minus_one() };
        let pos = Form { a: of_nat(1), b: of_nat(1), c: of_nat(1) };
        // b^2 - 4ac, for both forms
        let disc = |f: &Form| {
            z_add(&z_mul(&f.b, &f.b), &z_neg(&z_mul(&z_mul(&of_nat(4), &f.a), &f.c)))
        };
        // a pair is `first - second`, so `(1, 4)` is `1 - 4 = -3`
        assert_eq!(disc(&neg), (Term::lit(1), Term::lit(4)));
        assert_eq!(disc(&pos), (Term::lit(1), Term::lit(4)));
        // the negative form at every non-zero pair the test tries is negative
        for (x, y) in [(1u128, 0u128), (0, 1), (1, 1), (2, 1), (1, 3)] {
            let value = evaluate(&neg, &of_nat(x), &of_nat(y));
            assert_eq!(value.0, Term::lit(0), "[{x}, {y}] should be negative");
            assert_ne!(value.1, Term::lit(0), "[{x}, {y}] should not be zero");
        }
        // and the form it is supposed to reach does represent 1
        assert_eq!(evaluate(&pos, &of_nat(1), &of_nat(0)), (Term::lit(1), Term::lit(0)));
    }
}





#[cfg(test)]
mod measure {
    use super::*;

    /// MEASUREMENT, not registration: the one theorem `gauss.rs` defined and
    /// never registered, priced at the normaliser that collects like terms.
    #[test]
    fn the_transport_identity_at_the_new_normaliser() -> Result<(), Error> {
        // The proof is wide and the kernel walks it recursively; libtest gives a test
        // 8 MiB and that overflows. The proof is unchanged - only the stack it runs on.
        let handle = std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(|| -> Result<(), Error> {
            let t = shear_transports_representation()?;
            println!(
                "SHEAR_TRANSPORT state={} steps={} occ={} hyps={}",
                t.derivation_state(),
                t.steps(),
                t.occurrences(),
                t.hyps().len()
            );
            Ok(())
    
            })
            .expect("the measurement thread starts");
        handle.join().expect("the measurement runs").expect("the proof builds");
        Ok(())
    }
}

#[cfg(test)]
mod diagnose {
    use super::*;

    #[test]
    fn which_step_loses_the_trace() -> Result<(), Error> {
        let a = Term::var("a");
        let b = Term::var("b");
        let left = a.clone() * (b.clone() + b.clone());
        let right = a.clone() * b.clone() + a.clone() * b.clone();
        let t = crate::t2::identity(&left, &right)?;
        println!(
            "T2_IDENT state={} steps={} occ={}",
            t.derivation_state(),
            t.steps(),
            t.occurrences()
        );
        let ai = (Term::var("a1"), Term::var("a2"));
        let bi = (Term::var("b1"), Term::var("b2"));
        let f = crate::t2::four_form_z(&ai, &bi)?;
        println!(
            "FOUR_FORM state={} steps={} occ={}",
            f.derivation_state(),
            f.steps(),
            f.occurrences()
        );
        let d = crate::t2::shear_determinant_z(&ai, &bi)?;
        println!(
            "SHEAR_DET state={} steps={} occ={}",
            d.derivation_state(),
            d.steps(),
            d.occurrences()
        );
        Ok(())
    }
}

#[cfg(test)]
mod diagnose2 {
    use super::*;

    #[test]
    fn stage_by_stage_on_the_transport_terms() -> Result<(), Error> {
        // The proof is wide and the kernel walks it recursively; libtest runs a test on
        // 8 MiB and that overflows. Measured on the aggregate branch: a 64 MiB stack
        // carries it. The proof is unchanged - only the stack it runs on is.
        let handle = std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(|| -> Result<(), Error> {
            let (f, q, x, y) = form_vars();
            let shifted = z_add(&x, &z_mul(&q, &y));
            let left = evaluate(&f, &shifted, &y);
            let right = evaluate(&shear(&f, &q), &x, &y);
            let ls = left.0.clone() + right.1.clone();
            let rs = right.0.clone() + left.1.clone();
            let (_, pl) = crate::t2::polynomial(&ls)?;
            println!(
                "POLY_LEFT state={} steps={} occ={}",
                pl.derivation_state(),
                pl.steps(),
                pl.occurrences()
            );
            let (_, pr) = crate::t2::polynomial(&rs)?;
            println!(
                "POLY_RIGHT state={} steps={} occ={}",
                pr.derivation_state(),
                pr.steps(),
                pr.occurrences()
            );
            let id = crate::t2::identity(&ls, &rs)?;
            println!(
                "IDENT state={} steps={} occ={}",
                id.derivation_state(),
                id.steps(),
                id.occurrences()
            );
                Ok(())
            })
            .expect("the measurement thread starts");
        handle.join().expect("the measurement runs").expect("the proof builds");
        Ok(())
    }
}
