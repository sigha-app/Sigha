//! What `poly_of` has to preserve, tested on the implementation itself.
//!
//! THE THREE PROPERTIES THIS FILE TESTS ARE THE FUNCTION'S OWN, and they are stated
//! over `Term` and `Poly`, which are Rust types: `poly_of(t1 + t2)` is the sum of the
//! two polynomials, `poly_of(t1 * t2)` is the product, and a normalised term has the
//! same polynomial as the term it came from. The kernel cannot state any of the three -
//! it has terms and propositions, and no function from a term to a polynomial - so the
//! statements live here and the *consequences* of them, the identities the decision
//! procedure must accept, are the library entries beside them.
//!
//! The terms are generated rather than listed: a list would test the shapes someone
//! thought of, and the arms of `poly_of` that a hand-written list misses are exactly
//! the ones that were added after a law was refused.

use crate::kernel::{Term, poly_of};

fn key(m: &[Term]) -> String {
    m.iter().map(crate::artifact::show_term).collect()
}

/// The same polynomial written in one order: duplicates merged, zeros dropped, sorted by
/// the printed monomial. Both sides of every assertion go through it, so the test is
/// about the polynomial and not about the order `poly_of` happens to keep.
fn canon(p: &[(i128, Vec<Term>)]) -> Vec<(i128, Vec<Term>)> {
    let mut out: Vec<(i128, Vec<Term>)> = Vec::new();
    for (c, m) in p {
        match out.iter_mut().find(|(_, m2)| m2 == m) {
            Some((c2, _)) => *c2 += *c,
            None => out.push((*c, m.clone())),
        }
    }
    out.retain(|(c, _)| *c != 0);
    out.sort_by_key(|(_, m)| key(m));
    out
}

/// The polynomial sum, written independently of `poly_of`'s own `push_mono`.
fn add_poly(
    mut out: Vec<(i128, Vec<Term>)>,
    b: &[(i128, Vec<Term>)],
) -> Vec<(i128, Vec<Term>)> {
    for (c, m) in b {
        let mut found = false;
        for (c2, m2) in out.iter_mut() {
            if m2 == m {
                *c2 += *c;
                found = true;
                break;
            }
        }
        if !found {
            out.push((*c, m.clone()));
        }
    }
    out.retain(|(c, _)| *c != 0);
    out.sort_by_key(|(_, m)| key(m));
    out
}

/// The polynomial product, written independently too.
fn mul_poly(a: &[(i128, Vec<Term>)], b: &[(i128, Vec<Term>)]) -> Vec<(i128, Vec<Term>)> {
    let mut out: Vec<(i128, Vec<Term>)> = Vec::new();
    for (c1, m1) in a {
        for (c2, m2) in b {
            let mut m = m1.clone();
            m.extend(m2.iter().cloned());
            m.sort_by_key(crate::artifact::show_term);
            let mut found = false;
            for (c, m3) in out.iter_mut() {
                if *m3 == m {
                    *c += c1 * c2;
                    found = true;
                    break;
                }
            }
            if !found {
                out.push((c1 * c2, m));
            }
        }
    }
    out.retain(|(c, _)| *c != 0);
    out.sort_by_key(|(_, m)| key(m));
    out
}

/// A small deterministic generator, so a failure is reproducible.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

/// A term built from the four constructors the polynomial layer reads, to a depth.
fn term(rng: &mut Rng, vars: &[&str], depth: usize) -> Term {
    if depth == 0 {
        return match rng.next() % 5 {
            0 => Term::lit(0),
            1 => Term::lit(1 + (rng.next() % 4) as u128),
            2 => Term::succ(Term::lit(rng.next() as u128 % 3)),
            _ => Term::var(vars[(rng.next() as usize) % vars.len()]),
        };
    }
    match rng.next() % 6 {
        0 => Term::add(term(rng, vars, depth - 1), term(rng, vars, depth - 1)),
        1 => Term::mul(term(rng, vars, depth - 1), term(rng, vars, depth - 1)),
        2 => Term::Neg(Box::new(term(rng, vars, depth - 1))),
        3 => Term::succ(term(rng, vars, depth - 1)),
        _ => term(rng, vars, 0),
    }
}

#[test]
fn the_polynomial_of_a_sum_is_the_sum_of_the_polynomials() {
    let vars = ["a", "b", "c"];
    let mut rng = Rng(0x2026_1221_0624);
    for _ in 0..2000 {
        let t1 = term(&mut rng, &vars, 3);
        let t2 = term(&mut rng, &vars, 3);
        let right = match (poly_of("add", "mul", &t1), poly_of("add", "mul", &t2)) {
            (Some(p1), Some(p2)) => Some(add_poly(p1, &p2)),
            _ => None,
        };
        let what = format!("sum: {t1:?} + {t2:?}");
        let left = poly_of("add", "mul", &Term::add(t1, t2));
        assert_eq!(left.as_deref().map(canon), right.as_deref().map(canon), "{what}");
    }
}

#[test]
fn the_polynomial_of_a_product_is_the_product_of_the_polynomials() {
    let vars = ["a", "b", "c"];
    let mut rng = Rng(0x1221_0624_2026);
    for _ in 0..2000 {
        let t1 = term(&mut rng, &vars, 3);
        let t2 = term(&mut rng, &vars, 3);
        let right = match (poly_of("add", "mul", &t1), poly_of("add", "mul", &t2)) {
            (Some(p1), Some(p2)) => Some(mul_poly(&p1, &p2)),
            _ => None,
        };
        let what = format!("product: {t1:?} * {t2:?}");
        let left = poly_of("add", "mul", &Term::mul(t1, t2));
        assert_eq!(left.as_deref().map(canon), right.as_deref().map(canon), "{what}");
    }
}

#[test]
fn negation_is_the_negation_of_the_polynomial() {
    let vars = ["a", "b"];
    let mut rng = Rng(0x0624_2026_1221);
    for _ in 0..1000 {
        let t = term(&mut rng, &vars, 3);
        let right = poly_of("add", "mul", &t).map(|p| {
            let mut p: Vec<(i128, Vec<Term>)> =
                p.into_iter().map(|(c, m)| (-c, m)).collect();
            p.retain(|(c, _)| *c != 0);
            p
        });
        let what = format!("negation: {t:?}");
        let left = poly_of("add", "mul", &Term::Neg(Box::new(t)));
        assert_eq!(left.as_deref().map(canon), right.as_deref().map(canon), "{what}");
    }
}

/// The third property: a normalised term has the polynomial of the term it came from.
///
/// The normaliser is the one the kernel's `identity` runs before it compares, so this is
/// the property that says the comparison cannot depend on which side of a rewrite a term
/// was written on. It is a property of the implementation and not of the kernel: the
/// kernel has no way to say "the same polynomial" as a proposition.
#[test]
fn a_normalised_term_has_the_same_polynomial() {
    let env = crate::data::Env::new();
    let vars = ["a", "b"];
    let mut rng = Rng(0x0bad_c0de_2026_1221);
    let mut checked = 0;
    for _ in 0..2000 {
        let t = term(&mut rng, &vars, 3);
        let n = match env.normalize(&t) {
            Ok(n) => n,
            Err(_) => continue,
        };
        let before = poly_of("add", "mul", &t);
        let after = poly_of("add", "mul", &n);
        assert_eq!(
            before.as_deref().map(canon),
            after.as_deref().map(canon),
            "normalisation changed the polynomial of {t:?} into {n:?}"
        );
        checked += 1;
    }
    assert!(checked > 1500, "only {checked} terms normalised");
}
