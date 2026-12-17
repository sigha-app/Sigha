//! The ordering key the normaliser sorts monomials by must survive multiplication.
//!
//! `metric::ordered_products` put the two factors of a product in order by
//! comparing their printed forms (`peano::show_term(a) <= peano::show_term(b)`),
//! and the key is still the printed form, now `artifact::show_term` over a `Term`.
//! The ordering prototype rests on that key being compatible with multiplication:
//! for every pair of monomials `m1 < m2` and every atom `a`, `m1*a < m2*a`. If it
//! is not, distribution forces a swap however the recursion merges its two ordered
//! lists, and the ordering idea buys nothing.
//!
//! The first test is the critic's sample: a few atoms, every monomial of two and
//! of three of them in every order, every pair, every atom. The second test is the
//! shape where the key does not survive: it is here so the limit of the key is
//! written down rather than discovered later.

use burhan::artifact::show_term;
use burhan::kernel::Term;

/// The printed form, which is the key `ordered_products` compares.
fn key(t: &Term) -> String {
    show_term(t)
}

fn var(name: &str) -> Term {
    Term::var(name)
}

fn lit(n: u128) -> Term {
    Term::lit(n)
}

fn mul(a: Term, b: Term) -> Term {
    Term::mul(a, b)
}

/// Every product of `n` distinct atoms from `atoms`, in every order, right-nested.
fn monomials(atoms: &[Term], n: usize) -> Vec<Term> {
    let mut out = Vec::new();
    let mut picks = vec![0usize; n];
    loop {
        let mut used = Vec::new();
        let mut distinct = true;
        for &p in &picks {
            if used.contains(&p) {
                distinct = false;
                break;
            }
            used.push(p);
        }
        if distinct {
            let mut term = atoms[picks[n - 1]].clone();
            for i in (0..n - 1).rev() {
                term = mul(atoms[picks[i]].clone(), term);
            }
            out.push(term);
        }
        // next combination with repetition
        let mut i = n;
        loop {
            if i == 0 {
                return out;
            }
            i -= 1;
            picks[i] += 1;
            if picks[i] < atoms.len() {
                break;
            }
            picks[i] = 0;
            if i == 0 {
                return out;
            }
        }
    }
}

/// `m1 < m2` implies `m1*a < m2*a`, on the critic's sample: three atoms out of
/// four, every monomial of two and of three of them in every order.
#[test]
fn the_key_survives_multiplication_on_the_sample() {
    let atoms = vec![var("a"), var("b"), var("c"), lit(2)];
    let mut pool: Vec<Term> = Vec::new();
    pool.extend(monomials(&atoms, 2));
    pool.extend(monomials(&atoms, 3));
    pool.extend(atoms.iter().cloned());
    let mut pairs = 0usize;
    for m1 in &pool {
        for m2 in &pool {
            let (k1, k2) = (key(m1), key(m2));
            if !(k1 < k2) {
                continue;
            }
            for a in &atoms {
                let p1 = mul(m1.clone(), a.clone());
                let p2 = mul(m2.clone(), a.clone());
                assert!(
                    key(&p1) < key(&p2),
                    "the key is not compatible with multiplication: {k1} < {k2} but \
                     {k1}*{a_key} = {p1k} is not below {p2k}",
                    a_key = key(a),
                    p1k = key(&p1),
                    p2k = key(&p2),
                );
                pairs += 1;
            }
        }
    }
    assert!(pairs > 100, "the sample is too small to say anything: {pairs} pairs");
}

/// The case the sample does not reach, and the answer changed when the printed form
/// did: a printed form that is a proper prefix of another.
///
/// The old printer wrote `ab()` and `ab(1)`, and the comparison after the common
/// prefix `ab(` was `)` (41) against `1` (49), so the bare one sorted first and the
/// key survived. The printer this tree carries writes `(app (name ab))` and
/// `(app (name ab) (lit 1))`, and after the common prefix `(app (name ab)` the
/// comparison is `)` (41) against a space (32) - so the *applied* term sorts first
/// and the prefix case fails.
///
/// The test asserts the failure rather than the old property, because the property
/// is not true of this printer. What it says is that the key is compatible with
/// multiplication only if the separators are chosen for it: a space below `)` is
/// what breaks it, and nothing in the ordering code chooses the separators.
#[test]
fn the_prefix_case_does_not_survive_the_current_printed_form() {
    let bare = Term::sym("ab", Vec::new());
    let applied = Term::sym("ab", vec![lit(1)]);
    println!("bare:    {}", key(&bare));
    println!("applied: {}", key(&applied));
    assert!(
        key(&applied) < key(&bare),
        "the prefix case now holds, so the printed form changed again: {} vs {}",
        key(&applied),
        key(&bare)
    );
    let a = var("a");
    let p1 = mul(bare, a.clone());
    let p2 = mul(applied, a);
    assert!(
        key(&p2) < key(&p1),
        "the products order the same way as the factors: {} vs {}",
        key(&p2),
        key(&p1)
    );
}
