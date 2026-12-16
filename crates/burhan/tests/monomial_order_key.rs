//! The ordering key the normaliser sorts monomials by must survive multiplication.
//!
//! `metric::ordered_products` puts the two factors of a product in order by
//! comparing their printed forms (`peano::show_term(a) <= peano::show_term(b)`).
//! The ordering prototype rests on that key being compatible with multiplication:
//! for every pair of monomials `m1 < m2` and every atom `a`, `m1*a < m2*a`. If it
//! is not, distribution forces a swap however the recursion merges its two ordered
//! lists, and the ordering idea buys nothing.
//!
//! The first test is the critic's sample: a few atoms, every monomial of two and
//! of three of them in every order, every pair, every atom. The second test is the
//! shape where the key does not survive: it is here so the limit of the key is
//! written down rather than discovered later.

use burhan::kernel::Expr;
use burhan::peano::show_term;

/// The printed form, which is the key `ordered_products` compares.
fn key(e: &Expr) -> String {
    show_term(e)
}

fn var(name: &str) -> Expr {
    Expr::Var(name.to_string())
}

fn lit(n: u128) -> Expr {
    Expr::Lit(n)
}

fn mul(a: Expr, b: Expr) -> Expr {
    Expr::Mul(Box::new(a), Box::new(b))
}

/// Every product of `n` distinct atoms from `atoms`, in every order, right-nested.
fn monomials(atoms: &[Expr], n: usize) -> Vec<Expr> {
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
    let mut pool: Vec<Expr> = Vec::new();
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

/// The case the sample does not reach: a printed form that is a proper prefix of
/// another. `ab()` is a prefix of `ab(1)`, so the comparison of the two products
/// is decided by the characters the prefix leaves behind, not by the factors.
///
/// It survives, and the reason is the separator: after the prefix comes a space
/// (32) in `(ab() * a)` and a `)` (41) in the shorter one, and both sort below any
/// character a term can continue with. This test writes the reason down, so a
/// change to the printed form that broke it would be caught here.
#[test]
fn a_printed_form_that_is_a_prefix_still_orders_the_products_the_same_way() {
    let bare = Expr::Sym("ab".to_string(), Vec::new());
    let applied = Expr::Sym("ab".to_string(), vec![lit(1)]);
    let a = var("a");
    assert!(key(&bare) < key(&applied), "{} < {}", key(&bare), key(&applied));
    let p1 = mul(bare.clone(), a.clone());
    let p2 = mul(applied.clone(), a.clone());
    assert!(
        key(&p1) < key(&p2),
        "the prefix case flipped: {} vs {}",
        key(&p1),
        key(&p2)
    );
}
