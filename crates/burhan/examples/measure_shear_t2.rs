//! The shear transport at six integers, measured on `t2::polynomial`.
//!
//! The state is the one `docs/burhan-routes-measured.md` records as 96 monomials
//! a side, 66 distinct, 30 runs of like terms each:
//!
//!     a(x + qy)^2 + b(x + qy)y + c y^2 = a x^2 + (b + 2aq)xy + (c + bq + aq^2)y^2
//!
//! at six integers, each an ordered pair of naturals. The two sides are built the
//! way `gauss::evaluate` and `gauss::shear` built them when the route table was
//! written. `gauss.rs` is not in this tree any more, so the builder below is the
//! one that tree had (10313800), `prove::key` included: the builder's shape is
//! what the number is a number about.
//!
//!     cargo run --release -p burhan --example measure_shear_t2 -- shape
//!     cargo run --release -p burhan --example measure_shear_t2 -- lhs
//!     cargo run --release -p burhan --example measure_shear_t2 -- rhs
//!     cargo run --release -p burhan --example measure_shear_t2 -- prove
//!
//! `shape` prints each side's monomial count, distinct monomials and runs of like
//! terms, which is the check that this is the state the table measured. `lhs` and
//! `rhs` put one side through `t2::polynomial` and print `steps()` and
//! `occurrences()`; one side per process keeps the peak down, and `prove` does
//! both sides and the `trans` between them in one.

use burhan::kernel::{trans, Expr};
use burhan::peano;
use burhan::t2::{polynomial, Int};
use std::collections::BTreeMap;

/// An integer: `first - second`.
type Z = Int;

/// A key that makes two terms the same node. This is `prove::key` from the tree
/// that measured the route table (10313800), which `t2` no longer has.
fn key(term: &Expr) -> String {
    match term {
        Expr::Var(name) => format!("v{name}"),
        Expr::Lit(n) => format!("#{n}"),
        Expr::Succ(a) => format!("S({})", key(a)),
        Expr::Add(a, b) => format!("+({},{})", key(a), key(b)),
        Expr::Mul(a, b) => format!("*({},{})", key(a), key(b)),
        Expr::Apply(head, args) => {
            let mut out = format!("@{}(", key(head));
            for arg in args {
                out.push_str(&key(arg));
                out.push(',');
            }
            out.push(')');
            out
        }
        Expr::App(name, args) | Expr::Sym(name, args) => {
            let mut out = format!("a{name}(");
            for arg in args {
                out.push_str(&key(arg));
                out.push(',');
            }
            out.push(')');
            out
        }
    }
}

/// A term split into its numeral coefficient and the atoms it multiplies.
fn split_term(term: &Expr) -> (u128, Vec<Expr>) {
    fn walk(term: &Expr, coefficient: &mut u128, atoms: &mut Vec<Expr>) {
        match term {
            Expr::Mul(a, b) => {
                walk(a, coefficient, atoms);
                walk(b, coefficient, atoms);
            }
            Expr::Lit(n) => *coefficient = coefficient.saturating_mul(*n),
            Expr::Var(_)
            | Expr::Add(_, _)
            | Expr::Succ(_)
            | Expr::App(_, _)
            | Expr::Apply(_, _)
            | Expr::Sym(_, _) => atoms.push(term.clone()),
        }
    }
    let mut coefficient = 1u128;
    let mut atoms = Vec::new();
    walk(term, &mut coefficient, &mut atoms);
    atoms.sort_by_key(key);
    (coefficient, atoms)
}

fn monomial(coefficient: u128, atoms: &[Expr]) -> Expr {
    if atoms.is_empty() {
        return Expr::lit(coefficient);
    }
    let mut product = atoms[0].clone();
    for atom in &atoms[1..] {
        product = product * atom.clone();
    }
    if coefficient == 1 {
        product
    } else {
        Expr::lit(coefficient) * product
    }
}

/// A sum of terms, with its numerals folded and its like terms added, in key
/// order.
fn sum_of(terms: Vec<Expr>) -> Expr {
    let mut collected: BTreeMap<String, (u128, Vec<Expr>)> = BTreeMap::new();
    for term in terms {
        let (coefficient, atoms) = split_term(&term);
        if coefficient == 0 {
            continue;
        }
        let term_key: Vec<String> = atoms.iter().map(key).collect();
        let entry = collected.entry(term_key.join("*")).or_insert((0, atoms));
        entry.0 = entry.0.saturating_add(coefficient);
    }
    let kept: Vec<Expr> = collected
        .into_values()
        .filter(|(coefficient, _)| *coefficient != 0)
        .map(|(coefficient, atoms)| monomial(coefficient, &atoms))
        .collect();
    // Every numeral has the same key, so a sum of numerals is one term here.
    if kept.len() == 1 {
        if let Expr::Lit(n) = kept[0] {
            return Expr::lit(n);
        }
    }
    let mut iter = kept.into_iter();
    match iter.next() {
        None => Expr::lit(0),
        Some(first) => iter.fold(first, |acc, term| acc + term),
    }
}

fn zero_z() -> Z {
    (Expr::lit(0), Expr::lit(0))
}

fn of_nat(n: u128) -> Z {
    (Expr::lit(n), Expr::lit(0))
}

fn z_is_zero(a: &Z) -> bool {
    matches!(a.0, Expr::Lit(0)) && matches!(a.1, Expr::Lit(0))
}

fn z_add(a: &Z, b: &Z) -> Z {
    (
        sum_of(vec![a.0.clone(), b.0.clone()]),
        sum_of(vec![a.1.clone(), b.1.clone()]),
    )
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

/// `a x^2 + b x y + c y^2`, as an integer.
fn evaluate(a: &Z, b: &Z, c: &Z, x: &Z, y: &Z) -> Z {
    let xx = z_mul(&z_mul(a, x), x);
    let xy = z_mul(&z_mul(b, x), y);
    let yy = z_mul(&z_mul(c, y), y);
    z_add(&z_add(&xx, &xy), &yy)
}

/// The shear `(x, y) |-> (x + q y, y)` on the coefficients:
/// `[a, b + 2 a q, c + b q + a q^2]`.
fn shear(a: &Z, b: &Z, c: &Z, q: &Z) -> (Z, Z, Z) {
    let two_a_q = z_mul(&z_mul(&of_nat(2), a), q);
    (
        a.clone(),
        z_add(b, &two_a_q),
        z_add(&z_add(c, &z_mul(b, q)), &z_mul(&z_mul(a, q), q)),
    )
}

fn var(tag: &str) -> Z {
    (Expr::var(&format!("{tag}1")), Expr::var(&format!("{tag}2")))
}

/// The two sides of the natural identity the integer identity is: `l1 + r2` and
/// `r1 + l2`, which is how `trig::same_z` read them.
fn sides() -> (Expr, Expr) {
    let (a, b, c, q, x, y) = (var("a"), var("b"), var("c"), var("q"), var("x"), var("y"));
    let shifted = z_add(&x, &z_mul(&q, &y));
    let left = evaluate(&a, &b, &c, &shifted, &y);
    let (sa, sb, sc) = shear(&a, &b, &c, &q);
    let right = evaluate(&sa, &sb, &sc, &x, &y);
    (
        left.0.clone() + right.1.clone(),
        right.0.clone() + left.1.clone(),
    )
}

/// The expansion of a sum of products: every monomial with its coefficient.
fn monomials(e: &Expr, out: &mut Vec<(u128, Vec<Expr>)>) {
    match e {
        Expr::Add(a, b) => {
            monomials(a, out);
            monomials(b, out);
        }
        Expr::Mul(a, b) => {
            let mut left = Vec::new();
            let mut right = Vec::new();
            monomials(a, &mut left);
            monomials(b, &mut right);
            for (ca, ma) in &left {
                for (cb, mb) in &right {
                    let mut atoms = ma.clone();
                    atoms.extend(mb.iter().cloned());
                    atoms.sort_by_key(key);
                    out.push((ca.saturating_mul(*cb), atoms));
                }
            }
        }
        Expr::Lit(n) => out.push((*n, Vec::new())),
        Expr::Var(_) | Expr::Succ(_) | Expr::App(_, _) | Expr::Apply(_, _) | Expr::Sym(_, _) => {
            out.push((1, vec![e.clone()]))
        }
    }
}

fn report(name: &str, side: &Expr) {
    let mut list = Vec::new();
    monomials(side, &mut list);
    let mut distinct: BTreeMap<String, u128> = BTreeMap::new();
    for (coefficient, atoms) in &list {
        let k: Vec<String> = atoms.iter().map(key).collect();
        *distinct.entry(k.join("*")).or_insert(0) += coefficient;
    }
    let runs = list.len() - distinct.len();
    println!(
        "{name}: monomials={} distinct={} runs={}",
        list.len(),
        distinct.len(),
        runs
    );
}

/// The counter this example reads, on a shape `t2::polynomial`'s own doc comment
/// already priced, so the numbers below are read off the same counter.
fn check() {
    let v = Expr::var;
    let three = (v("a") + v("b")) + v("c");
    let other = (v("d") + v("e")) + v("f");
    match polynomial(&(three * other)) {
        Ok((_, t)) => println!(
            "product of two three-term sums: steps={} occurrences={}",
            t.steps(),
            t.occurrences()
        ),
        Err(e) => println!("product of two three-term sums: FAILED {e:?}"),
    }
}

fn main() {
    let which = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "shape".to_string());
    let (left, right) = sides();
    match which.as_str() {
        "shape" => {
            report("left", &left);
            report("right", &right);
        }
        "check" => check(),
        "lhs" | "rhs" => {
            let (name, side) = if which == "lhs" {
                ("left", &left)
            } else {
                ("right", &right)
            };
            let started = std::time::Instant::now();
            match polynomial(side) {
                Ok((normal, theorem)) => {
                    println!(
                        "{name}: steps={} occurrences={} secs={:.1}",
                        theorem.steps(),
                        theorem.occurrences(),
                        started.elapsed().as_secs_f64()
                    );
                    println!("{name} normal form: {}", key(&normal));
                }
                Err(e) => println!("{name}: FAILED {e:?}"),
            }
        }
        "prove" => match (polynomial(&left), polynomial(&right)) {
            (Ok((ln, lt)), Ok((rn, rt))) => {
                if ln != rn {
                    println!("the two normal forms are not one term");
                    return;
                }
                match trans(&lt, &burhan::kernel::sym(&rt).expect("sym")) {
                    Ok(total) => {
                        println!(
                            "identity: steps={} occurrences={}",
                            total.steps(),
                            total.occurrences()
                        );
                        println!("statement: {}", peano::show(total.concl()));
                    }
                    Err(e) => println!("trans FAILED {e:?}"),
                }
            }
            (Err(e), _) => println!("left FAILED {e:?}"),
            (_, Err(e)) => println!("right FAILED {e:?}"),
        },
        other => println!("usage: shape|lhs|rhs|prove|check (got {other})"),
    }
}
