//! Item 3: is `det(AB) = det(A)*det(B)` for 2x2 integer matrices affordable,
//! with the entries written the way this tree writes an integer (a pair)?
use burhan::kernel::Expr;

type Pair = (Expr, Expr);

fn v(n: &str) -> Expr {
    Expr::var(n)
}
fn add(a: &Pair, b: &Pair) -> Pair {
    (a.0.clone() + b.0.clone(), a.1.clone() + b.1.clone())
}
fn mul(a: &Pair, b: &Pair) -> Pair {
    (
        a.0.clone() * b.0.clone() + a.1.clone() * b.1.clone(),
        a.0.clone() * b.1.clone() + a.1.clone() * b.0.clone(),
    )
}
fn neg(a: &Pair) -> Pair {
    (a.1.clone(), a.0.clone())
}
fn sub(a: &Pair, b: &Pair) -> Pair {
    add(a, &neg(b))
}

fn entries(prefix: &[&str; 4]) -> [Pair; 4] {
    let mut out: [Pair; 4] = [
        (Expr::lit(0), Expr::lit(0)),
        (Expr::lit(0), Expr::lit(0)),
        (Expr::lit(0), Expr::lit(0)),
        (Expr::lit(0), Expr::lit(0)),
    ];
    for (i, name) in prefix.iter().enumerate() {
        out[i] = (v(&format!("{name}1")), v(&format!("{name}2")));
    }
    out
}

fn det(a: &Pair, b: &Pair, c: &Pair, d: &Pair) -> Pair {
    sub(&mul(a, d), &mul(b, c))
}

/// `det(AB) = det(A)*det(B)`, as the integer equation `l = r`.
fn det_multiplicative_sides() -> Pair {
    let a = entries(&["a", "b", "c", "d"]);
    let e = entries(&["e", "f", "g", "h"]);
    // AB = [[ae+bg, af+bh], [ce+dg, cf+dh]]
    let ab_00 = add(&mul(&a[0], &e[0]), &mul(&a[1], &e[2]));
    let ab_01 = add(&mul(&a[0], &e[1]), &mul(&a[1], &e[3]));
    let ab_10 = add(&mul(&a[2], &e[0]), &mul(&a[3], &e[2]));
    let ab_11 = add(&mul(&a[2], &e[1]), &mul(&a[3], &e[3]));
    let left = det(&ab_00, &ab_01, &ab_10, &ab_11);
    let right = mul(&det(&a[0], &a[1], &a[2], &a[3]), &det(&e[0], &e[1], &e[2], &e[3]));
    (left.0 + right.1, right.0 + left.1)
}

/// Item 2: `det M(a,b) = a*a - a*b + b*b` at the pairs.
#[test]
fn det_is_norm() {
    let r: Pair = (v("a1"), v("a2"));
    let i: Pair = (v("b1"), v("b2"));
    let r_minus_i = sub(&r, &i);
    let neg_i = neg(&i);
    let d = sub(&mul(&r, &r_minus_i), &mul(&neg_i, &i));
    let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
    let norm = (
        p(&r.0, &r.0) + p(&r.1, &r.1) + (p(&i.0, &i.0) + p(&i.1, &i.1)) + (p(&r.0, &i.1) + p(&r.1, &i.0)),
        p(&r.0, &r.1) + p(&r.1, &r.0) + (p(&i.0, &i.1) + p(&i.1, &i.0)) + (p(&r.0, &i.0) + p(&r.1, &i.1)),
    );
    let (l, rr) = (d.0 + norm.1, norm.0 + d.1);
    let size = burhan::ring::estimate(&l, &rr);
    let (m, a, b, ord, same) = burhan::ring::estimate_ordered(&l, &rr);
    println!("ORD norm m={m} inv={a}/{b} ord={ord} same={same}");
    match burhan::ring::ring_nf_with_budget(&l, &rr, 4096, 50_000_000) {
        Ok(t) => println!("DETNORM m={} est={} steps={} hyps={}", size.monomials, size.steps, t.steps(), t.hyps().len()),
        Err(e) => println!("DETNORM m={} est={} refused={e}", size.monomials, size.steps),
    }
}

/// The core identity of the bridge: with `k = a - b` the relation's value
/// `k*k + a*b` is the determinant `a*a - a*b + b*b`.
#[test]
fn bridge_core() {
    let a: Pair = (v("a1"), v("a2"));
    let b: Pair = (v("b1"), v("b2"));
    let k = sub(&a, &b);
    let lhs = add(&mul(&k, &k), &mul(&a, &b));
    let rhs = add(&sub(&mul(&a, &a), &mul(&a, &b)), &mul(&b, &b));
    let (l, r) = (lhs.0 + rhs.1, rhs.0 + lhs.1);
    let size = burhan::ring::estimate(&l, &r);
    let (m, ia, ib, ord, same) = burhan::ring::estimate_ordered(&l, &r);
    println!("BRIDGE m={} est={} inv={}/{} ord={} same={}", size.monomials, size.steps, ia, ib, ord, same);
    let start = std::time::Instant::now();
    match burhan::ring::ring_nf_one_route(&l, &r, 4096, 50_000_000) {
        Ok(t) => println!("BRIDGE steps={} hyps={} seconds={:.2}", t.steps(), t.hyps().len(), start.elapsed().as_secs_f64()),
        Err(e) => println!("BRIDGE refused={e}"),
    }
}

#[test]
fn det_mul() {
    let (l, r) = det_multiplicative_sides();
    let size = burhan::ring::estimate(&l, &r);
    println!("DET m={} exchanges={} est_steps={}", size.monomials, size.exchanges, size.steps);
    let (m, inv_a, inv_b, ord, same) = burhan::ring::estimate_ordered(&l, &r);
    println!("DET ordered m={m} inv={inv_a}/{inv_b} ord_steps={ord} same={same}");
    let start = std::time::Instant::now();
    match burhan::ring::ring_nf_one_route(&l, &r, 4096, 50_000_000) {
        Ok(t) => println!(
            "DET steps={} hyps={} peak_kb={} seconds={:.2}",
            t.steps(),
            t.hyps().len(),
            std::fs::read_to_string("/proc/self/status").ok().and_then(|s| {
                s.lines().find(|l| l.starts_with("VmHWM:")).and_then(|l| l.split_whitespace().nth(1).map(|n| n.to_string()))
            }).unwrap_or_default(),
            start.elapsed().as_secs_f64()
        ),
        Err(refusal) => println!("DET refused: {refusal}"),
    }
}
