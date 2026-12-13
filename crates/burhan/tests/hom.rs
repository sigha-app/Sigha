//! The matrix representation of Z[w]: is `M(x*y) = M(x)*M(y)` cheap to prove?
//! `a + b*w` is `[[a, -b], [b, a-b]]`, and an integer is a pair (p, q) = p - q.
use burhan::kernel::{Expr, Prop};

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

/// One entry of `M(x*y) = M(x)*M(y)`, as the integer equation `l = r`.
fn entry(which: usize) -> Pair {
    let x_r: Pair = (v("a1"), v("a2"));
    let x_i: Pair = (v("b1"), v("b2"));
    let y_r: Pair = (v("c1"), v("c2"));
    let y_i: Pair = (v("d1"), v("d2"));
    // x*y at the pairs: real = xr*yr - xi*yi, imag = xr*yi + xi*yr - xi*yi.
    let prod_real = sub(&mul(&x_r, &y_r), &mul(&x_i, &y_i));
    let prod_imag = sub(&add(&mul(&x_r, &y_i), &mul(&x_i, &y_r)), &mul(&x_i, &y_i));
    // M(z) = [[r, -i], [i, r - i]].
    let neg_x_i = neg(&x_i);
    let neg_y_i = neg(&y_i);
    let x_r_minus_i = sub(&x_r, &x_i);
    let y_r_minus_i = sub(&y_r, &y_i);
    let product = match which {
        0 => add(&mul(&x_r, &y_r), &mul(&neg_x_i, &y_i)),
        1 => add(&mul(&x_r, &neg_y_i), &mul(&neg_x_i, &y_r_minus_i)),
        2 => add(&mul(&x_i, &y_r), &mul(&x_r_minus_i, &y_i)),
        _ => add(&mul(&x_i, &neg_y_i), &mul(&x_r_minus_i, &y_r_minus_i)),
    };
    let m = match which {
        0 => prod_real.clone(),
        1 => neg(&prod_imag),
        2 => prod_imag.clone(),
        _ => sub(&prod_real, &prod_imag),
    };
    (product.0 + m.1, m.0 + product.1)
}

#[test]
fn hom() {
    for which in 0..4 {
        let (l, r) = entry(which);
        let size = burhan::ring::estimate(&l, &r);
        let (m, a, b, ord, same) = burhan::ring::estimate_ordered(&l, &r);
        println!("ORD entry={which} m={m} inv={a}/{b} ord={ord} same={same}");
        let goal = Prop::Eq(l, r);
        match burhan::prove::prove(&goal, burhan::prove::Limits { depth: 4, budget: 3_000 }) {
            Ok(Some(p)) => println!("HOM entry={which} m={} est={} steps={} hyps={}", size.monomials, size.steps, p.theorem.steps(), p.theorem.hyps().len()),
            Ok(None) => println!("HOM entry={which} m={} est={} search=no", size.monomials, size.steps),
            Err(e) => println!("HOM entry={which} m={} est={} err={:?}", size.monomials, size.steps, e),
        }
    }
}
