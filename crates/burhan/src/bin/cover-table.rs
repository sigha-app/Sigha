//! The covering table for `A_n*`, `n = 1..8`, printed from the count.
//!
//! ```text
//! cargo run --release -p burhan --bin cover-table
//! ```
//!
//! One row a dimension: the least norm, the covering radius squared as a fraction, the
//! ratio `k = lambda1^2/rho^2` as a fraction and as a decimal, and the state of the
//! dimension. The arithmetic is whole numbers; a decimal here is long division and not a
//! float.

use burhan::cover::table;

/// What is known about each dimension, from the literature and not from this scan.
fn state(n: usize) -> &'static str {
    match n {
        1..=5 => "proven optimal",
        6..=8 => "best known",
        _ => "open",
    }
}

fn main() {
    println!(" n  lambda1^2  rho^2      k        k (dec)   least  facets  tight  state");
    for row in table() {
        let (num, den) = row.k();
        let rho = if row.rho_sq_den == 1 {
            format!("{}", row.rho_sq_num)
        } else {
            format!("{}/{}", row.rho_sq_num, row.rho_sq_den)
        };
        let k = if den == 1 { format!("{num}") } else { format!("{num}/{den}") };
        println!(
            "{:2}  {:9}  {:8}  {:7}  {:8}  {:5}  {:6}  {:5}  {}",
            row.n,
            row.lambda1_sq,
            rho,
            k,
            row.k_decimal(),
            row.minimal,
            row.facets,
            row.tight,
            state(row.n),
        );
    }
    println!();
    println!("rho^2 as a decimal:");
    for row in table() {
        println!("  n = {}   rho^2 = {}   rho = sqrt({})", row.n, row.rho_sq_decimal(), row.rho_sq_decimal());
    }
}
