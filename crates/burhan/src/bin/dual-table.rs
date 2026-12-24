//! `dual-table`: the power rule by dual numbers, counted in the integers.
//!
//! **This is a scan and not a proof.** It walks the sixteen cases and checks that the
//! epsilon coefficient of `(x + e)^n` is `n * x^(n-1)`; it says nothing about an `n`
//! outside the four it walks, and it proves nothing about any of them.
//!
//! The dual number is a pair `(a, b)` meaning `a + b*e` with `e*e = 0`, and the product is
//! `(a, b) * (c, d) = (a*c, a*d + b*c)`: the `e*e` term is dropped, and that is the whole
//! of the construction. There is no limit and no division anywhere in it.
//!
//! THE POINT OF THE TABLE: `(x + e)^n` has epsilon coefficient `n * x^(n-1)` because the
//! coefficient of `e` in the binomial expansion is `C(n, 1) = n`. The entry
//! `dual_square` and `dual_cube` in `library.proofs` are the same fact written as a
//! polynomial identity for `n = 2` and `n = 3`; this table is the sixteen instances.

/// `(a + b*e) * (c + d*e)` with `e*e = 0`.
fn mul((a, b): (i64, i64), (c, d): (i64, i64)) -> (i64, i64) {
    (a * c, a * d + b * c)
}

/// `(x + e)^n` by repeated multiplication by `(x, 1)`.
fn power(x: i64, n: i64) -> (i64, i64) {
    let mut acc = (1i64, 0i64);
    let mut i = 0;
    while i < n {
        acc = mul(acc, (x, 1));
        i += 1;
    }
    acc
}

/// `x` to the `n - 1`, in the integers.
fn pow(x: i64, n: i64) -> i64 {
    let mut acc = 1i64;
    let mut i = 0;
    while i < n {
        acc *= x;
        i += 1;
    }
    acc
}

fn main() {
    println!("x\tn\treal part\tepsilon coefficient\tn * x^(n-1)\tagrees");
    let (mut ok, mut total) = (0, 0);
    for x in [2i64, 3, 5, 7] {
        for n in [2i64, 3, 4, 5] {
            let (real, eps) = power(x, n);
            let rule = n * pow(x, n - 1);
            let agrees = real == pow(x, n) && eps == rule;
            if agrees {
                ok += 1;
            }
            total += 1;
            println!(
                "{x}\t{n}\t{real}\t{eps}\t{rule}\t{}",
                if agrees { "yes" } else { "NO" }
            );
        }
    }
    println!();
    println!("{ok} of {total} cases: the real part is x^n and the epsilon coefficient is n * x^(n-1).");
    println!("the count is exact integer arithmetic; no case is sampled and none is rounded.");
}
