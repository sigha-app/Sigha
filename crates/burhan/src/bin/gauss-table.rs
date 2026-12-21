//! `gauss-table`: which primes to 50 split in `Z[i]`, and the witnesses.
//!
//! **This is a scan and not a proof.** It finds the numbers the entries
//! `gaussian_split_unit_*` and `gaussian_split_factor_*` then state, and it counts
//! what it looked at; it says nothing about a prime outside the bound, and it does
//! not prove that a prime with no root has none.
//!
//! Two scans per prime:
//!
//! - the roots of `-1` modulo `p`, by an exhaustive loop over `x` in `2..p`, tested
//!   as `(x*x + 1) % p == 0` so no negative ever appears;
//! - the elements of norm `p`, by a box over `(a, b)` in `1..p` squared. The box is
//!   complete and not a bound on a search: `a*a + b*b = p` with `b >= 1` gives
//!   `a < p` and `b < p`, so a pair outside the box has norm above `p`.
//!
//! The arithmetic is exact and integer. `i*i = -1`, a point `(a, b)` is `a + b*i`,
//! and the norm is `a*a + b*b`.

/// The largest prime the table covers.
const LIMIT: i64 = 50;

/// Whether `p` has no divisor below itself.
fn prime(p: i64) -> bool {
    if p < 2 {
        return false;
    }
    let mut d = 2;
    while d * d <= p {
        if p % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

/// The roots of `-1` modulo `p`, ascending, as `x` with `x*x + 1` a multiple of `p`.
fn roots(p: i64) -> Vec<i64> {
    let mut out = Vec::new();
    for x in 2..p {
        if (x * x + 1) % p == 0 {
            out.push(x);
        }
    }
    out
}

/// The pairs `(a, b)` with `a >= b >= 1` and `a*a + b*b = p`, ascending.
fn factors(p: i64) -> Vec<(i64, i64)> {
    let mut out = Vec::new();
    for a in 1..p {
        for b in 1..p {
            if a >= b && a * a + b * b == p {
                out.push((a, b));
            }
        }
    }
    out
}

fn main() {
    println!("primes to {LIMIT}: class, the roots of -1, and the sums of two squares");
    for p in 2..=LIMIT {
        if !prime(p) {
            continue;
        }
        let class = if p == 2 {
            "ramified"
        } else if p % 4 == 1 {
            "split"
        } else {
            "inert"
        };
        let r = roots(p);
        let f = factors(p);
        print!("{p:>3}  {class:<9} roots {r:?}  sums {f:?}");
        if class == "split" {
            let (x, y) = (r[0], r[1]);
            let (a, b) = f[0];
            println!(
                "  x*x + 1 = {}*{}  y*y + 1 = {}*{}  x*y = 1 + {}*{}  x + y = {}  factor = {a}+{b}i",
                (x * x + 1) / p,
                p,
                (y * y + 1) / p,
                p,
                (x * y - 1) / p,
                p,
                x + y
            );
        } else {
            println!();
        }
    }
}
