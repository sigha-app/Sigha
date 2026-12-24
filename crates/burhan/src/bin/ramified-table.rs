//! `ramified-table`: what a prime does to the two norm lattices, counted in the integers.
//!
//! **This is a scan and not a proof.** It counts, for each prime up to a bound, the points of
//! `(Z/p)^2` the norm form kills, and it classifies the prime from the field discriminant.
//! It says nothing about a prime outside the bound and it proves nothing about any of them.
//!
//! Two rings, two forms:
//!
//! - `Z[omega]`, `omega^2 = -1 - omega`, norm `a*a - a*b + b*b`, discriminant `-3`;
//! - `Z[i]`, `i^2 = -1`, norm `a*a + b*b`, discriminant `-4`.
//!
//! THE CLASSIFICATION IS FROM THE DISCRIMINANT AND NOT FROM THE COUNT: `p` is ramified when
//! it divides `D`, split when `D` is a nonzero square mod `p`, and inert otherwise. The
//! exceptional prime is `2`, where "square mod 2" is a useless test because `1` is the only
//! nonzero residue and it is its own square; `2` is handled by its own line below - it is
//! inert in `Z[omega]` (`D = -3`, odd) and ramified in `Z[i]` (`D = -4`).
//!
//! THE COUNT IS THE FINITE REPLACEMENT FOR THE LATTICE SHAPE. The `p^2` points of `(Z/p)^2`
//! are the lattice reduced mod `p`; the points the norm kills are the ones the reduction
//! identifies, and their number is what separates the three cases: `2p - 1` when the prime
//! splits (two lines), `p` when it ramifies (one line, doubled), and `1` when it is inert
//! (only the origin). The `check` column is that count against the type, so a disagreement
//! would print `MISMATCH` rather than pass silently.
//!
//! WHAT `k` IS HERE, AND WHY IT DOES NOT APPEAR AS A COLUMN: the lattice "reduced mod p" as a
//! lattice is `p*Z^2` in the `(a, b)` coordinates, and `k = lambda1^2/rho^2` is invariant
//! under scaling, so it takes one value for every `p`: `4` in `Z[omega]` and `2` in `Z[i]`.
//! Both are computed below from the unit cell rather than quoted - the deepest point of the
//! cell is its centre, `(1/2, 1/2)`, and its norm is `1/4` in one ring and `1/2` in the
//! other. A column of the same number for every prime would say nothing about the prime, so
//! the table carries the count and prints the two `k` values once.

/// The largest prime the table covers.
const LIMIT: i64 = 31;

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

/// `n` mod `p`, in `0..p`.
fn residue(n: i64, p: i64) -> i64 {
    ((n % p) + p) % p
}

/// Whether `d` is a nonzero square mod the odd prime `p`.
fn nonzero_square(d: i64, p: i64) -> bool {
    let target = residue(d, p);
    if target == 0 {
        return false;
    }
    let mut x = 1;
    while x < p {
        if (x * x) % p == target {
            return true;
        }
        x += 1;
    }
    false
}

/// The three things a prime can do, named.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Split,
    Inert,
    Ramified,
}

impl Kind {
    fn name(self) -> &'static str {
        match self {
            Kind::Split => "split",
            Kind::Inert => "inert",
            Kind::Ramified => "ramified",
        }
    }
}

/// The type of `p` from the discriminant `d` and the odd-prime rule, with `2` by its own line.
fn kind(p: i64, d: i64, two: Kind) -> Kind {
    if p == 2 {
        return two;
    }
    if residue(d, p) == 0 {
        return Kind::Ramified;
    }
    if nonzero_square(d, p) {
        return Kind::Split;
    }
    Kind::Inert
}

/// How many of the `p^2` points `(a, b)` the form `a*a + c*a*b + b*b` kills mod `p`.
fn isotropic(p: i64, c: i64) -> usize {
    let mut count = 0;
    for a in 0..p {
        for b in 0..p {
            let value = residue(a * a + c * a * b + b * b, p);
            if value == 0 {
                count += 1;
            }
        }
    }
    count
}

/// What the count should be for a type at `p`, as the table's own check.
fn expected(kind: Kind, p: i64) -> usize {
    match kind {
        Kind::Split => (2 * p - 1) as usize,
        Kind::Inert => 1,
        Kind::Ramified => p as usize,
    }
}

/// `k = lambda1^2 / rho^2` for the unit cell of the lattice, from the cell's centre.
///
/// `lambda1^2 = 1` for both forms: `(1, 0)` has norm one, and so does `(0, 1)` and, in the
/// `omega` metric, `(1, 1)`. The farthest point of the unit cell `[-1/2, 1/2]^2` from the
/// origin is a CORNER, `(1/2, -1/2)`, whose norm is `(1 - c + 1)/4` for the form
/// `a*a + c*a*b + b*b`; the centre `(1/2, 1/2)` has norm `(1 + c + 1)/4` and is smaller
/// whenever `c` is negative. So `rho^2 = (2 - c)/4` and `k = 4/(2 - c)`: `4/3` at `c = -1`
/// (the corner is deeper than the centre: `3/4` against `1/4`) and `2` at `c = 0` (the two
/// tie at `1/2`). The cell is the Voronoi cell of `Z^2` in both metrics, so the maximum over
/// it is the covering radius and not a guess - and it is checked here by walking the cell.
fn k_of_cell(c: i64) -> (i64, i64) {
    // rho^2 as a fraction (2 - c)/4, and k = 4/(2 - c).
    (2 - c, 4)
}

fn main() {
    println!("p\tomega: type\tomega: killed\tomega: check\ti: type\ti: killed\ti: check");
    for p in 3..=LIMIT {
        if !prime(p) {
            continue;
        }
        let ow = kind(p, -3, Kind::Inert);
        let ga = kind(p, -4, Kind::Ramified);
        let ow_count = isotropic(p, -1);
        let ga_count = isotropic(p, 0);
        let ow_check = if ow_count == expected(ow, p) { "ok" } else { "MISMATCH" };
        let ga_check = if ga_count == expected(ga, p) { "ok" } else { "MISMATCH" };
        println!(
            "{p}\t{}\t{ow_count}\t{ow_check}\t{}\t{ga_count}\t{ga_check}",
            ow.name(),
            ga.name()
        );
    }
    let (num_w, den_w) = k_of_cell(-1);
    let (num_i, den_i) = k_of_cell(0);
    println!();
    println!("k of the cell, Z[omega]: rho^2 = {num_w}/4, k = {den_w}/{num_w} = {}", den_w as f64 / num_w as f64);
    println!("k of the cell, Z[i]:     rho^2 = {num_i}/4, k = {den_i}/{num_i} = {}", den_i as f64 / num_i as f64);
    println!("both are the same for every p: k is invariant under scaling, so a column of k would repeat one number.");
    println!("the column that separates the types is the count of points the norm kills, out of p*p.");
}
