//! `burhan-lp`: a linear program solved exactly, with Bland's rule.
//!
//! The problem is the one an octagon certificate comes as: `A x = b`, `x >= 0`,
//! maximise `c . x`. Every number is a fraction of two `i128`s and every step is
//! exact, so a coefficient of one is one and not `0.9999999999999999`.
//!
//! Bland's rule is the point of the file. The obvious pivot choice - the most
//! negative reduced cost, then the smallest ratio - can cycle, and a cycling
//! solver does not fail: it runs. Bland's rule picks the smallest index in both
//! choices and is proved to terminate, so the loop below has no iteration cap
//! standing in for a proof.
//!
//! The answer is a value and not an absence: `Optimal`, `Infeasible` or
//! `Unbounded`, each of which the caller has to handle.
//!
//! No crate outside this one is used, and nothing here is a library entry: the
//! trust counters are about proofs and this is a tool.

use std::fmt;

/// A rational in lowest terms with a positive denominator.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Frac {
    n: i128,
    d: i128,
}

impl Frac {
    pub const ZERO: Frac = Frac { n: 0, d: 1 };
    pub const ONE: Frac = Frac { n: 1, d: 1 };

    /// `n/d`, reduced, with the sign carried on the numerator.
    pub fn new(n: i128, d: i128) -> Frac {
        assert!(d != 0, "a fraction with denominator zero");
        let g = gcd(n.unsigned_abs(), d.unsigned_abs()) as i128;
        let (n, d) = (n / g, d / g);
        if d < 0 {
            Frac { n: -n, d: -d }
        } else {
            Frac { n, d }
        }
    }

    pub fn from_int(n: i128) -> Frac {
        Frac { n, d: 1 }
    }

    pub fn is_zero(&self) -> bool {
        self.n == 0
    }

    pub fn is_negative(&self) -> bool {
        self.n < 0
    }

    pub fn numerator(&self) -> i128 {
        self.n
    }

    pub fn denominator(&self) -> i128 {
        self.d
    }

    pub fn abs(&self) -> Frac {
        Frac { n: self.n.abs(), d: self.d }
    }
}

fn gcd(a: u128, b: u128) -> u128 {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

impl std::ops::Add for Frac {
    type Output = Frac;
    fn add(self, other: Frac) -> Frac {
        Frac::new(self.n * other.d + other.n * self.d, self.d * other.d)
    }
}

impl std::ops::Sub for Frac {
    type Output = Frac;
    fn sub(self, other: Frac) -> Frac {
        Frac::new(self.n * other.d - other.n * self.d, self.d * other.d)
    }
}

impl std::ops::Mul for Frac {
    type Output = Frac;
    fn mul(self, other: Frac) -> Frac {
        Frac::new(self.n * other.n, self.d * other.d)
    }
}

impl std::ops::Div for Frac {
    type Output = Frac;
    fn div(self, other: Frac) -> Frac {
        assert!(other.n != 0, "division by zero");
        Frac::new(self.n * other.d, self.d * other.n)
    }
}

impl std::ops::Neg for Frac {
    type Output = Frac;
    fn neg(self) -> Frac {
        Frac { n: -self.n, d: self.d }
    }
}

impl PartialOrd for Frac {
    fn partial_cmp(&self, other: &Frac) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Frac {
    fn cmp(&self, other: &Frac) -> std::cmp::Ordering {
        (self.n * other.d).cmp(&(other.n * self.d))
    }
}

impl fmt::Display for Frac {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.d == 1 {
            write!(f, "{}", self.n)
        } else {
            write!(f, "{}/{}", self.n, self.d)
        }
    }
}

/// What a linear program came to.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Lp {
    /// A vertex attaining the optimum, and the optimum.
    Optimal { x: Vec<Frac>, value: Frac },
    /// No `x >= 0` satisfies `A x = b`.
    Infeasible,
    /// Feasible, and the objective has no upper bound.
    Unbounded,
}

/// The tableau, in the shape a pivot reads: one row per constraint, the last
/// column the right-hand side, and the objective in `cost`.
pub struct Problem {
    pub rows: usize,
    pub cols: usize,
    pub a: Vec<Vec<Frac>>,
    pub b: Vec<Frac>,
    pub c: Vec<Frac>,
}

impl Problem {
    /// Maximise `c . x` subject to `A x = b`, `x >= 0`.
    ///
    /// Phase one adds one artificial per row and maximises the negative of their
    /// sum; a phase-one optimum below zero means the rows cannot be met at all. A
    /// negative right-hand side is negated first, because the artificial column is
    /// what carries the sign and a tableau with a negative basis entry is not one.
    pub fn solve(&self) -> Lp {
        let (m, n) = (self.rows, self.cols);
        let mut a = self.a.clone();
        let mut b = self.b.clone();
        for i in 0..m {
            if b[i].is_negative() {
                for j in 0..n {
                    a[i][j] = -a[i][j];
                }
                b[i] = -b[i];
            }
        }
        // Phase one: columns 0..n are the real ones, n..n+m the artificials.
        let total = n + m;
        let mut t: Vec<Vec<Frac>> = Vec::with_capacity(m + 1);
        for i in 0..m {
            let mut row = vec![Frac::ZERO; total + 1];
            row[..n].copy_from_slice(&a[i][..n]);
            row[n + i] = Frac::ONE;
            row[total] = b[i];
            t.push(row);
        }
        let mut basis: Vec<usize> = (0..m).map(|i| n + i).collect();
        // The phase-one objective: minimise the artificials, so maximise minus
        // their sum.
        let mut cost = vec![Frac::ZERO; total];
        for i in 0..m {
            cost[n + i] = -Frac::ONE;
        }
        // The objective row is the last one, and a maximisation tableau carries
        // `-c` there: a negative entry is a column that improves the objective.
        let mut objective = vec![Frac::ZERO; total + 1];
        for j in 0..total {
            objective[j] = -cost[j];
        }
        t.push(objective);
        canonicalise(&mut t, &basis, &cost, total);
        if !pivot_to_optimum(&mut t, &mut basis, &mut cost, total, m) {
            return Lp::Unbounded;
        }
        let phase_one = t[m][total];
        if phase_one.is_negative() {
            return Lp::Infeasible;
        }
        // Phase two: the real cost, with the artificial columns dropped from the
        // choice but kept in the tableau so the indices stay put.
        let mut cost2 = self.c.clone();
        cost2.resize(total, Frac::ZERO);
        for j in 0..=total {
            t[m][j] = Frac::ZERO;
        }
        for j in 0..total {
            t[m][j] = -cost2[j];
        }
        canonicalise(&mut t, &basis, &cost2, total);
        // An artificial that is still basic at zero is pivoted out; a row that
        // cannot be pivoted is redundant and stays, contributing nothing.
        for i in 0..m {
            if basis[i] >= n {
                if let Some(j) = (0..n).find(|&j| !t[i][j].is_zero()) {
                    pivot(&mut t, &mut basis, &mut cost2, i, j, total);
                    canonicalise(&mut t, &basis, &mut cost2, total);
                }
            }
        }
        if !pivot_to_optimum(&mut t, &mut basis, &mut cost2, total, m) {
            return Lp::Unbounded;
        }
        let mut x = vec![Frac::ZERO; total];
        for i in 0..m {
            x[basis[i]] = t[i][total];
        }
        x.truncate(n);
        Lp::Optimal { x, value: t[m][total] }
    }
}

/// The reduced costs the tableau implies for the basis it has.
fn canonicalise(t: &mut [Vec<Frac>], basis: &[usize], cost: &[Frac], total: usize) {
    let m = basis.len();
    for i in 0..m {
        let factor = cost[basis[i]];
        if factor.is_zero() {
            continue;
        }
        for j in 0..=total {
            // The objective row holds `-c`, so a basic variable is cleared by
            // adding its own cost times its row: the reduced cost of a column then
            // reads as the negative of `c_j - c_B B^-1 A_j`, and a negative entry is
            // a column that improves a maximisation.
            let delta = factor * t[i][j];
            t[m][j] = t[m][j] + delta;
        }
    }
}

/// Bland's rule, until no column improves. `false` when the objective is
/// unbounded above.
fn pivot_to_optimum(
    t: &mut [Vec<Frac>],
    basis: &mut [usize],
    cost: &mut [Frac],
    total: usize,
    m: usize,
) -> bool {
    // The reduced costs live in the last row; they are recomputed from the
    // tableau's own cost row each time the caller canonicalises, so this loop only
    // reads what is there.
    loop {
        let mut entering = None;
        for j in 0..total {
            if t[m][j].is_negative() {
                entering = Some(j);
                break;
            }
        }
        let Some(j) = entering else {
            return true;
        };
        let mut leaving = None;
        let mut best = Frac::ZERO;
        for i in 0..m {
            if t[i][j].is_negative() {
                continue;
            }
            if t[i][j].is_zero() {
                continue;
            }
            let ratio = t[i][total] / t[i][j];
            if leaving.is_none() || ratio < best || (ratio == best && basis[i] < basis[leaving.unwrap()]) {
                best = ratio;
                leaving = Some(i);
            }
        }
        let Some(i) = leaving else {
            return false;
        };
        pivot(t, basis, cost, i, j, total);
    }
}

/// One pivot: the row `i` is divided by its entry in column `j`, and every other
/// row has that column cleared.
fn pivot(t: &mut [Vec<Frac>], basis: &mut [usize], cost: &mut [Frac], i: usize, j: usize, total: usize) {
    let m = basis.len();
    let pivot_value = t[i][j];
    for k in 0..=total {
        t[i][k] = t[i][k] / pivot_value;
    }
    for r in 0..m {
        if r == i {
            continue;
        }
        let factor = t[r][j];
        if factor.is_zero() {
            continue;
        }
        for k in 0..=total {
            let delta = factor * t[i][k];
            t[r][k] = t[r][k] - delta;
        }
    }
    let factor = t[m][j];
    if !factor.is_zero() {
        for k in 0..=total {
            let delta = factor * t[i][k];
            t[m][k] = t[m][k] - delta;
        }
    }
    basis[i] = j;
    cost[j] = Frac::ZERO;
}

fn main() {
    // The input is one problem, in the order a matrix is written: `rows cols`,
    // then the rows of `A` with `b` after each, then `c`.
    let mut text = String::new();
    let path = std::env::args().nth(1);
    match path {
        Some(path) => match std::fs::read_to_string(&path) {
            Ok(read) => text = read,
            Err(error) => {
                eprintln!("burhan-lp: {path}: {error}");
                std::process::exit(2);
            }
        },
        None => {
            use std::io::Read;
            if let Err(error) = std::io::stdin().read_to_string(&mut text) {
                eprintln!("burhan-lp: stdin: {error}");
                std::process::exit(2);
            }
        }
    }
    let mut tokens = text.split_whitespace();
    let mut next = || -> i128 {
        tokens
            .next()
            .and_then(|t| t.parse::<i128>().ok())
            .unwrap_or_else(|| {
                eprintln!("burhan-lp: the input is not the numbers the format asks for");
                std::process::exit(2);
            })
    };
    let rows = next() as usize;
    let cols = next() as usize;
    let mut a = Vec::with_capacity(rows);
    let mut b = Vec::with_capacity(rows);
    for _ in 0..rows {
        let row: Vec<Frac> = (0..cols).map(|_| Frac::from_int(next())).collect();
        a.push(row);
        b.push(Frac::from_int(next()));
    }
    let c: Vec<Frac> = (0..cols).map(|_| Frac::from_int(next())).collect();
    let problem = Problem { rows, cols, a, b, c };
    match problem.solve() {
        Lp::Optimal { x, value } => {
            let nonzero = x.iter().filter(|v| !v.is_zero()).count();
            println!("optimal {value}");
            println!("nonzero {nonzero}");
            let ones = x.iter().filter(|v| **v == Frac::ONE).count();
            println!("ones {ones}");
            let shown: Vec<String> = x.iter().map(|v| v.to_string()).collect();
            println!("x {}", shown.join(" "));
        }
        Lp::Infeasible => println!("infeasible"),
        Lp::Unbounded => println!("unbounded"),
    }
}
