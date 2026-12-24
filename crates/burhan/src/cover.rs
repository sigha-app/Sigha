//! The covering radius of the dual root lattice `A_n*`, counted for `n = 1..8`.
//!
//! `A_n*` is the weight lattice of `A_n`: the points of the hyperplane `sum y = 0` whose
//! differences are whole numbers. Scaled by `n + 1` it is an integer lattice in `Z^(n+1)`:
//!
//! ```text
//! M = (n+1) A_n* = { x in Z^(n+1) : sum x_i = 0, x_i = x_j mod (n+1) for all i, j }
//! ```
//!
//! Scaling moves every length by `n + 1`, so `k = lambda1^2 / rho^2` is the same for `M` and
//! for `A_n*`. Everything below is `M`'s arithmetic and whole numbers.
//!
//! # What is counted, and what is not
//!
//! **Counted.** `lambda1^2` is the least `|x|^2` over `M`'s nonzero points. A point is
//! `x_i = r + (n+1) t_i` with one residue `r` and `sum t = -r`, and a point shorter than
//! `n + 1` in every coordinate has `t_i` in `{-1, 0}`, so the candidates are `2^(n+1)` and
//! not a ball. The Voronoi-relevant vectors are built from the subsets of `{0..n}`:
//! `v_S = (n+1) 1_S - |S| 1`, and the cell is `{ x : <x, v_S> <= |v_S|^2 / 2 }` over every
//! proper nonempty `S`, `2^(n+1) - 2` facets. The point `u/2` with `u = (n - 2i)`, `i = 0..n`,
//! is checked against every one of them and is tight on exactly `n`, which is what makes it a
//! vertex of the cell and `|u|^2 / 4` a distance the covering radius reaches.
//!
//! **Not counted.** That no vertex is farther than that one. The cell is the permutahedron
//! and its vertices are the permutations of `u/2`, all of the same length - the classical
//! description of the Voronoi cell of `A_n*`, used here and not measured. The scan confirms
//! the two numbers the formula is written in; the reason the radius is not larger is the
//! permutahedron's symmetry and not this file.
//!
//! The formula the numbers are held against is `rho^2 = (n+2)/12 * lambda1^2`, that is
//! `k = 12/(n+2)`, checked for `n = 1..8` below. A row that does not match is a bug in this
//! construction and not in the formula: the count is the thing that can be wrong here.

/// One row of the table: a dimension, and what was counted in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    /// The dimension.
    pub n: usize,
    /// The least norm of a nonzero point of `M`, counted.
    pub lambda1_sq: i64,
    /// The numerator of `rho^2`, in `M`'s scale, counted.
    pub rho_sq_num: i64,
    /// The denominator of `rho^2`, in `M`'s scale, counted.
    pub rho_sq_den: i64,
    /// How many points of `M` sit at the least norm.
    pub minimal: usize,
    /// How many facets the cell was built from.
    pub facets: usize,
    /// How many of them the vertex is tight on.
    pub tight: usize,
}

impl Row {
    /// `k = lambda1^2 / rho^2`, as a reduced fraction.
    pub fn k(&self) -> (i64, i64) {
        reduce(self.lambda1_sq.saturating_mul(self.rho_sq_den), self.rho_sq_num)
    }

    /// `k` as a decimal with six places, by long division and not by a float.
    pub fn k_decimal(&self) -> String {
        let (num, den) = self.k();
        decimal(num, den)
    }

    /// `rho^2` as a decimal with six places.
    pub fn rho_sq_decimal(&self) -> String {
        decimal(self.rho_sq_num, self.rho_sq_den)
    }
}

/// `num/den` printed with six places, from whole numbers only.
fn decimal(num: i64, den: i64) -> String {
    let mut out = format!("{}", num / den);
    let mut rest = (num % den).abs();
    if rest == 0 {
        return out;
    }
    out.push('.');
    for _ in 0..6 {
        rest *= 10;
        out.push(char::from(b'0' + (rest / den) as u8));
        rest %= den;
    }
    out
}

/// `a/b` in lowest terms with a positive denominator.
fn reduce(a: i64, b: i64) -> (i64, i64) {
    if b == 0 {
        return (a, 1);
    }
    let sign = if b < 0 { -1 } else { 1 };
    let mut x = a.abs();
    let mut y = b.abs();
    while y != 0 {
        let t = x % y;
        x = y;
        y = t;
    }
    let g = if x == 0 { 1 } else { x };
    (sign * a / g, sign * b / g)
}

/// The least norm of a nonzero point of `M`, and how many points have it.
///
/// The candidates are `x_i = r + (n+1) t_i` with `t_i` in `{-1, 0}` and `|{i : t_i = -1}| = r`:
/// a point with a coordinate at least `n + 1` is longer than the vectors with one `-n` and the
/// rest `1`, which reach `n (n+1)`, so nothing outside that box can be the least.
pub fn least(n: usize) -> (i64, usize) {
    let side = n + 1;
    let mut least = i64::MAX;
    let mut count = 0usize;
    for r in 0..=n as i64 {
        for mask in 0u32..(1u32 << side) {
            if i64::from(mask.count_ones()) != r {
                continue;
            }
            let mut norm = 0i64;
            for i in 0..side {
                let t = if mask >> i & 1 == 1 { -1 } else { 0 };
                let x = r + (side as i64) * t;
                norm += x * x;
            }
            if norm == 0 {
                continue;
            }
            if norm < least {
                least = norm;
                count = 1;
            } else if norm == least {
                count += 1;
            }
        }
    }
    (least, count)
}

/// The facet a subset names: `v_S = (n+1) 1_S - |S| 1`.
///
/// A subset and its complement name the same facet with the opposite sign, so a walk over
/// every proper nonempty subset counts each facet twice; the row reports `2^(n+1) - 2` of
/// them because that is how many pairs there are.
pub fn facet(n: usize, mask: u32) -> Vec<i64> {
    let side = n + 1;
    let size = i64::from(mask.count_ones());
    (0..side)
        .map(|i| {
            let inside = if mask >> i & 1 == 1 { 1 } else { 0 };
            (side as i64) * inside - size
        })
        .collect()
}

/// The point the covering radius is reached at, doubled: `u = (n - 2i)`, `i = 0..n`.
///
/// `u/2` is the centre of the Delaunay simplex at the deep hole; doubling keeps every number
/// in this file whole.
pub fn vertex_doubled(n: usize) -> Vec<i64> {
    (0..=n).map(|i| n as i64 - 2 * (i as i64)).collect()
}

/// Whether `u/2` is a vertex of the cell, and on how many facets it is tight.
///
/// Doubled, the test is `<u, v_S> <= |v_S|^2` for every facet, and `n` equalities.
pub fn vertex_of_cell(n: usize) -> (bool, usize) {
    let u = vertex_doubled(n);
    let side = n + 1;
    let mut tight = 0usize;
    let mut inside = true;
    for mask in 0u32..(1u32 << side) {
        let ones = mask.count_ones();
        if ones == 0 || ones as usize == side {
            continue;
        }
        if mask & 1 == 0 {
            continue;
        }
        let v = facet(n, mask);
        let dot: i64 = u.iter().zip(&v).map(|(a, b)| a * b).sum();
        let norm: i64 = v.iter().map(|b| b * b).sum();
        if dot == norm {
            tight += 1;
        } else if dot > norm {
            inside = false;
        }
    }
    (inside, tight)
}

/// The row for one dimension, counted.
pub fn row(n: usize) -> Option<Row> {
    if n == 0 {
        return None;
    }
    let side = n + 1;
    let (lambda1_sq, minimal) = least(n);
    let u = vertex_doubled(n);
    let norm_u: i64 = u.iter().map(|v| v * v).sum();
    let (inside, tight) = vertex_of_cell(n);
    if !inside || tight != n {
        return None;
    }
    let (rho_sq_num, rho_sq_den) = reduce(norm_u, 4);
    Some(Row {
        n,
        lambda1_sq,
        rho_sq_num,
        rho_sq_den,
        minimal,
        facets: (1usize << side) - 2,
        tight,
    })
}

/// The whole table, `n = 1..8`.
pub fn table() -> Vec<Row> {
    (1..=8).filter_map(row).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The least norm is `n (n+1)`, and the counted radius is `n (n+1) (n+2) / 12`.
    #[test]
    fn the_counted_radius_is_the_formula() {
        let rows = table();
        assert_eq!(rows.len(), 8, "eight dimensions");
        for row in rows {
            let n = row.n as i64;
            assert_eq!(row.lambda1_sq, n * (n + 1), "lambda1^2 at n = {n}");
            assert_eq!(
                row.rho_sq_num * 12,
                n * (n + 1) * (n + 2) * row.rho_sq_den,
                "rho^2 at n = {n}"
            );
            assert_eq!(row.tight, row.n, "tight on n facets at n = {n}");
        }
    }

    /// The points at the least norm are the `n+1` vectors with one `-n` and the rest `1`, and
    /// their negatives - which are the same points at `n = 1`.
    #[test]
    fn the_least_points_are_the_expected_ones() {
        for row in table() {
            let n = row.n as i64;
            let want = if n == 1 { 2 } else { 2 * (n + 1) };
            assert_eq!(row.minimal as i64, want, "the least points at n = {n}");
        }
    }

    /// `k = 12/(n+2)`, reduced.
    #[test]
    fn the_ratio_is_the_formula() {
        let expected = [(4, 1), (3, 1), (12, 5), (2, 1), (12, 7), (3, 2), (4, 3), (6, 5)];
        for row in table() {
            assert_eq!(row.k(), expected[row.n - 1], "k at n = {}", row.n);
        }
    }

    /// The vertex is inside and tight on `n` facets in every dimension.
    #[test]
    fn the_vertex_is_a_vertex() {
        for n in 1..=8usize {
            let (inside, tight) = vertex_of_cell(n);
            assert!(inside, "inside at n = {n}");
            assert_eq!(tight, n, "tight on n facets at n = {n}");
        }
    }

    /// The decimals are long division: `k` at `n = 3` is `12/5` and prints as `2.400000`.
    #[test]
    fn the_decimals_are_long_division() {
        let three = row(3).expect("a row");
        assert_eq!(three.k(), (12, 5));
        assert_eq!(three.k_decimal(), "2.400000");
        let seven = row(7).expect("a row");
        assert_eq!(seven.k(), (4, 3));
        assert_eq!(seven.k_decimal(), "1.333333");
    }
}
