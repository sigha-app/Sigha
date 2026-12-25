//! A cell that computes: the points it saw, the polynomial through them, and the average.

use std::collections::HashMap;

use sigha_base::cell::CellRow;
use sigha_base::cell_rule::{run_with_edges, LAGRANGE};

/// A fraction, exact.
#[derive(Clone, Copy, Debug)]
pub struct Fraction {
    pub num: i128,
    pub den: i128,
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

impl Fraction {
    /// A whole number.
    pub fn of(value: i64) -> Self {
        Self { num: i128::from(value), den: 1 }
    }

    /// Reduced, with the sign on the numerator.
    pub fn reduced(num: i128, den: i128) -> Self {
        let sign = if den < 0 { -1 } else { 1 };
        let g = gcd(num, den);
        Self { num: sign * num / g, den: sign * den / g }
    }

    /// The sum of two.
    pub fn plus(self, other: Self) -> Self {
        Self::reduced(self.num * other.den + other.num * self.den, self.den * other.den)
    }

    /// The product of two.
    pub fn times(self, other: Self) -> Self {
        Self::reduced(self.num * other.num, self.den * other.den)
    }

    /// Divided by a whole number.
    pub fn over(self, count: i64) -> Self {
        Self::reduced(self.num, self.den * i128::from(count))
    }

    /// The nearest whole number, halves up.
    pub fn nearest(self) -> i64 {
        let value = self.num / self.den;
        let rest = self.num % self.den;
        let rounded = if (2 * rest).abs() >= self.den {
            value + if self.num < 0 { -1 } else { 1 }
        } else {
            value
        };
        rounded as i64
    }
}

/// How many points a cell keeps.
const CAP: usize = 3;

/// The kind every cell of this ensemble has: the router's key, and one kind is one segment.
pub const KIND: u16 = 0x0100;

/// Several cuttings of the input, and the average of what their cells say.
///
/// A cell is a row and its points are the row's edges: `first_edge` and `edge_count` say where
/// its points live in one flat array, and the polynomial is `cell_rule::LAGRANGE`, run on that
/// slice. The plan is the cell numbers sorted, so a read is a binary search and an index into
/// the array - no map, no allocation, and nothing on the read path that can resize.
///
/// Learning still needs a map: a cell number that has not been seen is created as the text is
/// walked, and a sorted array cannot be inserted into. So the two phases are named. `learn`
/// fills the map, `seal` sorts it into the plan and the flat edges, and `read` runs on the plan.
/// A caller that reads before sealing reads from the map, which answers the same thing by the
/// same rule - it is the path that allocates, and the one the plan exists to replace.
pub struct Ensemble {
    width: usize,
    stride: i64,
    span: i64,
    cells: HashMap<i64, Vec<(i64, i64)>>,
    keys: Vec<i64>,
    rows: Vec<CellRow>,
    edges: Vec<(i64, i64)>,
    sealed: bool,
}

impl Ensemble {
    /// An ensemble of cuttings, one cell a class.
    pub fn new(width: usize, stride: i64) -> Self {
        Self {
            width,
            stride,
            span: 4 * stride,
            cells: HashMap::new(),
            keys: Vec::new(),
            rows: Vec::new(),
            edges: Vec::new(),
            sealed: false,
        }
    }

    /// The input as one number: the last four bytes of the window.
    pub fn point(&self, window: &[u8]) -> i64 {
        let mut value = 0i64;
        for byte in &window[window.len().saturating_sub(4)..] {
            value = (value << 8) | i64::from(*byte);
        }
        value
    }

    /// The width of the window it reads.
    pub fn width(&self) -> usize {
        self.width
    }

    /// The cells it carries.
    pub fn cells(&self) -> usize {
        if self.sealed { self.rows.len() } else { self.cells.len() }
    }

    /// The first cell whose interval holds `x`.
    fn first_of(&self, x: i64) -> i64 {
        x.div_euclid(self.stride)
    }

    /// How many intervals hold `x`.
    fn depth(&self) -> i64 {
        self.span / self.stride
    }

    /// One byte read: every cutting puts the point in its cell.
    pub fn learn(&mut self, window: &[u8], next: u8) {
        let x = self.point(window);
        let first = self.first_of(x);
        for back in 0..self.depth() {
            let points = self.cells.entry(first - back).or_default();
            if points.len() < CAP {
                points.push((x, i64::from(next)));
            }
        }
        self.sealed = false;
    }

    /// One pass over a text: the learning, and then the plan.
    pub fn read_through(&mut self, text: &[u8]) {
        if text.len() <= self.width {
            return;
        }
        for position in self.width..text.len() {
            self.learn(&text[position - self.width..position], text[position]);
        }
        self.seal();
    }

    /// Sort the cells into the plan: one row each, and the points in one flat array.
    ///
    /// After this the map is dropped, so what a sealed ensemble holds is the keys, the rows and
    /// the edges - three contiguous arrays - and not a cell a hash.
    pub fn seal(&mut self) {
        if self.sealed {
            return;
        }
        self.keys = self.cells.keys().copied().collect();
        self.keys.sort_unstable();
        self.rows = Vec::with_capacity(self.keys.len());
        self.edges = Vec::with_capacity(self.keys.len() * CAP);
        for key in &self.keys {
            let points = self.cells.get(key).map(|points| points.as_slice()).unwrap_or(&[]);
            let first = self.edges.len() as u32;
            self.edges.extend_from_slice(points);
            self.rows.push(CellRow {
                kind: KIND,
                table: 1,
                rule: LAGRANGE,
                first_edge: first,
                edge_count: points.len() as u32,
            });
        }
        self.cells = HashMap::new();
        self.sealed = true;
    }

    /// The row a cell number names, once the plan exists.
    fn row_of(&self, key: i64) -> Option<&CellRow> {
        self.keys.binary_search(&key).ok().and_then(|at| self.rows.get(at))
    }

    /// The points a row owns.
    fn points_of(&self, row: &CellRow) -> &[(i64, i64)] {
        let start = row.first_edge as usize;
        let end = start + row.edge_count as usize;
        self.edges.get(start..end).unwrap_or(&[])
    }

    /// One cell's value at `x`, exact.
    fn cell_value(&self, points: &[(i64, i64)], x: i64) -> Option<Fraction> {
        if points.is_empty() {
            return None;
        }
        let (num, den) = run_with_edges(LAGRANGE, points, x).expect("the polynomial runs");
        Some(Fraction::reduced(num, den))
    }

    /// The average of the cells whose domain holds the window, exact.
    pub fn value(&self, window: &[u8]) -> Option<Fraction> {
        let x = self.point(window);
        let first = self.first_of(x);
        let mut total = Fraction::of(0);
        let mut count = 0i64;
        for back in 0..self.depth() {
            let key = first - back;
            let points: &[(i64, i64)] = if self.sealed {
                match self.row_of(key) {
                    Some(row) => self.points_of(row),
                    None => &[],
                }
            } else {
                self.cells.get(&key).map(|points| points.as_slice()).unwrap_or(&[])
            };
            if let Some(value) = self.cell_value(points, x) {
                total = total.plus(value);
                count += 1;
            }
        }
        if count == 0 { None } else { Some(total.over(count)) }
    }

    /// The byte the average names.
    pub fn read(&self, window: &[u8]) -> u8 {
        match self.value(window) {
            None => 0,
            Some(value) => value.nearest().rem_euclid(256) as u8,
        }
    }
}
