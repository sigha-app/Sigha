//! A cell that computes: the points it saw, the polynomial through them, and the average.

use std::collections::HashMap;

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

/// One cell: the points it has seen.
#[derive(Default)]
pub struct Cell {
    points: Vec<(i64, i64)>,
}

impl Cell {
    /// Add a point, if there is room.
    pub fn add(&mut self, x: i64, y: i64) {
        if self.points.len() < CAP {
            self.points.push((x, y));
        }
    }

    /// The polynomial through the points, read at x. None when the cell has seen nothing.
    pub fn value(&self, x: i64) -> Option<Fraction> {
        match self.points.len() {
            0 => None,
            1 => Some(Fraction::of(self.points[0].1)),
            _ => {
                let mut total = Fraction::of(0);
                for (slot, (at, result)) in self.points.iter().enumerate() {
                    let mut term = Fraction::of(*result);
                    for (other, (beside, _)) in self.points.iter().enumerate() {
                        if other == slot || beside == at {
                            continue;
                        }
                        let step = Fraction::reduced(i128::from(x - beside), i128::from(at - beside));
                        term = term.times(step);
                    }
                    total = total.plus(term);
                }
                Some(total)
            }
        }
    }

    /// How many points it holds.
    pub fn len(&self) -> usize {
        self.points.len()
    }

    /// Whether it holds none.
    pub fn is_empty(&self) -> bool {
        self.points.is_empty()
    }
}

/// One way of cutting the inputs into cells: intervals that overlap.
pub struct Table {
    stride: i64,
    span: i64,
    cells: HashMap<i64, Cell>,
}

impl Table {
    fn new(stride: i64) -> Self {
        Self { stride, span: 4 * stride, cells: HashMap::new() }
    }

    /// The first cell whose interval holds x.
    fn first_of(&self, x: i64) -> i64 {
        x.div_euclid(self.stride)
    }

    /// How many intervals hold x.
    fn depth(&self) -> i64 {
        self.span / self.stride
    }
}

/// Several cuttings, and the average of what their cells say.
pub struct Ensemble {
    table: Table,
    width: usize,
}

impl Ensemble {
    /// An ensemble of cuttings, one cell a class.
    pub fn new(width: usize, stride: i64) -> Self {
        Self { table: Table::new(stride), width }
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
        self.table.cells.len()
    }

    /// One byte read: every cutting puts the point in its cell.
    pub fn learn(&mut self, window: &[u8], next: u8) {
        let x = self.point(window);
        let first = self.table.first_of(x);
        for back in 0..self.table.depth() {
            self.table.cells.entry(first - back).or_default().add(x, i64::from(next));
        }
    }

    /// One pass over a text: the learning, and nothing else.
    pub fn read_through(&mut self, text: &[u8]) {
        if text.len() <= self.width {
            return;
        }
        for position in self.width..text.len() {
            self.learn(&text[position - self.width..position], text[position]);
        }
    }

    /// The average of the cells whose domain holds the window, exact.
    pub fn value(&self, window: &[u8]) -> Option<Fraction> {
        let x = self.point(window);
        let first = self.table.first_of(x);
        let mut total = Fraction::of(0);
        let mut count = 0i64;
        for back in 0..self.table.depth() {
            if let Some(cell) = self.table.cells.get(&(first - back))
                && let Some(value) = cell.value(x)
            {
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
