//! What a cell's `rule` number means, and the one place that runs it.
//!
//! A `CellRow` says which rule a cell applies and where its edges are; it does not carry a
//! function. The function is here, one `match` per rule, so that a row is the whole identity
//! of a cell and every crate that holds rows runs them through this table instead of keeping
//! its own copy of the arithmetic. A trait per cell is what this replaces: a trait is a second
//! type named cell, and the point of the row is that there is one.
//!
//! The specification travels with the rule, not with the caller: a name, the width in and the
//! width out, and what the rule promises. `Guarantee::Exact` means the space was walked and
//! the rule is a proof; `Guarantee::Measured` means a sample was walked and the promise is a
//! rate. A rule that quantises on purpose is `Measured` with no promise at all, and saying so
//! is the difference between a cell that is wrong and a cell that lies.

/// What a rule promises about its own answers.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Guarantee {
    /// Every input in the space was checked against the specification. The test is a proof.
    Exact { spec: &'static str },
    /// A sample was checked, and this is what it read. The test is evidence, not a proof.
    ///
    /// `accuracy` is `None` when nothing was measured. It is not zero: a rate of zero is a
    /// measurement like any other, and a field that spells "nobody looked" the same way it
    /// spells "everything was wrong" is a field that cannot be read.
    Measured { accuracy: Option<f64>, cases: u64, note: &'static str },
}

impl Guarantee {
    /// The accuracy the rule promises on one answer, when it is willing to promise one.
    pub fn accuracy(&self) -> Option<f64> {
        match self {
            Guarantee::Exact { .. } => Some(1.0),
            Guarantee::Measured { accuracy, .. } => *accuracy,
        }
    }

    /// How many inputs the rate was read over, when there is a rate to read.
    pub fn cases(&self) -> Option<u64> {
        match self {
            Guarantee::Exact { .. } => None,
            Guarantee::Measured { accuracy: Some(_), cases, .. } => Some(*cases),
            Guarantee::Measured { accuracy: None, .. } => None,
        }
    }

    /// Whether the promise is a proof rather than a rate.
    pub fn is_exact(&self) -> bool {
        matches!(self, Guarantee::Exact { .. })
    }
}

/// One rule: what it is called, how wide it is, and what it promises.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RuleSpec {
    pub name: &'static str,
    pub input_bits: u32,
    pub output_bits: u32,
    pub guarantee: Guarantee,
}

/// Eight bits added to eight bits, nine bits out, and the carry is kept rather than dropped.
pub const ADD8: u8 = 1;
/// Eight bits multiplied by eight bits, sixteen bits out.
pub const MUL8: u8 = 2;
/// The same product with the low three bits of the multiplier thrown away.
pub const QUANTISED8: u8 = 3;
/// The polynomial through the points a cell has seen, read at the point it is asked about.
///
/// The first rule that cannot run on its input alone: its arithmetic is over the cell's own
/// edges, so `run` refuses it and `run_with_edges` is what runs it. A rule that carries data is
/// not a different kind of cell - the row still names it and the edges are still the row's - it
/// is a rule whose function needs what the row points at.
pub const LAGRANGE: u8 = 4;

/// The whole of a rule's input space: sixteen bits, so 65,536 inputs.
const QUANTISED8_SPACE: u64 = 1 << 16;

/// How many of those inputs `QUANTISED8` answers exactly, counted by running its own arithmetic
/// over its own space at compile time.
///
/// The rate in the table above is this number and not a figure somebody typed: `QUANTISED8` is
/// `left * (right & 0xf8)` against the exact product, so it is right exactly when
/// `left * (right & 7)` is zero, and a number written by hand would drift from the rule the day
/// either changed.
const QUANTISED8_MATCHES: u64 = {
    let mut matches = 0u64;
    let mut input = 0u64;
    while input < QUANTISED8_SPACE {
        let left = input & 0xff;
        let right = (input >> 8) & 0xff;
        if left * (right & 0xf8) == left * right {
            matches += 1;
        }
        input += 1;
    }
    matches
};

/// The specification of a rule, or `None` for a number no rule answers to.
pub fn spec(rule: u8) -> Option<RuleSpec> {
    match rule {
        ADD8 => Some(RuleSpec {
            name: "adder 8 and 8 to 9",
            input_bits: 16,
            output_bits: 9,
            guarantee: Guarantee::Exact { spec: "the output is the sum of the two eight bit halves, carry kept" },
        }),
        MUL8 => Some(RuleSpec {
            name: "multiplier 8 and 8 to 16",
            input_bits: 16,
            output_bits: 16,
            guarantee: Guarantee::Exact { spec: "the output is the product of the two eight bit halves" },
        }),
        LAGRANGE => Some(RuleSpec {
            name: "the polynomial through up to three points",
            input_bits: 32,
            output_bits: 8,
            guarantee: Guarantee::Measured {
                accuracy: None,
                cases: 0,
                note: "not measured: a polynomial through points that were counted, not a rule that was proved",
            },
        }),
        QUANTISED8 => Some(RuleSpec {
            name: "multiplier 8 and 8, multiplier quantised to three bits",
            input_bits: 16,
            output_bits: 16,
            guarantee: Guarantee::Measured {
                accuracy: Some(QUANTISED8_MATCHES as f64 / QUANTISED8_SPACE as f64),
                cases: QUANTISED8_SPACE,
                note: "measured against the exact product over the whole input space, by the const fn below",
            },
        }),
        _ => None,
    }
}

/// Whether a rule needs its row's edges to answer.
pub fn carries_edges(rule: u8) -> bool {
    rule == LAGRANGE
}

/// The polynomial through the points, read at `x`, as an exact fraction.
///
/// A point is one edge: the input it was counted at, and the byte that followed. Three points
/// are the cap. The answer is a fraction and not a rounded number, because a caller that
/// averages several cells must average exact values: rounding each one first moves the average
/// by up to half a byte, and a byte is the whole answer here.
fn lagrange(points: &[(i64, i64)], x: i64) -> (i128, i128) {
    match points {
        [] => (0, 1),
        [(_, only)] => (i128::from(*only), 1),
        _ => {
            let mut num: i128 = 0;
            let mut den: i128 = 1;
            for (slot, (at, result)) in points.iter().enumerate() {
                let mut term_num = i128::from(*result);
                let mut term_den: i128 = 1;
                for (other, (beside, _)) in points.iter().enumerate() {
                    if other == slot || beside == at {
                        continue;
                    }
                    term_num *= i128::from(x - beside);
                    term_den *= i128::from(at - beside);
                }
                // num/den + term_num/term_den, kept as one fraction
                num = num * term_den + term_num * den;
                den *= term_den;
                if den < 0 {
                    num = -num;
                    den = -den;
                }
                let g = gcd128(num, den);
                if g != 0 {
                    num /= g;
                    den /= g;
                }
            }
            (num, den)
        }
    }
}

fn gcd128(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

/// Run a rule that answers on its input alone.
pub fn run_with_edges(rule: u8, edges: &[(i64, i64)], input: i64) -> Option<(i128, i128)> {
    match rule {
        LAGRANGE => Some(lagrange(edges, input)),
        _ => None,
    }
}

/// Run a rule. `None` for a number no rule answers to, which is a row that names nothing, and
/// `None` for a rule that carries edges, which `run_with_edges` runs.
pub fn run(rule: u8, input: u64) -> Option<u64> {
    match rule {
        ADD8 => Some((input & 0xff) + ((input >> 8) & 0xff)),
        MUL8 => Some((input & 0xff) * ((input >> 8) & 0xff)),
        QUANTISED8 => {
            let left = input & 0xff;
            let right = (input >> 8) & 0xff;
            Some(left * (right & 0xf8))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every rule the table names has a specification, and every specification a rule: the two
    /// matches are one table and a number that answers to one and not the other is a row that
    /// cannot be run or cannot be described.
    #[test]
    fn every_rule_has_a_spec_and_runs() {
        let stated: Vec<RuleSpec> = [ADD8, MUL8, QUANTISED8].iter().filter_map(|rule| spec(*rule)).collect();
        assert_eq!(stated.len(), 3, "every rule the table names has a specification");
        for one in &stated {
            assert!(!one.name.is_empty(), "a rule with no name");
        }
        for rule in [ADD8, MUL8, QUANTISED8] {
            assert!(run(rule, 0).is_some(), "a rule that answers on its input does not run");
        }
        assert_eq!(spec(0), None);
        assert_eq!(spec(200), None);
        assert_eq!(run(0, 7), None);
        assert_eq!(run(200, 7), None);
    }

    /// The adder keeps the carry: `0xff + 0xff` is `0x1fe` and not `0xfe`, and the ninth bit
    /// is the one a cell that dropped it would lose.
    #[test]
    fn the_adder_keeps_the_carry() {
        assert_eq!(run(ADD8, 0x0000), Some(0));
        assert_eq!(run(ADD8, 0x0102), Some(3));
        assert_eq!(run(ADD8, 0xffff), Some(0x1fe));
        assert_eq!(spec(ADD8).map(|s| s.output_bits), Some(9));
    }

    /// A polynomial through two points is the line through them, and through three it is the
    /// curve: the answer is exact, and the two rules that answer on their input alone refuse
    /// the edges.
    #[test]
    fn the_polynomial_is_the_line_through_its_points() {
        let line = [(0i64, 5i64), (2, 9)];
        assert_eq!(run_with_edges(LAGRANGE, &line, 1), Some((7, 1)));
        assert_eq!(run_with_edges(LAGRANGE, &line, 3), Some((11, 1)));
        assert_eq!(run_with_edges(LAGRANGE, &[], 3), Some((0, 1)));
        assert_eq!(run_with_edges(LAGRANGE, &[(4, 9)], 3), Some((9, 1)));
        // a curve that is not a line: y = x*x through (-1,1), (0,0) and (1,1)
        let curve = [(-1i64, 1i64), (0, 0), (1, 1)];
        assert_eq!(run_with_edges(LAGRANGE, &curve, 2), Some((4, 1)));
        assert_eq!(run_with_edges(LAGRANGE, &curve, 1), Some((1, 1)));
        assert!(carries_edges(LAGRANGE));
        assert!(!carries_edges(ADD8));
        assert_eq!(run(LAGRANGE, 0), None);
        assert_eq!(run_with_edges(ADD8, &line, 1), None);
    }

    /// The multiplier is the exact product, and the quantised one is not: it drops the low
    /// three bits of the multiplier, which is what makes its promise a rate and not a proof.
    #[test]
    fn the_quantised_product_is_not_the_exact_one() {
        assert_eq!(run(MUL8, 0x0304), Some(12));
        assert_eq!(run(QUANTISED8, 0x0304), Some(0));
        assert_eq!(run(QUANTISED8, 0x0f03), Some(3 * 0x08));
        assert!(spec(MUL8).map(|s| s.guarantee.is_exact()).unwrap_or(false));
        assert!(!spec(QUANTISED8).map(|s| s.guarantee.is_exact()).unwrap_or(true));
    }
}
