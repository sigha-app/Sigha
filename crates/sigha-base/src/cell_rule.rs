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
//! the rule is a proof; `Guarantee::Measured` means a run walked some of it and the promise is
//! the rate that run read; `Guarantee::Unmeasured` means nobody ran it and there is no rate at
//! all. A rule that quantises on purpose is measured and says how wrong it is, and saying so is
//! the difference between a cell that is wrong and a cell that lies.
//!
//! The rate is not a field anybody can write. A `Measured` guarantee carries a `Measurement`,
//! which is two counts and a division, and a `Derived` guarantee carries a `DerivedRate`, which
//! is the product of two other guarantees. No constructor takes a rate, so a number that no run
//! produced cannot be spelled.

/// What a run measured: how many of how many inputs the rule answered exactly.
///
/// The rate is not a field. It is `matched / total`, worked out when it is asked for, so no
/// field anywhere can hold a rate that no run produced.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Measurement {
    matched: u64,
    total: u64,
}

impl Measurement {
    /// A run over `total` inputs that answered `matched` of them exactly.
    ///
    /// `None` when there is nothing to measure: a run that walked no inputs, or one that claims
    /// more matches than it walked. A run over nothing has no rate, and it says so with `None`
    /// rather than with a rate of zero.
    pub const fn of(matched: u64, total: u64) -> Option<Measurement> {
        if total == 0 || matched > total {
            None
        } else {
            Some(Measurement { matched, total })
        }
    }

    /// How many inputs it answered exactly.
    pub const fn matched(&self) -> u64 {
        self.matched
    }

    /// How many inputs it walked.
    pub const fn total(&self) -> u64 {
        self.total
    }

    /// The share of them it answered exactly.
    pub fn accuracy(&self) -> f64 {
        self.matched as f64 / self.total as f64
    }
}

/// A rate that follows from other rates, with the sample behind the smaller of them.
///
/// The fields are private and nothing builds one from a number: a rate arrives here by
/// multiplying two guarantees, so a pair cannot promise a rate neither side measured.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DerivedRate {
    accuracy: Option<f64>,
    cases: u64,
}

impl DerivedRate {
    /// The product of the two rates, and the smaller sample behind it. An exact side has no
    /// sample, so the evidence is the measured side's.
    fn of(first: &Guarantee, second: &Guarantee) -> DerivedRate {
        DerivedRate {
            accuracy: match (first.accuracy(), second.accuracy()) {
                (Some(left), Some(right)) => Some(left * right),
                _ => None,
            },
            cases: match (first.cases(), second.cases()) {
                (Some(left), Some(right)) => left.min(right),
                (Some(only), None) | (None, Some(only)) => only,
                (None, None) => 0,
            },
        }
    }

    /// The rate the pair promises, when it promises one.
    pub fn accuracy(&self) -> Option<f64> {
        self.accuracy
    }

    /// The sample that rate rests on, when there is a rate to rest on.
    pub fn cases(&self) -> Option<u64> {
        self.accuracy.map(|_| self.cases)
    }
}

/// What a rule promises about its own answers.
///
/// A rate is never a field a caller can write: `Measured` carries a `Measurement`, which is
/// built from two counts, and `Derived` carries a `DerivedRate`, which is built from two
/// guarantees. A rule nobody ran is `Unmeasured`, which is a different thing from a rule that
/// was run and always wrong.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Guarantee {
    /// Every input in the space was checked against the specification. The test is a proof.
    Exact { spec: &'static str },
    /// A run walked `measurement.total()` inputs and answered `measurement.matched()` of them
    /// exactly. The test is evidence, not a proof.
    Measured { measurement: Measurement, note: &'static str },
    /// A rate that follows from other guarantees. No run of its own, so no measurement.
    Derived { rate: DerivedRate, note: &'static str },
    /// Nobody ran it. There is no rate, which is not the same as a rate of zero.
    Unmeasured { note: &'static str },
}

impl Guarantee {
    /// A proof: the whole space was walked and every answer matched.
    pub const fn exact(spec: &'static str) -> Guarantee {
        Guarantee::Exact { spec }
    }

    /// A measurement, which is the only way to put a rate on a rule: say what it was run over.
    pub const fn measured(measurement: Measurement, note: &'static str) -> Guarantee {
        Guarantee::Measured { measurement, note }
    }

    /// No run, so no rate.
    pub const fn unmeasured(note: &'static str) -> Guarantee {
        Guarantee::Unmeasured { note }
    }

    /// The guarantee of a pair whose output feeds the other's input.
    ///
    /// Exact only when both sides are exact. Otherwise the pair's rate is the product of the
    /// two rates, which is arithmetic on two claims and not a run of the pair.
    pub fn composed(first: &Guarantee, second: &Guarantee) -> Guarantee {
        if let (Guarantee::Exact { spec }, Guarantee::Exact { .. }) = (*first, *second) {
            return Guarantee::Exact { spec };
        }
        Guarantee::Derived {
            rate: DerivedRate::of(first, second),
            note: "one rule in this pair is not exact, so the pair cannot be exact; the rate is the product of the two rates and not a measurement of the pair",
        }
    }

    /// The accuracy the rule promises on one answer, when it is willing to promise one.
    pub fn accuracy(&self) -> Option<f64> {
        match self {
            Guarantee::Exact { .. } => Some(1.0),
            Guarantee::Measured { measurement, .. } => Some(measurement.accuracy()),
            Guarantee::Derived { rate, .. } => rate.accuracy(),
            Guarantee::Unmeasured { .. } => None,
        }
    }

    /// How many inputs the rate was read over, when there is a rate to read.
    pub fn cases(&self) -> Option<u64> {
        match self {
            Guarantee::Exact { .. } => None,
            Guarantee::Measured { measurement, .. } => Some(measurement.total()),
            Guarantee::Derived { rate, .. } => rate.cases(),
            Guarantee::Unmeasured { .. } => None,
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

/// The quantised rule's measurement, checked when the crate is compiled: the two counts are a
/// measurement of a real run and not two numbers that happen to sit next to each other.
const QUANTISED8_MEASUREMENT: Measurement = match Measurement::of(QUANTISED8_MATCHES, QUANTISED8_SPACE) {
    Some(measurement) => measurement,
    None => panic!("the quantised rule's counts are not a measurement"),
};

/// The specification of a rule, or `None` for a number no rule answers to.
pub fn spec(rule: u8) -> Option<RuleSpec> {
    match rule {
        ADD8 => Some(RuleSpec {
            name: "adder 8 and 8 to 9",
            input_bits: 16,
            output_bits: 9,
            guarantee: Guarantee::exact("the output is the sum of the two eight bit halves, carry kept"),
        }),
        MUL8 => Some(RuleSpec {
            name: "multiplier 8 and 8 to 16",
            input_bits: 16,
            output_bits: 16,
            guarantee: Guarantee::exact("the output is the product of the two eight bit halves"),
        }),
        LAGRANGE => Some(RuleSpec {
            name: "the polynomial through up to three points",
            input_bits: 32,
            output_bits: 8,
            guarantee: Guarantee::unmeasured(
                "not measured: a polynomial through points that were counted, not a rule that was proved",
            ),
        }),
        QUANTISED8 => Some(RuleSpec {
            name: "multiplier 8 and 8, multiplier quantised to three bits",
            input_bits: 16,
            output_bits: 16,
            guarantee: Guarantee::measured(
                QUANTISED8_MEASUREMENT,
                "measured against the exact product over the whole input space, by the const fn above",
            ),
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
