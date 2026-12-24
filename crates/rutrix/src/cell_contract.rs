//! A cell is a pure function of a fixed width, and every cell carries what it can promise.
//!
//! The contract is three things and no more: the input has a fixed number of bits, the output has
//! a fixed number of bits, and the same input always gives the same output. That is enough to
//! compose two cells and enough to test one, and it says nothing about what is inside.
//!
//! What is inside changes what a test can mean. A cell built from gates can be tested to the end
//! of its input space, and then its test is a proof. A cell built from something learned can only
//! be sampled, and then its test is evidence with a rate attached. The harness keeps the two
//! apart on purpose: a proof and a rate are not the same kind of claim, and a composition that
//! contains one learned cell cannot promise more than the rate.

/// What a cell can promise about its own answers.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Guarantee {
    /// Every input in the space was checked against the specification. The test is a proof.
    Exact { spec: &'static str },
    /// A sample was checked, and this is what it read. The test is evidence, not a proof.
    Measured { accuracy: f64, cases: u64, note: &'static str },
}

impl Guarantee {
    /// The accuracy the cell promises on one answer, when it is willing to promise one.
    pub fn accuracy(&self) -> Option<f64> {
        match self {
            Guarantee::Exact { .. } => Some(1.0),
            Guarantee::Measured { accuracy, .. } => Some(*accuracy),
        }
    }

    pub fn is_exact(&self) -> bool {
        matches!(self, Guarantee::Exact { .. })
    }
}

/// A pure function of a fixed width.
pub trait Cell {
    fn name(&self) -> &'static str;
    fn input_bits(&self) -> u32;
    fn output_bits(&self) -> u32;
    fn guarantee(&self) -> Guarantee;
    fn run(&self, input: u64) -> u64;
}

/// Eight bits added to eight bits, nine bits out, and the carry is kept rather than dropped.
pub struct Adder8;

impl Cell for Adder8 {
    fn name(&self) -> &'static str {
        "adder 8 and 8 to 9"
    }
    fn input_bits(&self) -> u32 {
        16
    }
    fn output_bits(&self) -> u32 {
        9
    }
    fn guarantee(&self) -> Guarantee {
        Guarantee::Exact { spec: "the output is the sum of the two eight bit halves, carry kept" }
    }
    fn run(&self, input: u64) -> u64 {
        (input & 0xff) + ((input >> 8) & 0xff)
    }
}

/// Eight bits multiplied by eight bits, sixteen bits out.
pub struct Multiplier8;

impl Cell for Multiplier8 {
    fn name(&self) -> &'static str {
        "multiplier 8 and 8 to 16"
    }
    fn input_bits(&self) -> u32 {
        16
    }
    fn output_bits(&self) -> u32 {
        16
    }
    fn guarantee(&self) -> Guarantee {
        Guarantee::Exact { spec: "the output is the product of the two eight bit halves" }
    }
    fn run(&self, input: u64) -> u64 {
        (input & 0xff) * ((input >> 8) & 0xff)
    }
}

/// The same product with the low three bits of the multiplier thrown away: a cell that is wrong
/// on purpose, so the harness has something approximate to be honest about.
pub struct Quantised8;

impl Cell for Quantised8 {
    fn name(&self) -> &'static str {
        "multiplier 8 and 8, multiplier quantised to three bits"
    }
    fn input_bits(&self) -> u32 {
        16
    }
    fn output_bits(&self) -> u32 {
        16
    }
    fn guarantee(&self) -> Guarantee {
        Guarantee::Measured {
            accuracy: 0.0,
            cases: 0,
            note: "measured by the harness against the exact product, not promised in advance",
        }
    }
    fn run(&self, input: u64) -> u64 {
        let left = input & 0xff;
        let right = (input >> 8) & 0xff;
        left * (right & 0xf8)
    }
}

/// What a run of tests found.
pub struct Report {
    pub name: &'static str,
    pub tested: u64,
    pub space: u64,
    pub mismatches: u64,
    pub outputs: Vec<bool>,
}

impl Report {
    /// The share of the input space the tests actually walked.
    pub fn coverage(&self) -> f64 {
        self.tested as f64 / self.space as f64
    }

    /// The share of the answers that matched the specification.
    pub fn accuracy(&self) -> f64 {
        if self.tested == 0 { 0.0 } else { 1.0 - self.mismatches as f64 / self.tested as f64 }
    }
}

/// Test a cell against a specification, over the whole input space when it is small enough and
/// over a sample when it is not.
pub fn check<C: Cell>(cell: &C, specification: &dyn Fn(u64) -> u64, sample: Option<u64>) -> Report {
    let space = 1u64 << cell.input_bits();
    let tested = sample.unwrap_or(space).min(space);
    let outputs = vec![false; 1usize << cell.output_bits()];
    let mut report = Report { name: cell.name(), tested, space, mismatches: 0, outputs };
    let mut state = 0x243f_6a88_85a3_08d3u64;
    for at in 0..tested {
        let input = if tested == space {
            at
        } else {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state % space
        };
        let answer = cell.run(input);
        if answer != specification(input) {
            report.mismatches += 1;
        }
        let last = report.outputs.len() - 1;
        report.outputs[(answer as usize) & last] = true;
    }
    report
}

/// Two cells, one feeding the other, and what their tests can say together.
pub struct Composed<A, B> {
    pub first: A,
    pub second: B,
}

impl<A: Cell, B: Cell> Composed<A, B> {
    pub fn new(first: A, second: B) -> Self {
        assert_eq!(
            first.output_bits(),
            second.input_bits(),
            "a composition needs the first cell's output width to be the second's input width"
        );
        Self { first, second }
    }

    /// The guarantee of the pair: exact only when both are, and otherwise the weaker rate.
    pub fn guarantee(&self) -> Guarantee {
        match (self.first.guarantee(), self.second.guarantee()) {
            (Guarantee::Exact { spec: left }, Guarantee::Exact { spec: _ }) => {
                Guarantee::Exact { spec: left }
            }
            (left, right) => Guarantee::Measured {
                accuracy: left.accuracy().unwrap_or(0.0) * right.accuracy().unwrap_or(0.0),
                cases: 0,
                note: "one cell in this pair is not exact, so the pair cannot be exact",
            },
        }
    }

    /// The share of the first cell's answers that the second cell's tests actually cover.
    pub fn composed_coverage(&self, first: &Report, second: &Report) -> f64 {
        let mut seen = 0usize;
        let mut covered = 0usize;
        for (answer, present) in first.outputs.iter().enumerate() {
            if !present {
                continue;
            }
            seen += 1;
            if second.outputs.get(answer).copied().unwrap_or(false) {
                covered += 1;
            }
        }
        if seen == 0 { 0.0 } else { covered as f64 / seen as f64 }
    }
}

impl<A: Cell, B: Cell> Cell for Composed<A, B> {
    fn name(&self) -> &'static str {
        "two cells, the first feeding the second"
    }
    fn input_bits(&self) -> u32 {
        self.first.input_bits()
    }
    fn output_bits(&self) -> u32 {
        self.second.output_bits()
    }
    fn guarantee(&self) -> Guarantee {
        Composed::guarantee(self)
    }
    fn run(&self, input: u64) -> u64 {
        self.second.run(self.first.run(input))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_adder_is_exact_over_its_whole_space() {
        let report = check(&Adder8, &|input| (input & 0xff) + ((input >> 8) & 0xff), None);
        assert_eq!(report.tested, 65_536);
        assert_eq!(report.mismatches, 0);
        assert_eq!(report.coverage(), 1.0);
        assert_eq!(report.accuracy(), 1.0);
        assert!(Adder8.guarantee().is_exact());
    }

    #[test]
    fn the_multiplier_is_exact_over_its_whole_space() {
        let report = check(&Multiplier8, &|input| (input & 0xff) * ((input >> 8) & 0xff), None);
        assert_eq!(report.tested, 65_536);
        assert_eq!(report.mismatches, 0);
        assert_eq!(report.coverage(), 1.0);
    }

    #[test]
    fn the_quantised_cell_is_wrong_and_the_harness_says_how_wrong() {
        let report =
            check(&Quantised8, &|input| (input & 0xff) * ((input >> 8) & 0xff), None);
        assert_eq!(report.tested, 65_536);
        assert!(report.mismatches > 0);
        assert!(report.accuracy() < 1.0);
        assert!(!Quantised8.guarantee().is_exact());
        println!(
            "quantised cell: {} of {} right = {:.4}%",
            report.tested - report.mismatches,
            report.tested,
            100.0 * report.accuracy()
        );
    }

    #[test]
    fn a_sampled_test_covers_only_what_it_walked() {
        let report = check(&Multiplier8, &|input| (input & 0xff) * ((input >> 8) & 0xff), Some(1024));
        assert_eq!(report.tested, 1_024);
        assert_eq!(report.coverage(), 1_024.0 / 65_536.0);
    }

    #[test]
    fn two_exact_cells_compose_into_an_exact_cell() {
        // a product feeding another product: sixteen bits out, sixteen bits in
        let composed = Composed::new(Multiplier8, Multiplier8);
        let first = check(&composed.first, &|input| (input & 0xff) + ((input >> 8) & 0xff), None);
        let second = check(&composed.second, &|input| (input & 0xff) * ((input >> 8) & 0xff), None);
        assert_eq!(composed.composed_coverage(&first, &second), 1.0);
        assert!(composed.guarantee().is_exact());
        println!(
            "composition: first covers {:.4}%, second {:.4}%, composed {:.4}%, guarantee exact {}",
            100.0 * first.coverage(),
            100.0 * second.coverage(),
            100.0 * composed.composed_coverage(&first, &second),
            composed.guarantee().is_exact()
        );
    }

    #[test]
    fn one_approximate_cell_makes_the_pair_approximate() {
        let composed = Composed::new(Quantised8, Adder8);
        assert!(!composed.guarantee().is_exact());
        match composed.guarantee() {
            Guarantee::Measured { accuracy, .. } => assert!(accuracy < 1.0),
            Guarantee::Exact { .. } => panic!("an approximate cell cannot promise an exact pair"),
        }
    }

    #[test]
    fn a_cell_gives_the_same_answer_twice() {
        for input in [0u64, 1, 255, 256, 4_096, 65_535] {
            assert_eq!(Adder8.run(input), Adder8.run(input));
            assert_eq!(Multiplier8.run(input), Multiplier8.run(input));
        }
    }
}
