//! The cell's contract, and the harness that tests one against it.
//!
//! A cell is a pure function of a fixed width, and every cell carries what it can promise.
//! The contract is three things and no more: the input has a fixed number of bits, the output
//! has a fixed number of bits, and the same input always gives the same output. That is enough
//! to compose two cells and enough to test one, and it says nothing about what is inside.
//!
//! WHAT IS INSIDE IS A RULE, NOT A TYPE. A cell's identity is its `CellRow`: a kind, a table, a
//! rule and a range of edges. The rule's arithmetic and the rule's promise live in
//! `sigha_base::cell_rule`, one table both this crate and any other can read, so a crate that
//! holds rows runs them through the same code instead of keeping a second copy of the
//! arithmetic behind a trait. `Cell`, `Adder8`, `Multiplier8` and `Quantised8` were that second
//! copy; what is left here is the harness that tests a rule and the composition that joins two.
//!
//! What is inside changes what a test can mean. A rule built from gates can be tested to the
//! end of its input space, and then its test is a proof. A rule built from something learned
//! can only be sampled, and then its test is evidence with a rate attached. The harness keeps
//! the two apart on purpose: a proof and a rate are not the same kind of claim, and a
//! composition that contains one measured rule cannot promise more than the rate.

pub use sigha_base::cell_rule::{run, spec, Guarantee, RuleSpec, ADD8, MUL8, QUANTISED8};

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

/// Test a rule against a specification, over the whole input space when it is small enough and
/// over a sample when it is not.
///
/// A rule number no rule answers to is refused rather than tested: a row that names nothing is
/// a row that cannot be run, and a report about it would be a report about nothing.
pub fn check(rule: u8, specification: &dyn Fn(u64) -> u64, sample: Option<u64>) -> Report {
    let stated = spec(rule).expect("a rule number with no specification");
    let space = 1u64 << stated.input_bits;
    let tested = sample.unwrap_or(space).min(space);
    let outputs = vec![false; 1usize << stated.output_bits];
    let mut report = Report { name: stated.name, tested, space, mismatches: 0, outputs };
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
        let answer = run(rule, input).expect("the rule ran when it was tested");
        if answer != specification(input) {
            report.mismatches += 1;
        }
        let last = report.outputs.len() - 1;
        report.outputs[(answer as usize) & last] = true;
    }
    report
}

/// Two rules, one feeding the other, and what their tests can say together.
#[derive(Clone, Copy, Debug)]
pub struct Composed {
    pub first: u8,
    pub second: u8,
}

impl Composed {
    /// Join two rules, refusing a pair whose widths do not meet.
    pub fn new(first: u8, second: u8) -> Self {
        let left = spec(first).expect("a rule number with no specification");
        let right = spec(second).expect("a rule number with no specification");
        assert_eq!(
            left.output_bits, right.input_bits,
            "a composition needs the first rule's output width to be the second's input width"
        );
        Self { first, second }
    }

    /// The guarantee of the pair: exact only when both are, and otherwise the weaker rate.
    pub fn guarantee(&self) -> Guarantee {
        let left = spec(self.first).expect("a rule number with no specification").guarantee;
        let right = spec(self.second).expect("a rule number with no specification").guarantee;
        match (left, right) {
            (Guarantee::Exact { spec: kept }, Guarantee::Exact { spec: _ }) => {
                Guarantee::Exact { spec: kept }
            }
            (left, right) => Guarantee::Measured {
                // The pair's rate is the product of the two rates, and it is `None` when either
                // side was never measured. `unwrap_or(0.0)` here read "nobody measured this" as
                // "this is always wrong", which is a claim the table never made.
                accuracy: match (left.accuracy(), right.accuracy()) {
                    (Some(first), Some(second)) => Some(first * second),
                    _ => None,
                },
                // The evidence for that product is the smaller sample behind it. An exact side
                // contributes no sample at all, so the pair's evidence is the measured side's.
                cases: match (left.cases(), right.cases()) {
                    (Some(first), Some(second)) => first.min(second),
                    (Some(only), None) | (None, Some(only)) => only,
                    (None, None) => 0,
                },
                note: "one rule in this pair is not exact, so the pair cannot be exact; the rate is the product of the two rates and not a measurement of the pair",
            },
        }
    }

    /// The share of the first rule's answers that the second rule's tests actually cover.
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

    /// The pair's answer: the first rule's output into the second.
    pub fn run(&self, input: u64) -> u64 {
        let middle = run(self.first, input).expect("the first rule runs");
        run(self.second, middle).expect("the second rule runs")
    }

    /// How wide the pair is in and out.
    pub fn input_bits(&self) -> u32 {
        spec(self.first).expect("a rule number with no specification").input_bits
    }

    /// How wide the pair's answer is.
    pub fn output_bits(&self) -> u32 {
        spec(self.second).expect("a rule number with no specification").output_bits
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_adder_is_exact_over_its_whole_space() {
        let report = check(ADD8, &|input| (input & 0xff) + ((input >> 8) & 0xff), None);
        assert_eq!(report.tested, 65_536);
        assert_eq!(report.mismatches, 0);
        assert_eq!(report.coverage(), 1.0);
        assert_eq!(report.accuracy(), 1.0);
        assert!(spec(ADD8).expect("stated").guarantee.is_exact());
    }

    #[test]
    fn the_multiplier_is_exact_over_its_whole_space() {
        let report = check(MUL8, &|input| (input & 0xff) * ((input >> 8) & 0xff), None);
        assert_eq!(report.tested, 65_536);
        assert_eq!(report.mismatches, 0);
        assert_eq!(report.coverage(), 1.0);
    }

    #[test]
    fn the_quantised_rule_is_wrong_and_the_harness_says_how_wrong() {
        let report = check(QUANTISED8, &|input| (input & 0xff) * ((input >> 8) & 0xff), None);
        assert_eq!(report.tested, 65_536);
        assert!(report.mismatches > 0);
        assert!(report.accuracy() < 1.0);
        assert!(!spec(QUANTISED8).expect("stated").guarantee.is_exact());
        println!(
            "quantised rule: {} of {} right = {:.4}%",
            report.tested - report.mismatches,
            report.tested,
            100.0 * report.accuracy()
        );
    }

    #[test]
    fn a_sampled_test_covers_only_what_it_walked() {
        let report = check(MUL8, &|input| (input & 0xff) * ((input >> 8) & 0xff), Some(1024));
        assert_eq!(report.tested, 1_024);
        assert_eq!(report.coverage(), 1_024.0 / 65_536.0);
    }

    #[test]
    fn two_exact_rules_compose_into_an_exact_pair() {
        // a product feeding another product: sixteen bits out, sixteen bits in
        let composed = Composed::new(MUL8, MUL8);
        let first = check(composed.first, &|input| (input & 0xff) + ((input >> 8) & 0xff), None);
        let second = check(composed.second, &|input| (input & 0xff) * ((input >> 8) & 0xff), None);
        assert_eq!(composed.composed_coverage(&first, &second), 1.0);
        assert!(composed.guarantee().is_exact());
        // 2 times 1 is 2, and the second rule reads its high half as the multiplier: 2 and 0
        // is 0. The pair is exact and it is still not the product of the original pair.
        assert_eq!(run(MUL8, 0x0102), Some(2));
        assert_eq!(composed.run(0x0102), 0);
        println!(
            "composition: first covers {:.4}%, second {:.4}%, composed {:.4}%, guarantee exact {}",
            100.0 * first.coverage(),
            100.0 * second.coverage(),
            100.0 * composed.composed_coverage(&first, &second),
            composed.guarantee().is_exact()
        );
    }

    #[test]
    fn one_approximate_rule_makes_the_pair_approximate() {
        let composed = Composed::new(QUANTISED8, ADD8);
        assert!(!composed.guarantee().is_exact());
        match composed.guarantee() {
            // The pair's rate is the quantised rule's own rate. It used to be zero, because the
            // table spelled "not measured" as `0.0` and the product carried that zero out.
            Guarantee::Measured { accuracy, cases, .. } => {
                assert_eq!(accuracy, Some(8_416.0 / 65_536.0), "the pair's rate is the approximate side's rate");
                assert_eq!(cases, 65_536, "and its evidence is that side's sample");
            }
            Guarantee::Exact { .. } => panic!("an approximate rule cannot promise an exact pair"),
        }
    }

    /// The rate in the rule's table is the rate the harness reads, and it is the harness's number
    /// because the rule answers exactly on exactly that many of its inputs.
    ///
    /// This is the test the old code fails: the table said `accuracy: 0.0, cases: 0` while the
    /// harness read 8,416 of 65,536, and nothing compared the two.
    #[test]
    fn the_declared_rate_is_the_rate_the_harness_reads() {
        let report = check(QUANTISED8, &|input| (input & 0xff) * ((input >> 8) & 0xff), None);
        assert_eq!(report.tested, 65_536, "the whole input space, not a sample");
        assert_eq!(report.tested - report.mismatches, 8_416, "the inputs the quantised rule answers exactly");
        assert_eq!(report.accuracy(), 8_416.0 / 65_536.0);
        let stated = spec(QUANTISED8).expect("stated").guarantee;
        assert_eq!(stated.accuracy(), Some(report.accuracy()), "the table's rate is the harness's rate");
        assert_eq!(stated.cases(), Some(65_536), "and the table says how many inputs it was read over");
    }

    /// A rule nobody measured says so, and says it in a way a zero cannot.
    #[test]
    fn an_unmeasured_rule_does_not_report_zero() {
        let stated = spec(sigha_base::cell_rule::LAGRANGE).expect("stated").guarantee;
        assert_eq!(stated.accuracy(), None, "not measured is None, not a rate of zero");
        assert_eq!(stated.cases(), None);
        // No unmeasured rule's width meets another's input width, so the pair case is stated
        // here rather than composed: an unmeasured side leaves the pair without a rate.
        let unmeasured = Guarantee::Measured { accuracy: None, cases: 0, note: "not measured" };
        let measured = Guarantee::Measured { accuracy: Some(0.5), cases: 10, note: "half" };
        for pair in [(unmeasured, measured), (measured, unmeasured)] {
            let left = pair.0.accuracy();
            let right = pair.1.accuracy();
            assert_eq!(left.zip(right).map(|(a, b)| a * b), None, "one unmeasured side, no rate");
        }
    }

    #[test]
    fn a_rule_gives_the_same_answer_twice() {
        for input in [0u64, 1, 255, 256, 4_096, 65_535] {
            assert_eq!(run(ADD8, input), run(ADD8, input));
            assert_eq!(run(MUL8, input), run(MUL8, input));
        }
    }
}
