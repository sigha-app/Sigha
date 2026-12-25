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
    Measured { accuracy: f64, cases: u64, note: &'static str },
}

impl Guarantee {
    /// The accuracy the rule promises on one answer, when it is willing to promise one.
    pub fn accuracy(&self) -> Option<f64> {
        match self {
            Guarantee::Exact { .. } => Some(1.0),
            Guarantee::Measured { accuracy, .. } => Some(*accuracy),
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
        QUANTISED8 => Some(RuleSpec {
            name: "multiplier 8 and 8, multiplier quantised to three bits",
            input_bits: 16,
            output_bits: 16,
            guarantee: Guarantee::Measured {
                accuracy: 0.0,
                cases: 0,
                note: "measured by the harness against the exact product, not promised in advance",
            },
        }),
        _ => None,
    }
}

/// Run a rule. `None` for a number no rule answers to, which is a row that names nothing.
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
        for rule in [ADD8, MUL8, QUANTISED8] {
            let spec = spec(rule).expect("a rule with no specification");
            assert!(!spec.name.is_empty());
            assert_eq!(run(rule, 0).is_some(), true, "{} does not run", spec.name);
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
