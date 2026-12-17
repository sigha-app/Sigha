//! Bounded enumeration for natural-number functions and equations. A search is
//! evidence only about the input tuples it evaluated, never a kernel proof.

use std::{collections::HashMap, fmt, ops::RangeInclusive};

use crate::{machine::eval_math, Term, Prop};
use crate::term_ops::{add_parts, mul_parts, apply_parts};

/// The value of the function under test, in the claim only.
pub const OUTPUT: &str = "__output";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Axis<'a> {
    pub name: &'a str,
    pub values: RangeInclusive<u128>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IncompleteReason {
    Budget,
    Overflow { inputs: Vec<(String, u128)> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Search {
    Witness { inputs: Vec<(String, u128)>, output: u128, left: u128, right: u128, checked: u128 },
    Exhausted { checked: u128 },
    Incomplete { checked: u128, reason: IncompleteReason },
    Unsupported { reason: String },
}

impl fmt::Display for Search {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Witness { inputs, output, left, right, checked } => write!(
                f, "witness: {inputs:?}, output={output}, left={left}, right={right}; checked {checked} input(s)"
            ),
            Self::Exhausted { checked } => write!(
                f, "exhausted: no counterexample in the supplied domain; checked {checked} input(s)"
            ),
            Self::Incomplete { checked, reason: IncompleteReason::Budget } => write!(
                f, "incomplete: budget reached; checked {checked} input(s)"
            ),
            Self::Incomplete { checked, reason: IncompleteReason::Overflow { inputs } } => write!(
                f, "incomplete: u128 overflow at {inputs:?}; checked {checked} input(s)"
            ),
            Self::Unsupported { reason } => write!(f, "unsupported: {reason}; checked 0 input(s)"),
        }
    }
}

fn validate(expr: &Term, axes: &[Axis<'_>], claim: bool) -> Result<(), String> {
    match expr {
        Term::Var(name) if (claim && name == OUTPUT) || axes.iter().any(|axis| axis.name == name) => Ok(()),
        Term::Var(name) => Err(format!("no input axis for `{name}`")),
        Term::Lit(_) => { sigha_base::law!(catchall); Ok(()) },
        Term::Succ(a) => validate(a, axes, claim),
        _ if apply_parts(expr).is_some() => { let (head, args) = apply_parts(expr).unwrap(); 
            validate(head, axes, claim)?;
            for a in args {
                validate(a, axes, claim)?;
            }
            Ok(())
        }
        _ if add_parts(expr).or_else(|| mul_parts(expr)).is_some() => { let (a, b) = add_parts(expr).or_else(|| mul_parts(expr)).unwrap(); validate(a, axes, claim)?;
            validate(b, axes, claim)
        }
        Term::App(..) => Err("function calls and inductive symbols must be eliminated before search".into()),
    }
}

/// Enumerate the Cartesian product of the given inclusive ranges in axis order,
/// last axis changing fastest. No axes denotes one empty tuple; an inverted range
/// is an invalid input. An expanded function and both sides of its claim must use
/// only literals, variables, successor, addition or multiplication. Use
/// `Defs::term` to expand nonrecursive definitions. In the equality, `__output`
/// denotes the value of the function; other variables denote input axes.
/// `checked` counts fully evaluated tuples, including a witness, never a tuple
/// whose evaluation overflowed. `budget` is the maximum number of tuples tried.
pub fn find(function: &Term, claim: &Prop, axes: &[Axis<'_>], budget: u128) -> Search {
    let Prop::Eq(left, right) = claim else {
        return Search::Unsupported { reason: "the claim must be an equation".into() };
    };
    for (i, axis) in axes.iter().enumerate() {
        if axis.name.is_empty() || axis.name == OUTPUT || axis.values.is_empty()
            || axes[..i].iter().any(|other| other.name == axis.name)
        {
            return Search::Unsupported { reason: format!("invalid or duplicate axis `{}`", axis.name) };
        }
    }
    if let Err(reason) = validate(function, axes, false)
        .and_then(|()| validate(left, axes, true))
        .and_then(|()| validate(right, axes, true))
    {
        return Search::Unsupported { reason };
    }
    let mut tuple: Vec<_> = axes.iter().map(|a| *a.values.start()).collect();
    let mut env: HashMap<String, u128> = axes.iter().map(|a| (a.name.into(), 0)).collect();
    env.insert(OUTPUT.into(), 0);
    let mut checked = 0;
    loop {
        if checked == budget {
            return Search::Incomplete { checked, reason: IncompleteReason::Budget };
        }
        for (axis, &value) in axes.iter().zip(&tuple) {
            *env.get_mut(axis.name).expect("validated axis") = value;
        }
        let inputs = || axes.iter().zip(&tuple).map(|(a, &v)| (a.name.into(), v)).collect();
        let values = eval_math(function, &env).and_then(|output| {
            *env.get_mut(OUTPUT).expect("reserved output slot") = output;
            Some((output, eval_math(left, &env)?, eval_math(right, &env)?))
        });
        let Some((output, left, right)) = values else {
            return Search::Incomplete { checked, reason: IncompleteReason::Overflow { inputs: inputs() } };
        };
        checked += 1;
        if left != right {
            return Search::Witness { inputs: inputs(), output, left, right, checked };
        }
        let Some(i) = (0..axes.len()).rev().find(|&i| tuple[i] < *axes[i].values.end()) else {
            return Search::Exhausted { checked };
        };
        tuple[i] += 1;
        for j in i + 1..axes.len() {
            tuple[j] = *axes[j].values.start();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{defs::Defs, machine};

    fn axis(name: &str, values: RangeInclusive<u128>) -> Axis<'_> {
        Axis { name, values }
    }

    fn claim(rhs: Term) -> Prop {
        Prop::Eq(Term::var(OUTPUT), rhs)
    }

    #[test]
    fn a_witness_carries_values_that_can_be_recomputed() {
        let defs = Defs::parse("square | n | n * n").unwrap();
        let function = defs.term("square(x)").unwrap();
        let x = Term::var("x");
        let rhs = x.clone() + x;
        let search = find(&function, &claim(rhs.clone()), &[axis("x", 0..=2)], 3);
        assert_eq!(search, Search::Witness {
            inputs: vec![("x".into(), 1)], output: 1, left: 1, right: 2, checked: 2,
        });
        let Search::Witness { inputs, output, right, .. } = search else { unreachable!() };
        let env = inputs.into_iter().collect();
        assert_eq!(eval_math(&function, &env), Some(output));
        assert_eq!(eval_math(&rhs, &env), Some(right));
    }

    #[test]
    fn exhaustion_counts_every_tuple_even_when_budget_matches_domain_size() {
        let x = Term::var("x");
        let y = Term::var("y");
        let sum = x.clone() + y.clone();
        let result = find(&sum, &claim(y + x), &[axis("x", 0..=1), axis("y", 4..=6)], 6);
        assert_eq!(result, Search::Exhausted { checked: 6 });
        assert_eq!(result.to_string(), "exhausted: no counterexample in the supplied domain; checked 6 input(s)");
    }

    #[test]
    fn a_budget_cut_never_claims_exhaustion() {
        let x = Term::var("x");
        let axes = [axis("x", 0..=2)];
        let bounded = find(&x, &claim(Term::lit(0)), &axes, 1);
        assert_eq!(bounded, Search::Incomplete { checked: 1, reason: IncompleteReason::Budget });
        assert!(!bounded.to_string().contains("no counterexample"));
        assert!(matches!(find(&x, &claim(Term::lit(0)), &axes, 2), Search::Witness { checked: 2, .. }));
        assert_eq!(find(&x, &claim(x.clone()), &axes, 0), Search::Incomplete { checked: 0, reason: IncompleteReason::Budget });
    }

    #[test]
    fn overflow_on_either_side_counts_only_preceding_tuples() {
        let x = Term::var("x");
        let successor = Term::Succ(Box::new(x.clone()));
        let axes = [axis("x", u128::MAX - 1..=u128::MAX)];
        let result = Search::Incomplete {
            checked: 1,
            reason: IncompleteReason::Overflow { inputs: vec![("x".into(), u128::MAX)] },
        };
        assert_eq!(find(&successor, &claim(successor.clone()), &axes, 2), result);
        assert_eq!(find(&x, &Prop::Eq(successor.clone(), successor), &axes, 2), result);
        assert!(!result.to_string().contains("no counterexample"));
        assert_eq!(find(&x, &claim(x.clone()), &axes, 2), Search::Exhausted { checked: 2 });
    }

    #[test]
    fn unsupported_claim_or_input_is_not_a_search_result_about_truth() {
        let n = Term::lit(0);
        for result in [
            find(&n, &Prop::False, &[], 1),
            find(&Term::sym("x".into(), vec![]), &claim(n.clone()), &[], 1),
            find(&Term::var(OUTPUT), &claim(n.clone()), &[], 1),
            find(&n, &claim(Term::var("missing")), &[], 1),
            find(&n, &claim(n.clone()), &[axis("x", 1..=2), axis("x", 1..=2)], 1),
            find(&n, &claim(n.clone()), &[axis("x", RangeInclusive::new(2, 1))], 1),
        ] {
            assert!(matches!(result, Search::Unsupported { .. }));
            assert!(!result.to_string().contains("no counterexample"));
        }
        assert_eq!(find(&n, &claim(n.clone()), &[], 1), Search::Exhausted { checked: 1 });
    }

    #[test]
    fn rgba_byte_count_is_unchanged_by_swapping_small_dimensions() {
        let w = Term::var("w");
        let h = Term::var("h");
        let function = machine::rgba_bytes(w.clone(), h.clone());
        let swapped = machine::rgba_bytes(h, w);
        let result = find(&function, &claim(swapped), &[axis("w", 0..=256), axis("h", 0..=256)], 257 * 257);
        assert_eq!(result, Search::Exhausted { checked: 257 * 257 });

        // Cross-check the actual in-tree implementation on the exact same grid.
        // Do not count `None == None`: both calls must return a byte count.
        for w in 0..=256 {
            for h in 0..=256 {
                let env = HashMap::from([("w".into(), u128::from(w)), ("h".into(), u128::from(h))]);
                let direct = sigha_base::pixels::rgba_bytes(w, h).expect("fixture returns a count");
                assert_eq!(eval_math(&function, &env), Some(u128::from(direct)));
                assert_eq!(sigha_base::pixels::rgba_bytes(h, w), Some(direct));
            }
        }
        println!("rgba_bytes(w, h) == rgba_bytes(h, w), w,h=0..=256: {result}");
    }
}
