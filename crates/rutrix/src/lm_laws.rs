//! The model's forward, as the laws that state it.
//!
//! `crates/burhan/library.proofs` is the single source of every proof in this tree. This
//! module is the other half of the one thing that has to agree with it: the list of
//! operations the model's forward runs. [`Op`] is that list, in the order the forward runs
//! them, and each op names the entries that say what it may do. `crates/rutrix/tests/lm_laws.rs`
//! compares the two in both directions - an op whose law is not in the library fails, and a
//! law in [`ENTRIES`] that no op names fails. An op and a law that drift apart is the one
//! failure this file exists to catch, and it is a failure of the pair, not of either side.
//!
//! WHAT IS PROVEN AND WHAT IS MEASURED. Every entry named here is an identity in the
//! integers: addition, multiplication, and a power of two. The model is written in those and
//! nothing else - no float, no square root, no softmax. Three things this file cannot put in
//! a goal are numbers instead, and [`stated_numbers`] pins them to the code:
//!
//! - the widths the accumulators are proved against ([`D`], [`QMAX`], [`XMAX`], [`HD`],
//!   [`CTX`], [`WMAX`]), which the entries `lm_accumulator_bound`, `lm_score_fits_in_i64`
//!   and `lm_weighted_sum_fits_in_i64` state as arithmetic;
//! - the exp approximation's degree and error, which no identity states at all: `2.41e-06`
//!   is a measurement of a degree-five polynomial on a range, and it is checked by running
//!   the polynomial, not by proving anything about it ([`EXP`]);
//! - the sign of the normalizer's divisor, which needs an order this library's goals have
//!   and these entries do not use: the engine asserts it on the run, and an assertion is a
//!   run.
//!
//! A number in a goal is a claim the kernel checks. A number here is a claim a test checks
//! against the code. They are not the same claim, and this module does not let one stand in
//! for the other.

use std::sync::OnceLock;

/// `d`: the width of a linear layer, and the number of terms one row of the dot has.
///
/// It is the same 128 the checkpoint's header states, and `lm_accumulator_bound` states it
/// as the first factor of its bound.
pub const D: u128 = 128;

/// The largest magnitude an `i8` weight carries, which is the second factor of the bound.
pub const QMAX: u128 = 127;

/// The largest magnitude an activation carries, derived and not chosen.
///
/// An activation is an `i16` at scale 2^12, and the activation `s(t) = (t*t >> 12) + t` has
/// to stay inside it: `9716` is the largest `t` for which that holds (`s(9716) = 32763`, and
/// `s(9717) = 32768` leaves the type). A bound picked at the type's edge instead - 32767 -
/// would let the polynomial produce 294895, which is nineteen bits and not sixteen, so the
/// check that read as `XMAX <= i16::MAX` would have been guarding a quantity the code never
/// computes. `crates/rutrix/tests/lm_laws.rs` re-derives this number from the polynomial.
pub const XMAX: u128 = 9_716;

/// The scale every activation is fixed at: one integer unit is 2^-12.
pub const S: u32 = 12;

/// `2^31`: the bound `lm_accumulator_bound` states the i32 accumulator against.
pub const ACC_BOUND: u128 = 2_147_483_648;

/// The positions the causal attention sums over, and the third factor of the weighted
/// sum's bound.
pub const CTX: u128 = 256;

/// The head's width: the number of coordinates one score sums over, and the first factor of
/// the score's bound.
pub const HD: u128 = 32;

/// The largest attention weight: `(s*s >> S) + 2^S` at the largest score a head can reach,
/// which is 737505, gives 132795508, and the bound is the next power of two above it.
///
/// It is `2^34` and not a number near the weights a trained model actually produces: a
/// score is a dot over `HD` coordinates, so it is bounded by `HD*XMAX*XMAX >> S` and the
/// weight by the square of that, which is a type-level bound and not a measurement.
pub const WMAX: u128 = 134_217_728;

/// `2^32`: the bound `lm_score_fits_in_i64` states a head's dot against, before the shift.
pub const SCORE_BOUND: u128 = 4_294_967_296;

/// `2^63`: the bound `lm_weighted_sum_fits_in_i64` states the weighted sum against.
pub const WS_BOUND: u128 = 9_223_372_036_854_775_808;

/// The exp approximation, as the three numbers the measurement produced.
///
/// The reduction is `x = m*ln2 + r` with `m` an integer, `2^m` a shift, and `r` inside
/// `[-0.347, 0.347]`; the polynomial is degree five and its largest error over that range is
/// 2.41e-06. A direct Taylor series on the same argument needed degree thirty for 1.79e-04,
/// which is why the reduction is there. NOTHING IN THIS STRUCT IS PROVEN: it is what the
/// run measured, and `crates/rutrix/tests/lm_int.rs` re-measures it.
pub struct Exp {
    /// The degree of `p(r)`.
    pub degree: u32,
    /// The largest |p(r) - e^r| over the reduced range, scaled by 1e9 so it is an integer.
    pub max_error_e9: u64,
    /// The widest `exp` argument the model produces after the maximum is subtracted,
    /// scaled by 1000: -18.802.
    pub argument_min_milli: i64,
    /// The half-width of the reduced range, scaled by 1000: 0.347.
    pub reduced_milli: i64,
}

/// The measured exp, as `lm-v10-s1.bin`'s logits produced it.
///
/// `max_error_e9` is a bound and not the measurement: the reduction's own arithmetic reaches
/// 1.61e-07 over `[-18.802, 0]`, and the entry states 2.0e-06 so the claim holds with an
/// order of magnitude in hand. A bound tightened to the measurement is a claim that fails the
/// first time a coefficient moves by one unit of its scale.
pub const EXP: Exp = Exp {
    degree: 5,
    max_error_e9: 2_000,
    argument_min_milli: -18_802,
    reduced_milli: 347,
};

/// One operation of the forward, in the order the forward first runs it.
///
/// The order is the model: a block is `Linear` on the stream, `Score` of every position
/// against every earlier one, `Weight` on each score, `WeightedSum` over the earlier
/// positions, `Normalize` by the weights' own sum, `Linear` back to the stream, `Residual`
/// into it, then `Activation` on a widened copy and `Linear` back down. `Embed` opens the
/// run. `crates/rutrix/src/lm_int.rs` walks exactly this list, and the test that compares
/// the two is the reason the list is `pub const` and not a comment.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Op {
    /// A token id reads one row of the table.
    Embed,
    /// An integer dot with an `i8` weight row, then one shift.
    Linear,
    /// The stream plus a block's output.
    Residual,
    /// `s(t) = t*t + C*t` on every coordinate.
    Activation,
    /// `q.k` at one coordinate, summed over the head's width.
    Score,
    /// `w(s) = (s*s >> S) + C` on every score: the polynomial that replaces softmax.
    Weight,
    /// The sum of `w_i * v_i` over the positions a token may see.
    WeightedSum,
    /// The weighted sum divided by the weights' own sum, one division per coordinate.
    Normalize,
}

impl Op {
    /// Every op, in the order the forward first spends it.
    ///
    /// The order is the trace a forward leaves: `Embed` opens the run, then a block
    /// projects (`Linear`), scores every earlier position (`Score`), turns each score into
    /// a weight (`Weight`), sums the weights times the values (`WeightedSum`), divides by
    /// the weights' own sum (`Normalize`), adds the result back into the stream
    /// (`Residual`), and widens the stream through the activation (`Activation`) before the
    /// block's last `Linear`. An op that appears here in a position the forward does not
    /// give it is a list that stopped describing the model, which is what the trace test in
    /// `crates/rutrix/tests/lm_int.rs` refuses.
    pub const ALL: [Op; 8] = [
        Op::Embed,
        Op::Linear,
        Op::Score,
        Op::Weight,
        Op::WeightedSum,
        Op::Normalize,
        Op::Residual,
        Op::Activation,
    ];

    /// The op's name, which is the word the engine's own code uses for it.
    pub const fn name(self) -> &'static str {
        match self {
            Op::Embed => "embed",
            Op::Linear => "linear",
            Op::Residual => "residual",
            Op::Activation => "activation",
            Op::Score => "score",
            Op::Weight => "weight",
            Op::WeightedSum => "weighted_sum",
            Op::Normalize => "normalize",
        }
    }

    /// The library entries that state what this op may do.
    ///
    /// `Linear` carries five: the two halves of linearity, the composition of two of them,
    /// the bound its accumulator is proved against, and the block-scale law the quantized
    /// path already had. An op with no entry is an op nobody has stated, and that is what
    /// the test refuses.
    pub fn laws(self) -> &'static [&'static str] {
        match self {
            Op::Embed => &["lm_embedding_is_a_one_hot_linear"],
            Op::Linear => &[
                "lm_linear_is_additive",
                "lm_linear_is_homogeneous",
                "lm_two_linears_compose",
                "lm_accumulator_bound",
                "rutrix_dequant_linear_at_block",
            ],
            Op::Residual => &["lm_residual_is_associative"],
            Op::Activation => &["lm_activation_is_the_quadratic"],
            Op::Score => &["lm_score_is_bilinear", "lm_score_fits_in_i64"],
            Op::Weight => &["lm_weight_is_a_square_plus_a_constant"],
            Op::WeightedSum => &[
                "lm_quadratic_weight_makes_attention_a_product",
                "lm_weighted_sum_fits_in_i64",
            ],
            Op::Normalize => &["lm_normalizer_scales_out"],
        }
    }
}

/// Every entry the model names, once each, sorted.
///
/// It is written out rather than derived from [`Op::ALL`] on purpose: a list computed from
/// the ops cannot disagree with them, and a list that cannot disagree cannot be the other
/// side of a comparison. This one is compared against the ops in both directions by
/// `crates/rutrix/tests/lm_laws.rs`.
pub const ENTRIES: [&str; 14] = [
    "lm_accumulator_bound",
    "lm_activation_is_the_quadratic",
    "lm_embedding_is_a_one_hot_linear",
    "lm_linear_is_additive",
    "lm_linear_is_homogeneous",
    "lm_normalizer_scales_out",
    "lm_quadratic_weight_makes_attention_a_product",
    "lm_residual_is_associative",
    "lm_score_fits_in_i64",
    "lm_score_is_bilinear",
    "lm_two_linears_compose",
    "lm_weight_is_a_square_plus_a_constant",
    "lm_weighted_sum_fits_in_i64",
    "rutrix_dequant_linear_at_block",
];

/// The constant each entry's `goal:` line must state, and this crate's value for it.
///
/// The number is not written in the goal and here twice by hand: the goal is read out of
/// the library by [`numbers_in`], and a constant that moves breaks the test rather than the
/// proof.
pub fn stated_numbers() -> [(&'static str, u128); 11] {
    [
        ("lm_accumulator_bound", D),
        ("lm_accumulator_bound", QMAX),
        ("lm_accumulator_bound", XMAX),
        ("lm_accumulator_bound", ACC_BOUND),
        ("lm_score_fits_in_i64", HD),
        ("lm_score_fits_in_i64", XMAX),
        ("lm_score_fits_in_i64", SCORE_BOUND),
        ("lm_weighted_sum_fits_in_i64", CTX),
        ("lm_weighted_sum_fits_in_i64", WMAX),
        ("lm_weighted_sum_fits_in_i64", XMAX),
        ("lm_weighted_sum_fits_in_i64", WS_BOUND),
    ]
}

/// The integers an entry's `goal:` line states, in the order they appear.
///
/// A digit run is one number and everything else separates them, the same reading
/// `crate::laws::numbers_in` does, so the two checks read a goal the same way.
fn numbers_in(name: &str) -> Result<Vec<u128>, String> {
    let text = burhan::library::script(name)
        .ok_or_else(|| format!("{name}: no entry of that name in library.proofs"))?;
    let goal = text
        .lines()
        .find(|line| line.starts_with("goal: "))
        .ok_or_else(|| format!("{name}: the entry states no goal line"))?;
    let mut out = Vec::new();
    let mut run = String::new();
    for ch in goal.chars() {
        if ch.is_ascii_digit() {
            run.push(ch);
        } else if !run.is_empty() {
            out.push(run.parse::<u128>().map_err(|e| format!("{name}: {e}"))?);
            run.clear();
        }
    }
    if !run.is_empty() {
        out.push(run.parse::<u128>().map_err(|e| format!("{name}: {e}"))?);
    }
    if out.is_empty() {
        return Err(format!("{name}: the goal line states no number"));
    }
    Ok(out)
}

/// Every op has at least one law, every law belongs to an op, and the two sets are equal.
///
/// This is the direction pair `ENTRIES` exists for: a law added to an op and not to the
/// list is a law the other side of the comparison cannot see, and a law in the list that no
/// op names is a law the model does not use.
pub fn ops_and_laws_agree() -> Result<(), String> {
    let mut named: Vec<&'static str> = Vec::new();
    for op in Op::ALL {
        let laws = op.laws();
        if laws.is_empty() {
            return Err(format!("op `{}` names no law", op.name()));
        }
        for law in laws {
            if !named.contains(law) {
                named.push(law);
            }
        }
    }
    for law in &named {
        if !ENTRIES.contains(law) {
            return Err(format!(
                "`{law}` is named by an op and is not in ENTRIES, so the library side of the comparison cannot see it"
            ));
        }
    }
    for entry in ENTRIES {
        if !named.contains(&entry) {
            return Err(format!(
                "`{entry}` is in ENTRIES and no op names it, so the model does not use the law it carries"
            ));
        }
    }
    for op in Op::ALL {
        if Op::ALL.iter().filter(|other| other.name() == op.name()).count() != 1 {
            return Err(format!("`{}` is named twice in Op::ALL", op.name()));
        }
    }
    Ok(())
}

/// Whether the library carries an entry of this name.
///
/// The test crate asks through here rather than calling the kernel itself: the name a test
/// has to reach is the library's, and one function that reads it is one place to change when
/// the reader changes.
pub fn entry_exists(name: &str) -> bool {
    burhan::library::script(name).is_some()
}

/// The binary model's two laws: the arithmetic a one-bit weight model rests on.
///
/// `lm_binary_dot_is_twice_the_popcount_minus_n` says a dot of signs is twice the XNOR's
/// popcount minus the width, and `lm_binary_xnor_is_one_where_the_bits_agree` says what XNOR
/// is at the four values a bit has. They are not any op's law, because the op does not exist
/// yet: the law lands first, as the thing the model will be built on.
///
/// WHAT THEY DO NOT BUY. `lm_int::Widths::stated` keeps refusing one-bit weights, and that is
/// on purpose: a law about a dot is not a bound on an accumulator, and a model cannot be
/// built without the second. The bounds for a one-bit configuration are a different set of
/// numbers and they are not in this file yet.
pub const BINARY: [&str; 2] = [
    "lm_binary_dot_is_twice_the_popcount_minus_n",
    "lm_binary_xnor_is_one_where_the_bits_agree",
];

/// Run the binary laws through the kernel.
pub fn prove_binary() -> Result<(), String> {
    let env = burhan::kernel::Env::nat();
    for name in BINARY {
        let text = burhan::library::script(name)
            .ok_or_else(|| format!("{name}: no entry of that name in library.proofs"))?;
        burhan::kernel::run_script(&env, &text).map_err(|e| format!("{name}: {e}"))?;
    }
    Ok(())
}

/// The entries whose goal is arithmetic: `exists k. A + k = B`.
///
/// A hand-typed witness is a claim nothing measures, and a witness computed from a different
/// product than the one the goal states is a false entry that still looks right - which is
/// what happened to `lm_weighted_sum_fits_in_i64` when its bound was written as a power of
/// two and its witness was computed from the weight the model actually reaches.
pub const ARITHMETIC: [&str; 3] = [
    "lm_accumulator_bound",
    "lm_score_fits_in_i64",
    "lm_weighted_sum_fits_in_i64",
];

/// The product a goal line's left side states: digits and `*`, nothing else.
fn product(expr: &str) -> Result<u128, String> {
    let mut acc: u128 = 1;
    for part in expr.split('*') {
        let v: u128 = part
            .trim()
            .parse()
            .map_err(|_| format!("`{part}` is not a number in `{expr}`"))?;
        acc = acc
            .checked_mul(v)
            .ok_or_else(|| format!("`{expr}` does not fit in a u128"))?;
    }
    Ok(acc)
}

/// Every arithmetic entry adds up, computed from the entry's own goal line.
///
/// It reads the product and the bound out of `goal: exists k. A + k = B`, reads the witness
/// out of the `exists` line that follows, and checks `A + k = B`. A number that is right in
/// one of the two places and wrong in the other fails here, which no reading of the file can
/// catch and no proof can: `exists k. A + k = B` is true for any `A` with `B >= A`.
pub fn arithmetic_holds() -> Result<(), String> {
    for entry in ARITHMETIC {
        let text = burhan::library::script(entry)
            .ok_or_else(|| format!("{entry}: no entry of that name in library.proofs"))?;
        let goal = text
            .lines()
            .find(|line| line.starts_with("goal: "))
            .ok_or_else(|| format!("{entry}: the entry states no goal line"))?;
        let rest = goal
            .strip_prefix("goal: exists k. ")
            .ok_or_else(|| format!("{entry}: the goal is not `exists k. A + k = B`: {goal}"))?;
        let (lhs, rhs) = rest
            .split_once(" + k = ")
            .ok_or_else(|| format!("{entry}: the goal is not `A + k = B`: {goal}"))?;
        let product = product(lhs)?;
        let bound: u128 = rhs
            .trim()
            .parse()
            .map_err(|_| format!("{entry}: `{rhs}` is not a number"))?;
        let witness_line = text
            .lines()
            .find(|line| line.trim_start().starts_with("exists "))
            .ok_or_else(|| format!("{entry}: the entry states no witness"))?;
        let witness: u128 = witness_line
            .trim_start()
            .trim_start_matches("exists ")
            .trim()
            .parse()
            .map_err(|_| format!("{entry}: the witness is not a number: {witness_line}"))?;
        let sum = product
            .checked_add(witness)
            .ok_or_else(|| format!("{entry}: the sum does not fit in a u128"))?;
        if sum != bound {
            return Err(format!(
                "{entry}: {lhs} is {product}, the witness is {witness}, and the sum is {sum}, not the bound {bound} it states"
            ));
        }
    }
    Ok(())
}

/// Every entry states the number this crate uses.
pub fn constants_hold() -> Result<(), String> {
    let mut read: Vec<(&'static str, Vec<u128>)> = Vec::new();
    for (entry, actual) in stated_numbers() {
        if !read.iter().any(|(name, _)| *name == entry) {
            read.push((entry, numbers_in(entry)?));
        }
        let stated = &read
            .iter()
            .find(|(name, _)| *name == entry)
            .expect("the entry was just read")
            .1;
        if !stated.contains(&actual) {
            return Err(format!(
                "{entry} does not state {actual}: its goal line carries {stated:?}, and this crate's constant is {actual}"
            ));
        }
    }
    Ok(())
}

/// Run every entry the model names through the kernel.
pub fn prove() -> Result<(), String> {
    let env = burhan::kernel::Env::nat();
    for name in ENTRIES {
        let text = burhan::library::script(name)
            .ok_or_else(|| format!("{name}: no entry of that name in library.proofs"))?;
        burhan::kernel::run_script(&env, &text).map_err(|e| format!("{name}: {e}"))?;
    }
    Ok(())
}

/// [`ops_and_laws_agree`], [`constants_hold`] and [`prove`], once per process.
pub fn prove_once() -> Result<(), String> {
    static DONE: OnceLock<Result<(), String>> = OnceLock::new();
    DONE.get_or_init(|| {
        ops_and_laws_agree()?;
        constants_hold()?;
        arithmetic_holds()?;
        prove()?;
        prove_binary()
    })
    .clone()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The op list is the forward's order, and the order is a claim about the model: the
    /// embedding first, then a block's nine steps, then the head's linear. A list that
    /// moves is a model that changed, and the test says which position moved.
    #[test]
    fn the_forward_order_is_the_one_the_block_runs() {
        let names: Vec<&str> = Op::ALL.iter().map(|op| op.name()).collect();
        assert_eq!(
            names,
            vec![
                "embed",
                "linear",
                "score",
                "weight",
                "weighted_sum",
                "normalize",
                "residual",
                "activation"
            ],
            "the forward's order changed: {names:?}"
        );
    }

    /// No op names the same law twice, which would make the count of names a number that
    /// says nothing.
    #[test]
    fn no_op_names_a_law_twice() {
        for op in Op::ALL {
            let laws = op.laws();
            for (i, law) in laws.iter().enumerate() {
                assert!(
                    !laws[i + 1..].contains(law),
                    "op `{}` names `{law}` twice",
                    op.name()
                );
            }
        }
    }
}
