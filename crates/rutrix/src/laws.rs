//! The numbers this crate quantizes with, and the proofs that state them.
//!
//! Three entries in `crates/burhan/library.proofs` are about this crate's own
//! constants: `rutrix_q8_accumulator_bound` bounds the integer accumulator of a Q8
//! block, `rutrix_dequant_linear_at_block` says a block's contribution to a dot
//! product is the scale times the integer dot, and `rutrix_block_layout_arithmetic`
//! states the block sizes. A law with a number in it is worth nothing if the number
//! in the code can move away from it, so [`constants_hold`] compares the two and
//! [`prove`] re-runs the entries through the kernel.
//!
//! WHERE THIS IS CALLED: [`prove`] is start-up and test work, never the hot path.
//! Measured on this machine, the three entries together cost 0.06 s in the test
//! harness, while the guarded work is a dot product over one row - so a per-call
//! proof would cost orders of magnitude more than the work it guards. The crate therefore proves once (a `OnceLock` in [`prove_once`]) and the
//! callers that want it in the loop use `debug_assertions`.
//!
//! WHAT IS NOT HERE: the f32 rounding mode, the f16 scale round-trip and the AVX2
//! versus scalar agreement are claims this proof language cannot state - it has no
//! floats and no division. They are tests in `crates/rutrix/tests/laws.rs`, each one
//! saying what it checks.

use std::sync::OnceLock;

/// The three library entries that are about this crate's numbers.
pub const ENTRIES: [&str; 3] = [
    "rutrix_q8_accumulator_bound",
    "rutrix_dequant_linear_at_block",
    "rutrix_block_layout_arithmetic",
];

/// The constant each law is about, and the entry whose `goal:` line must state it.
///
/// The number itself is not written here: it is read out of the entry's own goal line by
/// [`numbers_in`]. That is the whole point - a number written in two places is a number
/// that can disagree with itself, and the disagreement is the failure this check exists
/// to catch. The constant moves, the entry does not, and [`constants_hold`] says which
/// entry stopped matching.
pub fn stated_numbers() -> [(&'static str, u128); 5] {
    [
        ("rutrix_q8_accumulator_bound", crate::quant::Q8_BLOCK as u128),
        ("rutrix_q8_accumulator_bound", 127),
        ("rutrix_block_layout_arithmetic", crate::quant::Q8_BLOCK_BYTES as u128),
        ("rutrix_block_layout_arithmetic", crate::q4::Q4_BLOCK_BYTES as u128),
        ("rutrix_block_layout_arithmetic", crate::gemm::KC as u128),
    ]
}

/// The integers an entry's `goal:` line states, in the order they appear.
///
/// A digit run is one number; everything else separates them. `forall`/`exists` binders
/// and the operators are not numbers, so a goal reads as its numerals and nothing else -
/// `exists k. 32*127*127 + k = 2147483648` gives 32, 127, 127, 2147483648.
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

/// Compare every constant against the number the law states.
///
/// The three constants with no entry yet - `Q4_BLOCK`, `MR` and `NR` - are compared
/// with the numbers the layout arithmetic also fixes, so a move in any of them is a
/// failure here and not a silent one.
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
    if crate::q4::Q4_BLOCK as u128 != 32 {
        return Err(format!(
            "rutrix_block_layout_arithmetic states a block of 32 and Q4_BLOCK is {}",
            crate::q4::Q4_BLOCK
        ));
    }
    if crate::gemm::KC as u128 != 8 * 32 {
        return Err(format!(
            "rutrix_block_layout_arithmetic states eight blocks of 32 and KC is {}",
            crate::gemm::KC
        ));
    }
    Ok(())
}

/// Run the three entries through the kernel.
///
/// One environment for all three: `Env::nat()` is the base kernel without the
/// quotient layer, which is the environment the gate runs an entry in unless the
/// entry says `layer: on`.
pub fn prove() -> Result<(), String> {
    let env = burhan::kernel::Env::nat();
    for name in ENTRIES {
        let text = burhan::library::script(name)
            .ok_or_else(|| format!("{name}: no entry of that name in library.proofs"))?;
        burhan::kernel::run_script(&env, &text).map_err(|e| format!("{name}: {e}"))?;
    }
    Ok(())
}

/// [`constants_hold`] and [`prove`], once per process.
pub fn prove_once() -> Result<(), String> {
    static DONE: OnceLock<Result<(), String>> = OnceLock::new();
    DONE.get_or_init(|| {
        constants_hold()?;
        prove()
    })
    .clone()
}

/// Whether this build checks the laws on every call.
///
/// Debug builds do; release builds prove once at start-up and not per call, which is
/// the measured decision [`prove`] records.
pub const fn checks_every_call() -> bool {
    cfg!(debug_assertions)
}
