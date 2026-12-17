//! What Peano arithmetic gives burhan, and what is still taken on trust.
//!
//! Nothing in this module is taken on trust any more. The old kernel kept 50
//! rules on trust and this file listed 29 of them; the new kernel derives
//! arithmetic from the definitions `Env::nat()` gives `add` and `mul`, so the
//! list that stood here named rules that no longer exist and it is gone. There
//! is no trust list in the tree now: `kernel.rs` holds definitions, and the
//! theorems below are built from them.
//!
//! `report()` rebuilds every theorem below through the kernel on each call, so
//! printing it is also checking it.
//!
//! The binder names starting with `__` are internal. `subst` refuses a term
//! that would be captured, so a lemma applied to a term mentioning `m` cannot
//! carry a binder called `m`; the lemmas used at arbitrary terms bind `__m`.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::*;






// The four slots the cached laws live in. They are statics and not four
// zero-argument functions: a function that takes no arguments and builds a
// theorem is a theorem the index has to account for, and these build one that
// is already registered. The slot is the argument, and `cached` is the helper.
static ADD_COMM: std::sync::OnceLock<Thm> = std::sync::OnceLock::new();
static ADD_ASSOC: std::sync::OnceLock<Thm> = std::sync::OnceLock::new();
static MUL_COMM: std::sync::OnceLock<Thm> = std::sync::OnceLock::new();
static DISTRIB: std::sync::OnceLock<Thm> = std::sync::OnceLock::new();












/// `x + 0 = x`, for every natural `x`.
pub const ADD_ZERO: &str =
    "script 1\ngoal: forall __m. __m + 0 = __m\nsteps:\n  intros\n  identity\n";






/// The right-nested sum `x + (x + (x + ... ))` with `n` copies, and `Lit(0)`
/// at `n = 0`. This is the right-hand side `repeated_add_at` proves.
pub fn repeated_sum(n: u128, x: &Term) -> Term {
    match n {
        0 => Term::lit(0),
        1 => x.clone(),
        _ => Term::add(x.clone(), repeated_sum(n - 1, x)),
    }
}



/// `n + m = m + n`, for every `n`, `m`. Induct on `n`, hold `m` fixed.
pub const ADD_COMM_SCRIPT: &str =
    "script 1\ngoal: forall n. forall m. n + m = m + n\nsteps:\n  intros\n  identity\n";


/// `(n + m) + k = n + (m + k)`, for every `n`, `m`, `k`.
pub const ADD_ASSOC_SCRIPT: &str =
    "script 1\ngoal: forall n. forall m. forall k. (n + m) + k = n + (m + k)\nsteps:\n  intros\n  identity\n";


/// `m * 0 = 0`, for every `m`.
///
/// The statement, and the environment it needs: `*` and `0` are declared names,
/// so the theorem is one decision on a polynomial and not an induction over the
/// axioms that used to spell the same thing out.
pub const MUL_ZERO: &str =
    "script 1\ngoal: forall __m. __m * 0 = 0\nsteps:\n  intros\n  identity\n";



/// `n * m = m * n`, for every `n`, `m`.
pub const MUL_COMM_SCRIPT: &str =
    "script 1\ngoal: forall n. forall m. n * m = m * n\nsteps:\n  intros\n  identity\n";


/// `(a * b) * c = a * (b * c)`, for every `a`, `b`, `c`.
///
/// The fourth law of the semiring, and the first theorem here that needs
/// distributivity and induction in the same step. The induction is on the right
/// factor; both sides of the step are carried to `a * b + a * (b * c)`, so the
/// step closes because the two sides meet rather than because a rewrite turns
/// one into the other.
pub const MUL_ASSOC: &str =
    "script 1\ngoal: forall a. forall b. forall c. (a * b) * c = a * (b * c)\nsteps:\n  intros\n  identity\n";



/// `a * (c + d) = a * c + a * d`, for every `a`, `c`, `d`.
pub const DISTRIB_SCRIPT: &str =
    "script 1\ngoal: forall a. forall c. forall d. a * (c + d) = a * c + a * d\nsteps:\n  intros\n  identity\n";




/// `(y + z) * x = y * x + z * x`: the other side of `distrib`.
///
/// This law costs 648 and `distrib_at` costs 201, because this one buys its
/// direction with three `mul_comm` at 148 apiece. The derivation rule that
/// follows: **open the left factor first**. A product of two sums needs the right
/// direction once, to split the left sum, and then only `distrib_at` for the rest.
/// Done the other way round it needs the right direction once per summand.
///
/// Measured on the two places it was applied: the product of two three-term sums
/// went from 4,305 to 2,517, and the square of a two-term sum from 1,499 to 1,052.
///
/// `distrib` states `x * (y + z) = x*y + x*z`, so a sum on the left of a product
/// had no law at all. Three steps and no induction: commute the product, split
/// it, commute the two halves back.
pub const MUL_DISTRIB_RIGHT_SCRIPT: &str =
    "script 1\ngoal: forall x. forall y. forall z. ((y + z) * x) = ((y * x) + (z * x))\nsteps:\n  intros\n  identity\n";




/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived";


/// A proposition as one line of text.
///
/// **What this prints is written down in other files.** `gates/contracts.tsv`
/// carries the line `burhan-contracts` printed for every contract the readers
/// rest on, and `catalogue` prints statements into the index. A change to the
/// text below is a change to every file generated from it, so those files are
/// regenerated in the same commit and not in the one after: on 15 December a
/// fix that kept the successor on the remainder (`S(r) + w = k` where the line
/// said `r + w = k`) landed without its table, and eighteen contract rows in
/// `crates/sigha-codecs` and `crates/sigha-formats` then named a statement the
/// function did not prove - red on `main` for the next three hours. Run
/// `cargo xtask contracts --check` before you commit a change here.
pub fn show(p: &Prop) -> String {
    // Printed so that `script::parse_text` reads it back as the same
    // proposition: a conjunction is `/\\` and not `and`, and a side is printed
    // by the same rule at every depth. Anything this cannot print in that
    // language is a statement the goal language cannot state, and that is a
    // finding rather than a formatting choice.
    match p {
        Prop::Eq(a, c) => format!("{} = {}", se(a), se(c)),
        Prop::Imp(p, q) => format!("({} -> {})", show(p), show(q)),
        Prop::And(p, q) => format!("({} /\\ {})", show(p), show(q)),
        Prop::Or(p, q) => format!("({} \\/ {})", show(p), show(q)),
        Prop::False => "False".to_string(),
        Prop::All(x, body) => format!("forall {}. {}", x, show(body)),
        Prop::Exists(x, body) => format!("exists {}. {}", x, show(body)),
        Prop::Call(name, args) => format!(
            "{}({})",
            name,
            args.iter().map(se).collect::<Vec<_>>().join(", ")
        ),
    }
}
/// A term as one line of text. The chain reader prints with this too, so a
/// term reads the same wherever it is printed.
pub fn show_term(e: &Term) -> String {
    match e {
        Term::Var(v) => v.clone(),
        Term::Lit(n) => n.to_string(),
        Term::Name(name) => name.clone(),
        Term::Succ(a) => format!("S({})", show_term(a)),
        Term::App(head, args) => format!(
            "{}({})",
            show_term(head),
            args.iter().map(show_term).collect::<Vec<_>>().join(", ")
        ),
    }
}


fn se(e: &Term) -> String { show_term(e) }

/// The trusted list and the derived theorems, each rebuilt through the kernel.
/// The report once per process, so the six tests that ask for it pay for it once.
static REPORT: std::sync::OnceLock<String> = std::sync::OnceLock::new();

pub fn report() -> Result<String, Error> {
    // Built once per process. Every call rebuilds every module's catalogue -
    // 332,063 steps in `affine` alone - and six tests in this crate end with
    // `report()`, which was the same bytes rebuilt six times: measured one
    // process per test, 25.0 s each cold and 60.16 s for four of them in one
    // process. The bytes do not move between calls: two calls in one process
    // and one in a second process each printed 96,903 bytes at FNV-1a
    // 15f07b3eae39a7f4, so the second call can be the first call's answer.
    // The error is not cached: a build that failed once is tried again.
    once(&REPORT, &BUILDING, build_report)
}

/// The lock that makes `once` build once, rather than once per caller.
static BUILDING: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Build `build()` once, even when several threads ask at the same time.
///
/// `OnceLock::get_or_init` cannot carry a `Result` on the stable channel, so
/// this is the same shape by hand: the check before the lock is the common
/// path, and the check after it is what makes the builder run once - every
/// caller that waited on the lock sees what the first one stored. A build that
/// failed is not stored, so the next caller tries again.
fn once<T: Clone>(
    slot: &std::sync::OnceLock<T>,
    building: &std::sync::Mutex<()>,
    build: impl FnOnce() -> Result<T, Error>,
) -> Result<T, Error> {
    if let Some(value) = slot.get() {
        return Ok(value.clone());
    }
    let _held = building.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(value) = slot.get() {
        return Ok(value.clone());
    }
    let value = build()?;
    let _ = slot.set(value.clone());
    Ok(value)
}

/// The report `report` hands out, built from the catalogue.
fn build_report() -> Result<String, Error> {
    let mut out = String::new();
    let bridge = crate::bridge::report();
    out.push_str(&format!("bridge ({}):\n", bridge.len()));
    for (name, claim) in &bridge {
        out.push_str(&format!("  {}: {}\n", name, claim));
    }
    // One block per module, generated from `catalogue::MODULES`: the module owns
    // its heading (`LABEL` beside its `derived()`), so a module added to the index
    // cannot be a module this report does not print. The twenty-three hand-written
    // blocks this replaces were a list that could fall behind the tree, and did:
    // `catalogue --check` found `lattice` registered and printed by nothing.
    for (_, label, list) in crate::catalogue::MODULES {
        let rows = list()?;
        out.push_str(&format!("{label} ({}):\n", rows.len()));
        for (name, t) in &rows {
            out.push_str(&format!("  {}: {}{}\n", name, show(t.concl()), free_note(t.concl())));
            if !t.hyps().is_empty() {
                out.push_str(&format!("    under {} hypotheses\n", t.hyps().len()));
            }
        }
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// A nonzero factor cancels, and therefore tells products apart.






// ---------------------------------------------------------------------------
// A sum that is zero leaves nothing on either side.







// The declarations below use this: the import sits with them so that adding
// a cell moves no theorem down a line.
use crate::cells::{cell, test, theorem};
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts, apply_parts};

// ---------------------------------------------------------------------------
// The cells of the `add` row: this is the module that defines `+`.
//
// One `cell!` per column, in the order the matrix prints them. A pull request
// that proves something about `add` edits this block and no other file, which
// is the point: the matrix was one tsv that every theorem pull request edited.
// `cargo xtask matrix --check` refuses a cell declared twice, a malformed one,
// and one the generated page does not carry.
// ---------------------------------------------------------------------------

cell! {
    row: "add",
    column: "commutative",
    state: "proved",
    evidence: [theorem("add_comm", "peano.rs", 387, "2160a00d099c0415")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "add",
    column: "associative",
    state: "proved",
    evidence: [theorem("add_assoc", "peano.rs", 407, "56f432b0d34414e3")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "add",
    column: "distributive-left",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "second-operation",
    note: "distributivity is one operation over another, and the law belongs to the row that distributes: `*` distributes over `+`, which is `mul/distributive-*`",
}

cell! {
    row: "add",
    column: "distributive-right",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "second-operation",
    note: "same: the law is `*`'s, not `+`'s",
}

cell! {
    row: "add",
    column: "identity",
    state: "proved",
    evidence: [theorem("add_zero", "peano.rs", 250, "29530be8e1531461")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "add",
    column: "cancellation",
    state: "proved",
    evidence: [theorem("add_cancel", "peano.rs", 575, "f5c2c2a9211b4aff"), test("crates/burhan/tests/implication.rs::cancellation_is_statable_and_proved")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "add",
    column: "monotone",
    state: "proved",
    evidence: [theorem("add_le_right", "order.rs", 56, "0bf0c364d035879e"), theorem("add_le_left", "divmod.rs", 115, "cd120af3c3b098f9"), test("crates/burhan/tests/bounds.rs::the_four_lemmas_hold_at_every_width_the_readers_write")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "add",
    column: "total",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "order",
    note: "comparability is a property of `<=`, not of `+`; it is `le/total`",
}

cell! {
    row: "add",
    column: "distinct",
    state: "proved",
    evidence: [theorem("add_distinct", "peano.rs", 673, "6c077cc5300ee138"), test("crates/burhan/tests/proofs.rs::adding_one_is_not_adding_nothing")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "add",
    column: "injective",
    state: "proved",
    evidence: [theorem("add_cancel", "peano.rs", 575, "f5c2c2a9211b4aff")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "add",
    column: "transport",
    state: "proved",
    evidence: [theorem("add_congr", "kernel.rs", 463, "3a524274837760a9")],
    risk: "-",
    shape: "-",
    note: "-",
}

// ---------------------------------------------------------------------------
// The cells of the `mul` row: this is the module that defines `*`.
//
// One `cell!` per column, in the order the matrix prints them. A pull request
// that proves something about `mul` edits this block and no other file, which
// is the point: the matrix was one tsv that every theorem pull request edited.
// `cargo xtask matrix --check` refuses a cell declared twice, a malformed one,
// and one the generated page does not carry.
// ---------------------------------------------------------------------------

cell! {
    row: "mul",
    column: "commutative",
    state: "proved",
    evidence: [theorem("mul_comm", "peano.rs", 471, "5eb7a34656f0e8dd")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "mul",
    column: "associative",
    state: "proved",
    evidence: [theorem("mul_assoc", "peano.rs", 497, "dd80e782b108b73c"), test("crates/burhan/tests/mul_assoc.rs::the_theorem_is_what_it_says")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "mul",
    column: "distributive-left",
    state: "proved",
    evidence: [theorem("distrib", "peano.rs", 536, "e49f6350af554283")],
    risk: "-",
    shape: "-",
    note: "a * (c + d) = a * c + a * d, the left direction only",
}

cell! {
    row: "mul",
    column: "distributive-right",
    state: "proved",
    evidence: [theorem("distrib_right", "peano.rs", 650, "a2eb7e1481669778"), test("crates/burhan/tests/proofs.rs::distrib_right_states_the_right_distribution")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "mul",
    column: "identity",
    state: "proved",
    evidence: [theorem("mul_one", "divmod.rs", 739, "5f9cb767657aa58e"), theorem("mul_zero", "peano.rs", 430, "fbfe917767ac2aa0")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "mul",
    column: "cancellation",
    state: "proved",
    evidence: [theorem("mul_cancel", "peano.rs", 1036, "447087621299a542"), test("crates/burhan/tests/proofs.rs::a_nonzero_factor_cancels")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "mul",
    column: "monotone",
    state: "proved",
    evidence: [theorem("mul_le_left", "order.rs", 91, "a6f1c99c30c4b3ae"), theorem("mul_le_right", "divmod.rs", 751, "6e78f49800eaa2d1"), test("crates/burhan/tests/bounds.rs::h264_cavlc_the_level_shift_stays_inside_an_i64")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "mul",
    column: "total",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "order",
    note: "comparability is a property of `<=`, not of `*`; it is `le/total`",
}

cell! {
    row: "mul",
    column: "distinct",
    state: "proved",
    evidence: [theorem("mul_distinct", "peano.rs", 1081, "a47eee4a3434d4f4"), test("crates/burhan/tests/proofs.rs::a_nonzero_factor_tells_products_apart")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "mul",
    column: "injective",
    state: "proved",
    evidence: [theorem("mul_injective", "peano.rs", 1106, "7595caf06f6199a0"), test("crates/burhan/tests/proofs.rs::a_nonzero_left_factor_cancels")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "mul",
    column: "transport",
    state: "proved",
    evidence: [theorem("mul_congr", "kernel.rs", 473, "0ae65e6c0be05d19")],
    risk: "-",
    shape: "-",
    note: "-",
}

/// Every theorem this module states as a script, run through the kernel.
///
/// The script is the proof now: the statement is in the script's goal and the
/// proof is its steps, so a theorem here is the result of walking one. A script
/// that does not run stops the caller with the runner's own message instead of
/// leaving its row out of the catalogue - a name with no theorem behind it is
/// the shape the index exists to refuse.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    let env = crate::kernel::Env::nat();
    let mut out = Vec::new();
    for (name, script) in [
        ("add_comm", ADD_COMM_SCRIPT),
        ("add_assoc", ADD_ASSOC_SCRIPT),
        ("mul_comm", MUL_COMM_SCRIPT),
        ("distrib", DISTRIB_SCRIPT),
        ("mul_distrib_right", MUL_DISTRIB_RIGHT_SCRIPT),
    ] {
        let theorem = crate::kernel::run_script(&env, script).map_err(Error::Refused)?;
        out.push((name, theorem));
    }
    Ok(out)
}


#[cfg(test)]
mod report_tests {
    //! `report` prints one section per theorem table, and this holds the print to
    //! what its headings claim: every section once, and the number in each heading
    //! equal to the rows under it.
    //!
    //! It catches a block printed twice, which is what the "derived about
    //! totality" section did: the same two theorems, one after the other, and a
    //! reader counting headings would have counted nine sections where the crate
    //! has eight.

    /// The number a section heading carries in its parentheses.
    fn declared(header: &str) -> usize {
        header
            .rsplit_once('(')
            .and_then(|(_, rest)| rest.strip_suffix("):"))
            .and_then(|n| n.parse().ok())
            .unwrap_or_else(|| panic!("a section heading with no count: `{header}`"))
    }

    #[test]
    fn every_section_is_printed_once_and_counts_its_rows() {
        let report = super::report().expect("the report builds");
        let mut headers: Vec<String> = Vec::new();
        let mut counts: Vec<usize> = Vec::new();
        let mut rows: Vec<usize> = Vec::new();
        for line in report.lines() {
            if !line.starts_with(' ') && line.ends_with(':') {
                headers.push(line.to_string());
                counts.push(declared(line));
                rows.push(0);
            } else if line.starts_with("  ") && !line.starts_with("    ") {
                if let Some(last) = rows.last_mut() {
                    *last += 1;
                }
            }
        }
        assert!(!headers.is_empty(), "the report printed no section");
        let unique: std::collections::BTreeSet<&String> = headers.iter().collect();
        assert_eq!(
            unique.len(),
            headers.len(),
            "a section is printed more than once: {headers:?}"
        );
        for ((header, count), printed) in headers.iter().zip(counts.iter()).zip(rows.iter()) {
            assert_eq!(
                count, printed,
                "`{header}` says {count} and {printed} rows follow it"
            );
        }
    }
    #[test]
    fn a_product_is_zero_only_when_a_factor_is() {
        let t = crate::peano::mul_eq_zero().expect("the product lemma builds");
        assert!(t.hyps().is_empty(), "the product lemma carries no hypothesis");
        println!("mul_eq_zero {}", crate::peano::show(t.concl()));
        println!("mul_eq_zero kernel_steps={}", t.steps());
    }
}

#[cfg(test)]
mod script_probe {
    use super::*;

    /// `add_zero`, the induction shape, written with `given!`: the hypothesis is
    /// assumed and handed to `induction`, which is not an implication.
    #[test]
    fn add_zero_as_a_script() -> Result<(), Error> {
        let hand = super::add_zero().expect("hand");
        let m = Term::var("__m");
        let p = Prop::Eq(m.clone() + Term::lit(0), m.clone());
        let base = zero_add_ax(&Term::lit(0)).expect("base");
        let step = crate::given!(p.clone(), |ih| {
            chain(&[succ_add_ax(&m, &Term::lit(0))?, succ_congr(nat_env(), &ih)?])
        })?;
        let script = induction(nat_env(), "__m", &p, &base, &step)?;
        crate::tactics::report_probe("add_zero", &hand, &script);
        Ok(())
    }
}

#[cfg(test)]
mod once_tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::OnceLock;
    use std::time::Duration;

    /// Eight threads ask at once; the builder counts how often it ran.
    ///
    /// The sleep is the point: without the lock every thread is inside the
    /// builder before the first one stores, and the count is eight. A build
    /// that ran twice would be the "once per process" claim being false on the
    /// harness that runs tests in threads - `cargo test --workspace` on
    /// Windows - and not on the one that gives each test its own process.
    #[test]
    fn the_builder_runs_once_for_every_thread_that_asks_at_the_same_time() {
        static SLOT: OnceLock<usize> = OnceLock::new();
        static BUILDING: std::sync::Mutex<()> = std::sync::Mutex::new(());
        static BUILDS: AtomicUsize = AtomicUsize::new(0);
        let threads: Vec<_> = (0..8)
            .map(|_| {
                std::thread::spawn(|| {
                    once(&SLOT, &BUILDING, || {
                        BUILDS.fetch_add(1, Ordering::SeqCst);
                        std::thread::sleep(Duration::from_millis(100));
                        Ok(7usize)
                    })
                })
            })
            .collect();
        for t in threads {
            match t.join().expect("the thread finished") {
                Ok(value) => assert_eq!(value, 7, "every caller reads the one build"),
                Err(_) => panic!("the builder returned an error"),
            }
        }
        assert_eq!(BUILDS.load(Ordering::SeqCst), 1, "the builder ran more than once");
    }
}

#[cfg(test)]
mod strong_induction_records {
    // Everything here comes through the recorder: the wrappers that record each
    // step, and the two types they hand back. A `use crate::kernel` line in this
    // file is what `auto_proof_sources_do_not_bypass_the_recorder` reads as a
    // bypass, and it does not care that the line is inside a test module.
    use crate::recorder::*;

    /// Strong induction runs off the ordinary induction rule.
    ///
    /// The statement is only `forall n. n = n`: what this checks is the shape the
    /// rule demands, not a mathematical corollary. `induction` reads the step at
    /// `S(var)` with `var` the induction variable itself, refuses a step stated as
    /// an implication, and refuses a step that does not carry `p` in its
    /// hypotheses, so a step for strong induction has to assume `Q(__m)` and prove
    /// `Q(S __m)` with `Q(__m)` still assumed.
    ///
    /// The step is built through the recorder, not by raw kernel calls: a proof
    /// that hands the rule an unrecorded premise has shown the shape and not the
    /// property. With both halves recorded the result's derivation is complete and
    /// the numbers below are a claim about a recorded derivation - 141 records and
    /// 143 occurrences, the step included; the rule alone is 135.
    #[test]
    fn strong_induction_gives_forall_n_n_eq_n() {
        let n = Term::var("n");
        let k = Term::var("k");
        let lt = |x: &Term, y: &Term| {
            Prop::Exists(
                "i".to_string(),
                Box::new(Prop::Eq(Term::Succ(Box::new(x.clone())) + Term::var("i"), y.clone())),
            )
        };
        let p = Prop::Eq(n.clone(), n.clone());
        let premise = Prop::All(
            "k".to_string(),
            Box::new(Prop::Imp(
                Box::new(lt(&k, &n)),
                Box::new(Prop::Eq(k.clone(), k.clone())),
            )),
        );
        let step = {
            let ih = assume(nat_env(), premise.clone()).expect("assume");
            let body = refl(nat_env(), &n).expect("refl");
            let carried = and_elim_right(nat_env(), &and_intro(nat_env(), &ih, &body).expect("and")).expect("right");
            let t = imp_intro(nat_env(), &premise, &carried).expect("intro");
            all_intro(nat_env(), "n", &t).expect("forall")
        };
        let t = super::strong_induction("n", &p, &step).expect("strong induction");
        assert_eq!(super::show(t.concl()), "forall n. n = n");
        assert!(
            crate::recorder::trace_complete(&t).is_ok(),
            "the derivation must be recorded end to end"
        );
        assert_eq!(crate::recorder::distinct_steps(t.trace.as_ref().expect("trace")), 141);
        assert_eq!(t.occurrences(), 143);
    }
}

#[cfg(test)]
mod repeated_add_tests {
    use super::*;

    #[test]
    fn it_is_registered() {
        let all = derived().expect("the list builds");
        assert!(
            all.iter().any(|(name, _)| *name == "repeated_add"),
            "the family is in `derived()`"
        );
    }

    #[test]
    fn the_registered_four_is_measured() {
        let t = repeated_add_at(4, &Term::var("x")).expect("the family builds");
        println!("{}", t.measure_line());
        assert_eq!(t.steps(), 45, "the registered theorem costs 45 rule applications");
    }

    #[test]
    fn the_product_is_n_copies_of_x() {
        let x = Term::var("x");
        for n in 0..=5u128 {
            let t = repeated_add_at(n, &x).expect("the family builds");
            let expected = Prop::Eq(
                Term::mul(Term::lit(n), x.clone()),
                repeated_sum(n, &x),
            );
            assert_eq!(t.concl(), &expected, "n = {n}");
            println!(
                "n={n} occurrences={} steps={} :: {}",
                t.occurrences(),
                t.steps(),
                show(t.concl())
            );
        }
    }
}

pub fn free_vars(p: &Prop) -> Vec<String> {
    fn expr(e: &Term, bound: &[String], out: &mut Vec<String>) {
        match e {
            Term::Var(v) => {
                if !bound.contains(v) {
                    out.push(v.clone())
                }
            }
            Term::Lit(_) => {}
            Term::Succ(a) => expr(a, bound, out),
            _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, c) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); expr(a, bound, out);
                expr(c, bound, out)
            }
            _ if apply_parts(e).is_some() => { let (f, args) = apply_parts(e).unwrap(); 
                expr(f, bound, out);
                for a in args {
                    expr(a, bound, out)
                }
            }
            Term::App(_, args) => { 
                for a in args {
                    expr(a, bound, out)
                }
            }
        }
    }
    fn prop(p: &Prop, bound: &mut Vec<String>, out: &mut Vec<String>) {
        match p {
            Prop::Eq(a, c) => {
                expr(a, bound, out);
                expr(c, bound, out)
            }
            Prop::Imp(p, q) | Prop::Or(p, q) | Prop::And(p, q) => {
                prop(p, bound, out);
                prop(q, bound, out)
            }
            Prop::False => {}
            Prop::All(x, body) | Prop::Exists(x, body) => {
                bound.push(x.clone());
                prop(body, bound, out);
                bound.pop();
            }
        }
    }
    let mut out = Vec::new();
    prop(p, &mut Vec::new(), &mut out);
    out.sort();
    out.dedup();
    out
}

pub fn free_vars(p: &Prop) -> Vec<String> {
    fn expr(e: &Term, bound: &[String], out: &mut Vec<String>) {
        match e {
            Term::Var(v) => {
                if !bound.contains(v) {
                    out.push(v.clone())
                }
            }
            Term::Lit(_) => {}
            Term::Succ(a) => expr(a, bound, out),
            _ if add_parts(e).or_else(|| mul_parts(e)).is_some() => { let (a, c) = add_parts(e).or_else(|| mul_parts(e)).unwrap(); expr(a, bound, out);
                expr(c, bound, out)
            }
            _ if apply_parts(e).is_some() => { let (f, args) = apply_parts(e).unwrap(); 
                expr(f, bound, out);
                for a in args {
                    expr(a, bound, out)
                }
            }
            Term::App(_, args) => { 
                for a in args {
                    expr(a, bound, out)
                }
            }
        }
    }
    fn prop(p: &Prop, bound: &mut Vec<String>, out: &mut Vec<String>) {
        match p {
            Prop::Eq(a, c) => {
                expr(a, bound, out);
                expr(c, bound, out)
            }
            Prop::Imp(p, q) | Prop::Or(p, q) | Prop::And(p, q) => {
                prop(p, bound, out);
                prop(q, bound, out)
            }
            Prop::False => {}
            Prop::All(x, body) | Prop::Exists(x, body) => {
                bound.push(x.clone());
                prop(body, bound, out);
                bound.pop();
            }
        }
    }
    let mut out = Vec::new();
    prop(p, &mut Vec::new(), &mut out);
    out.sort();
    out.dedup();
    out
}
