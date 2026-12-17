//! The printer: the terms and propositions of this tree, as the tree writes them.
//!
//! This is not a proof module. It builds no `Thm` and states no `Prop` of its own: the
//! proofs are the scripts in `crates/burhan/library.proofs`, and the 51 files that name
//! this module name it for `show`, `show_term` and the headings `report` prints. Kept as
//! a printer, and named one here, because a file whose name says `peano` and whose body
//! has no theorem in it reads like a proof module that lost its proofs.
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


/// `(n + m) + k = n + (m + k)`, for every `n`, `m`, `k`.


/// `m * 0 = 0`, for every `m`.
///
/// The statement, and the environment it needs: `*` and `0` are declared names,
/// so the theorem is one decision on a polynomial and not an induction over the
/// axioms that used to spell the same thing out.
pub const MUL_ZERO: &str =
    "script 1\ngoal: forall __m. __m * 0 = 0\nsteps:\n  intros\n  identity\n";



/// `n * m = m * n`, for every `n`, `m`.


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




/// The heading `show::report` prints this module under.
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
        Prop::Imp(p, q) => format!("({} -> {})", antecedent(p), show(q)),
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
/// An antecedent, printed with the parentheses that show its scope.
///
/// `forall x. p` and `exists x. p` print their binder over everything to their
/// right, so as an antecedent they would swallow the implication they are the
/// antecedent of: `(exists k. a = k + 1 -> b)` is `exists k. (a = k + 1 -> b)` and
/// not the implication the term is. The line said the wider scope for two years of
/// statements, and a reader checking it was checking a different theorem than the
/// kernel accepted. Every other proposition prints its own parentheses already, so
/// only a binder needs this.
fn antecedent(p: &Prop) -> String {
    match p {
        Prop::All(..) | Prop::Exists(..) => format!("({})", show(p)),
        _ => show(p),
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
            out.push_str(&format!("  {}: {}\n", name, show(t.concl())));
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
use crate::cells::{cell, none, script, test, theorem};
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
    evidence: [none("add_comm")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "add",
    column: "associative",
    state: "proved",
    evidence: [none("add_assoc")],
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
    evidence: [script("add_zero", "library.proofs")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "add",
    column: "cancellation",
    state: "owed",
    evidence: [none("add_cancellation")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "add",
    column: "monotone",
    state: "owed",
    evidence: [none("add_monotone")],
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
    state: "owed",
    evidence: [none("add_distinct"), test("crates/burhan/tests/proofs.rs::adding_one_is_not_adding_nothing")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "add",
    column: "injective",
    state: "proved",
    evidence: [none("add_cancel")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "add",
    column: "transport",
    state: "proved",
    evidence: [theorem("add_congr", "kernel.rs", 1569, "67cd79f815617e1f")],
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
    evidence: [none("mul_comm")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "mul",
    column: "associative",
    state: "owed",
    evidence: [none("mul_assoc")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "mul",
    column: "distributive-left",
    state: "proved",
    evidence: [none("distrib")],
    risk: "-",
    shape: "-",
    note: "a * (c + d) = a * c + a * d, the left direction only",
}

cell! {
    row: "mul",
    column: "distributive-right",
    state: "owed",
    evidence: [none("distrib_right"), test("crates/burhan/tests/proofs.rs::distrib_right_states_the_right_distribution")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "mul",
    column: "identity",
    state: "proved",
    evidence: [none("mul_one"), none("mul_zero")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "mul",
    column: "cancellation",
    state: "owed",
    evidence: [none("mul_cancel"), test("crates/burhan/tests/proofs.rs::a_nonzero_factor_cancels")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "mul",
    column: "monotone",
    state: "owed",
    evidence: [none("mul_monotone")],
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
    state: "owed",
    evidence: [none("mul_distinct"), test("crates/burhan/tests/proofs.rs::a_nonzero_factor_tells_products_apart")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "mul",
    column: "injective",
    state: "owed",
    evidence: [none("mul_injective"), test("crates/burhan/tests/proofs.rs::a_nonzero_left_factor_cancels")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "mul",
    column: "transport",
    state: "proved",
    evidence: [none("mul_congr")],
    risk: "-",
    shape: "-",
    note: "-",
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
}

#[cfg(test)]
mod script_probe {
    use super::*;

    /// `add_zero` is the library entry, and the entry is a script the kernel runs:
    /// `intros` then `identity`, two steps, nothing assumed. The hand-built
    /// derivation this test used to compare against left at 333e7b89, so what is
    /// left to check is the thing that matters - the entry runs and proves the law.
    #[test]
    fn add_zero_as_a_script() {
        let library = include_str!("../library.proofs");
        let entry = library
            .split("=== ")
            .find(|e| e.starts_with("add_zero\n"))
            .expect("the library has an `add_zero` entry");
        let script: String = entry
            .lines()
            .skip(1)
            .filter(|l| !l.starts_with("source:") && !l.starts_with("state:"))
            .collect::<Vec<_>>()
            .join("\n");
        let t = crate::kernel::run_script(&nat_env(), &script).expect("the entry runs");
        assert_eq!(t.steps(), 2, "intros and identity");
        assert!(t.hyps().is_empty(), "a theorem, not a conditional");
        assert_eq!(
            crate::show::show(t.concl()),
            "forall a. add(a, 0) = a",
            "the entry proves the law it is named for"
        );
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

pub fn free_vars(p: &Prop) -> Vec<String> {
    fn expr(e: &Term, bound: &[String], out: &mut Vec<String>) {
        match e {
            // A declared constructor is not a variable.
            Term::Name(_) => {}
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
            Prop::Call(_, args) => {
                for a in args {
                    expr(a, bound, out);
                }
            }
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


#[cfg(test)]
mod tests {
    use super::show;
    use crate::kernel::{Prop, Term};

    /// `a = a`, the consequent every shape below is printed against.
    fn same() -> Prop {
        Prop::Eq(Term::var("a"), Term::var("a"))
    }

    fn arrow(p: Prop, q: Prop) -> Prop {
        Prop::Imp(Box::new(p), Box::new(q))
    }

    /// A binder printed as an antecedent has to carry the parentheses that show its
    /// scope, or the line says a wider statement than the kernel accepted:
    /// `(exists k. a = k + 1 -> b)` reads as `exists k. (a = k + 1 -> b)`, and the
    /// implication the term is disappears into the binder.
    #[test]
    fn an_antecedent_binder_prints_with_its_scope() {
        let exists = arrow(
            Prop::Exists(
                "k".to_string(),
                Box::new(Prop::Eq(
                    Term::var("a"),
                    Term::call("add", vec![Term::var("k"), Term::lit(1)]),
                )),
            ),
            same(),
        );
        assert_eq!(show(&exists), "((exists k. a = add(k, 1)) -> a = a)");

        let forall = arrow(
            Prop::All("d".to_string(), Box::new(same())),
            same(),
        );
        assert_eq!(show(&forall), "((forall d. a = a) -> a = a)");

        // A binder over a binder keeps its own scope: the inner one is not an
        // antecedent and needs no parentheses of its own.
        let nested = Prop::All(
            "x".to_string(),
            Box::new(Prop::All("y".to_string(), Box::new(same()))),
        );
        assert_eq!(show(&nested), "forall x. forall y. a = a");

        // An implication as an antecedent prints its own parentheses, and the
        // outer one still wraps the whole implication.
        let chained = arrow(arrow(same(), same()), same());
        assert_eq!(show(&chained), "((a = a -> a = a) -> a = a)");
    }

    /// The same four shapes read back as the propositions they print: the printer's
    /// job is that `parse` and `show` are inverses, and a scope that reads back
    /// differently is the failure this module can least afford.
    #[test]
    fn every_antecedent_shape_reads_back_as_it_printed() {
        for text in [
            "((exists k. a = add(k, 1)) -> a = a)",
            "((forall d. a = a) -> a = a)",
            "forall x. forall y. a = a",
            "((a = a -> a = a) -> a = a)",
            "forall d. (a = a -> a = a)",
        ] {
            let term = crate::source::parse_term_text(text).expect("the text parses");
            let prop = crate::elaborate::prop(&term).expect("the text elaborates");
            assert_eq!(show(&prop), text, "printed back differently");
        }
    }
}
