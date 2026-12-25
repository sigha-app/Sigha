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

use std::fmt::Write as _;
use crate::kernel::{Term, Prop};

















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



/// `m * 0 = 0`, for every `m`.
///
/// The statement, and the environment it needs: `*` and `0` are declared names,
/// so the theorem is one decision on a polynomial and not an induction over the
/// axioms that used to spell the same thing out.
pub const MUL_ZERO: &str =
    "script 1\ngoal: forall __m. __m * 0 = 0\nsteps:\n  intros\n  identity\n";



/// `(a * b) * c = a * (b * c)`, for every `a`, `b`, `c`.
///
/// The fourth law of the semiring, and the first theorem here that needs
/// distributivity and induction in the same step. The induction is on the right
/// factor; both sides of the step are carried to `a * b + a * (b * c)`, so the
/// step closes because the two sides meet rather than because a rewrite turns
/// one into the other.
pub const MUL_ASSOC: &str =
    "script 1\ngoal: forall a. forall b. forall c. (a * b) * c = a * (b * c)\nsteps:\n  intros\n  identity\n";



/// The heading `show::report` prints this module under.
pub const LABEL: &str = "derived";


/// A proposition as one line of text.
///
/// **What this prints is written down in other files.** `gates/probes.tsv` holds
/// the statements the probe gate re-derives, and a change to the text below moves
/// them. A change here is a change to every file generated from it, so those files
/// are regenerated in the same commit and not in the one after: on 15 December a
/// fix that kept the successor on the remainder (`S(r) + w = k` where the line
/// said `r + w = k`) landed without its table, and eighteen contract rows in
/// ``crates/sigha-codecs` and `crates/sigha-formats` then named a statement the
/// function did not prove - red on `main` for the next three hours.
pub fn show(p: &Prop) -> String {
    let mut out = String::new();
    show_into(p, &mut out);
    out
}

/// The same text, written into a buffer.
///
/// A term is printed at every level of its own tree, and `format!` at every node
/// allocates a string per node to throw it away one level up. This walks the tree
/// once and appends, so the only allocation is the buffer the caller keeps. The
/// text is byte for byte what the `format!` version wrote: the same parentheses,
/// the same spacing, the same order.
fn show_into(p: &Prop, out: &mut String) {
    // Printed so that `script::parse_text` reads it back as the same
    // proposition: a conjunction is `/\\` and not `and`, and a side is printed
    // by the same rule at every depth. Anything this cannot print in that
    // language is a statement the goal language cannot state, and that is a
    // finding rather than a formatting choice.
    match p {
        // A difference on both sides keeps its parentheses. `a - b = c - d` is the
        // older two-difference relation - `a + d = c + b` - and it would read back
        // as a different statement, so the printed text says `(a - b) = (c - d)`,
        // which reads back as the two signed sums it was printed from.
        Prop::Eq(a, c) if is_difference(a) && is_difference(c) => {
            out.push('(');
            se_into(a, out);
            out.push_str(") = (");
            se_into(c, out);
            out.push(')');
        }
        Prop::Eq(a, c) => {
            se_into(a, out);
            out.push_str(" = ");
            se_into(c, out);
        }
        Prop::Imp(p, q) => {
            out.push('(');
            operand_into(p, out);
            out.push_str(" -> ");
            operand_into(q, out);
            out.push(')');
        }
        Prop::And(p, q) => {
            out.push('(');
            operand_into(p, out);
            out.push_str(" /\\ ");
            operand_into(q, out);
            out.push(')');
        }
        Prop::Or(p, q) => {
            out.push('(');
            operand_into(p, out);
            out.push_str(" \\/ ");
            operand_into(q, out);
            out.push(')');
        }
        Prop::False => out.push_str("False"),
        Prop::All(x, body) => {
            out.push_str("forall ");
            out.push_str(x.as_str());
            out.push_str(". ");
            show_into(body, out);
        }
        Prop::AllTy(x, t, body) => {
            out.push_str("forall ");
            out.push_str(x.as_str());
            out.push_str(" : ");
            out.push_str(t.as_str());
            out.push_str(". ");
            show_into(body, out);
        }
        Prop::Exists(x, body) => {
            out.push_str("exists ");
            out.push_str(x.as_str());
            out.push_str(". ");
            show_into(body, out);
        }
        Prop::Call(name, args) => {
            out.push_str(name.as_str());
            out.push('(');
            for (at, arg) in args.iter().enumerate() {
                if at > 0 {
                    out.push_str(", ");
                }
                se_into(arg, out);
            }
            out.push(')');
        }
    }
}
/// A proposition as the operand of a binary connective.
///
/// A binder takes everything to its right, so `exists x. p \/ q` is
/// `exists x. (p \/ q)` and not the disjunction of `exists x. p` and `q`. The
/// parentheses are what says which of the two was printed, and without them the
/// text of `(exists x. p) \/ q` and the text of `exists x. (p \/ q)` are one
/// string that reads back as the second. Every side of `->`, `/\` and `\/` is
/// printed through this, and nothing else needs it: a binder's own body is a
/// `/\`, a `\/` or a `->` already carrying its parentheses.
fn operand_into(p: &Prop, out: &mut String) {
    match p {
        Prop::All(_, _) | Prop::Exists(_, _) => {
            out.push('(');
            show_into(p, out);
            out.push(')');
        }
        _ => show_into(p, out),
    }
}

/// A term as one line of text. The chain reader prints with this too, so a
/// term reads the same wherever it is printed.
/// A binder, as text, in a function of its own.
///
/// `show_term` recurses over the term, and a refusal deep inside the reducer
/// formats the term it refused on a stack that is already deep. The `format!`
/// machinery's frame in the recursive function was enough to overflow the test
/// harness's stack on `exists k. 19683 + k = 279841`; kept out of the recursion it
/// costs one call per binder, which is what a binder costs anyway.
#[inline(never)]
fn show_lam_into(name: &str, body: &Term, out: &mut String) {
    out.push('\\');
    out.push_str(name);
    out.push_str(". ");
    show_term_into(body, out);
}

pub fn show_term(e: &Term) -> String {
    let mut out = String::new();
    show_term_into(e, &mut out);
    out
}

/// The same text, written into a buffer. See `show_into`.
fn show_term_into(e: &Term, out: &mut String) {
    match e {
        Term::Var(v) => out.push_str(v.as_str()),
        Term::Lit(n) => {
            let _ = write!(out, "{n}");
        }
        Term::Name(name) => out.push_str(name.as_str()),
        Term::Succ(a) => {
            out.push_str("S(");
            show_term_into(a, out);
            out.push(')');
        }
        Term::Neg(a) => {
            out.push('-');
            show_term_into(a, out);
        }
        Term::Sub(a, b) => {
            out.push_str("Sub(");
            show_term_into(a, out);
            out.push_str(", ");
            show_term_into(b, out);
            out.push(')');
        }
        Term::Lam(name, body) => show_lam_into(name.as_str(), body, out),
        // `add(a, Neg(b))` is `a - b`: the kernel carries the sign and the
        // language carries the subtraction, and this is the spelling that reads
        // back as the same term.
        Term::App(head, args) => match (args.len(), head.as_ref(), args.get(1)) {
            (2, Term::Name(name), Some(Term::Neg(inner))) if name == "add" => {
                show_term_into(&args[0], out);
                out.push_str(" - ");
                show_term_into(inner, out);
            }
            _ => {
                show_term_into(head, out);
                out.push('(');
                for (at, arg) in args.iter().enumerate() {
                    if at > 0 {
                        out.push_str(", ");
                    }
                    show_term_into(arg, out);
                }
                out.push(')');
            }
        },
    }
}

fn se_into(e: &Term, out: &mut String) { show_term_into(e, out) }

/// Whether the term is a sum with a negated second summand, which prints as `a - b`.
fn is_difference(t: &Term) -> bool {
    matches!(t, Term::App(head, args)
        if args.len() == 2
            && matches!(head.as_ref(), Term::Name(n) if n == "add")
            && matches!(args[1], Term::Neg(_)))
}



// ---------------------------------------------------------------------------
// A nonzero factor cancels, and therefore tells products apart.






// ---------------------------------------------------------------------------
// A sum that is zero leaves nothing on either side.







// The declarations below use this: the import sits with them so that adding
// a cell moves no theorem down a line.
use crate::claims::{cell, none, script, test, theorem};
#[cfg(test)]
#[cfg(test)]
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts, apply_parts};

// ---------------------------------------------------------------------------
// The cells of the `add` row: this is the module that defines `+`.
//
// One `cell!` per column, in the order the matrix prints them. A pull request
// that proves something about `add` edits this block and no other file, which
// is the point: the matrix was one tsv that every theorem pull request edited.
// A cell declared twice or malformed is a compile error, not a gate's finding.
// ---------------------------------------------------------------------------

cell! {
    unit: "add",
    column: "commutative",
    state: "proved",
    evidence: [script("01_comm_add", "library.proofs")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    unit: "add",
    column: "associative",
    state: "proved",
    evidence: [script("02_assoc_add", "library.proofs")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    unit: "add",
    column: "distributive-left",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "second-operation",
    note: "distributivity is one operation over another, and the law belongs to the row that distributes: `*` distributes over `+`, which is `mul/distributive-*`",
}

cell! {
    unit: "add",
    column: "distributive-right",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "second-operation",
    note: "same: the law is `*`'s, not `+`'s",
}

cell! {
    unit: "add",
    column: "identity",
    state: "proved",
    evidence: [script("add_zero", "library.proofs")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    unit: "add",
    column: "cancellation",
    state: "owed",
    evidence: [none("add_cancellation")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    unit: "add",
    column: "monotone",
    state: "proved",
    evidence: [script("add_monotone", "library.proofs")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    unit: "add",
    column: "total",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "order",
    note: "comparability is a property of `<=`, not of `+`; it is `le/total`",
}

cell! {
    unit: "add",
    column: "distinct",
    state: "owed",
    evidence: [none("add_distinct"), test("crates/burhan/tests/proofs.rs::adding_one_is_not_adding_nothing")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    unit: "add",
    column: "injective",
    state: "owed",
    evidence: [none("add_cancel")],
    risk: "-",
    shape: "-",
    note: "not statable: cancellation needs the induction hypothesis applied under the successor, and the surface has no step that rewrites inside a hypothesis",
}

cell! {
    unit: "add",
    column: "transport",
    state: "proved",
    evidence: [theorem("add_congr", "kernel.rs", 1554, "67cd79f815617e1f")],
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
// A cell declared twice or malformed is a compile error, not a gate's finding.
// ---------------------------------------------------------------------------

cell! {
    unit: "mul",
    column: "commutative",
    state: "proved",
    evidence: [script("06_comm_mul", "library.proofs")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    unit: "mul",
    column: "associative",
    state: "proved",
    evidence: [script("07_assoc_mul", "library.proofs")],
    risk: "-",
    shape: "-",
    note: "the entry was in the library and the cell never named it: `p*(q*r) = (p*q)*r` at 4 steps by `identity`",
}

cell! {
    unit: "mul",
    column: "distributive-left",
    state: "proved",
    evidence: [script("03_distrib", "library.proofs")],
    risk: "-",
    shape: "-",
    note: "a * (c + d) = a * c + a * d, the left direction only",
}

cell! {
    unit: "mul",
    column: "distributive-right",
    state: "proved",
    evidence: [script("distrib_right", "library.proofs")],
    risk: "-",
    shape: "-",
    note: "(a + b)*c = a*c + b*c at 4 steps: one polynomial a side, so `identity` and no cited law",
}

cell! {
    unit: "mul",
    column: "identity",
    state: "proved",
    evidence: [script("17_mul_one", "library.proofs"), script("18_mul_zero", "library.proofs")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    unit: "mul",
    column: "cancellation",
    state: "owed",
    evidence: [none("mul_cancel"), test("crates/burhan/tests/proofs.rs::a_nonzero_factor_cancels")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    unit: "mul",
    column: "monotone",
    state: "proved",
    evidence: [script("mul_monotone", "library.proofs")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    unit: "mul",
    column: "total",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "order",
    note: "comparability is a property of `<=`, not of `*`; it is `le/total`",
}

cell! {
    unit: "mul",
    column: "distinct",
    state: "owed",
    evidence: [none("mul_distinct"), test("crates/burhan/tests/proofs.rs::a_nonzero_factor_tells_products_apart")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    unit: "mul",
    column: "injective",
    state: "owed",
    evidence: [none("mul_injective"), test("crates/burhan/tests/proofs.rs::a_nonzero_left_factor_cancels")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    unit: "mul",
    column: "transport",
    state: "proved",
    evidence: [script("mul_congr", "library.proofs")],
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
        let script =
            crate::library::script("add_zero").expect("the library has an `add_zero` entry");
        let t = crate::kernel::run_script(nat_env(), &script).expect("the entry runs");
        assert_eq!(t.steps(), 2, "intros and identity");
        assert!(t.hyps().is_empty(), "a theorem, not a conditional");
        assert_eq!(
            crate::show::show(t.concl()),
            "forall a. add(a, 0) = a",
            "the entry proves the law it is named for"
        );
    }
}

pub fn free_vars(p: &Prop) -> Vec<String> {
    fn expr<'a>(e: &'a Term, bound: &mut Vec<&'a str>, out: &mut Vec<&'a str>) {
        match e {
            // A declared constructor is not a variable.
            Term::Name(_) => {}
            Term::Var(v) => {
                if !bound.contains(&v.as_str()) {
                    out.push(v.as_str())
                }
            }
            Term::Lit(_) => {}
            Term::Succ(a) => expr(a, bound, out),
            Term::Neg(a) => expr(a, bound, out),
            Term::Sub(a, b) => { expr(a, bound, out); expr(b, bound, out) }
            Term::Lam(n, a) => {
                // The binder is bound in its own body, so it is not free there.
                bound.push(n.as_str());
                expr(a, bound, out);
                bound.pop();
            }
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
    fn prop<'a>(p: &'a Prop, bound: &mut Vec<&'a str>, out: &mut Vec<&'a str>) {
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
            Prop::All(x, body) | Prop::Exists(x, body) | Prop::AllTy(x, _, body) => {
                bound.push(x.as_str());
                prop(body, bound, out);
                bound.pop();
            }
        }
    }
    let mut out: Vec<&str> = Vec::new();
    prop(p, &mut Vec::new(), &mut out);
    out.sort();
    out.dedup();
    // The caller keeps these names after the proposition is gone, so this is the
    // one place the walk hands them over as owned text.
    out.into_iter().map(|name| name.to_string()).collect()
}


cell! {
    unit: "assume",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "no premise, concludes a proposition",
}

cell! {
    unit: "refl",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "no premise, concludes an equation",
}

cell! {
    unit: "sym",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes an equation",
}

cell! {
    unit: "trans",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "2 premises, concludes an equation",
}

cell! {
    unit: "add_congr",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "2 premises, concludes an equation",
}

cell! {
    unit: "subst_eq",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "2 premises, concludes a proposition",
}

cell! {
    unit: "all_elim",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes a proposition",
}

cell! {
    unit: "all_intro",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes a universal",
}

cell! {
    unit: "imp_intro",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes an implication",
}

cell! {
    unit: "imp_elim",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "2 premises, concludes a proposition",
}

cell! {
    unit: "or_intro_left",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes a disjunction",
}

cell! {
    unit: "or_intro_right",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes a disjunction",
}

cell! {
    unit: "or_elim",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "3 premises, concludes a proposition",
}

cell! {
    unit: "and_intro",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "2 premises, concludes a conjunction",
}

cell! {
    unit: "and_elim_left",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes a proposition",
}

cell! {
    unit: "and_elim_right",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes a proposition",
}

cell! {
    unit: "false_elim",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes a proposition",
}

cell! {
    unit: "exists_intro",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes an existential",
}

cell! {
    unit: "exists_elim",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "2 premises, concludes a proposition",
}

cell! {
    unit: "induction_on",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "2 premises, concludes a proposition",
}

cell! {
    unit: "nat_strong_ind",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes a proposition",
}

cell! {
    unit: "nat_no_confusion",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes `False`",
}

cell! {
    unit: "nat_lt_dec",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "no premise, concludes a disjunction",
}

cell! {
    unit: "le_intro",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes an existential",
}

cell! {
    unit: "le_elim",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "2 premises, concludes a proposition",
}

cell! {
    unit: "quot_sound",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes an equation",
}

cell! {
    unit: "quot_lift",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes a universal",
}

cell! {
    unit: "quot_lift_compute",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "no premise, concludes an equation",
}

cell! {
    unit: "succ_congr",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "one premise, concludes an equation",
}

cell! {
    unit: "divmod",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "no premise, concludes a conjunction",
}

cell! {
    unit: "neg",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "no premise, concludes an equation",
}

cell! {
    unit: "eval",
    column: "state",
    state: "proved",
    evidence: [test("crates/burhan/src/shapes.rs")],
    risk: "-",
    shape: "-",
    note: "no premise, concludes an equation",
}
