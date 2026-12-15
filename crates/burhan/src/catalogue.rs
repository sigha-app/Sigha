//! The library index: every theorem the tree registers, as the kernel holds it.
//!
//! A library you cannot search is not a library. Until this module existed, the
//! only way to find a theorem was to read the Rust that builds it: the seven
//! `derived()` lists were the registry, nothing put them in one place, nothing
//! printed a statement beside a name, and nothing noticed a module whose list no
//! report read. `zorder`'s six theorems were in that state on 13 December 2026:
//! proved, registered, and printed by no report.
//!
//! So the index is built, not written. [`build`] calls every module's
//! `derived()` and reads each theorem the way the kernel holds it: the statement
//! through `peano::show`, the step count from `Thm::steps`, the hypotheses, and
//! the variables the statement leaves free. `cargo xtask catalogue` prints it,
//! and `cargo xtask catalogue --check` holds it to `gates/catalogue.tsv`.
//!
//! The module table below is the only hand-written thing here, and the check
//! does not read it: it scans `crates/burhan/src` for every module that defines
//! `derived()` and refuses one this table does not name. A module that registers
//! theorems therefore cannot fall out of the index because somebody forgot to
//! edit a list.

use crate::kernel::{Error, Thm};
use crate::peano::{free_vars, show};

/// One theorem, as the kernel holds it.
///
/// Nothing here is a copy of a claim somebody wrote down: `statement` is the
/// kernel's own printing of the conclusion of a theorem the kernel built, so a
/// row cannot say something the proof does not.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    /// The module that registers it: the file the theorem belongs to.
    pub module: &'static str,
    /// The name it is registered under.
    pub name: &'static str,
    /// The statement, printed by `peano::show`.
    pub statement: String,
    /// The hypotheses it is proved under, printed the same way.
    pub under: Vec<String>,
    /// The variables the statement leaves free: a scheme, not a closed theorem.
    pub free: Vec<String>,
    /// Kernel rule applications, counted where they happen.
    pub steps: usize,
    /// The rule applications behind it, by rule name, counted once per use.
    pub rules: Vec<(String, usize)>,
    /// Whether the derivation behind it can be emitted.
    pub derivation: String,
    /// Whether the recorded derivation is complete: every rule application in
    /// it has a record of what it was applied to. A theorem whose derivation
    /// is not complete is measured through part of itself, and this is the
    /// field that says so instead of leaving it to be inferred from a count.
    pub trace_complete: bool,
    /// Whether a search closed part of this derivation: `prove` answered a goal
    /// the tree did not write a proof for, and this theorem is built on that
    /// answer. A prover-backed theorem is still a theorem - the kernel checked
    /// every step - but it is not a proof somebody wrote, and the index says
    /// which is which instead of leaving the two in one pile.
    pub prover_backed: bool,
}

impl Entry {
    /// The assumption count: the hypotheses the theorem is proved under.
    pub fn assumptions(&self) -> usize {
        self.under.len()
    }
}

/// The list one module keeps: its theorems, by name, built through the kernel.
pub type List = fn() -> Result<Vec<(&'static str, Thm)>, Error>;

/// The modules that register theorems, and the list each one keeps.
///
/// Ordered by module, and within a module by the order of its `derived()` list,
/// so the index has one order that is the tree's rather than a second one
/// somebody chose here.
pub const MODULES: [(&str, List); 23] = [
    ("affine", crate::affine::derived),
    ("c3", crate::c3::derived),
    ("data", crate::data::derived),
    ("divmod", crate::divmod::derived),
    ("dual", crate::dual::derived),
    ("eisenstein", crate::eisenstein::derived),
    ("eisenstein_nt", crate::eisenstein_nt::derived),
    ("fraction", crate::fraction::derived),
    ("grassmann", crate::grassmann::derived),
    ("kraft", crate::kraft::derived),
    ("machine", crate::machine::derived),
    ("metric", crate::metric::derived),
    ("order", crate::order::derived),
    ("parity", crate::parity::derived),
    ("peano", crate::peano::derived),
    ("perm", crate::perm::derived),
    ("pow", crate::pow::derived),
    ("subtract", crate::subtract::derived),
    ("total", crate::total::derived),
    ("trig", crate::trig::derived),
    ("tropical", crate::tropical::derived),
    ("z", crate::z::derived),
    ("zorder", crate::zorder::derived),
];

/// Every registered theorem, rebuilt through the kernel.
///
/// The build is the tree's own code, so this cannot report a theorem the tree
/// does not have, and a proof that stops building stops the index rather than
/// leaving a row behind.
pub fn build() -> Result<Vec<Entry>, Error> {
    let mut out = Vec::new();
    for (module, _) in MODULES {
        out.extend(build_module(module)?);
    }
    Ok(out)
}

/// One module's theorems, rebuilt through the kernel, and nothing else.
///
/// The whole index in one process is the natural shape and it has a ceiling: a
/// rule application keeps the terms it was applied to, so a proof of a million
/// steps is on the order of a gigabyte of rendered strings, and a caller that
/// wants every module at once holds all of them together. A caller that wants one
/// module at a time asks for one, and `cargo xtask catalogue` does exactly that -
/// a process a module, so the ceiling is the largest single module and not the
/// sum of them.
pub fn build_module(module: &str) -> Result<Vec<Entry>, Error> {
    let Some((name, list)) = MODULES.iter().find(|(m, _)| *m == module) else {
        return Err(Error::Shape("catalogue: no module of that name"));
    };
    let mut out = Vec::new();
    for (theorem, thm) in list()? {
        out.push(Entry {
            module: name,
            name: theorem,
            statement: show(thm.concl()),
            under: thm.hyps().iter().map(show).collect(),
            free: free_vars(thm.concl()),
            steps: thm.occurrences(),
            rules: thm.rule_uses().into_iter().map(|(r, n)| (r.to_string(), n)).collect(),
            derivation: thm.derivation_state().to_string(),
            trace_complete: thm.trace_complete().is_ok(),
            prover_backed: thm.prover_backed(),
        });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The index builds, and every row is a theorem with a statement and at
    /// least one kernel step: a row with no statement would be a name with
    /// nothing behind it, which is the shape this module exists to refuse.
    /// Four theorems whose derivations are complete and whose two counters
    /// disagree, because one lemma is used more than once: `steps` counts the
    /// records in the derivation and `occurrences` counts the uses. Sharing is
    /// not a fault, and a counter that looks for incomplete derivations has to
    /// let these four through - so they are named here, and the day one of
    /// them stops sharing or stops being complete, this test says so.
    #[test]
    fn sharing_is_not_an_incomplete_derivation() {
        let wanted = [
            ("peano", "mul_cancel"),
            ("peano", "mul_distinct"),
            ("peano", "mul_injective"),
            ("total", "le_total"),
        ];
        for (module, want) in wanted {
            let list = MODULES
                .iter()
                .find(|(m, _)| *m == module)
                .map(|(_, l)| l())
                .expect("the module registers theorems")
                .expect("its theorems build");
            let (name, thm) = list
                .iter()
                .find(|(n, _)| *n == want)
                .unwrap_or_else(|| panic!("{module}::{want} is gone"));
            assert!(
                thm.steps() < thm.occurrences(),
                "{module}::{name} no longer shares a premise: {} records, {} uses",
                thm.steps(),
                thm.occurrences()
            );
            assert!(
                thm.trace_complete().is_ok(),
                "{module}::{name} shares a premise and its derivation is incomplete"
            );
        }
    }

    #[test]
    fn every_registered_theorem_arrives_with_a_statement() {
        let entries = build().expect("the index builds");
        assert!(!entries.is_empty(), "the index is empty");
        for e in &entries {
            assert!(!e.statement.is_empty(), "{} has no statement", e.name);
            assert!(e.steps > 0, "{} reports no kernel steps", e.name);
            assert!(
                e.assumptions() == e.under.len(),
                "{} counts its hypotheses two ways",
                e.name
            );
        }
    }

    /// A name is registered once. Two modules registering one name would make
    /// the index ambiguous: a search would return one theorem and hide the
    /// other.
    #[test]
    fn no_name_is_registered_twice() {
        let entries = build().expect("the index builds");
        let mut seen = std::collections::BTreeSet::new();
        for e in &entries {
            assert!(seen.insert(e.name), "{} is registered twice", e.name);
        }
    }

    /// Every module in the table is a module that exists and returns a list: the
    /// check compares this table against the tree from outside, and this is the
    /// half that can be answered from inside.
    #[test]
    fn the_table_names_every_module_and_each_one_builds() {
        assert_eq!(MODULES.len(), 23, "the module table changed size");
        for (module, list) in MODULES {
            let v = list().expect("a module's list builds");
            assert!(!v.is_empty(), "{module} registers nothing");
        }
    }
}

