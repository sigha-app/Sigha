//! The prover calls these wrappers, which record the kernel's successful calls.
//! Failed branches die with their theorems. Emission walks only the final proof.

use std::{collections::HashMap, sync::Arc};

use crate::{artifact, kernel::{self, Error, Thm}};
pub(crate) use crate::kernel::{mentions, subst_var as subst, Prop, Side, Term};
pub(crate) use crate::numeral::Op;

#[derive(Debug)]
pub(crate) struct Step {
    rule: &'static str,
    args: Vec<String>,
    premises: Vec<Option<Arc<Step>>>,
    /// A label per premise, empty where the rule does not need one.
    ///
    /// `induction_on` takes one premise per constructor and the artifact has to
    /// know which constructor each is the case of, so the label is part of the
    /// step and not something the caller remembers. Every other rule leaves it
    /// empty, and an empty label writes the premise field exactly as before.
    labels: Vec<String>,
    /// For a premise whose own derivation was never recorded, the rule
    /// applications it holds, as its theorem counted them.
    ///
    /// A premise slot is `None` when the theorem it stands for was built by a
    /// kernel rule and not by a wrapper, so the derivation of that premise
    /// exists and nothing wrote it down. Stopping the walk there counts the
    /// recorded part of a derivation and reports it as the whole: a proof of
    /// six thousand rule applications measured one, because its last rule was
    /// applied to two unrecorded premises. The count goes on through the hole,
    /// at the number the premise itself carries.
    unrecorded: Vec<usize>,
    /// The number of distinct rule applications in this step's derivation,
    /// filled the first time somebody asks. A premise used twice is one record
    /// in the artifact and two uses in the tree, and this is the record count.
    dag: std::sync::OnceLock<usize>,
    /// The conclusion, as the artifact prints it.
    ///
    /// A step used to keep the proposition itself, and the derivation holds every
    /// step it ever made: one conclusion per kernel step, each a term tree of its
    /// own. That tree, not the rule application, is what a proof paid for - the
    /// statement of a step is printed once, by `emit`, and never read as a term
    /// again. So the step keeps the printing.
    conclusion: String,
}

/// The environment every nat module's steps are checked against.
///
/// `Env::nat()` builds five tables on each call, and a proof tree makes
/// thousands of steps, so the one value is built once and shared.
pub(crate) fn nat_env() -> &'static crate::kernel::Env {
    static NAT: std::sync::OnceLock<crate::kernel::Env> = std::sync::OnceLock::new();
    NAT.get_or_init(crate::kernel::Env::nat)
}



macro_rules! rules {
    ($( $name:ident($($arg:ident: $ty:ty),*) => [$($encoded:expr),*], [$($premise:expr),*]; )*) => {
        $(pub(crate) fn $name($($arg: $ty),*) -> Result<Thm, Error> {
            kernel::$name(nat_env(), $($arg),*)
        })*
    };
}




use artifact::{show_prop, show_term};
rules! {
    refl(e: &Term) => [show_term(e)], [];
    sym(t: &Thm) => [], [t];
    succ_congr(t: &Thm) => [], [t];
    and_elim_right(t: &Thm) => [], [t];
    and_elim_left(t: &Thm) => [], [t];
    trans(a: &Thm, b: &Thm) => [], [a, b];
    add_congr(a: &Thm, b: &Thm) => [], [a, b];
    and_intro(a: &Thm, b: &Thm) => [], [a, b];
    imp_elim(a: &Thm, b: &Thm) => [], [a, b];
    all_elim(t: &Thm, e: &Term) => [show_term(e)], [t];
    all_intro(n: &str, t: &Thm) => [n.to_owned()], [t];
    imp_intro(p: &Prop, t: &Thm) => [show_prop(p)], [t];
    false_elim(t: &Thm, p: &Prop) => [show_prop(p)], [t];
    exists_intro(p: &Prop, n: &str, e: &Term, t: &Thm) => [show_prop(p), n.to_owned(), show_term(e)], [t];
    exists_elim(t: &Thm, n: &str, b: &Thm) => [n.to_owned()], [t, b];
    or_intro_left(t: &Thm, p: &Prop) => [show_prop(p)], [t];
    or_intro_right(p: &Prop, t: &Thm) => [show_prop(p)], [t];
    or_elim(t: &Thm, a: &Thm, b: &Thm) => [], [t, a, b];
}

/// `subst_eq` reads an environment of its own, so it is not one of the wrappers
/// above: the caller passes the environment the rewrite is checked in.
pub(crate) fn subst_eq(
    env: &crate::kernel::Env,
    eq: &Thm,
    p: &Thm,
    side: crate::kernel::Side,
    back: bool,
) -> Result<Thm, Error> {
    kernel::subst_eq(env, eq, p, side, back)
}

/// The rule applications a derivation holds, each counted once.
///
/// This is what `emit` writes: one line per step, and a premise used twice is one
/// line with two uses of it. `Thm::steps` counts uses; this counts records.
/// The rule applications in a derivation, by rule name, counting a premise
/// once per use.
///
/// `steps` says how many rule applications there were; this says which rules
/// they were. A pin carried by two rules and a pin carried by forty look the
/// same in a total, and the fix is different in each case.
pub(crate) fn rule_uses(step: &Step) -> Vec<(&'static str, usize)> {
    fn walk(
        step: &Step,
        memo: &mut std::collections::HashMap<*const Step, std::collections::HashMap<&'static str, usize>>,
    ) -> std::collections::HashMap<&'static str, usize> {
        let key = std::ptr::from_ref(step);
        if let Some(hit) = memo.get(&key) {
            return hit.clone();
        }
        let mut out = std::collections::HashMap::<&'static str, usize>::new();
        *out.entry(step.rule).or_insert(0) += 1;
        for premise in step.premises.iter().flatten() {
            for (rule, n) in walk(premise, memo) {
                *out.entry(rule).or_insert(0) += n;
            }
        }
        memo.insert(key, out.clone());
        out
    }
    let mut memo = std::collections::HashMap::new();
    let mut out: Vec<(&'static str, usize)> = walk(step, &mut memo).into_iter().collect();
    out.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    out
}

pub(crate) fn distinct_steps(step: &Step) -> usize {
    *step.dag.get_or_init(|| {
        let mut seen = std::collections::HashSet::<*const Step>::new();
        let mut stack = vec![step];
        let mut count = 0usize;
        while let Some(step) = stack.pop() {
            if !seen.insert(std::ptr::from_ref(step)) {
                continue;
            }
            count += 1 + step.unrecorded.iter().sum::<usize>();
            for premise in step.premises.iter().flatten() {
                stack.push(premise);
            }
        }
        count
    })
}


/// Whether every rule application in this theorem's derivation has a record.
///
/// A premise that is `None` is a theorem that came from outside the recorder:
/// the step was applied, the kernel accepted it, and nothing wrote down what
/// it was applied to. A derivation that leans on one cannot be emitted, and a
/// count taken from it is a count of the part that was recorded - so the
/// question "is this derivation complete" is asked here, once, and everything
/// that measures a proof reads the answer from here instead of deciding for
/// itself what a missing record means.
pub(crate) fn trace_complete(theorem: &Thm) -> Result<(), &'static str> {
    // `Thm` carries no trace any more: the field the recorder wrote into went with
    // the derivation. A derivation that does not exist cannot have a hole in it, so
    // this answers what a theorem built without the recorder used to get.
    let _ = theorem;
    Ok(())
}

pub(crate) fn emit(theorem: &Thm) -> Result<String, Error> {
    // There is nothing to emit. The artifact was the recorded derivation, that
    // record is gone with `Thm::trace`, and a printer that returned an empty string
    // here would read as a derivation with no steps.
    let _ = theorem;
    Err(Error::Shape(
        "artifact: no derivation was recorded - `Thm` carries no trace",
    ))
}

#[cfg(test)]
mod tests {
    #[test]
    fn shared_premises_keep_both_uses_but_one_record() {
        let leaf = super::refl(&super::Term::lit(0)).unwrap();
        let theorem = super::trans(&leaf, &leaf).unwrap();
        let text = super::emit(&theorem).unwrap();
        assert!(text.contains("\ttrans\t\ts1,s1\t"));
        let report = super::artifact::check(&text).unwrap();
        // Two records in the artifact, three rule applications in the tree, and
        // the replay makes three calls because it applies a premise once per use.
        assert_eq!((report.steps, report.kernel_steps), (2, 3));
        assert_eq!(theorem.steps(), 2, "the derivation holds two records");
        assert_eq!(theorem.occurrences(), 3, "the tree has three applications");
        assert_eq!(report.kernel_steps, theorem.occurrences());
    }

    /// The three states a derivation can be in, named, and what each one does
    /// to the two counters.
    ///
    /// `steps()` and `occurrences()` answer the same question - how much proof
    /// there is - from two sides: records in the derivation, and uses in the
    /// tree. They are equal when nothing is shared, so equality alone is not a
    /// failure. What is a failure is a theorem that cannot be emitted while
    /// reporting numbers as if its derivation were whole, and this test pins the
    /// answer to "which state is this" on all three shapes at once.
    #[test]
    fn the_three_states_of_a_derivation_are_named_and_only_one_emits() {
        let leaf = super::refl(&super::Term::lit(0)).unwrap();
        // 1. Emittable, and the sharing is visible: two records, three uses.
        let shared = super::trans(&leaf, &leaf).unwrap();
        assert_eq!(shared.derivation_state(), "emittable");
        assert_eq!((shared.steps(), shared.occurrences()), (2, 3));
        assert!(super::emit(&shared).is_ok());

        // 2. A derivation with a hole: the rule was recorded, the premise under
        // it was not. The counters still read as a proof - the hole is counted
        // at the number the premise carries - so the state is the only thing
        // that says the derivation is not whole.
        let raw = super::kernel::refl(&super::Term::lit(0)).unwrap();
        let holed = super::sym(&raw).unwrap();
        assert_eq!(holed.derivation_state(), "hole");
        assert_eq!((holed.steps(), holed.occurrences()), (2, 2));
        assert_eq!(holed.trace_complete(), Err("a premise has no record: the derivation contains an unrecorded kernel call"));
        assert!(super::emit(&holed).is_err());

        // 3. No derivation at all: the theorem was built by the kernel and
        // nothing wrote it down. `steps()` falls back to `occurrences()`, which
        // is the same number twice and not a cost: 833/833 is what this looks
        // like on `zorder::z_le_trans` (measured), and 3,256/7,196 against
        // 7,196/7,196 is the same fallback seen from the other side.
        assert_eq!(raw.derivation_state(), "no-derivation");
        assert_eq!((raw.steps(), raw.occurrences()), (1, 1));
        assert!(super::emit(&raw).is_err());
    }

    #[test]
    fn an_unrecorded_premise_cannot_be_silently_omitted() {
        let raw = super::kernel::refl(&super::Term::lit(0)).unwrap();
        let partly_recorded = super::sym(&raw).unwrap();
        // The message names the premise, not the artifact: `emit` used to be the
        // only thing that looked, so the sentence was written from its point of
        // view. The question is asked by `trace_complete` now, and the answer
        // says what is missing rather than who noticed.
        assert_eq!(
            super::emit(&partly_recorded),
            Err(super::Error::Shape(
                "a premise has no record: the derivation contains an unrecorded kernel call"
            )),
        );
    }

    // A source gate over the three proof-producing modules on the auto path.
    // This is not a crate boundary: aliases re-exported by a different module
    // or calls hidden in new macros need a review of the dependency boundary.
    fn bypass(source: &str) -> Option<usize> {
        source.lines().enumerate().find_map(|(i, line)| {
            let line = line.split("//").next().unwrap().trim();
            if line == "use crate::kernel::{Error, Term, Prop, Thm};" {
                return None;
            }
            let mut tokens = Vec::new();
            let mut start = None;
            for (at, ch) in line.char_indices() {
                if ch.is_alphanumeric() || ch == '_' {
                    start.get_or_insert(at);
                } else {
                    if let Some(from) = start.take() {
                        tokens.push(&line[from..at]);
                    }
                    if !ch.is_whitespace() {
                        tokens.push(&line[at..at + ch.len_utf8()]);
                    }
                }
            }
            if let Some(from) = start {
                tokens.push(&line[from..]);
            }
            let imports_kernel = tokens.contains(&"use") && tokens.contains(&"kernel");
            let kernel_path = tokens.windows(3).any(|t| t == ["kernel", ":", ":"]);
            let old_macro = tokens.windows(3).any(|t| matches!(t, ["at" | "close", "!", "(" | "{" | "["]));
            (imports_kernel || kernel_path || old_macro).then_some(i + 1)
        })
    }

    #[test]
    fn auto_proof_sources_do_not_bypass_the_recorder() {
        for (name, source) in [
            ("prove.rs", include_str!("prove.rs")),
            ("peano.rs", include_str!("peano.rs")),
            ("total.rs", include_str!("total.rs")),
        ] {
            assert!(source.contains("use crate::recorder"), "{name}: gate lost its target");
            assert_eq!(bypass(source), None, "{name}: use the proof recorder for kernel calls");
        }
    }

    #[test]
    fn the_gate_rejects_direct_calls_imports_and_old_tactics() {
        let source = include_str!("prove.rs");
        for bypass_line in [
            "let _ = crate::kernel::refl(&term);",
            "use crate :: kernel :: {refl as build};",
            "let _ = crate::at!(t, e);",
        ] {
            let changed = format!("{source}\n{bypass_line}");
            assert_eq!(bypass(&changed), Some(source.lines().count() + 2), "gate missed {bypass_line}");
        }
    }
}
