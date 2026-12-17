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

/// The steps recorded in this run, by the handle of the theorem each one built.
///
/// `Thm` carries a handle and no trace, on purpose: the kernel proves and this table
/// remembers, and neither has to be the other. A theorem with no entry here was built
/// by a kernel call and not by a wrapper, which is a fact about the derivation and is
/// what `derivation_state` reports.
fn steps() -> &'static std::sync::Mutex<HashMap<u64, Arc<Step>>> {
    static STEPS: std::sync::OnceLock<std::sync::Mutex<HashMap<u64, Arc<Step>>>> =
        std::sync::OnceLock::new();
    STEPS.get_or_init(|| std::sync::Mutex::new(HashMap::new()))
}

/// The step this theorem was built by, when a wrapper built it.
fn recorded(thm: &Thm) -> Option<Arc<Step>> {
    steps().lock().ok()?.get(&thm.id()).cloned()
}

/// Write down the step a wrapper just made, and return it.
fn record(thm: &Thm, rule: &'static str, args: Vec<String>, premises: &[&Thm]) -> Arc<Step> {
    let unlabelled: Vec<(&str, &Thm)> = premises.iter().map(|t| ("", *t)).collect();
    record_labelled(thm, rule, args, &unlabelled)
}

/// A step whose premises carry a label: the rule, its arguments, and one name per
/// premise for the rules that need to know which case a premise is.
fn record_labelled(
    thm: &Thm,
    rule: &'static str,
    args: Vec<String>,
    premises: &[(&str, &Thm)],
) -> Arc<Step> {
    let step = Arc::new(Step {
        rule,
        args,
        premises: premises.iter().map(|(_, t)| recorded(t)).collect(),
        labels: premises.iter().map(|(l, _)| l.to_string()).collect(),
        // A premise nobody recorded still has a derivation: the kernel counted it.
        // The count goes on through the hole at the number the premise carries, and
        // the hole is remembered so `trace_complete` can say the derivation is not
        // whole rather than report the recorded part as the whole.
        unrecorded: premises
            .iter()
            .map(|(_, t)| if recorded(t).is_none() { t.steps() } else { 0 })
            .collect(),
        conclusion: show_prop(thm.concl()),
        dag: std::sync::OnceLock::new(),
    });
    if let Ok(mut table) = steps().lock() {
        table.insert(thm.id(), step.clone());
    }
    step
}



macro_rules! rules {
    ($( $name:ident($($arg:ident: $ty:ty),*) => [$($encoded:expr),*], [$($premise:expr),*]; )*) => {
        $(pub(crate) fn $name($($arg: $ty),*) -> Result<Thm, Error> {
            let thm = kernel::$name(nat_env(), $($arg),*)?;
            record(&thm, stringify!($name), vec![$($encoded),*], &[$($premise),*]);
            Ok(thm)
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

/// `p |- p`. A hypothesis is a step like any other, and the artifact names it `h<n>`,
/// so it is recorded rather than passed through.
pub(crate) fn assume(p: Prop) -> Result<Thm, Error> {
    let thm = kernel::assume(nat_env(), &p)?;
    record(&thm, "assume", vec![], &[]);
    Ok(thm)
}

/// `|- a = a`, recorded so a derivation can be emitted from it.
pub(crate) fn identity(goal: &Prop) -> Result<Thm, Error> {
    let thm = kernel::identity(nat_env(), goal)?;
    record(&thm, "identity", vec![show_prop(goal)], &[]);
    Ok(thm)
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
    // No derivation at all is not a hole: the recorder is only on where something asks
    // for the artifact, and a theorem built by a kernel call has no derivation to be
    // missing a piece of. A hole is a derivation that exists and has a premise nobody
    // wrote down.
    let Some(root) = recorded(theorem) else {
        return Ok(());
    };
    let mut seen = std::collections::HashSet::<*const Step>::new();
    let mut stack = vec![root];
    while let Some(step) = stack.pop() {
        if !seen.insert(std::ptr::from_ref(&step)) {
            continue;
        }
        for premise in &step.premises {
            match premise {
                None => {
                    return Err(
                        "a premise has no record: the derivation contains an unrecorded kernel call",
                    )
                }
                Some(p) => stack.push(p.clone()),
            }
        }
    }
    Ok(())
}

/// The rule applications in this theorem's tree, counting a premise once per use.
///
/// `Thm::steps` counts uses inside the kernel's own bookkeeping; this is the same
/// question asked of the record, and it is the number a route is ranked on. A theorem
/// with no record answers with `steps`, because that is the only count there is.
pub(crate) fn occurrences(theorem: &Thm) -> usize {
    fn uses(step: &Step) -> usize {
        1 + step
            .premises
            .iter()
            .enumerate()
            .map(|(i, p)| match p {
                Some(p) => uses(p),
                None => step.unrecorded.get(i).copied().unwrap_or(0),
            })
            .sum::<usize>()
    }
    match recorded(theorem) {
        Some(step) => uses(&step),
        None => theorem.steps(),
    }
}

/// Which of the three states this theorem's derivation is in, named.
pub(crate) fn derivation_state(theorem: &Thm) -> &'static str {
    if recorded(theorem).is_none() {
        return "no-derivation";
    }
    match trace_complete(theorem) {
        Ok(()) => "emittable",
        Err(_) => "hole",
    }
}

pub(crate) fn emit(theorem: &Thm) -> Result<String, Error> {
    // The completeness question is answered in one place; `emit` reads it here rather
    // than discovering it again premise by premise.
    trace_complete(theorem).map_err(Error::Shape)?;
    let missing = || Error::Shape("artifact: the derivation contains an unrecorded kernel call");
    let root = recorded(theorem).ok_or(Error::Shape("artifact: no derivation was recorded"))?;
    let mut ids = HashMap::<*const Step, usize>::new();
    let mut stack = vec![(root.clone(), false)];
    let mut steps_text = String::new();
    let mut assumptions: Vec<String> = Vec::new();
    while let Some((step, ready)) = stack.pop() {
        let ptr = std::ptr::from_ref(step.as_ref());
        if ids.contains_key(&ptr) {
            continue;
        }
        if !ready {
            stack.push((step.clone(), true));
            for premise in step.premises.iter().rev() {
                stack.push((premise.clone().ok_or_else(missing)?, false));
            }
            continue;
        }
        let id = ids.len() + 1;
        let premises = step
            .premises
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let p = p.as_deref().ok_or_else(missing)?;
                let id = ids
                    .get(&std::ptr::from_ref(p))
                    .map(|id| format!("s{id}"))
                    .ok_or(Error::Shape("artifact: premise not emitted"))?;
                match step.labels.get(i) {
                    Some(label) if !label.is_empty() => Ok(format!("{label}={id}")),
                    _ => Ok(id),
                }
            })
            .collect::<Result<Vec<_>, Error>>()?
            .join(",");
        let args = if step.rule == "assume" {
            let i = assumptions
                .iter()
                .position(|p| *p == step.conclusion)
                .unwrap_or_else(|| {
                    assumptions.push(step.conclusion.clone());
                    assumptions.len() - 1
                });
            format!("h{}", i + 1)
        } else {
            step.args.join(";")
        };
        steps_text.push_str(&format!(
            "step\ts{id}\t{}\t{args}\t{premises}\t{}\n",
            step.rule, step.conclusion
        ));
        ids.insert(ptr, id);
    }
    let mut out = format!("{}\nenv\t0\n", artifact::VERSION);
    for (i, prop) in assumptions.iter().enumerate() {
        out.push_str(&format!("assume\th{}\t{}\n", i + 1, prop));
    }
    out.push_str(&steps_text);
    let id = ids
        .get(&std::ptr::from_ref(root.as_ref()))
        .ok_or_else(missing)?;
    out.push_str(&format!("theorem\ts{id}\t{}\n", show_prop(theorem.concl())));
    Ok(out)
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
        assert_eq!(super::occurrences(&theorem), 3, "the tree has three applications");
        assert_eq!(report.kernel_steps, super::occurrences(&theorem));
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
        assert_eq!(super::derivation_state(&shared), "emittable");
        assert_eq!((shared.steps(), super::occurrences(&shared)), (2, 3));
        assert!(super::emit(&shared).is_ok());

        // 2. A derivation with a hole: the rule was recorded, the premise under
        // it was not. The counters still read as a proof - the hole is counted
        // at the number the premise carries - so the state is the only thing
        // that says the derivation is not whole.
        let raw = super::kernel::refl(super::nat_env(), &super::Term::lit(0)).unwrap();
        let holed = super::sym(&raw).unwrap();
        assert_eq!(super::derivation_state(&holed), "hole");
        assert_eq!((holed.steps(), super::occurrences(&holed)), (2, 2));
        assert_eq!(super::trace_complete(&holed), Err("a premise has no record: the derivation contains an unrecorded kernel call"));
        assert!(super::emit(&holed).is_err());

        // 3. No derivation at all: the theorem was built by the kernel and
        // nothing wrote it down. `steps()` falls back to `occurrences()`, which
        // is the same number twice and not a cost: 833/833 is what this looks
        // like on `zorder::z_le_trans` (measured), and 3,256/7,196 against
        // 7,196/7,196 is the same fallback seen from the other side.
        assert_eq!(super::derivation_state(&raw), "no-derivation");
        assert_eq!((raw.steps(), super::occurrences(&raw)), (1, 1));
        assert!(super::emit(&raw).is_err());
    }

    #[test]
    fn an_unrecorded_premise_cannot_be_silently_omitted() {
        let raw = super::kernel::refl(super::nat_env(), &super::Term::lit(0)).unwrap();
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
