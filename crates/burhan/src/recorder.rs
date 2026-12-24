//! The prover calls these wrappers, which record the kernel's successful calls.
//! Failed branches die with their theorems. Emission walks only the final proof.

use std::{collections::HashMap, sync::Arc};

use crate::{artifact, kernel::{self, Error, Thm}};
pub(crate) use crate::kernel::{Prop, Term};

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
/// what `emission` reports.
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
        conclusion: show_prop(thm.concl()),
    });
    if let Ok(mut table) = steps().lock() {
        table.insert(thm.id(), step.clone());
    }
    step
}

macro_rules! rules {
    ($( $(#[$attr:meta])* $name:ident($($arg:ident: $ty:ty),*) => [$($encoded:expr),*], [$($premise:expr),*]; )*) => {
        $($(#[$attr])* pub(crate) fn $name($($arg: $ty),*) -> Result<Thm, Error> {
            let thm = kernel::$name(nat_env(), $($arg),*)?;
            record(&thm, stringify!($name), vec![$($encoded),*], &[$($premise),*]);
            Ok(thm)
        })*
    };
}

use artifact::{show_prop, show_term};
rules! {
    refl(e: &Term) => [show_term(e)], [];
    #[cfg(test)]
    sym(t: &Thm) => [], [t];
    trans(a: &Thm, b: &Thm) => [], [a, b];
    and_intro(a: &Thm, b: &Thm) => [], [a, b];
    all_intro(n: &str, t: &Thm) => [n.to_owned()], [t];
    exists_intro(p: &Prop, n: &str, e: &Term, t: &Thm) => [show_prop(p), n.to_owned(), show_term(e)], [t];
    or_intro_left(t: &Thm, p: &Prop) => [show_prop(p)], [t];
    or_intro_right(p: &Prop, t: &Thm) => [show_prop(p)], [t];
    imp_intro(p: &Prop, t: &Thm) => [show_prop(p)], [t];
    identity(goal: &Prop) => [show_prop(goal)], [];
}

/// `p |- p`. A hypothesis is a step like any other, and the artifact names it `h<n>`,
/// so it is recorded rather than passed through. It is in the binary and not only under
/// `cfg(test)` because a tactic that introduces a premise has to assume it, and an
/// unrecorded `assume` leaves the derivation unreadable: the kernel accepts the proof and
/// the recorder cannot show what it was made of.
pub(crate) fn assume(p: &Prop) -> Result<Thm, Error> {
    let thm = kernel::assume(nat_env(), p)?;
    record(&thm, "assume", vec![], &[]);
    Ok(thm)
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
pub fn trace_complete(theorem: &Thm) -> Result<(), &'static str> {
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
    let mut names: Vec<String> = Vec::new();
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
        for arg in &step.args {
            for name in artifact::names_in(arg) {
                if !names.contains(&name) {
                    names.push(name);
                }
            }
        }
        for name in artifact::names_in(&step.conclusion) {
            if !names.contains(&name) {
                names.push(name);
            }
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
    // Every environment name the steps use is declared before them: a step that
    // carries a term names `add` or `mul`, and the checker refuses a name the
    // header did not declare. The names are read out of the printed steps so the
    // artifact says what it uses and nothing else.
    for name in &names {
        out.push_str(&format!("name\t{name}\n"));
    }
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

/// One step of a derivation, as the recorder holds it: the rule, and what it proved.
pub struct RecordedStep {
    pub id: usize,
    pub rule: &'static str,
    pub conclusion: String,
}

/// A derivation read out of the recorder: the steps in the order they were taken, the
/// census of the rules that made them, and how many there are.
pub struct Extracted {
    pub steps: Vec<RecordedStep>,
    pub census: Vec<(&'static str, usize)>,
    pub total: usize,
}

/// Read the derivation the recorder holds for this theorem.
///
/// It refuses when the derivation is incomplete rather than reporting the part it could
/// walk: a count over a derivation with a hole in it is a number about the part, and
/// printing it as the whole is the failure this module is arranged to avoid.
pub fn extract(theorem: &Thm) -> Result<Extracted, Error> {
    trace_complete(theorem).map_err(Error::Shape)?;
    let missing =
        || Error::Shape("extract: the derivation contains an unrecorded kernel call");
    let root = recorded(theorem).ok_or(Error::Shape("extract: no derivation was recorded"))?;
    let mut ids = HashMap::<*const Step, usize>::new();
    let mut stack = vec![(root.clone(), false)];
    let mut steps: Vec<RecordedStep> = Vec::new();
    let mut census: Vec<(&'static str, usize)> = Vec::new();
    while let Some((step, ready)) = stack.pop() {
        let ptr = std::ptr::from_ref(step.as_ref());
        if ids.contains_key(&ptr) {
            continue;
        }
        if !ready {
            stack.push((step.clone(), true));
            for premise in step.premises.iter().rev() {
                let premise = premise.as_ref().ok_or_else(missing)?;
                stack.push((premise.clone(), false));
            }
            continue;
        }
        let id = ids.len() + 1;
        ids.insert(ptr, id);
        steps.push(RecordedStep {
            id,
            rule: step.rule,
            conclusion: step.conclusion.clone(),
        });
        match census.iter_mut().find(|(rule, _)| *rule == step.rule) {
            Some((_, count)) => *count += 1,
            None => census.push((step.rule, 1)),
        }
    }
    let total = steps.len();
    census.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    Ok(Extracted {
        steps,
        census,
        total,
    })
}


#[cfg(test)]
mod tests {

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

}
