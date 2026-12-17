//! The prover calls these wrappers, which record the kernel's successful calls.
//! Failed branches die with their theorems. Emission walks only the final proof.

use std::{collections::HashMap, sync::Arc};

use crate::{artifact, kernel::{self, Error, Thm}};
pub(crate) use crate::numeral::{eval_lit as num_eval_lit, succ_lit as num_succ_lit, Op};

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

fn record(thm: Thm, rule: &'static str, args: Vec<String>, premises: &[&Thm]) -> Thm {
    let unlabelled: Vec<(&str, &Thm)> = premises.iter().map(|t| ("", *t)).collect();
    record_labelled(thm, rule, args, &unlabelled)
}

/// A step whose premises carry a label: the rule, its arguments, and one name per
/// premise for the rules that need to know which case a premise is.
fn record_labelled(
    mut thm: Thm,
    rule: &'static str,
    args: Vec<String>,
    premises: &[(&str, &Thm)],
) -> Thm {
    thm.trace = Some(Arc::new(Step {
        rule,
        args,
        premises: premises.iter().map(|(_, t)| t.trace.clone()).collect(),
        labels: premises.iter().map(|(l, _)| l.to_string()).collect(),
        unrecorded: premises
            .iter()
            .map(|(_, t)| if t.trace.is_none() { t.occurrences() } else { 0 })
            .collect(),
        conclusion: show_prop(thm.concl()),
        dag: std::sync::OnceLock::new(),
    }));
    thm
}

macro_rules! rules {
    ($( $name:ident($($arg:ident: $ty:ty),*) => [$($encoded:expr),*], [$($premise:expr),*]; )*) => {
        $(pub(crate) fn $name(env: &crate::kernel::Env, $($arg: $ty),*) -> Result<Thm, Error> {
            let thm = kernel::$name(env, $($arg),*)?;
            Ok(record(thm, stringify!($name), vec![$($encoded),*], &[$($premise),*]))
        })*
    };
}

/// `a = a'` and `b = b'` give `a * b = a' * b'`.
///
/// The old kernel had this as a rule. The new one has `add_congr` and no
/// multiplication twin, and it does not need one: the derivation is two
/// `subst_eq` steps on the reflexive equation `a' * b' = a' * b'`, rewriting the
/// left factor and then the right back to the ones the caller named. Nothing is
/// added to the kernel to say it.
pub(crate) fn mul_congr(
    env: &crate::kernel::Env,
    a: &Thm,
    b: &Thm,
) -> Result<Thm, Error> {
    let (x, x2) = match a.concl() {
        Prop::Eq(l, r) => (l.clone(), r.clone()),
        _ => return Err(Error::Shape("mul_congr: the first premise is not an equation")),
    };
    let (y, y2) = match b.concl() {
        Prop::Eq(l, r) => (l.clone(), r.clone()),
        _ => return Err(Error::Shape("mul_congr: the second premise is not an equation")),
    };
    let start = kernel::refl(env, &(x2.clone() * y2.clone()))?;
    let left = kernel::subst_eq(env, a, &start, crate::kernel::Side::Left, true)?;
    let thm = kernel::subst_eq(env, b, &left, crate::kernel::Side::Right, true)?;
    Ok(record(thm, "mul_congr", vec![], &[a, b]))
}

/// The numeral an addition or a multiplication of two numerals comes to, recorded
/// under the name the artifact already prints for it.
pub(crate) fn eval_lit(env: &crate::kernel::Env, op: Op, a: u128, b: u128) -> Result<Thm, Error> {
    let thm = num_eval_lit(op, a, b)?;
    Ok(record(
        thm,
        "eval_lit",
        vec![
            String::from(match op {
                Op::Add => "add",
                Op::Mul => "mul",
            }),
            a.to_string(),
            b.to_string(),
        ],
        &[],
    ))
}

/// The numeral after a numeral.
pub(crate) fn succ_lit(env: &crate::kernel::Env, n: u128) -> Result<Thm, Error> {
    let thm = num_succ_lit(n)?;
    Ok(record(thm, "succ_lit", vec![n.to_string()], &[]))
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
    // The two power inversions. `artifact` already replays both, so the
    // serialisation side exists; what was missing was the recording side, and a
    // proof that opened a power through the kernel recorded nothing for it.
    pow_congr(a: &Thm, b: &Thm) => [], [a, b];
    le_intro(a: &Term, b: &Term, k: &Term, t: &Thm) => [show_term(a), show_term(b), show_term(k)], [t];
    le_elim(t: &Thm) => [], [t];
    and_intro(a: &Thm, b: &Thm) => [], [a, b];
    imp_elim(a: &Thm, b: &Thm) => [], [a, b];
    all_elim(t: &Thm, e: &Term) => [show_term(e)], [t];
    all_intro(n: &str, t: &Thm) => [n.to_owned()], [t];
    imp_intro(p: &Prop, t: &Thm) => [show_prop(p)], [t];
    induction(n: &str, p: &Prop, a: &Thm, b: &Thm) => [n.to_owned(), show_prop(p)], [a, b];
    convert(env: &crate::data::Env, a: &Term, b: &Term) => [show_term(a), show_term(b)], [];
    // The integer pair's two directions. `artifact` already replays both, so a
    // `ZEq` closed by `z_intro` is a step the checker can read; leaving them out
    // of this list only meant the trace stopped at the last rule, and a theorem
    // that ends there was measured at its tree size under both names.
    // The equality rewrite, and the side it rewrites. The artifact replays it from one
    // encoded argument and two premises, so the side travels as the numeral the artifact
    // already reads: 0 both, 1 left, 2 right.
    subst_eq(env: &crate::data::Env, eq: &Thm, p: &Thm, side: crate::kernel::Side) => [show_term(&Term::Lit(match side { crate::kernel::Side::Both => 0, crate::kernel::Side::Left => 1, crate::kernel::Side::Right => 2 }))], [eq, p];
    false_elim(t: &Thm, p: &Prop) => [show_prop(p)], [t];
    exists_intro(p: &Prop, n: &str, e: &Term, t: &Thm) => [show_prop(p), n.to_owned(), show_term(e)], [t];
    exists_elim(t: &Thm, n: &str, b: &Thm) => [n.to_owned()], [t, b];
    or_intro_left(t: &Thm, p: &Prop) => [show_prop(p)], [t];
    or_intro_right(p: &Prop, t: &Thm) => [show_prop(p)], [t];
    or_elim(t: &Thm, a: &Thm, b: &Thm) => [], [t, a, b];
    // The three the integer and division modules were still reaching the kernel
    // for. Each has a replay arm in `artifact` already, so a step recorded here
    // is a step the checker can run again.
    ceil_intro(a: &Term, k: &Term, c: &Term, e: &Term, up: &Thm, down: &Thm, ek: &Thm) =>
        [show_term(a), show_term(k), show_term(c), show_term(e)], [up, down, ek];
    ceil_up(t: &Thm) => [], [t];
    ceil_down(t: &Thm) => [], [t];
}

/// `p |- p`.
pub(crate) fn assume(env: &crate::kernel::Env, p: Prop) -> Result<Thm, Error> {
    let thm = kernel::assume(env, &p)?;
    Ok(record(thm, "assume", vec![], &[]))
}

/// `induction_on`: the elimination of a declared inductive, one premise per constructor.
///
/// The premise is positional - the kernel pairs it with the signature's constructor at
/// the same index - and the artifact needs the constructor by name, because a premise
/// without one is a case nobody can place. So the label is read from the signature
/// rather than taken from the caller: a caller passes binder names, not constructor
/// names, and asking every caller to repeat what the environment already knows is how
/// the two get out of step. This is the rule the kraft module reaches for, and the one
/// whose absence kept its twenty-nine theorems out of the recorder.
pub(crate) fn induction_on(
    env: &crate::data::Env,
    ind: &str,
    var: &str,
    p: &Prop,
    premises: &[(&[&str], &Thm)],
) -> Result<Thm, Error> {
    let thm = kernel::induction_on(env, ind, var, p, premises)?;
    let ctors: Vec<String> = env
        .signature(ind)
        .map(|s| s.ctors.iter().map(|c| c.name.clone()).collect())
        .unwrap_or_default();
    let labelled: Vec<(&str, &Thm)> = premises
        .iter()
        .enumerate()
        .map(|(i, (_, t))| (ctors.get(i).map(|s| s.as_str()).unwrap_or(""), *t))
        .collect();
    Ok(record_labelled(
        thm,
        "induction_on",
        vec![ind.to_owned(), var.to_owned(), show_prop(p)],
        &labelled,
    ))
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
    // No derivation at all is not a hole: the recorder is only on where
    // something asks for the artifact, and a theorem built without it has no
    // derivation to be missing a piece of. A hole is a derivation that exists
    // and has a premise nobody wrote down.
    let Some(root) = theorem.trace.as_deref() else {
        return Ok(());
    };
    let mut seen = std::collections::HashSet::<*const Step>::new();
    let mut stack = vec![root];
    while let Some(step) = stack.pop() {
        if !seen.insert(std::ptr::from_ref(step)) {
            continue;
        }
        for premise in &step.premises {
            match premise {
                None => {
                    return Err(
                        "a premise has no record: the derivation contains an unrecorded kernel call",
                    )
                }
                Some(p) => stack.push(p),
            }
        }
    }
    Ok(())
}

pub(crate) fn emit(theorem: &Thm) -> Result<String, Error> {
    // The completeness question is answered in one place; `emit` reads it here
    // rather than discovering it again premise by premise.
    trace_complete(theorem).map_err(Error::Shape)?;
    let missing = || Error::Shape("artifact: the derivation contains an unrecorded kernel call");
    let root = theorem.trace.as_deref().ok_or(Error::Shape("artifact: no derivation was recorded"))?;
    let mut ids = HashMap::<*const Step, usize>::new();
    let mut stack = vec![(root, false)];
    let mut steps = String::new();
    let mut assumptions: Vec<&str> = Vec::new();
    while let Some((step, ready)) = stack.pop() {
        let ptr = std::ptr::from_ref(step);
        if ids.contains_key(&ptr) { continue; }
        if !ready {
            stack.push((step, true));
            for premise in step.premises.iter().rev() {
                stack.push((premise.as_deref().ok_or_else(missing)?, false));
            }
            continue;
        }
        let id = ids.len() + 1;
        let premises = step.premises.iter().enumerate().map(|(i, p)| {
            let p = p.as_deref().ok_or_else(missing)?;
            let id = ids.get(&std::ptr::from_ref(p)).map(|id| format!("s{id}")).ok_or(Error::Shape("artifact: premise not emitted"))?;
            // `ctor=s3` is how the artifact already spells a labelled premise; an
            // empty label writes the id alone, which is what every other rule does.
            match step.labels.get(i) {
                Some(label) if !label.is_empty() => Ok(format!("{label}={id}")),
                _ => Ok(id),
            }
        }).collect::<Result<Vec<_>, Error>>()?.join(",");
        let args = if step.rule == "assume" {
            let i = assumptions.iter().position(|p| *p == step.conclusion).unwrap_or_else(|| {
                assumptions.push(step.conclusion.as_str());
                assumptions.len() - 1
            });
            format!("h{}", i + 1)
        } else { step.args.join(";") };
        steps.push_str(&format!("step\ts{id}\t{}\t{args}\t{premises}\t{}\n", step.rule, step.conclusion));
        ids.insert(ptr, id);
    }
    let mut out = format!("{}\nenv\t0\n", artifact::VERSION);
    for (i, prop) in assumptions.into_iter().enumerate() {
        out.push_str(&format!("assume\th{}\t{}\n", i + 1, prop));
    }
    out.push_str(&steps);
    let id = ids.get(&std::ptr::from_ref(root)).ok_or_else(missing)?;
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
