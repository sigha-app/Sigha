//! The prover calls these wrappers, which record the kernel's successful calls.
//! Failed branches die with their theorems. Emission walks only the final proof.

use std::{collections::HashMap, sync::Arc};

use crate::{artifact, kernel::{self, Error, Expr, Prop, Thm}};
pub(crate) use crate::kernel::{mentions, subst, Op};

#[derive(Debug)]
pub(crate) struct Step {
    rule: &'static str,
    args: Vec<String>,
    premises: Vec<Option<Arc<Step>>>,
    /// The label each premise carries, when the rule pairs a premise with
    /// something in the environment - `induction_on` pairs a case with the
    /// constructor it is the case of, and with the names the case's arguments
    /// are bound to. Empty for every rule whose premises are just premises.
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

fn record(mut thm: Thm, rule: &'static str, args: Vec<String>, premises: &[&Thm]) -> Thm {
    record_labelled(thm, rule, args, premises, Vec::new())
}

/// `record`, for a rule whose premises are paired with something in the
/// environment and the pairing has to reach the artifact.
fn record_labelled(
    mut thm: Thm,
    rule: &'static str,
    args: Vec<String>,
    premises: &[&Thm],
    labels: Vec<String>,
) -> Thm {
    debug_assert!(labels.is_empty() || labels.len() == premises.len());
    thm.trace = Some(Arc::new(Step {
        rule, args,
        premises: premises.iter().map(|t| t.trace.clone()).collect(),
        labels,
        unrecorded: premises
            .iter()
            .map(|t| if t.trace.is_none() { t.occurrences() } else { 0 })
            .collect(),
        conclusion: show_prop(thm.concl()),
        dag: std::sync::OnceLock::new(),
    }));
    thm
}

macro_rules! rules {
    ($( $name:ident($($arg:ident: $ty:ty),*) => [$($encoded:expr),*], [$($premise:expr),*]; )*) => {
        $(pub(crate) fn $name($($arg: $ty),*) -> Result<Thm, Error> {
            let thm = kernel::$name($($arg),*)?;
            Ok(record(thm, stringify!($name), vec![$($encoded),*], &[$($premise),*]))
        })*
    };
}
/// The induction, recorded with the pairing the artifact needs.
///
/// The kernel takes one premise per constructor, in the type's own order, with
/// the names that constructor's arguments are bound to. The artifact needs all
/// of that written down: which case a premise is, and what its arguments are
/// called, because the case's statement mentions them. Neither is a function of
/// the premise's own text, so the wrapper writes `ctor(a;b)` as the label and
/// `emit` puts it in front of the premise id.
pub(crate) fn induction_on(
    env: &crate::data::Env,
    ind: &str,
    var: &str,
    p: &Prop,
    premises: &[(&[&str], &Thm)],
) -> Result<Thm, Error> {
    let thm = kernel::induction_on(env, ind, var, p, premises)?;
    let labels: Vec<String> = match env.signature(ind) {
        Some(signature) => signature
            .ctors
            .iter()
            .zip(premises.iter())
            .map(|(ctor, (binders, _))| format!("{}({})", ctor.name, binders.join(";")))
            .collect(),
        None => Vec::new(),
    };
    let cases: Vec<&Thm> = premises.iter().map(|(_, premise)| *premise).collect();
    Ok(record_labelled(
        thm,
        "induction_on",
        vec![ind.to_owned(), var.to_owned(), show_prop(p), show_env(env)],
        &cases,
        labels,
    ))
}

use artifact::{show_env, show_prop, show_term};
rules! {
    refl(e: &Expr) => [show_term(e)], [];
    zero_add_ax(e: &Expr) => [show_term(e)], [];
    zero_mul_ax(e: &Expr) => [show_term(e)], [];
    succ_add_ax(a: &Expr, b: &Expr) => [show_term(a), show_term(b)], [];
    succ_mul_ax(a: &Expr, b: &Expr) => [show_term(a), show_term(b)], [];
    succ_lit(n: u128) => [n.to_string()], [];
    eval_lit(op: Op, a: u128, b: u128) => [String::from(match op { Op::Add => "add", Op::Mul => "mul" }), a.to_string(), b.to_string()], [];
    pow_zero(a: &Expr) => [show_term(a)], [];
    sym(t: &Thm) => [], [t];
    succ_congr(t: &Thm) => [], [t];
    succ_inj(t: &Thm) => [], [t];
    succ_ne_zero(t: &Thm) => [], [t];
    and_elim_right(t: &Thm) => [], [t];
    and_elim_left(t: &Thm) => [], [t];
    trans(a: &Thm, b: &Thm) => [], [a, b];
    add_congr(a: &Thm, b: &Thm) => [], [a, b];
    mul_congr(a: &Thm, b: &Thm) => [], [a, b];
    // The two power inversions. `artifact` already replays both, so the
    // serialisation side exists; what was missing was the recording side, and a
    // proof that opened a power through the kernel recorded nothing for it.
    pow_zero_inv(p: &Thm) => [], [p];
    pow_succ_inv(p: &Thm) => [], [p];
    pow_congr(a: &Thm, b: &Thm) => [], [a, b];
    le_intro(a: &Expr, b: &Expr, k: &Expr, t: &Thm) => [show_term(a), show_term(b), show_term(k)], [t];
    le_elim(t: &Thm) => [], [t];
    pow_succ(a: &Thm, b: &Thm) => [], [a, b];
    and_intro(a: &Thm, b: &Thm) => [], [a, b];
    imp_elim(a: &Thm, b: &Thm) => [], [a, b];
    all_elim(t: &Thm, e: &Expr) => [show_term(e)], [t];
    all_intro(n: &str, t: &Thm) => [n.to_owned()], [t];
    imp_intro(p: &Prop, t: &Thm) => [show_prop(p)], [t];
    induction(n: &str, p: &Prop, a: &Thm, b: &Thm) => [n.to_owned(), show_prop(p)], [a, b];
    // The environment is the third argument: a `convert` is true by computation,
    // and computation is the fold's case table, so the step that says two terms
    // are equal carries the declarations that make them equal.
    convert(env: &crate::data::Env, a: &Expr, b: &Expr) => [show_term(a), show_term(b), show_env(env)], [];
    // The rewrite `c3`'s distinctions go through. `artifact` already replays it
    // (`artifact.rs`, the `subst_eq` arm), so a step recorded here is a step the
    // checker can run again; the recording side was the one missing, and every
    // proof that used it had a premise nobody wrote down. The side is encoded the
    // way the replay reads it: `0` both, `1` left, `2` right.
    subst_eq(env: &crate::data::Env, eq: &Thm, p: &Thm, side: crate::kernel::Side) =>
        [format!("(lit {})", match side {
            crate::kernel::Side::Both => 0,
            crate::kernel::Side::Left => 1,
            crate::kernel::Side::Right => 2,
        }), show_env(env)], [eq, p];
    // The integer pair's two directions. `artifact` already replays both, so a
    // `ZEq` closed by `z_intro` is a step the checker can read; leaving them out
    // of this list only meant the trace stopped at the last rule, and a theorem
    // that ends there was measured at its tree size under both names.
    z_intro(a: &Expr, b: &Expr, c: &Expr, d: &Expr, t: &Thm) => [show_term(a), show_term(b), show_term(c), show_term(d)], [t];
    z_elim(t: &Thm) => [], [t];
    false_elim(t: &Thm, p: &Prop) => [show_prop(p)], [t];
    exists_intro(p: &Prop, n: &str, e: &Expr, t: &Thm) => [show_prop(p), n.to_owned(), show_term(e)], [t];
    exists_elim(t: &Thm, n: &str, b: &Thm) => [n.to_owned()], [t, b];
    or_intro_left(t: &Thm, p: &Prop) => [show_prop(p)], [t];
    or_intro_right(p: &Prop, t: &Thm) => [show_prop(p)], [t];
    or_elim(t: &Thm, a: &Thm, b: &Thm) => [], [t, a, b];
    assume(p: Prop) => [], [];
    // The three the integer and division modules were still reaching the kernel
    // for. Each has a replay arm in `artifact` already, so a step recorded here
    // is a step the checker can run again.
    lit_ne(t: &Thm) => [], [t];
    ceil_intro(a: &Expr, k: &Expr, c: &Expr, e: &Expr, up: &Thm, down: &Thm, ek: &Thm) =>
        [show_term(a), show_term(k), show_term(c), show_term(e)], [up, down, ek];
    ceil_up(t: &Thm) => [], [t];
    ceil_down(t: &Thm) => [], [t];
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
        let premises = step.premises.iter().enumerate().map(|(position, p)| {
            let p = p.as_deref().ok_or_else(missing)?;
            let id = ids.get(&std::ptr::from_ref(p)).map(|id| format!("s{id}")).ok_or(Error::Shape("artifact: premise not emitted"))?;
            Ok(match step.labels.get(position) {
                Some(label) if !label.is_empty() => format!("{label}={id}"),
                _ => id,
            })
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
        let leaf = super::refl(&super::Expr::lit(0)).unwrap();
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
        let leaf = super::refl(&super::Expr::lit(0)).unwrap();
        // 1. Emittable, and the sharing is visible: two records, three uses.
        let shared = super::trans(&leaf, &leaf).unwrap();
        assert_eq!(shared.derivation_state(), "emittable");
        assert_eq!((shared.steps(), shared.occurrences()), (2, 3));
        assert!(super::emit(&shared).is_ok());

        // 2. A derivation with a hole: the rule was recorded, the premise under
        // it was not. The counters still read as a proof - the hole is counted
        // at the number the premise carries - so the state is the only thing
        // that says the derivation is not whole.
        let raw = super::kernel::refl(&super::Expr::lit(0)).unwrap();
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
        let raw = super::kernel::refl(&super::Expr::lit(0)).unwrap();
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
            if line == "use crate::kernel::{Error, Expr, Prop, Thm};" {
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

    /// The crate's own modules, name and source, read at run time.
    ///
    /// A list written here would be one more thing to forget: the module added
    /// tomorrow has to be scanned without a row of its own, and reading the
    /// directory is what makes that true.
    fn crate_modules() -> Vec<(String, String)> {
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/src");
        let mut out: Vec<(String, String)> = std::fs::read_dir(dir)
            .expect("the crate has a src directory")
            .filter_map(|e| e.ok())
            .map(|e| e.path())
            .filter(|p| p.extension().and_then(|x| x.to_str()) == Some("rs"))
            .filter_map(|p| {
                let name = p.file_name()?.to_str()?.to_string();
                let text = std::fs::read_to_string(&p).ok()?;
                Some((name, text))
            })
            .collect();
        out.sort();
        out
    }

    /// Every rule the kernel builds: a `pub fn` whose signature returns a
    /// theorem. Read the signature, not the body, so the answer is the kernel's
    /// list and not a copy of it kept here.
    fn kernel_rule_names(source: &str) -> std::collections::BTreeSet<String> {
        let mut out = std::collections::BTreeSet::new();
        let mut rest = source;
        while let Some(at) = rest.find("pub fn ") {
            let after = &rest[at + "pub fn ".len()..];
            let name: String = after
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            let tail = &after[name.len()..];
            let end = tail.find('{').unwrap_or(tail.len());
            if !name.is_empty() && tail[..end].contains("Result<Thm") {
                out.insert(name);
            }
            rest = &after[end.min(after.len())..];
        }
        out
    }

    /// The places this source reaches the kernel's rules directly: the line, and
    /// the rule it names there.
    ///
    /// A rule is direct when the name resolves to the kernel - a glob, an explicit
    /// kernel import the recorder does not shadow, or a `kernel::` path - and the
    /// module calls it. A call through the recorder's own name is not direct, which
    /// is why the imports are read and not just the calls.
    fn direct_kernel_sites(
        source: &str,
        rules: &std::collections::BTreeSet<String>,
    ) -> Vec<(usize, String)> {
        let mut glob = false;
        let mut imported: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        let mut recorded: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        let mut rest = source;
        while let Some(at) = rest.find("use ") {
            let after = &rest[at..];
            let Some(end) = after.find(';') else { break };
            let stmt = &after[..end];
            if stmt.contains("kernel::*") {
                glob = true;
            }
            for (from, into) in [("kernel::{", 0), ("recorder::{", 1)] {
                let Some(p) = stmt.find(from) else { continue };
                let Some(close) = stmt[p..].find('}') else { continue };
                for name in stmt[p + from.len()..p + close].split(',') {
                    let name = name.trim().split(" as ").next().unwrap_or("").trim().to_string();
                    if name.is_empty() {
                        continue;
                    }
                    if into == 0 {
                        imported.insert(name);
                    } else {
                        recorded.insert(name);
                    }
                }
            }
            if stmt.contains("recorder::*") {
                recorded.extend(rules.iter().cloned());
            }
            rest = &after[end..];
        }
        let mut in_scope: std::collections::BTreeSet<String> = if glob {
            rules.iter().cloned().collect()
        } else {
            std::collections::BTreeSet::new()
        };
        for name in imported {
            if rules.contains(&name) {
                in_scope.insert(name);
            }
        }
        for name in &recorded {
            in_scope.remove(name);
        }
        let mut sites: Vec<(usize, String)> = Vec::new();
        for (i, line) in source.lines().enumerate() {
            let code = line.split("//").next().unwrap_or("");
            if code.trim_start().starts_with("use ") {
                continue;
            }
            for name in rules {
                if code.contains(&format!("kernel::{name}(")) {
                    sites.push((i + 1, name.clone()));
                    continue;
                }
                if !in_scope.contains(name) {
                    continue;
                }
                let mut from = 0;
                while let Some(p) = code[from..].find(name.as_str()) {
                    let at = from + p;
                    let before = code[..at].chars().last();
                    let after = code[at + name.len()..].trim_start();
                    let bare = !before.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == ':');
                    if bare && after.starts_with('(') {
                        sites.push((i + 1, name.clone()));
                    }
                    from = at + name.len();
                }
            }
        }
        sites.sort();
        sites
    }

    /// The modules that reach the kernel's rules directly, and how many of the
    /// rules each one names. Every one of them builds theorems the recorder never
    /// sees, so `trace_complete` answers `Ok` on the absence and nothing counts
    /// the hole: `kraft` is twenty-nine theorems in that state.
    ///
    /// The list may only shrink. A module that leaves it fails this test until the
    /// row goes, which is the same rule `kernel`'s `UNWRAPPED` keeps; a module
    /// that joins it fails until a row arrives.
    const BYPASS: [(&str, usize); 11] = [
        ("bits", 4),
        ("bounds", 48),
        ("chain", 2),
        ("data", 61),
        ("eisenstein", 4),
        ("kraft", 641),
        ("machine", 45),
        ("pi", 7),
        ("pow", 146),
        ("tensor", 7),
        ("tiff", 61),
    ];

    /// Every module in the crate, against the kernel's rule list.
    ///
    /// The gate covered three modules by name (`prove`, `peano`, `total`) and the
    /// kernel grew rules in eleven more places. A list of three is a list of the
    /// places somebody looked at.
    #[test]
    fn every_module_in_the_crate_is_scanned_for_a_kernel_rule() {
        let rules = kernel_rule_names(include_str!("kernel.rs"));
        assert!(
            rules.len() > 40,
            "the scan found {} rules, so it is not reading the kernel it thinks it is",
            rules.len()
        );
        let mut found: Vec<(String, usize)> = Vec::new();
        let mut report = String::new();
        for (file, source) in crate_modules() {
            if ["kernel.rs", "recorder.rs", "artifact.rs"].contains(&file.as_str()) {
                continue;
            }
            let sites = direct_kernel_sites(&source, &rules);
            if sites.is_empty() {
                continue;
            }
            found.push((file.trim_end_matches(".rs").to_string(), sites.len()));
            for (line, rule) in sites {
                report.push_str(&format!("\n  {file}:{line} {rule}"));
            }
        }
        let pinned: Vec<(String, usize)> = BYPASS.iter().map(|(m, n)| (m.to_string(), *n)).collect();
        assert_eq!(
            found, pinned,
            "a module that reaches the kernel directly is a module whose theorems the recorder \
             never sees. The list may only shrink: drop the row in the commit that moves the \
             module onto the recorder, and add the row in the commit that finds a new one. \
             The sites found:{report}"
        );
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

    /// The theorems the gate cannot reach on this machine, each with why.
    ///
    /// This list may only shrink. A name here that the tree no longer has, or no
    /// longer calls `emittable`, fails the gate, so it cannot quietly become the
    /// place where a broken derivation hides.
    const UNMEASURED: &[(&str, &str)] = &[(
        "affine_compose_is_associative",
        "592,779 steps: emitting it alone exhausts the memory ceiling",
    )];

    /// Every `emittable` theorem emits, and the checker replays what it emits.
    ///
    /// `derivation_state` says a theorem has a derivation worth writing down.
    /// This test is what makes that a claim: a theorem that cannot be emitted, or
    /// whose artifact the checker refuses, fails here with its module, its name
    /// and the reason the checker gave.
    #[test]
    fn every_emittable_theorem_emits_and_the_checker_replays_it() {
        let mut measured = 0usize;
        let mut failures: Vec<String> = Vec::new();
        let mut seen: Vec<&str> = Vec::new();
        let mut unemittable: std::collections::BTreeMap<&str, usize> = Default::default();
        for (module, list) in crate::catalogue::MODULES {
            for (name, thm) in list().expect("the module builds") {
                let state = thm.derivation_state();
                if state != "emittable" {
                    *unemittable.entry(state).or_default() += 1;
                    continue;
                }
                if let Some((_, why)) = UNMEASURED.iter().find(|(unmeasured, _)| *unmeasured == name) {
                    println!("unmeasured {module}::{name}: {why}");
                    seen.push(name);
                    continue;
                }
                measured += 1;
                match super::emit(&thm) {
                    Ok(text) => {
                        if let Err(refusals) = crate::artifact::check(&text) {
                            let reason = format!("{module}::{name}: {}", refusals.join(" | "));
                            println!("FAIL {reason}");
                            failures.push(reason);
                        }
                    }
                    Err(e) => {
                        let reason = format!("{module}::{name}: emit refused: {e:?}");
                        println!("FAIL {reason}");
                        failures.push(reason);
                    }
                }
            }
        }
        for (unmeasured, _) in UNMEASURED {
            assert!(
                seen.contains(unmeasured),
                "`{unmeasured}` is listed as unmeasured and the tree no longer calls it emittable"
            );
        }
        assert!(
            failures.is_empty(),
            "{} of {measured} measured theorems do not check: {failures:#?}",
            failures.len()
        );
        println!(
            "gate: {measured} measured, {} unmeasured, and of the rest: {unemittable:?}",
            UNMEASURED.len()
        );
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
