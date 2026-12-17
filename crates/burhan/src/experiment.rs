//! The experimenter: relations between the library's own objects.
//!
//! A third thing beside the calculator (`calc`) and the kernel. It adds no rule, it
//! states nothing the tree cannot already state, and it proves nothing the kernel
//! would not prove on its own. What it does is read what the library already holds -
//! the entries in `library.proofs`, their statements, the named variables their
//! statements bind, and the constants that appear in them - and try relations
//! between those objects, keeping only the ones that measurably lower the number of
//! variables a computation between them needs.
//!
//! # What a relation is here
//!
//! An object is a library entry: a closed statement over named variables. Two
//! objects meet when one of them can be read as an instance of the other, or as a
//! part of the other: a substitution `sigma` over the source's variables whose
//! image is a term over the host's variables, such that `sigma(source)` is a
//! statement that occurs inside the host's. The relation is that instance, and it
//! is stored in one direction only.
//!
//! The measure is the number of distinct variables the computation needs.
//!
//! - **Before**: the variables the source's own statement is written over. That is
//!   what the computation costs while it uses the general law.
//! - **After**: the variables the instance needs, once the substitution has been
//!   made. That is what the same computation costs through the host.
//!
//! The relation is kept when the second number is smaller, which happens exactly
//! when the substitution identifies two of the source's variables or fixes one at a
//! constant. The two numbers are stored beside the relation, because a relation
//! without its measurement is a claim.
//!
//! The first version of this measure was the union of both objects' variables
//! against the instance's, and it kept everything: a substitution that renames the
//! source into the host's letters always removes the source's own vocabulary, so the
//! second number was smaller by construction and the filter never fired. A count
//! that cannot come out the other way is not a measurement.
//!
//! # The three decisions this module is built on
//!
//! 1. **A relation is kept only when it lowers the measured count.** A relation
//!    that is true and lowers nothing is recorded in [`Tried`] with its numbers and
//!    its reason, and it is not a registry entry.
//! 2. **A stored relation rewrites one way.** Both directions of a bridge would let
//!    a simplifier cycle and gain nothing, so an unordered pair of objects carries
//!    at most one relation: the direction with the larger saving. The other
//!    direction is recorded as [`Discard::Reversed`].
//! 3. **The proof goes through the kernel like any other script.** A candidate is
//!    proved by `kernel::run_script` on a script this module writes, `intros` then
//!    `identity`. There is no second checker and no shortcut: a candidate that the
//!    kernel does not close is discarded with the kernel's own words, never stored
//!    with a hole.
//!
//! # The classes it rejects, and why
//!
//! Every candidate that is not stored is kept in [`Tried`] with its numbers and one
//! reason, so the search can be read back instead of guessed at:
//!
//! - [`Discard::NoGain`] - true, proved, and the instance needs as many variables as
//!   the source did. This is the largest class by far: a substitution that renames
//!   one object's variables onto another's lowers nothing.
//! - [`Discard::Renaming`] - the substitution is a bijection onto variables, so the
//!   instance is the same statement under other letters and needs exactly as many
//!   variables. The count does not fall for a renaming, and the run's own numbers say
//!   so on every row: before and after are equal on all 1,520 of them.
//! - [`Discard::Captures`] - an image mentions a name the source binds inside itself.
//!   Substituting `n := k` into `even_or_odd` gives a statement whose `k` is the bound
//!   one, and the first run measured that as a fall of one: it was a capture, and it
//!   was labelled a renaming because the image was a bare variable.
//! - [`Discard::Vacuous`] - the two sides are the same computation once the
//!   environment has reduced them. `1 + p = p + 1` is one of these: the kernel
//!   finishes it by unfolding, and there is no relation in it.
//! - [`Discard::Narrowed`] - the substitution fixes a variable at a constant. True,
//!   one variable cheaper, and it narrows the source to a case rather than connecting
//!   it to the host. Without this rule the run kept eleven specialisations of
//!   `power_unique_at_an_exponent` at `c := 1, 0, 2, 8, ...`.
//! - [`Discard::NotProvable`] - the kernel did not close the instance from any script
//!   this module writes. What is left in this class is one shape: a statement whose
//!   goal is not an equation at all, which here means `<=` or an `exists`, because the
//!   surface has no step that takes one apart.
//! - [`Discard::AlreadyInLibrary`] and [`Discard::AlreadyHeld`] - the instance is a
//!   statement the tree already holds, or the same instance found from a second host.
//! - [`Discard::Reversed`] - the same bridge the other way, where the other direction
//!   saves more. One direction per pair is what keeps a simplifier from cycling.
//!
//! # What it does not do
//!
//! It does not add a theorem to the library, and it does not touch a module's
//! `derived()` list. The registry it writes is `relations.proofs`, one entry per
//! stored relation, each carrying its proof as a script so the file can be re-run
//! by the same interpreter that produced it (`tests/experiment.rs` re-runs it).

use std::collections::{BTreeMap, BTreeSet};

use crate::kernel::{self, Env, Prop, Term};
use crate::script;
use crate::show;

/// The library the objects are read from.
const LIBRARY: &str = include_str!("../library.proofs");

/// One entry of the library, as the file writes it.
#[derive(Clone, Debug)]
pub struct Entry {
    /// The name the entry is registered under.
    pub name: String,
    /// Its `state:` line: `closed ...` or `refused ...`.
    pub state: String,
    /// Its `goal:` line, the statement the entry proves.
    pub goal: String,
}

impl Entry {
    /// Whether the entry is a theorem: a statement the kernel closed.
    pub fn closed(&self) -> bool {
        self.state.starts_with("closed")
    }
}

/// The library, in the order the file lists it.
pub fn entries() -> Vec<Entry> {
    entries_in(LIBRARY)
}

/// The same, from any text in the library's format.
pub fn entries_in(text: &str) -> Vec<Entry> {
    let mut out: Vec<Entry> = Vec::new();
    let mut current: Option<Entry> = None;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("=== ") {
            if let Some(done) = current.take() {
                out.push(done);
            }
            current = Some(Entry {
                name: rest.trim().to_string(),
                state: String::new(),
                goal: String::new(),
            });
            continue;
        }
        let Some(entry) = current.as_mut() else { continue };
        if let Some(rest) = line.strip_prefix("state: ") {
            entry.state = rest.trim().to_string();
        } else if let Some(rest) = line.strip_prefix("goal: ") {
            if entry.goal.is_empty() {
                entry.goal = rest.trim().to_string();
            }
        }
    }
    if let Some(done) = current {
        out.push(done);
    }
    out.retain(|e| !e.goal.is_empty());
    out
}

/// An object the experimenter tries relations between.
#[derive(Clone, Debug)]
pub struct Object {
    /// The library entry it is.
    pub name: String,
    /// The statement the entry proves, binders closed over it.
    pub goal: Prop,
    /// The variables its statement leaves free, in the order they first appear.
    pub vars: Vec<String>,
    /// Every side of every equation in the statement: the terms it computes with.
    pub sides: Vec<Term>,
}

impl Object {
    /// The object an entry is, or `None` when the entry is not a theorem or its
    /// statement does not read.
    pub fn of(entry: &Entry) -> Option<Object> {
        if !entry.closed() {
            return None;
        }
        let goal = script::parse_goal(&entry.goal).ok()?;
        // The variables the statement is written over: the binders it opens, kept
        // only when the body under them actually uses the name. A binder the body
        // never mentions is a letter, and counting it would inflate every number
        // this module prints.
        let mut bound: Vec<String> = Vec::new();
        let mut body = &goal;
        while let Prop::All(x, inner) = body {
            bound.push(x.clone());
            body = inner;
        }
        let used = show::free_vars(body);
        let mut vars = Vec::new();
        for name in bound {
            if used.contains(&name) && !vars.contains(&name) {
                vars.push(name);
            }
        }
        for name in used {
            if !vars.contains(&name) {
                vars.push(name);
            }
        }
        let mut sides = Vec::new();
        collect_sides(&goal, &mut sides);
        Some(Object { name: entry.name.clone(), goal, vars, sides })
    }
}

/// Every side of every equation in a statement, in reading order.
fn collect_sides(p: &Prop, out: &mut Vec<Term>) {
    match p {
        Prop::Eq(a, b) => {
            out.push(a.clone());
            out.push(b.clone());
        }
        Prop::All(_, body) | Prop::Exists(_, body) => collect_sides(body, out),
        Prop::Imp(a, b) | Prop::And(a, b) | Prop::Or(a, b) => {
            collect_sides(a, out);
            collect_sides(b, out);
        }
        Prop::False | Prop::Call(_, _) => {}
    }
}

/// A relation the experimenter kept: a source object read as an instance in the
/// host object's variables, with the two counts that justify it.
#[derive(Clone, Debug)]
pub struct Relation {
    /// The name the registry stores it under.
    pub name: String,
    /// The object the substitution is applied to.
    pub source: String,
    /// The object whose statement the instance is a part of.
    pub host: String,
    /// The substitution, each source variable and the term it went to.
    pub bind: Vec<(String, String)>,
    /// The variables of the computation between the two objects before the relation.
    pub before: Vec<String>,
    /// The variables of the instance, which is what the computation needs after it.
    pub after: Vec<String>,
    /// The statement the instance makes.
    pub statement: Prop,
    /// The goal text the proof states.
    pub goal: String,
    /// The script that proves it, exactly as the kernel ran it.
    pub script: String,
    /// Kernel steps behind the instance.
    pub steps: usize,
    /// Binders the proof introduced.
    pub aux_vars: usize,
}

impl Relation {
    /// How many variables the relation removes from the computation.
    pub fn saved(&self) -> usize {
        self.before.len() - self.after.len()
    }

    /// The entry as the registry file writes it.
    pub fn entry(&self) -> String {
        let bind = self
            .bind
            .iter()
            .map(|(k, v)| format!("{k}:={v}"))
            .collect::<Vec<_>>()
            .join(" ");
        let mut out = String::new();
        out.push_str(&format!("=== {}\n", self.name));
        out.push_str(&format!("source: {}\n", self.source));
        out.push_str(&format!("host: {}\n", self.host));
        out.push_str(&format!("bind: {bind}\n"));
        out.push_str(&format!(
            "measure: before={} after={} saved={}\n",
            self.before.len(),
            self.after.len(),
            self.saved()
        ));
        out.push_str(&format!("before: {}\n", self.before.join(" ")));
        out.push_str(&format!("after: {}\n", self.after.join(" ")));
        out.push_str(&format!(
            "state: closed steps={} aux_vars={}\n",
            self.steps, self.aux_vars
        ));
        out.push_str(&self.script);
        out
    }

    /// The relation as one line, for a report.
    pub fn line(&self) -> String {
        format!(
            "{}: {} -> {} | before {} [{}] after {} [{}] saved {} | steps {} aux_vars {} | {}",
            self.name,
            self.source,
            self.host,
            self.before.len(),
            self.before.join(","),
            self.after.len(),
            self.after.join(","),
            self.saved(),
            self.steps,
            self.aux_vars,
            show::show(&self.statement)
        )
    }
}

/// Why a candidate is not a registry entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Discard {
    /// The substitution only renames the source's variables, and it is a bijection
    /// on them, so the instance is the same statement under other letters and needs
    /// exactly as many variables. It is named apart from [`Discard::NoGain`] because
    /// the reason it lowers nothing is structural, not incidental.
    Renaming,
    /// The instance needs as many variables as the computation already had, so the
    /// relation lowers nothing.
    NoGain { before: usize, after: usize },
    /// The instance is a statement the library already holds, under a name.
    AlreadyInLibrary(String),
    /// The kernel did not close the instance from the script the experimenter writes.
    NotProvable(String),
    /// The same relation in the other direction is stored, with a larger saving.
    Reversed(String),
    /// The same instance was found from another host first, and is stored once.
    AlreadyHeld(String),
    /// The instance says `t = t`: the substitution made the statement say nothing.
    Vacuous,
    /// The substitution would capture a variable: an image mentions a name the source
    /// binds inside itself, so the instance says something the source does not.
    Captures,
    /// The substitution fixes a variable at a constant. The instance is true and it
    /// does need fewer variables, and what it did is narrow the source to a case
    /// rather than connect it to the host: a computation does not get cheaper by
    /// being about `1`.
    Narrowed,
}

impl Discard {
    /// The reason as one word, for a report's column.
    pub fn word(&self) -> &'static str {
        match self {
            Discard::Renaming => "renaming",
            Discard::NoGain { .. } => "no-gain",
            Discard::AlreadyInLibrary(_) => "already-in-library",
            Discard::NotProvable(_) => "not-provable",
            Discard::Reversed(_) => "reversed",
            Discard::AlreadyHeld(_) => "held",
            Discard::Vacuous => "vacuous",
            Discard::Narrowed => "narrowed",
            Discard::Captures => "captures",
        }
    }

    /// The reason as a sentence.
    pub fn say(&self) -> String {
        match self {
            Discard::Renaming => {
                "the substitution only renames the source's variables".to_string()
            }
            Discard::NoGain { before, after } => {
                format!("before {before} variables, after {after}: the relation lowers nothing")
            }
            Discard::AlreadyInLibrary(name) => {
                format!("the instance is the statement of `{name}`, which the library holds")
            }
            Discard::NotProvable(why) => format!("the kernel refused the instance: {why}"),
            Discard::Reversed(kept) => {
                format!("`{kept}` is the same bridge the other way, with a larger saving")
            }
            Discard::AlreadyHeld(name) => {
                format!("the same instance is stored once, as `{name}`")
            }
            Discard::Vacuous => "the instance says `t = t`, which states nothing".to_string(),
            Discard::Captures => {
                "an image mentions a name the source binds inside itself, so the instance captures it".to_string()
            }
            Discard::Narrowed => {
                "the substitution fixes a variable at a constant, so it narrows the source rather than connecting it to the host".to_string()
            }
        }
    }
}

/// A candidate that was tried and is not an entry, with its reason.
#[derive(Clone, Debug)]
pub struct Tried {
    /// The object the substitution is applied to.
    pub source: String,
    /// The object it was matched against.
    pub host: String,
    /// The substitution, as the registry would write it.
    pub bind: String,
    /// The count before, when the candidate got as far as being measured.
    pub before: usize,
    /// The count after, when the candidate got as far as being measured.
    pub after: usize,
    /// Why it is not stored.
    pub reason: Discard,
}

impl Tried {
    /// The candidate as one line.
    pub fn line(&self) -> String {
        format!(
            "{} -> {} [{}] before {} after {}: {} ({})",
            self.source,
            self.host,
            self.bind,
            self.before,
            self.after,
            self.reason.word(),
            self.reason.say()
        )
    }
}

/// What one run of the experimenter came to.
pub struct Outcome {
    /// The relations kept, one per unordered pair of objects, in the library's order.
    pub kept: Vec<Relation>,
    /// Every candidate tried and not kept.
    pub tried: Vec<Tried>,
    /// How many objects were read.
    pub objects: usize,
    /// How many entries the library holds.
    pub entries: usize,
}

impl Outcome {
    /// The registry file: the kept relations, in the order they were found.
    pub fn registry(&self) -> String {
        let mut out = String::new();
        out.push_str("# The relations: what the experimenter kept, one direction each.\n");
        out.push_str("# Written by `cargo run -p burhan --bin burhan-experiment -- --write`.\n");
        out.push_str("# Every entry is a script; `tests/experiment.rs` re-runs each one and\n");
        out.push_str("# holds it to the counts on its own `measure:` line.\n");
        out.push_str(&format!("# {} entries.\n", self.kept.len()));
        for relation in &self.kept {
            out.push('\n');
            out.push_str(&relation.entry());
        }
        out
    }

    /// The report the command prints.
    pub fn report(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!(
            "objects: {} closed entries of {}\n",
            self.objects, self.entries
        ));
        out.push_str(&format!("kept: {}\n", self.kept.len()));
        for relation in &self.kept {
            out.push_str(&format!("  {}\n", relation.line()));
        }
        out.push_str(&format!("tried and discarded: {}\n", self.tried.len()));
        for tried in &self.tried {
            out.push_str(&format!("  {}\n", tried.line()));
        }
        out
    }
}

// --- the search -------------------------------------------------------------

/// Run the experimenter over the library.
pub fn run() -> Outcome {
    run_on(&entries())
}

/// The same, over entries the caller supplies.
pub fn run_on(entries: &[Entry]) -> Outcome {
    let objects: Vec<Object> = entries.iter().filter_map(Object::of).collect();
    let held: BTreeMap<String, String> = objects
        .iter()
        .map(|o| (canonical(&o.goal), o.name.clone()))
        .collect();
    let env = Env::nat();
    let mut tried: Vec<Tried> = Vec::new();
    let mut proved: Vec<(Relation, (String, String))> = Vec::new();

    for source in &objects {
        for host in &objects {
            if source.name == host.name {
                continue;
            }
            let pair = unordered(&source.name, &host.name);
            for candidate in candidates(source, host) {
                let (before, after, instance) = measure(source, host, &candidate.bind);
                let bind = describe(&candidate.bind);
                let record = |reason: Discard| Tried {
                    source: source.name.clone(),
                    host: host.name.clone(),
                    bind: bind.clone(),
                    before: before.len(),
                    after: after.len(),
                    reason,
                };
                if captures(&source.goal, &candidate.bind) {
                    tried.push(record(Discard::Captures));
                    continue;
                }
                if is_renaming(&candidate.bind, &source.vars) {
                    tried.push(record(Discard::Renaming));
                    continue;
                }
                if narrows(&candidate.bind) {
                    tried.push(record(Discard::Narrowed));
                    continue;
                }
                if after.len() >= before.len() {
                    tried.push(record(Discard::NoGain {
                        before: before.len(),
                        after: after.len(),
                    }));
                    continue;
                }
                if vacuous(&instance) {
                    tried.push(record(Discard::Vacuous));
                    continue;
                }
                let key = canonical(&instance);
                if let Some(name) = held.get(&key) {
                    tried.push(record(Discard::AlreadyInLibrary(name.clone())));
                    continue;
                }
                let goal = show::show(&instance);
                let scripts = scripts_for(&instance);
                let mut closed = None;
                let mut refusal = String::new();
                for script in &scripts {
                    match kernel::run_script(&env, script) {
                        Ok(thm) => {
                            closed = Some((thm, script.clone()));
                            break;
                        }
                        Err(why) => refusal = why,
                    }
                }
                match closed {
                    Some((thm, script)) => proved.push((
                        Relation {
                            name: name_for(source, host, &candidate.bind),
                            source: source.name.clone(),
                            host: host.name.clone(),
                            bind: candidate
                                .bind
                                .iter()
                                .map(|(k, v)| (k.clone(), show::show_term(v)))
                                .collect(),
                            before,
                            after,
                            statement: instance,
                            goal,
                            script,
                            steps: thm.steps(),
                            aux_vars: thm.aux_vars(),
                        },
                        pair.clone(),
                    )),
                    None => tried.push(record(Discard::NotProvable(refusal))),
                }
            }
        }
    }

    // One relation per unordered pair, and the larger saving wins: a bridge stored
    // both ways would let a simplifier cycle and gain nothing.
    let mut best: BTreeMap<(String, String), usize> = BTreeMap::new();
    for (index, (relation, pair)) in proved.iter().enumerate() {
        let saving = relation.saved();
        match best.get(pair) {
            Some(&at) if proved[at].0.saved() >= saving => {}
            _ => {
                best.insert(pair.clone(), index);
            }
        }
    }
    let mut kept: Vec<Relation> = Vec::new();
    for (index, (relation, pair)) in proved.iter().enumerate() {
        if best.get(pair) == Some(&index) {
            kept.push(relation.clone());
        } else {
            let winner = &proved[best[pair]].0.name;
            tried.push(Tried {
                source: relation.source.clone(),
                host: relation.host.clone(),
                bind: describe_bind(&relation.bind),
                before: relation.before.len(),
                after: relation.after.len(),
                reason: Discard::Reversed(winner.clone()),
            });
        }
    }
    // One relation per statement: the same instance found from several hosts is one
    // relation, and the first host in the library's order is the one it names.
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    let mut unique: Vec<Relation> = Vec::new();
    for relation in kept.drain(..) {
        let key = canonical(&relation.statement);
        if let Some(&at) = seen.get(&key) {
            tried.push(Tried {
                source: relation.source.clone(),
                host: relation.host.clone(),
                bind: describe_bind(&relation.bind),
                before: relation.before.len(),
                after: relation.after.len(),
                reason: Discard::AlreadyHeld(unique[at].name.clone()),
            });
            continue;
        }
        seen.insert(key, unique.len());
        unique.push(relation);
    }
    let mut kept = unique;
    // The library's order, so the registry does not depend on the walk.
    let order: BTreeMap<&str, usize> = objects
        .iter()
        .enumerate()
        .map(|(i, o)| (o.name.as_str(), i))
        .collect();
    kept.sort_by_key(|r| (order[r.source.as_str()], order[r.host.as_str()]));

    Outcome { kept, tried, objects: objects.len(), entries: entries.len() }
}

fn describe_bind(bind: &[(String, String)]) -> String {
    bind.iter()
        .map(|(k, v)| format!("{k}:={v}"))
        .collect::<Vec<_>>()
        .join(" ")
}

/// One substitution the matcher found.
struct Candidate {
    bind: BTreeMap<String, Term>,
}

/// Every substitution that reads `source` as an instance inside `host`.
fn candidates(source: &Object, host: &Object) -> Vec<Candidate> {
    let mut out: Vec<Candidate> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let pattern_vars: BTreeSet<String> = source.vars.iter().cloned().collect();
    for pattern in &source.sides {
        for target in &host.sides {
            for sub in subterms(target) {
                let mut found: Vec<BTreeMap<String, Term>> = Vec::new();
                let mut bind = BTreeMap::new();
                collect_matches(pattern, &sub, &pattern_vars, &mut bind, &mut found);
                for bind in found {
                    if bind.is_empty() {
                        continue;
                    }
                    let key = describe(&bind);
                    if !seen.insert(key) {
                        continue;
                    }
                    out.push(Candidate { bind });
                    if out.len() >= 24 {
                        return out;
                    }
                }
            }
        }
    }
    out
}

/// Every consistent way the pattern reads as the target, with the pattern's
/// variables standing for terms.
fn collect_matches(
    pattern: &Term,
    target: &Term,
    pvars: &BTreeSet<String>,
    bind: &mut BTreeMap<String, Term>,
    out: &mut Vec<BTreeMap<String, Term>>,
) {
    match pattern {
        Term::Var(v) if pvars.contains(v) => {
            if matches!(target, Term::Name(_)) {
                return;
            }
            match bind.get(v) {
                Some(prev) => {
                    if prev == target {
                        out.push(bind.clone());
                    }
                }
                None => {
                    bind.insert(v.clone(), target.clone());
                    out.push(bind.clone());
                    bind.remove(v);
                }
            }
        }
        Term::Lit(n) => {
            if matches!(target, Term::Lit(m) if m == n) {
                out.push(bind.clone());
            }
        }
        Term::Name(n) => {
            if matches!(target, Term::Name(m) if m == n) {
                out.push(bind.clone());
            }
        }
        Term::Succ(a) => {
            if let Term::Succ(b) = target {
                collect_matches(a, b, pvars, bind, out);
            }
        }
        Term::App(f, args) => {
            if let Term::App(g, targs) = target {
                if f == g && args.len() == targs.len() {
                    let mut binds = vec![bind.clone()];
                    for (a, t) in args.iter().zip(targs.iter()) {
                        let mut next = Vec::new();
                        for b in &binds {
                            let mut b = b.clone();
                            collect_matches(a, t, pvars, &mut b, &mut next);
                        }
                        binds = next;
                        if binds.is_empty() {
                            return;
                        }
                    }
                    out.extend(binds);
                }
            }
        }
        _ => {}
    }
}

/// Every subterm of a term, the term itself included.
fn subterms(t: &Term) -> Vec<Term> {
    let mut out = vec![t.clone()];
    match t {
        Term::Succ(a) => out.extend(subterms(a)),
        // The head of an application is not a term a variable may stand for: a
        // variable is a number here, and `add` is not one. Matching one cost a run
        // its first answer (`mul(add, 1) = add`, from `04_unit_mul`), which the
        // kernel accepted and which means nothing.
        Term::App(_, args) => {
            for a in args {
                out.extend(subterms(a));
            }
        }
        _ => {}
    }
    out
}

/// The two counts, and the instance that carries the second.
///
/// `before` is what the source's own statement needs: the variables it is written
/// over. `after` is what the instance needs: the variables the same statement needs
/// once the substitution has been made. A relation is kept when the second is
/// smaller, which happens exactly when the substitution identifies two of the
/// source's variables or fixes one at a constant.
fn measure(
    source: &Object,
    _host: &Object,
    bind: &BTreeMap<String, Term>,
) -> (Vec<String>, Vec<String>, Prop) {
    let before = source.vars.clone();
    let (body, _binders) = strip(&source.goal);
    let substituted = subst_prop(&body, bind);
    let mut after: Vec<String> = Vec::new();
    for v in show::free_vars(&substituted) {
        if !after.contains(&v) {
            after.push(v);
        }
    }
    (before, after, close(&substituted))
}

/// A statement without its binders, and the binders it opened.
fn strip(goal: &Prop) -> (Prop, Vec<String>) {
    let mut binders = Vec::new();
    let mut body = goal.clone();
    while let Prop::All(x, inner) = body {
        binders.push(x);
        body = *inner;
    }
    (body, binders)
}

/// The statement closed over the variables it leaves free.
fn close(body: &Prop) -> Prop {
    let mut free: Vec<String> = Vec::new();
    for v in show::free_vars(body) {
        if !free.contains(&v) {
            free.push(v);
        }
    }
    let mut out = body.clone();
    for name in free.into_iter().rev() {
        out = Prop::All(name, Box::new(out));
    }
    out
}

fn subst_prop(p: &Prop, bind: &BTreeMap<String, Term>) -> Prop {
    match p {
        Prop::Eq(a, b) => Prop::Eq(subst_term(a, bind), subst_term(b, bind)),
        Prop::Imp(a, b) => Prop::Imp(
            Box::new(subst_prop(a, bind)),
            Box::new(subst_prop(b, bind)),
        ),
        Prop::And(a, b) => Prop::And(
            Box::new(subst_prop(a, bind)),
            Box::new(subst_prop(b, bind)),
        ),
        Prop::Or(a, b) => Prop::Or(
            Box::new(subst_prop(a, bind)),
            Box::new(subst_prop(b, bind)),
        ),
        Prop::False => Prop::False,
        Prop::Call(name, args) => {
            Prop::Call(name.clone(), args.iter().map(|a| subst_term(a, bind)).collect())
        }
        Prop::All(x, body) => {
            let mut inner = bind.clone();
            inner.remove(x);
            Prop::All(x.clone(), Box::new(subst_prop(body, &inner)))
        }
        Prop::Exists(x, body) => {
            let mut inner = bind.clone();
            inner.remove(x);
            Prop::Exists(x.clone(), Box::new(subst_prop(body, &inner)))
        }
    }
}

fn subst_term(t: &Term, bind: &BTreeMap<String, Term>) -> Term {
    match t {
        Term::Var(v) => bind.get(v).cloned().unwrap_or_else(|| t.clone()),
        Term::Lit(_) | Term::Name(_) => t.clone(),
        Term::Succ(a) => Term::Succ(Box::new(subst_term(a, bind))),
        Term::App(f, args) => Term::App(
            Box::new(subst_term(f, bind)),
            args.iter().map(|a| subst_term(a, bind)).collect(),
        ),
    }
}

/// The scripts the experimenter writes for a candidate, in the order it tries them.
///
/// The first is `intros` then `identity`, which is what most candidates need. The
/// second exists because a statement with a hypothesis is not an equation: after
/// `intros` the goal is an equation under an assumption, and `identity` reads no
/// assumption. `rewrite` with that assumption is the tree's own step for it, and it
/// is written from the instance's own antecedent, not from the source's script, so
/// nothing is carried over that the candidate does not say.
fn scripts_for(goal: &Prop) -> Vec<String> {
    let text = show::show(goal);
    let binders = matches!(goal, Prop::All(_, _));
    let intro = if binders { "  intros\n" } else { "" };
    let mut out = vec![format!("script 1\ngoal: {text}\nsteps:\n{intro}  identity\n")];
    let (body, _) = strip(goal);
    if let Prop::Imp(ante, _) = &body {
        if let Prop::Eq(_, _) = **ante {
            let equation = show::show(ante);
            out.push(format!(
                "script 1\ngoal: {text}\nsteps:\n{intro}  rewrite {equation}\n  identity\n"
            ));
            out.push(format!(
                "script 1\ngoal: {text}\nsteps:\n{intro}  rewrite {equation}\n  assumption\n"
            ));
        }
    }
    out
}

/// Whether the substitution fixes any of the source's variables at a closed term.
///
/// A closed image is a case, not a bridge. The run before this rule existed kept
/// eleven specialisations of `power_unique_at_an_exponent` at `c := 1, 0, 2, 8, ...`
/// and fourteen of `rewrite_inside_a_product` with a variable at `1`: every one is
/// true, every one measures one variable fewer, and none of them says anything about
/// the object it was found in.
fn narrows(bind: &BTreeMap<String, Term>) -> bool {
    bind.values().any(|image| {
        let mut free = Vec::new();
        free_vars_term(image, &mut free);
        free.is_empty()
    })
}

fn free_vars_term(t: &Term, out: &mut Vec<String>) {
    match t {
        Term::Var(v) => {
            if !out.contains(v) {
                out.push(v.clone());
            }
        }
        Term::Lit(_) | Term::Name(_) => {}
        Term::Succ(a) => free_vars_term(a, out),
        Term::App(f, args) => {
            free_vars_term(f, out);
            for a in args {
                free_vars_term(a, out);
            }
        }
    }
}

/// Whether the instance says nothing: both sides are the same computation.
///
/// The comparison is after the environment's own reduction, and it has to be. The
/// first run of this module kept `1 + p = p + 1` and `(0 + p) * p = p * p`: neither
/// is literally `t = t`, and both reduce to it, so both are a computation the
/// kernel finishes by unfolding rather than a relation between two objects.
fn vacuous(goal: &Prop) -> bool {
    let (body, _) = strip(goal);
    vacuous_body(&body)
}

fn vacuous_body(body: &Prop) -> bool {
    let env = Env::nat();
    let same = |a: &Term, b: &Term| match (env.normal(a), env.normal(b)) {
        (Ok((x, _)), Ok((y, _))) => x == y,
        _ => a == b,
    };
    match body {
        Prop::Eq(a, b) => same(a, b),
        // An implication whose consequent says nothing says nothing, and one whose
        // antecedent is `t = t` is the consequent with a decoration. Both were kept
        // before this arm existed: `(a + b = a + b) -> a * (a + b) = a * (a + b)` is
        // an entry in the first registry.
        Prop::Imp(a, b) => {
            let antecedent = match &**a {
                Prop::Eq(x, y) => same(x, y),
                _ => false,
            };
            antecedent || vacuous_body(b)
        }
        Prop::And(a, b) | Prop::Or(a, b) => vacuous_body(a) && vacuous_body(b),
        Prop::All(_, inner) | Prop::Exists(_, inner) => vacuous_body(inner),
        _ => false,
    }
}

/// Whether the substitution only renames: every source variable goes to a distinct
/// variable. Such an instance is the same statement under other letters.
fn is_renaming(bind: &BTreeMap<String, Term>, vars: &[String]) -> bool {
    let mut images: Vec<Term> = Vec::new();
    for v in vars {
        // A variable the substitution leaves alone stands for itself. Without this
        // arm a partial substitution that maps `q` to `p` and leaves `p` free read as
        // a bijection, and the two variables it had just made one were counted as
        // two.
        let image = bind.get(v).cloned().unwrap_or_else(|| Term::var(v));
        if !matches!(image, Term::Var(_)) {
            return false;
        }
        if images.contains(&image) {
            return false;
        }
        images.push(image);
    }
    true
}

/// Whether the substitution would capture a variable: some image mentions a name the
/// source binds inside itself.
///
/// `even_or_odd` is `forall n. (exists k. n = k + k) \/ (exists k. n = S(k + k))`,
/// and substituting `n := k` gives a statement whose `k` is the bound one: the
/// instance has no free variable at all, and the measure reported a fall of one for
/// what is a capture. Seventy-one rows of the first run were this, all of them
/// labelled renamings because the image was a bare variable.
fn captures(goal: &Prop, bind: &BTreeMap<String, Term>) -> bool {
    let (body, _) = strip(goal);
    let mut bound: Vec<String> = Vec::new();
    collect_bound(&body, &mut bound);
    bind.values().any(|image| {
        let mut free = Vec::new();
        free_vars_term(image, &mut free);
        free.iter().any(|v| bound.contains(v))
    })
}

fn collect_bound(p: &Prop, out: &mut Vec<String>) {
    match p {
        Prop::All(x, body) | Prop::Exists(x, body) => {
            out.push(x.clone());
            collect_bound(body, out);
        }
        Prop::Imp(a, b) | Prop::And(a, b) | Prop::Or(a, b) => {
            collect_bound(a, out);
            collect_bound(b, out);
        }
        Prop::Eq(_, _) | Prop::False | Prop::Call(_, _) => {}
    }
}

/// A statement with its variables renamed to `v0, v1, ...` in the order they first
/// appear, so two statements that differ only in their letters compare equal.
///
/// The binders come off first: `show::free_vars` answers nothing for a closed
/// `forall`, and the first version of this function compared the instance's renamed
/// body against the entry's original letters, so it never found a duplicate and the
/// registry carried `2 * (R1 + R2) = 2 * R1 + 2 * R2` beside the entry that states it.
fn canonical(goal: &Prop) -> String {
    let (body, _binders) = strip(goal);
    let mut names: Vec<String> = Vec::new();
    for v in show::free_vars(&body) {
        if !names.contains(&v) {
            names.push(v);
        }
    }
    let mut bind = BTreeMap::new();
    for (i, name) in names.iter().enumerate() {
        bind.insert(name.clone(), Term::var(&format!("v{i}")));
    }
    show::show(&subst_prop(&body, &bind))
}

/// The substitution as the registry writes it.
fn describe(bind: &BTreeMap<String, Term>) -> String {
    bind.iter()
        .map(|(k, v)| format!("{k}:={}", show::show_term(v)))
        .collect::<Vec<_>>()
        .join(" ")
}

/// The two names in the order that does not depend on which is the source.
fn unordered(a: &str, b: &str) -> (String, String) {
    if a <= b {
        (a.to_string(), b.to_string())
    } else {
        (b.to_string(), a.to_string())
    }
}

/// The name a relation is stored under: the source, the host, and what the
/// substitution did, shortest first.
fn name_for(source: &Object, _host: &Object, bind: &BTreeMap<String, Term>) -> String {
    let mut parts: Vec<String> = Vec::new();
    for (k, v) in bind {
        let image = show::show_term(v);
        parts.push(format!("{k}_{}", sanitize(&image)));
    }
    format!("{}_at_{}", source.name, parts.join("_"))
}

fn sanitize(text: &str) -> String {
    text.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect::<String>()
        .trim_matches('_')
        .to_string()
}
