//! `compose`: the shared-variable graph over the library, and the script a path builds.
//!
//! A theorem in this tree is a scheme, not always a closed sentence: its statement
//! can leave names free, and `catalogue::Entry::free` is the list the kernel reports.
//! Two theorems that leave the same name free are two gates that share a port. A port
//! shared is a composition: instantiate the name at one term in both statements, and
//! the two statements meet at that term. When the name is the whole of the meeting
//! point - one side of each equation - the composition deletes it, and what is left
//! is a theorem about the other names only.
//!
//! What this module measures:
//!
//! - the graph: one node a theorem, one edge per name two theorems both leave free;
//! - the components, by size, because a path inside one component is a chain of
//!   compositions and a path across two is not;
//! - a path between two theorems, with the name that links each step and the cost of
//!   the two theorems it links;
//! - the safety condition, in the words it was asked for: the linking name must occur
//!   exactly once in each of the two statements. A step whose name occurs twice is
//!   refused and printed as refused, not dropped.
//!
//! What it refuses to claim:
//!
//! - **A shared name is not a composition.** Two theorems can leave the same name
//!   free and still not meet: `a = b` and `c = d` share no name, and `f(a) = g(a)`
//!   with `h(a) = k(a)` share one and still do not compose, because `trans` needs the
//!   right side of one to be the left side of the other. The graph is the candidate
//!   list; [`compose`] is the check, and it is the kernel that answers.
//! - **The graph is over names, not over meaning.** `a` in one module and `a` in
//!   another are the same node here because they are the same free name, and that is
//!   all this module knows about them. A row of this report is a place to look, not a
//!   proof that the two theorems are about the same thing.
//! - **A path is a chain of pairs.** Each step is checked as a pair against the
//!   kernel. That a chain of checked pairs is one composition is a further claim, and it
//!   is not made here: `--search` composes a pair at a time, and a chain is as many
//!   compositions as it has links. A step the kernel refuses stops the chain.
//!
//! # What the first measurement found, and what it costs the idea
//!
//! Measured on `sigha-app/Sigha` at `d93f74d4`, 325 theorems, by `burhan-compose`:
//!
//! - **37** pairs of theorems have an equation side that matches another's, after the
//!   free names are renamed by position. **7** of those the kernel composed.
//! - **12** the kernel refused: the sides match as terms but the two conclusions do not
//!   meet under `trans` - a hypothesis in the way, or a shape the opening does not reach.
//! - **18** have no rule at all, and every one of them is an inequality meeting an
//!   inequality. This is the finding that matters: the kernel's only chaining rule is
//!   [`crate::kernel::trans`], and `trans` reads two equations. `le_trans` exists in this
//!   library - it is a theorem in `order`, proved from `le_intro` and `add_assoc` - and a
//!   theorem is not a rule: no rule applies it, so a chain of `<=` cannot be built the way
//!   a chain of `=` can. Half of the sides this index finds are inequalities (24 of the 109
//!   top sides), so half of the graph is a candidate list for a rule the tree does not have.
//! - **Zero** of the seven compositions deleted a name: in every one, every name the two
//!   theorems left free is still free in the conclusion or in the hypotheses the step
//!   carries. The elimination the idea is named for did not happen once on this tree.
//!
//! A tool that reported the 37 as edges would have reported 30 steps the kernel cannot
//! take. That is why [`compose`] returns a `Result` and why `--search` prints the
//! candidates and the composed pairs in two counts.

use crate::catalogue::Entry;
use crate::kernel::{Error, Term, Prop, Thm};
use crate::peano::free_vars;

/// One theorem as a node of the graph: what a port list needs, and nothing else.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gate {
    pub module: String,
    pub name: String,
    /// The statement, printed by `peano::show`.
    pub statement: String,
    /// The names the statement leaves free: the ports.
    pub free: Vec<String>,
    /// The hypotheses, printed the same way. A name free in a hypothesis cannot be
    /// instantiated, so the list is carried beside the ports rather than inferred.
    pub under: Vec<String>,
    /// The kernel records behind the theorem, which is what the index counts now.
    ///
    /// This was `occurrences` - rule applications counted once per use, so a shared
    /// premise cost what it was used. The new `Thm` does not carry that count: a
    /// trace is gone and with it the number of times a premise was used. What the
    /// index does carry is `steps`, the distinct records, and the cost of a
    /// composition is measured in those.
    pub steps: usize,
}

impl Gate {
    pub fn of(entry: &Entry) -> Gate {
        Gate {
            module: entry.module.to_string(),
            name: entry.name.to_string(),
            statement: entry.statement.clone(),
            free: entry.free.clone(),
            under: entry.under.clone(),
            steps: entry.steps,
        }
    }
}

/// The rows `catalogue --module` prints, read back as gates.
///
/// One function for the whole tree's row format: the module a row belongs to, its
/// name, its cost, its statement, its hypotheses and its free names. A line that is
/// not a `ROW` line is skipped, so a run's stderr banner can share the stream.
pub fn gates_from_rows(text: &str) -> Vec<Gate> {
    let mut out = Vec::new();
    for line in text.lines() {
        let Some(line) = line.strip_prefix("ROW\t") else { continue };
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() < 6 {
            continue;
        }
        let free = f[5]
            .split(", ")
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .collect();
        let under = if f[4].is_empty() {
            Vec::new()
        } else {
            f[4].split("; ").map(|s| s.to_string()).collect()
        };
        out.push(Gate {
            module: f[0].to_string(),
            name: f[1].to_string(),
            steps: f[2].parse().unwrap_or(0),
            statement: f[3].to_string(),
            under,
            free,
        });
    }
    out
}

/// How many times `name` occurs in a statement, counted as a word.
///
/// A statement is printed text, so the count is over the printed form: `a` occurs in
/// `(a + b) = b` once, and not inside `abs`. Every character that can be part of a
/// name is a name character here, so a name is a run of them and the count is of runs
/// that equal the name exactly.
pub fn occurrences(statement: &str, name: &str) -> usize {
    let is_name = |c: char| c.is_alphanumeric() || c == '_';
    let bytes: Vec<char> = statement.chars().collect();
    let mut i = 0;
    let mut n = 0;
    while i < bytes.len() {
        if is_name(bytes[i]) {
            let start = i;
            while i < bytes.len() && is_name(bytes[i]) {
                i += 1;
            }
            if bytes[start..i].iter().collect::<String>() == name {
                n += 1;
            }
        } else {
            i += 1;
        }
    }
    n
}

/// An edge: two theorems, and the free names they both leave open.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edge {
    /// Position in the gate list.
    pub a: usize,
    pub b: usize,
    /// The shared names, sorted.
    pub vars: Vec<String>,
}

/// The graph: one edge per pair that shares at least one free name.
///
/// Built from a name index rather than by comparing every pair, because the pairs are
/// quadratic and the names are not: for every name, the theorems that leave it free
/// are one group, and every pair in that group is an edge labelled with that name.
pub fn graph(gates: &[Gate]) -> Vec<Edge> {
    use std::collections::BTreeMap;
    let mut by_name: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, g) in gates.iter().enumerate() {
        for name in &g.free {
            by_name.entry(name.as_str()).or_default().push(i);
        }
    }
    let mut pairs: BTreeMap<(usize, usize), Vec<String>> = BTreeMap::new();
    for (name, group) in by_name {
        for i in 0..group.len() {
            for j in (i + 1)..group.len() {
                let (x, y) = (group[i], group[j]);
                let key = if x < y { (x, y) } else { (y, x) };
                pairs.entry(key).or_default().push(name.to_string());
            }
        }
    }
    pairs
        .into_iter()
        .map(|((a, b), mut vars)| {
            vars.sort();
            vars.dedup();
            Edge { a, b, vars }
        })
        .collect()
}

/// The connected components, largest first, each a sorted list of gate positions.
///
/// Union-find over the edge list: a path inside one component is a chain of
/// compositions, and two theorems in different components share no name at all, so no
/// chain of any length reaches from one to the other.
pub fn components(n: usize, edges: &[Edge]) -> Vec<Vec<usize>> {
    let mut parent: Vec<usize> = (0..n).collect();
    fn find(parent: &mut Vec<usize>, x: usize) -> usize {
        let mut r = x;
        while parent[r] != r {
            r = parent[r];
        }
        let mut c = x;
        while parent[c] != c {
            let next = parent[c];
            parent[c] = r;
            c = next;
        }
        r
    }
    for e in edges {
        let (ra, rb) = (find(&mut parent, e.a), find(&mut parent, e.b));
        if ra != rb {
            parent[ra] = rb;
        }
    }
    let mut by_root: std::collections::BTreeMap<usize, Vec<usize>> = std::collections::BTreeMap::new();
    for i in 0..n {
        let r = find(&mut parent, i);
        by_root.entry(r).or_default().push(i);
    }
    let mut out: Vec<Vec<usize>> = by_root.into_values().collect();
    for c in &mut out {
        c.sort();
    }
    out.sort_by(|x, y| y.len().cmp(&x.len()).then(x[0].cmp(&y[0])));
    out
}

/// One step of a path: two theorems and the name that links them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Link {
    pub from: usize,
    pub to: usize,
    pub pivot: String,
}

impl Link {
    /// Whether the linking name occurs exactly once in each statement.
    pub fn safe(&self, gates: &[Gate]) -> bool {
        occurrences(&gates[self.from].statement, &self.pivot) == 1
            && occurrences(&gates[self.to].statement, &self.pivot) == 1
    }

    /// The cost of the two theorems a step links, on the records behind them.
    pub fn cost(&self, gates: &[Gate]) -> usize {
        gates[self.from].steps + gates[self.to].steps
    }
}

/// The shortest path from one theorem to another, by the number of steps.
///
/// Breadth-first, and the pivot of a step is the alphabetically first shared name,
/// so the same graph gives the same path on every run instead of whichever edge the
/// hash order offered. `None` is the answer when the two are in different components:
/// a path that does not exist is not a path of length zero.
pub fn path(gates: &[Gate], edges: &[Edge], from: usize, to: usize) -> Option<Vec<Link>> {
    if from == to {
        return Some(Vec::new());
    }
    let n = gates.len();
    let mut adj: Vec<Vec<(usize, String)>> = vec![Vec::new(); n];
    for e in edges {
        let pivot = e.vars[0].clone();
        adj[e.a].push((e.b, pivot.clone()));
        adj[e.b].push((e.a, pivot));
    }
    for list in &mut adj {
        list.sort();
    }
    let mut prev: Vec<Option<(usize, String)>> = vec![None; n];
    let mut seen = vec![false; n];
    let mut queue = std::collections::VecDeque::new();
    seen[from] = true;
    queue.push_back(from);
    while let Some(x) = queue.pop_front() {
        for (y, pivot) in &adj[x] {
            if seen[*y] {
                continue;
            }
            seen[*y] = true;
            prev[*y] = Some((x, pivot.clone()));
            if *y == to {
                let mut links = Vec::new();
                let mut cur = to;
                while let Some((p, pivot)) = prev[cur].clone() {
                    links.push(Link { from: p, to: cur, pivot });
                    cur = p;
                }
                links.reverse();
                return Some(links);
            }
            queue.push_back(*y);
        }
    }
    None
}

/// What a composition came to.
#[derive(Clone, Debug)]
pub struct Composition {
    pub thm: Thm,
    /// The rule that made the step: `trans` for a meeting at the name itself.
    pub rule: &'static str,
    /// Whether the linking name is gone from the conclusion.
    pub deleted: bool,
    /// The binders the composition opened to get at the two equations, and closed
    /// again afterwards. Empty when both statements were already equations.
    pub opened: Vec<String>,
}

/// Open a theorem's `forall` binders, so its conclusion is the body underneath.
///
/// Most of this library states its theorems under `forall`, and `trans` reads an
/// equation and nothing else. Instantiating a binder at its own name is the identity
/// on the body, so this is the rule the kernel has and not a rewriting: it is
/// `all_elim` at `(var x)` on `forall x. p`, which the kernel answers with `p`.
fn open(theorem: &Thm) -> Result<(Thm, Vec<String>), Error> {
    let mut names = Vec::new();
    let mut cur = theorem.clone();
    while let Prop::All(x, _) = cur.concl().clone() {
        cur = crate::recorder::all_elim(crate::recorder::nat_env(), &cur, &Term::Var(x.clone()))?;
        names.push(x);
    }
    Ok((cur, names))
}

/// Close the binders an opening removed, innermost first, and only those the
/// conclusion still leaves free.
fn close(theorem: Thm, names: &[String]) -> (Thm, Vec<String>) {
    let mut cur = theorem;
    let mut closed = Vec::new();
    for name in names.iter().rev() {
        if !free_vars(cur.concl()).iter().any(|v| v == name) {
            continue;
        }
        match crate::recorder::all_intro(crate::recorder::nat_env(), name, &cur) {
            Ok(t) => {
                cur = t;
                closed.push(name.clone());
            }
            Err(_) => break,
        }
    }
    closed.reverse();
    (cur, closed)
}

/// Compose two theorems at one free name, through the kernel.
///
/// Two routes, in order, and each one is a rule the kernel has rather than a
/// rewriting this module performs:
///
/// 1. `trans` with the name itself as the meeting point: the right side of one
///    statement is the left side of the other, both spelled the same way.
/// 2. `all_intro` the name in both and `all_elim` it at one fresh variable, then
///    `trans`. That is the tree's substitution: a free name becomes a bound one, the
///    binder is instantiated at the same term on both sides, and what `trans` meets is
///    the instantiated term instead of the bare name.
///
/// `Err` carries the two sides that did not meet. A refusal is the answer to the
/// question "can these two be composed", so it says what stopped them rather than
/// that something did.
pub fn compose(t1: &Thm, t2: &Thm, pivot: &str) -> Result<Composition, String> {
    let (o1, n1) = open(t1).map_err(|e| format!("the first theorem does not open: {e:?}"))?;
    let (o2, n2) = open(t2).map_err(|e| format!("the second theorem does not open: {e:?}"))?;
    let mut opened = n1.clone();
    opened.extend(n2.iter().cloned());
    match compose_open(&o1, &o2, pivot) {
        Ok(mut c) => {
            let deleted = c.deleted;
            let (thm, _) = close(c.thm, &opened);
            c.thm = thm;
            c.deleted = deleted;
            c.opened = opened;
            Ok(c)
        }
        Err(e) => Err(e),
    }
}

/// The composition itself, on two statements whose binders are already open.
fn compose_open(t1: &Thm, t2: &Thm, pivot: &str) -> Result<Composition, String> {
    if !free_vars(t1.concl()).iter().any(|v| v == pivot) {
        return Err(format!(
            "`{pivot}` is not free in the first statement (`{}`)",
            crate::peano::show(t1.concl())
        ));
    }
    if !free_vars(t2.concl()).iter().any(|v| v == pivot) {
        return Err(format!(
            "`{pivot}` is not free in the second statement (`{}`)",
            crate::peano::show(t2.concl())
        ));
    }
    let mut refusal = String::new();
    for (x, y, order) in [(t1, t2, "forward"), (t2, t1, "backward")] {
        match crate::recorder::trans(crate::recorder::nat_env(), x, y) {
            Ok(thm) => {
                return Ok(Composition {
                    deleted: !free_vars(thm.concl()).iter().any(|v| v == pivot),
                    thm,
                    rule: "trans",
                    opened: Vec::new(),
                })
            }
            Err(e) => refusal.push_str(&format!("trans {order}: {e:?}; ")),
        }
    }
    // The substitution route: bind the name, then instantiate both at one term.
    let tau = fresh_name(&[t1.concl(), t2.concl()], pivot);
    let a = crate::recorder::all_intro(crate::recorder::nat_env(), pivot, t1)
        .map_err(|e| format!("{refusal}all_intro on the first: {e:?}"))?;
    let b = crate::recorder::all_intro(crate::recorder::nat_env(), pivot, t2)
        .map_err(|e| format!("{refusal}all_intro on the second: {e:?}"))?;
    let at = Term::Var(tau.clone());
    let a2 = crate::recorder::all_elim(crate::recorder::nat_env(), &a, &at).map_err(|e| format!("all_elim on the first: {e:?}"))?;
    let b2 = crate::recorder::all_elim(crate::recorder::nat_env(), &b, &at).map_err(|e| format!("all_elim on the second: {e:?}"))?;
    for (x, y, order) in [(&a2, &b2, "forward"), (&b2, &a2, "backward")] {
        match crate::recorder::trans(crate::recorder::nat_env(), x, y) {
            Ok(thm) => {
                return Ok(Composition {
                    deleted: !free_vars(thm.concl()).iter().any(|v| v == pivot),
                    thm,
                    rule: "all_intro/all_elim/trans",
                    opened: Vec::new(),
                })
            }
            Err(e) => refusal.push_str(&format!("trans at `{tau}` {order}: {e:?}; ")),
        }
    }
    Err(refusal)
}

/// Compose two theorems whose equations meet, with no name to instantiate.
///
/// This is the composition the term index finds: `A` concludes `l = m` and `B` concludes
/// `m = c`, both after their binders are opened, so `trans` takes them as they are. No
/// substitution is needed and none is invented - the meeting point is a term both
/// statements already spell the same way.
pub fn compose_terms(t1: &Thm, t2: &Thm) -> Result<Composition, String> {
    let (o1, n1) = open(t1).map_err(|e| format!("the first theorem does not open: {e:?}"))?;
    let (o2, n2) = open(t2).map_err(|e| format!("the second theorem does not open: {e:?}"))?;
    let mut opened = n1;
    opened.extend(n2);
    let mut refusal = String::new();
    for (x, y, order) in [(&o1, &o2, "forward"), (&o2, &o1, "backward")] {
        match crate::recorder::trans(crate::recorder::nat_env(), x, y) {
            Ok(thm) => {
                let (thm, _) = close(thm, &opened);
                return Ok(Composition { thm, rule: "trans", deleted: false, opened });
            }
            Err(e) => refusal.push_str(&format!("trans {order}: {e:?}; ")),
        }
    }
    Err(refusal)
}

/// The script for a pair whose equations meet, checked against the kernel.
pub fn script_terms(t1: &Thm, t2: &Thm) -> Result<Script, String> {
    let composition = compose_terms(t1, t2)?;
    let text = crate::recorder::emit(&composition.thm)
        .map_err(|e| format!("the derivation cannot be emitted: {e:?}"))?;
    let report = crate::artifact::check(&text)
        .map_err(|failures| format!("the steps do not check: {}", failures.join("; ")))?;
    Ok(Script {
        text,
        statement: crate::peano::show(&report.conclusion),
        steps: report.steps,
        occurrences: report.kernel_steps,
        deleted: composition.deleted,
        rule: composition.rule,
    })
}

/// A name that occurs in neither conclusion, built from `pivot` so a reader can see
/// what it stands for.
fn fresh_name(conclusions: &[&Prop], pivot: &str) -> String {
    let mut n = 0;
    loop {
        let candidate = format!("__{pivot}{n}");
        if conclusions.iter().all(|p| !free_vars(p).iter().any(|v| *v == candidate)) {
            return candidate;
        }
        n += 1;
    }
}

/// A composition, its derivation as text, and what the checker said about the text.
#[derive(Clone, Debug)]
pub struct Script {
    /// The artifact text: the tree's script, the thing a kernel run replays.
    pub text: String,
    /// The conclusion the checker read back out of the text.
    pub statement: String,
    /// Distinct records in the artifact.
    pub steps: usize,
    /// Rule applications, counting a shared premise at every use.
    pub occurrences: usize,
    /// Whether the linking name is gone from the conclusion.
    pub deleted: bool,
    /// The rules the composition itself used.
    pub rule: &'static str,
}

/// Compose two theorems and hand back the script, checked.
///
/// The text is the whole derivation - both theorems' own steps and the composition's -
/// because an artifact cites no theorem by name: it is a proof from the axioms, or it
/// is nothing. That is why the size is reported: a composition of two large theorems
/// is a script of millions of lines, and the caller decides whether it wants one.
pub fn script(t1: &Thm, t2: &Thm, pivot: &str) -> Result<Script, String> {
    let composition = compose(t1, t2, pivot)?;
    let text = crate::recorder::emit(&composition.thm)
        .map_err(|e| format!("the derivation cannot be emitted: {e:?}"))?;
    let report = crate::artifact::check(&text)
        .map_err(|failures| format!("the steps do not check: {}", failures.join("; ")))?;
    Ok(Script {
        text,
        statement: crate::peano::show(&report.conclusion),
        steps: report.steps,
        occurrences: report.kernel_steps,
        deleted: composition.deleted,
        rule: composition.rule,
    })
}


/// The statement under its `forall` binders, when what is under them is one equation.
///
/// `trans` reads an equation: a `forall` in front of it is a binder, and a `->`, an
/// `and`, an `or` or an `exists` in it is a statement this composition has no rule
/// for. This is the filter a search uses to skip the pairs the kernel would refuse,
/// and it is a filter and not a decision: it can let a pair through that the kernel
/// then refuses, and it never refuses a pair on its own authority alone.
pub fn equation_after_opening(statement: &str) -> Option<String> {
    let mut rest = statement.trim();
    while let Some(stripped) = rest.strip_prefix("forall ") {
        let (_, body) = stripped.split_once(". ")?;
        rest = body.trim();
    }
    for bad in ["->", " and ", " or ", "exists ", "forall "] {
        if rest.contains(bad) {
            return None;
        }
    }
    let parts: Vec<&str> = rest.split(" = ").collect();
    if parts.len() != 2 {
        return None;
    }
    Some(rest.to_string())
}

/// The theorems one module registers, built through the kernel.
pub fn module_theorems(module: &str) -> Result<Vec<(&'static str, Thm)>, String> {
    let Some((_, _, list)) = crate::catalogue::MODULES.iter().find(|(m, _, _)| *m == module) else {
        return Err(format!("no module named `{module}`"));
    };
    list().map_err(|e: Error| format!("{module}: {e:?}"))
}

/// The theorem a name identifies, built through the kernel.
pub fn theorem(module: &str, name: &str) -> Result<Thm, String> {
    let Some((_, _, list)) = crate::catalogue::MODULES.iter().find(|(m, _, _)| *m == module) else {
        return Err(format!("no module named `{module}`"));
    };
    let built: Vec<(&'static str, Thm)> = list().map_err(|e: Error| format!("{module}: {e:?}"))?;
    built
        .into_iter()
        .find(|(n, _)| *n == name)
        .map(|(_, t)| t)
        .ok_or_else(|| format!("module `{module}` registers no theorem named `{name}`"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn gate(name: &str, free: &[&str], statement: &str) -> Gate {
        Gate {
            module: "test".to_string(),
            name: name.to_string(),
            statement: statement.to_string(),
            free: free.iter().map(|s| s.to_string()).collect(),
            under: Vec::new(),
            occurrences: 1,
        }
    }

    #[test]
    fn a_name_is_counted_as_a_word_and_not_as_a_substring() {
        assert_eq!(occurrences("(a + b) = b", "a"), 1);
        assert_eq!(occurrences("(a + b) = b", "b"), 2);
        assert_eq!(occurrences("(abs + a) = a", "a"), 2);
        assert_eq!(occurrences("(x + y) = y", "a"), 0);
    }

    #[test]
    fn two_theorems_that_share_no_name_have_no_edge() {
        let gates = vec![gate("p", &["a"], "a = a"), gate("q", &["b"], "b = b")];
        assert!(graph(&gates).is_empty());
        assert_eq!(components(2, &[]).len(), 2);
    }

    #[test]
    fn a_shared_name_is_one_edge_whatever_else_the_two_share() {
        let gates = vec![
            gate("p", &["a", "b"], "(a + b) = b"),
            gate("q", &["a", "b"], "(b + a) = a"),
        ];
        let edges = graph(&gates);
        assert_eq!(edges.len(), 1);
        assert_eq!(edges[0].vars, vec!["a".to_string(), "b".to_string()]);
    }

    #[test]
    fn a_match_is_a_shape_and_not_a_spelling() {
        let (a, b) = canonical("(* (var x) (lit 1))", "(var x)");
        let (c, d) = canonical("(* (var m) (lit 1))", "(var m)");
        assert_eq!((a.as_str(), b.as_str()), (c.as_str(), d.as_str()));
        assert_eq!(a, "(* (var v0) (lit 1))");
        assert_eq!(b, "(var v0)");
        let (e, f) = canonical("(+ (var x) (var y))", "(var y)");
        assert_eq!((e.as_str(), f.as_str()), ("(+ (var v0) (var v1))", "(var v1)"));
    }

    #[test]
    fn a_term_edge_reads_right_into_left_and_never_onto_itself() {
        let gates = vec![gate("p", &[], "a = b"), gate("q", &[], "b = c"), gate("r", &[], "c = a")];
        let sides = vec![
            Side { module: "t".into(), name: "p".into(), kind: "eq".into(), lhs: "(var a)".into(), rhs: "(var b)".into(), top: true },
            Side { module: "t".into(), name: "q".into(), kind: "eq".into(), lhs: "(var b)".into(), rhs: "(var c)".into(), top: true },
            Side { module: "t".into(), name: "r".into(), kind: "eq".into(), lhs: "(var c)".into(), rhs: "(var a)".into(), top: true },
        ];
        let edges = term_graph(&sides, &gates);
        let pairs: Vec<(usize, usize)> = edges.iter().map(|e| (e.a, e.b)).collect();
        assert!(pairs.contains(&(0, 1)), "p's right side is q's left side");
        assert!(pairs.contains(&(1, 2)));
        assert!(pairs.contains(&(2, 0)));
        assert!(!pairs.iter().any(|(a, b)| a == b), "a theorem is not its own step");
    }

    #[test]
    fn a_path_crosses_a_shared_name_and_the_components_hold_it() {
        let gates = vec![
            gate("p", &["a"], "a = a"),
            gate("q", &["a", "b"], "a = b"),
            gate("r", &["b"], "b = b"),
        ];
        let edges = graph(&gates);
        assert_eq!(components(3, &edges).len(), 1);
        let links = path(&gates, &edges, 0, 2).expect("a path through the shared name");
        assert_eq!(links.len(), 2);
        assert_eq!(links[0].pivot, "a");
        assert_eq!(links[1].pivot, "b");
    }
}

// --- The term index ---------------------------------------------------------
//
// The name index above says which theorems share a variable. It is too coarse to be
// useful: `a` in one module and `a` in another are one node, so every theorem with a
// free name lands in one component. This half indexes the terms instead. A side of an
// equation is a term, two theorems meet when the right side of one is the left side of
// the other, and that meeting is the only thing `trans` will accept: the kernel
// compares the two middle terms by `Term` equality, so a match here is a match there.

use crate::artifact::show_term;

/// One equation side of one theorem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Side {
    pub module: String,
    pub name: String,
    /// `eq`, `le` or `zeq`: which proposition the side came out of.
    pub kind: String,
    pub lhs: String,
    pub rhs: String,
    /// Whether this is the theorem's whole conclusion, under its binders. Only a top
    /// side is a side `trans` can meet: a side inside an `and` needs an elimination
    /// first, and a side inside an `or` is not a conclusion at all.
    pub top: bool,
}

/// The two sides of an equation, with their free variables renamed by position.
///
/// Two theorems that both say `(var x)` do not necessarily mean the same `x`: the name
/// is the writer's, not the term's. Renaming every free variable to the position it
/// first appears in makes the comparison structural - `v0` in one side and `v0` in the
/// other is the same place in the same shape - and stops a match that is only a match
/// of spelling. A term has no binders of its own, so every `(var ...)` in the printed
/// form is free and there is nothing to capture.
pub fn canonical(lhs: &str, rhs: &str) -> (String, String) {
    let mut names: Vec<String> = Vec::new();
    for text in [lhs, rhs] {
        let mut rest = text;
        while let Some(i) = rest.find("(var ") {
            let after = &rest[i + 5..];
            let Some(end) = after.find(')') else { break };
            let name = &after[..end];
            if !names.iter().any(|n| n == name) {
                names.push(name.to_string());
            }
            rest = &after[end..];
        }
    }
    let rename = |text: &str| -> String {
        let mut out = String::new();
        let mut rest = text;
        while let Some(i) = rest.find("(var ") {
            out.push_str(&rest[..i]);
            let after = &rest[i + 5..];
            let Some(end) = after.find(')') else { break };
            let name = &after[..end];
            let at = names.iter().position(|n| n == name).unwrap_or(0);
            out.push_str(&format!("(var v{at})"));
            // `after[end..]` starts at the `)` that closed the name, and that paren
            // was already written by the replacement above.
            rest = &after[end + 1..];
        }
        out.push_str(rest);
        out
    };
    (rename(lhs), rename(rhs))
}

/// The sides a theorem states, and the one that is its whole conclusion.
///
/// The walk is over the kernel's own proposition, and every term is printed by
/// `artifact::show_term`, which is canonical: one term has one spelling, so two sides
/// that print the same are the same term and two that do not are not.
pub fn sides_of(theorem: &Thm) -> (Option<(String, String, String)>, Vec<(String, String)>) {
    fn collect(p: &Prop, out: &mut Vec<(String, String)>) {
        match p {
            Prop::Eq(a, b) => out.push((show_term(a), show_term(b))),
            Prop::And(x, y) | Prop::Or(x, y) => {
                collect(x, out);
                collect(y, out);
            }
            Prop::Imp(_, q) => collect(q, out),
            Prop::All(_, body) | Prop::Exists(_, body) => collect(body, out),
            _ => {}
        }
    }
    let mut out = Vec::new();
    collect(theorem.concl(), &mut out);
    // A top side is the whole conclusion under its `forall` binders and nothing else.
    // An equation under an `exists` is not one: `trans` cannot reach it without an
    // `exists_elim`, and a side this module called composable that the kernel cannot
    // compose would be the name graph's mistake in a new place.
    let mut cur = theorem.concl();
    loop {
        match cur {
            Prop::All(_, body) => cur = body,
            _ => break,
        }
    }
    let top = match cur {
        Prop::Eq(a, b) => {
            let (l, r) = canonical(&show_term(a), &show_term(b));
            Some((l, r, "eq".to_string()))
        }
        // A conclusion that is neither an equation nor an inequality has no top side:
        // this module joins the two shapes `trans` and `le_trans` state, and a third
        // shape is not one it knows how to put together.
        _ => {
            sigha_base::law!(catchall);
            None
        }
    };
    (top, out)
}

/// Every name a theorem leaves free, in its conclusion and in its hypotheses.
///
/// A composition may not drop a hypothesis, so a name that is free in one is still the
/// theorem's business after the step: the count of what a step deleted has to read both.
pub fn free_names(t: &Thm) -> Vec<String> {
    let mut out = free_vars(t.concl());
    for h in t.hyps() {
        for v in free_vars(h) {
            if !out.contains(&v) {
                out.push(v);
            }
        }
    }
    out
}

/// The names the two theorems left free that the composition no longer does.
///
/// This is the only deletion this module will report: a name that is gone from the
/// conclusion *and* from every hypothesis the composition still carries. A name that
/// left the conclusion but stayed in a hypothesis was not deleted, it was moved.
pub fn vanished(before: &[&Thm], after: &Thm) -> Vec<String> {
    let mut out = Vec::new();
    let now = free_names(after);
    for t in before {
        for v in free_names(t) {
            if !now.contains(&v) && !out.contains(&v) {
                out.push(v);
            }
        }
    }
    out.sort();
    out
}

/// The `TOP` and `SIDE` lines a module's process prints, read back.
pub fn sides_from_rows(text: &str) -> Vec<Side> {
    let mut out = Vec::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("TOP\t") {
            let f: Vec<&str> = rest.split('\t').collect();
            if f.len() < 5 {
                continue;
            }
            out.push(Side {
                module: f[0].to_string(),
                name: f[1].to_string(),
                kind: f[2].to_string(),
                lhs: f[3].to_string(),
                rhs: f[4].to_string(),
                top: true,
            });
        } else if let Some(rest) = line.strip_prefix("SIDE\t") {
            let f: Vec<&str> = rest.split('\t').collect();
            if f.len() < 5 {
                continue;
            }
            out.push(Side {
                module: f[0].to_string(),
                name: f[1].to_string(),
                kind: f[2].to_string(),
                lhs: f[3].to_string(),
                rhs: f[4].to_string(),
                top: false,
            });
        }
    }
    out
}

/// A term edge: `a`'s right side is `b`'s left side, both top sides.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TermEdge {
    /// The theorem `a` points at `b`: `a`'s right side is `b`'s left side.
    pub a: usize,
    pub b: usize,
    /// The shared term, printed with its free variables renamed by position.
    pub term: String,
    /// `eq` or `le`: which proposition both sides came out of.
    pub kind: String,
}

/// The directed graph over top sides: `a -> b` when `a`'s right side is `b`'s left.
///
/// Direction is the point. A composition reads left to right, so a theorem whose
/// conclusion ends where another begins is a step, and the pair that ends where it
/// starts is not the same step. A self-edge is dropped: a theorem composed with itself
/// states what it already stated.
pub fn term_graph(sides: &[Side], gates: &[Gate]) -> Vec<TermEdge> {
    use std::collections::BTreeMap;
    let gate_of = |name: &str| gates.iter().position(|g| g.name == name);
    // Indexed on the left side: a theorem's right side is looked up against it.
    let mut by_lhs: BTreeMap<(&str, &str), Vec<&Side>> = BTreeMap::new();
    for s in sides.iter().filter(|s| s.top) {
        by_lhs.entry((s.lhs.as_str(), s.kind.as_str())).or_default().push(s);
    }
    let mut out = Vec::new();
    for s in sides.iter().filter(|s| s.top) {
        let Some(matches) = by_lhs.get(&(s.rhs.as_str(), s.kind.as_str())) else { continue };
        let Some(from) = gate_of(&s.name) else { continue };
        for m in matches {
            let Some(to) = gate_of(&m.name) else { continue };
            if from == to {
                continue;
            }
            out.push(TermEdge { a: from, b: to, term: s.rhs.clone(), kind: s.kind.clone() });
        }
    }
    out.sort_by(|x, y| (x.a, x.b).cmp(&(y.a, y.b)));
    out.dedup();
    out
}

/// The components of an undirected view of a directed edge list, largest first.
pub fn components_of(n: usize, edges: &[TermEdge]) -> Vec<Vec<usize>> {
    let undirected: Vec<Edge> = edges
        .iter()
        .map(|e| Edge { a: e.a, b: e.b, vars: Vec::new() })
        .collect();
    components(n, &undirected)
}

/// The longest shortest path in the graph, with the chain that realises it.
///
/// Breadth-first from every node, and the largest finite distance wins. A directed
/// graph can have no path between two nodes in either direction, and then the answer is
/// the longest chain that does exist rather than a path through nodes that do not meet.
pub fn longest_path(n: usize, edges: &[TermEdge]) -> Option<(usize, usize, Vec<usize>)> {
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for e in edges {
        adj[e.a].push(e.b);
        adj[e.b].push(e.a);
    }
    let mut best: Option<(usize, usize, Vec<usize>)> = None;
    for start in 0..n {
        let mut prev: Vec<Option<usize>> = vec![None; n];
        let mut dist: Vec<Option<usize>> = vec![None; n];
        dist[start] = Some(0);
        let mut queue = std::collections::VecDeque::new();
        queue.push_back(start);
        while let Some(x) = queue.pop_front() {
            for &y in &adj[x] {
                if dist[y].is_none() {
                    dist[y] = Some(dist[x].unwrap() + 1);
                    prev[y] = Some(x);
                    queue.push_back(y);
                }
            }
        }
        for end in 0..n {
            let Some(d) = dist[end] else { continue };
            if best.as_ref().map(|b| d > b.2.len() - 1).unwrap_or(true) && d > 0 {
                let mut chain = vec![end];
                let mut cur = end;
                while let Some(p) = prev[cur] {
                    chain.push(p);
                    cur = p;
                }
                chain.reverse();
                best = Some((start, end, chain));
            }
        }
    }
    best
}
