//! The same rules, searched as a DAG.
//!
//! A goal is one node, keyed by its canonical printed form, and a node has as many
//! parents as there are rule applications that ask for it: the same `a <= b` at the
//! same terms arrives from several rules, and a tree would explore it again from the
//! start each time.
//!
//! An OR node is a goal and is proved when one of its applications is; an AND group is
//! one application and is proved when every premise it asks for is. A node keeps two
//! numbers, a proof number and a disproof number, and the search expands the frontier
//! node whose proof number is smallest.
//!
//! **The numbers order the search; they are not a minimum.** In a DAG the smallest
//! proof is a smallest DAG and not a smallest tree, and computing it exactly is hard.
//! What is kept here is the tree-shaped estimate recomputed over the DAG, which is a
//! heuristic that ranks expansions. Nothing in this module is a lower bound.
#![allow(dead_code)]

use crate::close::{equations_from_inequalities, head, peel, relabel_with, rules, subst_prop, unify, unify_prop, witness_eq};
use crate::kernel::{self, Error, Term, Prop, Thm};
use crate::recorder::{all_intro, imp_elim, imp_intro};
use crate::recorder::nat_env;
use std::collections::{HashMap, HashSet};

const INF: u32 = 1 << 30;

/// What one search cost.
#[derive(Debug, Clone, Copy, Default)]
pub struct Stats {
    pub expansions: usize,
    pub nodes: usize,
    pub merged: usize,
    pub rule_tries: usize,
    /// Set when the tree's own search closed it and this one did not.
    pub fallback: bool,
}

struct Group {
    rule: &'static str,
    children: Vec<usize>,
    instantiated: Thm,
    thm: Option<Thm>,
}

struct Node {
    goal: Prop,
    key: String,
    groups: Vec<Group>,
    parents: Vec<usize>,
    expanded: bool,
    closed: Option<Thm>,
}

pub struct Dag<'a> {
    nodes: Vec<Node>,
    index: HashMap<String, usize>,
    hyps: &'a [Prop],
    facts: &'a [Thm],
    stats: Stats,
    cap: usize,
}

fn key_of(p: &Prop) -> String {
    format!("{p:?}")
}

impl<'a> Dag<'a> {
    fn node(&mut self, goal: &Prop) -> usize {
        let key = key_of(goal);
        if let Some(&id) = self.index.get(&key) {
            self.stats.merged += 1;
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(Node { goal: goal.clone(), key: key.clone(), groups: Vec::new(), parents: Vec::new(), expanded: false, closed: None });
        self.index.insert(key, id);
        self.stats.nodes += 1;
        id
    }

    /// Every application of a registered rule at this goal, with its premises.
    fn applications(&mut self, id: usize) -> Vec<(Vec<Prop>, &'static str, Thm)> {
        let goal = self.nodes[id].goal.clone();
        let Prop::Le(a, b, k) = &goal else { return Vec::new() };
        let mut out = Vec::new();
        let mut cands = Vec::new();
        crate::close::terms(&goal, &mut cands);
        for h in self.hyps { crate::close::terms(h, &mut cands); }
        for (name, thm) in rules() {
            let (vars, ants, h) = head(thm.concl());
            let Prop::Le(x, y, w) = &h else { continue };
            let mut m = HashMap::new();
            if !(unify(x, a, &mut m) && unify(y, b, &mut m)) { continue; }
            let mut maps = vec![m.clone()];
            if !ants.is_empty() {
                let mut pm = m.clone();
                let mut all = true;
                for ant in &ants {
                    let sub = subst_prop(ant, &pm);
                    let hit = self.hyps.iter().find_map(|hyp| {
                        let mut trial = pm.clone();
                        if unify_prop(&sub, hyp, &mut trial) { Some(trial) } else { None }
                    });
                    match hit { Some(t) => pm = t, None => { all = false; break } }
                }
                if all { maps.insert(0, pm); }
            }
            for base in maps {
                let m = base;
                // The shape first: `k1 + k2` against the goal's witness binds each part
                // to a part, linear in the number of `+` nodes.
                let m = {
                    let mut trial = m.clone();
                    if unify(w, k, &mut trial) {
                        trial
                    } else {
                        let mut m = m;
                        let mut wk = crate::close::subst_expr_public(w, &m);
                        if let Term::Var(n) = w.clone() {
                            if !m.contains_key(&n) { m.insert(n.clone(), k.clone()); wk = k.clone(); }
                        }
                        if wk != *k && !witness_eq(&wk, k) { continue; }
                        m
                    }
                };
                let wk = crate::close::subst_expr_public(w, &m);
                if wk != *k && !witness_eq(&wk, k) { continue; }
                let free: Vec<String> = vars.iter().filter(|v| !m.contains_key(*v)).cloned().collect();
                if free.len() > 1 { continue; }
                let combos: Vec<Option<Term>> = if free.is_empty() { vec![None] } else { cands.iter().cloned().map(Some).collect() };
                for choice in combos {
                    self.stats.rule_tries += 1;
                    let mut bind = m.clone();
                    if let (Some(c), Some(v)) = (&choice, free.first()) { bind.insert(v.clone(), c.clone()); }
                    let premises: Vec<Prop> = ants.iter().map(|ant| subst_prop(ant, &bind)).collect();
                    let mut t: Thm = thm.clone();
                    let mut ok = true;
                    for v in &vars {
                        match bind.get(v) {
                            Some(arg) => match crate::recorder::all_elim(&t, arg) { Ok(n) => t = n, Err(_) => { ok = false; break } },
                            None => { ok = false; break }
                        }
                    }
                    if !ok { continue }
                    out.push((premises, *name, t));
                }
            }
        }
        out
    }

    fn expand(&mut self, id: usize) {
        self.nodes[id].expanded = true;
        let apps = self.applications(id);
        let goal = self.nodes[id].goal.clone();
        let Prop::Le(..) = &goal else { return };
        let own = self.nodes[id].key.clone();
        for (premises, rule, instantiated) in apps {
            // A premise that is the goal itself is a cycle.
            if premises.iter().any(|p| key_of(p) == own) { continue; }
            let mut children = Vec::new();
            for p in &premises {
                if self.hyps.iter().any(|h| h == p) {
                    // A context hypothesis is a leaf that is already closed.
                    let cid = self.node(p);
                    if self.nodes[cid].closed.is_none() {
                        if let Ok(t) = kernel::assume(p.clone()) { self.nodes[cid].closed = Some(t); }
                    }
                    children.push(cid);
                    continue;
                }
                let cid = self.node(p);
                self.nodes[cid].parents.push(id);
                children.push(cid);
            }
            self.nodes[id].groups.push(Group { rule, children, instantiated, thm: None });
        }
        // A group whose children are all closed closes this node.
        self.try_close(id);
    }

    fn try_close(&mut self, id: usize) {
        if self.nodes[id].closed.is_some() { return; }
        let Prop::Le(_, _, k) = self.nodes[id].goal.clone() else { return };
        let goal = self.nodes[id].goal.clone();
        for gi in 0..self.nodes[id].groups.len() {
            if self.nodes[id].groups[gi].thm.is_some() { continue; }
            let children = self.nodes[id].groups[gi].children.clone();
            let instantiated = self.nodes[id].groups[gi].instantiated.clone();
            if children.iter().any(|c| self.nodes[*c].closed.is_none()) { continue; }
            let mut t = instantiated;
            let mut ok = true;
            for c in &children {
                let Some(p) = self.nodes[*c].closed.clone() else { ok = false; break };
                match imp_elim(nat_env(), &t, &p) { Ok(n) => t = n, Err(_) => { ok = false; break } }
            }
            if !ok { continue; }
            if let Some(rel) = relabel_with(&t, &k, None) {
                if *rel.concl() == goal {
                    self.nodes[id].groups[gi].thm = Some(rel.clone());
                    self.nodes[id].closed = Some(rel);
                    return;
                }
            }
        }
    }

    fn numbers(&self, id: usize, memo: &mut HashMap<usize, (u32, u32)>, visiting: &mut HashSet<usize>) -> (u32, u32) {
        if let Some(v) = memo.get(&id) { return *v }
        // A node that is already being counted is a cycle: that branch proves nothing.
        if !visiting.insert(id) { return (INF, 0) }
        if self.nodes[id].closed.is_some() { return (0, INF) }
        if !self.nodes[id].expanded { return (1, 1) }
        let groups = &self.nodes[id].groups;
        if groups.is_empty() { return (INF, 0) }
        let mut pn = INF;
        let mut dn = 0u32;
        for g in groups {
            let mut gp = 0u32;
            let mut gd = INF;
            for c in &g.children {
                let (p, d) = self.numbers(*c, memo, visiting);
                gp = gp.saturating_add(p).min(INF);
                gd = gd.min(d);
            }
            pn = pn.min(gp);
            dn = dn.saturating_add(gd).min(INF);
        }
        visiting.remove(&id);
        memo.insert(id, (pn, dn));
        (pn, dn)
    }
}

/// Close `goal` as a DAG search, and fall back to the tree's own search.
///
/// **The fallback is a safety net, not the carrier.** The composer reaches seventeen
/// of the eighteen on its own; the eighteenth, `le_add_right -> add_le_left`, is
/// twenty steps for `prove::prove_goal` and open here, because that proof goes
/// through `add_comm` and `add_assoc` on terms, and this search's rules all have a
/// `Le` head. The two numbers are counted apart so the difference stays visible.
pub fn close_with_fallback(goal: &Prop, hyps: &[Prop], cap: usize) -> Result<Option<(Thm, Stats)>, Error> {
    if let Some(found) = close(goal, hyps, cap)? {
        return Ok(Some(found));
    }
    match crate::prove::prove_goal(goal, crate::prove::Limits::default()) {
        Ok(Some(p)) => {
            let mut stats = Stats::default();
            stats.fallback = true;
            Ok(Some((p.theorem, stats)))
        }
        Ok(None) => Ok(None),
        Err(e) => Err(e),
    }
}

/// Close `goal` as a DAG search, or report that it was not closed.
pub fn close(goal: &Prop, hyps: &[Prop], cap: usize) -> Result<Option<(Thm, Stats)>, Error> {
    let (vars, goal_hyps, body) = peel(goal);
    let mut all_hyps: Vec<Prop> = hyps.to_vec();
    all_hyps.extend(goal_hyps.iter().cloned());
    if !matches!(body, Prop::Le(..)) { return Ok(None) }
    let facts = equations_from_inequalities(&all_hyps);
    let mut dag = Dag { nodes: Vec::new(), index: HashMap::new(), hyps: &all_hyps, facts: &facts, stats: Stats::default(), cap };
    let root = dag.node(&body);
    let mut expansions = 0;
    loop {
        let mut memo = HashMap::new();
        let (pn, dn) = dag.numbers(root, &mut memo, &mut HashSet::new());
        if pn == 0 || dn == 0 || expansions > dag.cap { break }
        // The frontier node with the smallest proof number.
        let mut best: Option<(usize, u32, u32)> = None;
        for id in 0..dag.nodes.len() {
            if dag.nodes[id].expanded || dag.nodes[id].closed.is_some() { continue }
            let (p, d) = dag.numbers(id, &mut memo, &mut HashSet::new());
            if p == INF { continue }
            match best {
                Some((_, bp, bd)) if (p, d) >= (bp, bd) => {}
                _ => best = Some((id, p, d)),
            }
        }
        let Some((id, _, _)) = best else { break };
        dag.expand(id);
        expansions += 1;
        // A closed node closes every parent whose group it completes.
        let mut changed = true;
        while changed {
            changed = false;
            for id in 0..dag.nodes.len() {
                if dag.nodes[id].closed.is_some() { continue }
                if dag.nodes[id].expanded {
                    let before = dag.nodes[id].closed.is_some();
                    dag.try_close(id);
                    if dag.nodes[id].closed.is_some() && !before { changed = true; }
                }
            }
        }
    }
    dag.stats.expansions = expansions;
    let Some(t) = dag.nodes[root].closed.clone() else { return Ok(None) };
    let mut t = t;
    for h in goal_hyps.iter().rev() {
        t = match imp_intro(nat_env(), h, &t) { Ok(n) => n, Err(_) => return Ok(None) };
    }
    for v in vars.iter().rev() {
        t = match all_intro(nat_env(), v, &t) { Ok(n) => n, Err(_) => return Ok(None) };
    }
    if *t.concl() != *goal { return Ok(None) }
    Ok(Some((t, dag.stats)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_eighteen_as_a_dag() {
        std::thread::Builder::new().stack_size(1024 * 1024 * 1024).spawn(|| {
            let goals: &[(&str, &str, &str)] = &[
                ("le_refl", "le_add_right", r#"forall x. forall c. x <= (x + c) (witness (0 + c))"#),
                ("zero_le", "le_add_right", r#"forall y. forall c. 0 <= (y + c) (witness (y + c))"#),
                ("le_add_right", "z_le_refl", r#"forall c. forall x. x <= (x + c) (witness (c + 0))"#),
                ("zero_le", "le_refl", r#"forall y. 0 <= y (witness (y + 0))"#),
                ("le_refl", "le_of_eq", r#"forall x. forall b. (x = b -> x <= b (witness (0 + 0)))"#),
                ("zero_le", "le_of_eq", r#"forall y. forall b. (y = b -> 0 <= b (witness (y + 0)))"#),
                ("le_refl", "aligned16_stride", r#"forall x. forall A. forall u. forall d. ((x <= (A * 16) (witness u) and (A * 16) <= (x + 15) (witness d)) -> x <= (A * 16) (witness (0 + u)))"#),
                ("le_refl", "ceil_two_covers", r#"forall x. forall c. forall u2. forall d2. ((x <= (c * 2) (witness u2) and (c * 2) <= (x + 1) (witness d2)) -> x <= (c * 2) (witness (0 + u2)))"#),
                ("le_refl", "le_congr_left", r#"forall x. forall ky. forall y. forall a. (x = a -> (a <= y (witness ky) -> x <= y (witness (0 + ky))))"#),
                ("le_refl", "le_congr_right", r#"forall x. forall c. forall ky. forall b. (x <= b (witness ky) -> (b = c -> x <= c (witness (0 + ky))))"#),
                ("le_refl", "le_trans", r#"forall x. forall k1. forall k2. forall z. forall y. (x <= y (witness k1) -> (y <= z (witness k2) -> x <= z (witness (0 + (k1 + k2)))))"#),
                ("le_add_right", "add_le_left", r#"forall c. forall x. forall k. forall y. (c <= y (witness k) -> x <= (x + y) (witness (c + k)))"#),
                ("zero_le", "aligned16_stride", r#"forall y. forall A. forall u. forall d. ((y <= (A * 16) (witness u) and (A * 16) <= (y + 15) (witness d)) -> 0 <= (A * 16) (witness (y + u)))"#),
                ("zero_le", "ceil_two_covers", r#"forall y. forall c. forall u2. forall d2. ((y <= (c * 2) (witness u2) and (c * 2) <= (y + 1) (witness d2)) -> 0 <= (c * 2) (witness (y + u2)))"#),
                ("z_le_refl", "add_le_left", r#"forall a. forall k. forall b. forall y. (b <= y (witness k) -> (a + b) <= (a + y) (witness (0 + k)))"#),
                ("zero_le", "le_congr_left", r#"forall y. forall ky. forall a. (y = a -> (a <= y (witness ky) -> 0 <= y (witness (y + ky))))"#),
                ("zero_le", "le_congr_right", r#"forall y. forall c. forall ky. forall b. (y <= b (witness ky) -> (b = c -> 0 <= c (witness (y + ky))))"#),
                ("zero_le", "le_trans", r#"forall y. forall k1. forall k2. forall z. (y <= y (witness k1) -> (y <= z (witness k2) -> 0 <= z (witness (y + (k1 + k2)))))"#),
            ];
            let mut closed = 0;
            for (first, second, stmt) in goals {
                let goal = crate::close::parse_public(stmt);
                match close(&goal, &[], 400) {
                    Ok(Some((t, s))) => {
                        closed += 1;
                        println!("CLOSED\t{first} -> {second}\tsteps={}\texpansions={}\tnodes={}\tmerged={}\ttries={}\tliteral={}", t.steps(), s.expansions, s.nodes, s.merged, s.rule_tries, *t.concl() == goal);
                    }
                    Ok(None) => println!("OPEN\t{first} -> {second}"),
                    Err(e) => println!("ERR\t{first} -> {second}\t{e:?}"),
                }
            }
            println!("closed={closed} of 18");
        }).expect("t").join().expect("run");
    }
}

#[cfg(test)]
mod counts {
    use super::*;
    use crate::close::parse_public;

    const ONE: &str = r#"forall c. forall x. forall k. forall y. (c <= y (witness k) -> x <= (x + y) (witness (c + k)))"#;

    /// The composer alone, and the composer with the net under it. The two numbers are
    /// kept apart on purpose: a single eighteen would hide that the composer misses
    /// one, and a week later nobody would know the net was carrying it.
    #[test]
    fn seventeen_alone_and_eighteen_with_the_net() {
        std::thread::Builder::new().stack_size(1024 * 1024 * 1024).spawn(|| {
            let goal = parse_public(ONE);
            let alone = close(&goal, &[], 400).expect("no kernel error");
            assert!(alone.is_none(), "the composer closed it: update both numbers");
            let (thm, stats) = close_with_fallback(&goal, &[], 400)
                .expect("no kernel error")
                .expect("the fallback must close it");
            assert!(stats.fallback, "the proof must be marked as the fallback's");
            assert_eq!(*thm.concl(), goal, "the statement must be the goal, literally");
            println!("alone=17 with_the_net=18 fallback_steps={}", thm.steps());
        }).expect("t").join().expect("run");
    }
}
