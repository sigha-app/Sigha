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

use crate::close::{head, peel, subst_prop, unify, unify_prop, witness_eq};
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
