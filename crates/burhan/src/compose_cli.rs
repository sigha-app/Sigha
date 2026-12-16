//! The command line for `compose`, in one place so two front ends can share it.
//!
//! `burhan-compose` is the command a person runs, and `cargo xtask compose` is the same
//! command under the name the tree's other gates use. Both call [`cli`] and differ only
//! in the prefix they pass, which is the argument the child process needs to find its way
//! back to the same subcommand: the index is built one module a process, and the child is
//! this binary run again with `--module NAME`.
//!
//! Nothing here decides anything about the library: the graph, the matching and the
//! composition are in [`crate::compose`], and this module prints them.
//!
//! **What has not been run.** `cargo xtask compose` has not been built or run on any
//! machine: the front end that was built and measured is `burhan-compose`, because
//! `xtask` links the whole workspace and the machine this was developed on has one
//! gigabyte of memory, where the root crate does not finish building. The logic is the
//! same function the measured front end calls, so what is unverified is the dispatch line
//! and not the composition - but it is unverified, and a reader should not have to guess
//! that.

//! `burhan-compose`: the composition graph over the library, and the script a path builds.
//!
//! `burhan-compose`                     the graph over equation sides: sides, edges,
//!                                      components, and the longest chain
//! `burhan-compose --search`            compose every matching pair and count what the
//!                                      kernel accepted
//! `burhan-compose --between A B`       the shortest chain between two named theorems
//! `burhan-compose --script A B`        compose the two, emit the artifact, check it
//!                                      against the kernel, print the text
//! `burhan-compose --var X --var Y`     the coarser index over free variable names, kept
//!                                      because it is the one that was asked for first
//! `burhan-compose --module NAME`       internal: one module's rows and sides, so the
//!                                      index is built one module a process
//!
//! An edge is a term and not a name: theorem `A` points at theorem `B` when the right
//! side of `A`'s equation is the left side of `B`'s, both printed canonically by
//! `artifact::show_term`. That is the match `trans` makes - the kernel compares the two
//! middle terms by `Expr` equality - so a pair this command calls a match is a pair the
//! kernel will compose, and `--search` is where that claim is cashed.
//!
//! Exit: 0 when the question was answered, 1 when a chain or a composition was refused,
//! 2 on a bad argument or a module that does not build.

use crate::catalogue;
use crate::compose::{self, Gate, Link, Side, TermEdge};
use crate::kernel::Thm;

fn usage() {
    eprintln!("usage: burhan-compose");
    eprintln!("       burhan-compose --search [--slice FROM TO] [--list-groups]");
    eprintln!("       burhan-compose --between THEOREM THEOREM");
    eprintln!("       burhan-compose --script THEOREM THEOREM [--out PATH]");
    eprintln!("       burhan-compose --var NAME --var NAME");
    eprintln!("       burhan-compose --module NAME");
    eprintln!();
    eprintln!("a theorem is named by its catalogue name, which is unique across the tree");
}

/// One module's rows and sides, in the format the parent process reads back.
///
/// One pass over the module's `derived()` list, and every field read from the theorem
/// the kernel built: the statement and the hypotheses through `peano::show`, the free
/// names through `peano::free_vars`, the cost through `Thm::occurrences`. A second pass
/// would build every theorem twice, and on the largest module that is the difference
/// between a run that finishes and one that does not.
fn row_text(module: &str) -> Result<String, String> {
    let clean = |s: &str| s.replace(['\t', '\n'], " ");
    let mut out = String::new();
    for (name, thm) in compose::module_theorems(module)? {
        out.push_str(&format!(
            "ROW\t{}\t{}\t{}\t{}\t{}\t{}\n",
            module,
            name,
            thm.occurrences(),
            clean(&crate::peano::show(thm.concl())),
            clean(&thm.hyps().iter().map(crate::peano::show).collect::<Vec<_>>().join("; ")),
            clean(&crate::peano::free_vars(thm.concl()).join(", ")),
        ));
        let (top, sides) = compose::sides_of(&thm);
        if let Some((lhs, rhs, kind)) = top {
            out.push_str(&format!("TOP\t{module}\t{name}\t{kind}\t{lhs}\t{rhs}\n"));
        }
        for (lhs, rhs) in sides {
            out.push_str(&format!("SIDE\t{module}\t{name}\teq\t{lhs}\t{rhs}\n"));
        }
    }
    Ok(out)
}

/// Every module's rows and sides, one process a module.
///
/// The index in one process has a ceiling that is memory and not arithmetic: a proof of
/// a million steps is on the order of a gigabyte of rendered terms. A process a module
/// keeps the peak at the largest single module, which is the discipline `catalogue`
/// uses and the same reason.
fn collect(prefix: &[&str]) -> Result<(Vec<Gate>, Vec<Side>), String> {
    let exe = std::env::current_exe().map_err(|e| format!("cannot find the running binary: {e}"))?;
    let mut gates = Vec::new();
    let mut sides = Vec::new();
    for (i, (module, _, _)) in catalogue::MODULES.iter().enumerate() {
        eprintln!("compose: measuring {}/{}, {module}", i + 1, catalogue::MODULES.len());
        let mut command = std::process::Command::new(&exe);
        for a in prefix {
            command.arg(a);
        }
        let run = command.arg("--module").arg(module).output()
            .map_err(|e| format!("cannot run {module} in its own process: {e}"))?;
        if !run.status.success() {
            return Err(format!(
                "module `{module}` did not build: {}",
                String::from_utf8_lossy(&run.stderr).trim()
            ));
        }
        let text = String::from_utf8_lossy(&run.stdout);
        gates.extend(compose::gates_from_rows(&text));
        sides.extend(compose::sides_from_rows(&text));
    }
    Ok((gates, sides))
}

/// The side index, printed as the things it was asked for.
fn print_index(gates: &[Gate], sides: &[Side], edges: &[TermEdge]) {
    let _ = &sides;
    let tops: Vec<&Side> = sides.iter().filter(|s| s.top).collect();
    println!("theorems\t{}", gates.len());
    println!("sides\t{}", sides.len());
    println!("top_sides\t{}", tops.len());
    println!("eq_top_sides\t{}", tops.iter().filter(|s| s.kind == "eq").count());
    println!("le_top_sides\t{}", tops.iter().filter(|s| s.kind == "le").count());
    println!("candidates\t{}", edges.len());
    let components = compose::components_of(gates.len(), edges);
    println!("components\t{}", components.len());
    println!();
    println!("rank\tmembers\tnames");
    for (i, c) in components.iter().take(10).enumerate() {
        let mut names: Vec<&str> = c.iter().map(|&g| gates[g].name.as_str()).collect();
        names.sort();
        let shown = if names.len() > 10 {
            format!("{}, ...", names[..10].join(", "))
        } else {
            names.join(", ")
        };
        println!("{}\t{}\t{}", i + 1, c.len(), shown);
    }
    println!();
    match compose::longest_path(gates.len(), edges) {
        Some((_, _, chain)) => {
            println!("longest_chain\t{}", chain.len());
            for (i, g) in chain.iter().enumerate() {
                println!("  {}\t{} [{}]\t{}", i + 1, gates[*g].name, gates[*g].module, gates[*g].statement);
            }
        }
        None => println!("longest_chain\tnone: no two theorems meet"),
    }
}


/// The statement a pair of inequalities would make if the kernel had a rule for it.
///
/// Nothing here is a claim about the kernel: it is the text of the two statements, cut
/// at the operator, with the pieces put back together the way `order::le_trans` states
/// them - `x <= y` and `y <= z` give `x <= z` with the witness `k1 + k2`. That theorem
/// is the shape this goal copies, and it is a theorem and not a rule, which is the whole
/// reason the pair has no rule to apply.
///
/// A statement that is not a plain `a <= b (witness k)` under its binders returns `None`
/// rather than a goal this function made up.
fn le_goal(a: &Gate, b: &Gate) -> Option<(String, String, String)> {
    fn split(statement: &str) -> Option<(String, String, String)> {
        let mut rest = statement.trim();
        while let Some(stripped) = rest.strip_prefix("forall ") {
            let (_, body) = stripped.split_once(". ")?;
            rest = body.trim();
        }
        let (left, right) = rest.split_once(" <= ")?;
        let (right, witness) = right.rsplit_once(" (witness ")?;
        let witness = witness.strip_suffix(')')?;
        Some((left.trim().to_string(), right.trim().to_string(), witness.trim().to_string()))
    }
    /// The names in a term, in the order they appear.
    fn names(text: &str) -> Vec<String> {
        let is_name = |c: char| c.is_alphanumeric() || c == '_';
        let chars: Vec<char> = text.chars().collect();
        let mut out: Vec<String> = Vec::new();
        let mut i = 0;
        while i < chars.len() {
            if is_name(chars[i]) {
                let start = i;
                while i < chars.len() && is_name(chars[i]) {
                    i += 1;
                }
                let word: String = chars[start..i].iter().collect();
                let starts_digit = word.chars().next().map(|c| c.is_ascii_digit()).unwrap_or(true);
                if !starts_digit && !out.contains(&word) {
                    out.push(word);
                }
            } else {
                i += 1;
            }
        }
        out
    }
    fn rename(text: &str, map: &[(String, String)]) -> String {
        let is_name = |c: char| c.is_alphanumeric() || c == '_';
        let chars: Vec<char> = text.chars().collect();
        let mut out = String::new();
        let mut i = 0;
        while i < chars.len() {
            if is_name(chars[i]) {
                let start = i;
                while i < chars.len() && is_name(chars[i]) {
                    i += 1;
                }
                let word: String = chars[start..i].iter().collect();
                match map.iter().find(|(from, _)| *from == word) {
                    Some((_, to)) => out.push_str(to),
                    None => out.push_str(&word),
                }
            } else {
                out.push(chars[i]);
                i += 1;
            }
        }
        out
    }
    let (l1, m1, k1) = split(&a.statement)?;
    let (l2, r2, k2) = split(&b.statement)?;
    // The two sides met as candidates because they have one shape; the substitution that
    // would make them one term sends the second side's names to the first's, in the order
    // the names appear. That is the substitution the composition would have to apply, and
    // the goal below is written after it. Two sides with different numbers of names have no
    // such substitution, and then there is no goal to write.
    let (na, nb) = (names(&m1), names(&l2));
    if na.len() != nb.len() {
        return None;
    }
    let map: Vec<(String, String)> = nb
        .iter()
        .zip(na.iter())
        .filter(|(x, y)| x != y)
        .map(|(x, y)| (x.clone(), y.clone()))
        .collect();
    let r2 = rename(&r2, &map);
    let k2 = rename(&k2, &map);
    let mut vars: Vec<String> = a.free.clone();
    for v in &b.free {
        let v = match map.iter().find(|(from, _)| from == v) {
            Some((_, to)) => to.clone(),
            None => v.clone(),
        };
        if !vars.contains(&v) {
            vars.push(v);
        }
    }
    let mut hyps: Vec<String> = a.under.clone();
    for h in &b.under {
        let h = rename(h, &map);
        if !hyps.contains(&h) {
            hyps.push(h);
        }
    }
    // A name that appears only in a hypothesis is still a name the goal has to bind.
    let keywords = ["forall", "exists", "and", "or", "witness", "false", "true", "S"];
    for h in hyps.clone() {
        for word in names(&h) {
            if !keywords.contains(&word.as_str()) && !vars.contains(&word) {
                vars.push(word);
            }
        }
    }
    let mut goal = format!("{l1} <= {r2} (witness ({k1} + {k2}))");
    for h in hyps.iter().rev() {
        goal = format!("({h} -> {goal})");
    }
    for v in vars.iter().rev() {
        goal = format!("forall {v}. {goal}");
    }
    Some((goal, l1, r2))
}

/// Compose every matched pair, and count what the kernel accepted.
///
/// A matched side is a candidate, not an edge of the composition: the kernel is what
/// decides, and the two counts are printed apart. A pair of inequalities is a candidate
/// with no rule behind it - the kernel has `trans` for equations and nothing for `<=`,
/// and the library's `le_trans` is a theorem, which a rule cannot apply.
///
/// The pairs are grouped by the two modules they come from: the two modules are built,
/// their pairs tried, and both dropped before the next pair of modules, because the
/// whole index in one process does not fit in memory.
fn search(gates: &[Gate], edges: &[TermEdge], slice: Option<(usize, usize)>, list_groups: bool) -> usize {
    use std::collections::BTreeMap;
    let mut groups: BTreeMap<(String, String), Vec<usize>> = BTreeMap::new();
    for (i, e) in edges.iter().enumerate() {
        let (a, b) = (&gates[e.a], &gates[e.b]);
        let key = if a.module <= b.module {
            (a.module.clone(), b.module.clone())
        } else {
            (b.module.clone(), a.module.clone())
        };
        groups.entry(key).or_default().push(i);
    }
    println!("candidates\t{}", edges.len());
    println!("module_pairs\t{}", groups.len());
    println!();
    if list_groups {
        for (k, ((ma, mb), list)) in groups.iter().enumerate() {
            println!("group\t{}\t{ma}\t{mb}\t{}", k, list.len());
        }
        return 0;
    }
    println!("first\tsecond\tshared_term\tkind\tcomposed\tsteps\tvanished\tstatement\thypotheses");
    let mut composed = 0usize;
    let mut refused = 0usize;
    let mut no_rule = 0usize;
    let (lo, hi) = slice.unwrap_or((0, groups.len()));
    for (k, ((ma, mb), list)) in groups.iter().enumerate() {
        if k < lo || k >= hi {
            continue;
        }
        let left = match compose::module_theorems(ma) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("compose: {e}");
                continue;
            }
        };
        let right = if ma == mb { Vec::new() } else {
            match compose::module_theorems(mb) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("compose: {e}");
                    continue;
                }
            }
        };
        let find = |name: &str| -> Option<Thm> {
            left.iter().chain(right.iter()).find(|(n, _)| *n == name).map(|(_, t)| t.clone())
        };
        for &i in list {
            let e = &edges[i];
            let (sa, sb) = (&gates[e.a], &gates[e.b]);
            if e.kind != "eq" {
                no_rule += 1;
                let (goal, left, right) = match le_goal(sa, sb) {
                    Some((g, l, r)) => (g, l, r),
                    None => (
                        format!("unset: not a plain a <= b (witness k) in both: {} ; {}", sa.statement, sb.statement),
                        String::new(),
                        String::new(),
                    ),
                };
                println!(
                    "NO_RULE\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                    sa.name,
                    sa.module,
                    sb.name,
                    sb.module,
                    e.term,
                    e.kind,
                    goal,
                    left,
                    right,
                    if sa.under.is_empty() { "-".to_string() } else { sa.under.join("; ") },
                    if sb.under.is_empty() { "-".to_string() } else { sb.under.join("; ") }
                );
                continue;
            }
            let (Some(t1), Some(t2)) = (find(&sa.name), find(&sb.name)) else { continue };
            match compose::compose_terms(&t1, &t2) {
                Ok(c) => {
                    composed += 1;
                    let gone = compose::vanished(&[&t1, &t2], &c.thm);
                    let hyps: Vec<String> = c.thm.hyps().iter().map(crate::peano::show).collect();
                    println!(
                        "{} [{}]\t{} [{}]\t{}\teq\tyes\t{}\t{}\t{}\t{}",
                        sa.name,
                        sa.module,
                        sb.name,
                        sb.module,
                        e.term,
                        c.thm.steps(),
                        if gone.is_empty() { "-".to_string() } else { gone.join(",") },
                        crate::peano::show(c.thm.concl()),
                        if hyps.is_empty() { "-".to_string() } else { hyps.join("; ") }
                    );
                }
                Err(_) => refused += 1,
            }
        }
    }
    println!();
    println!("candidates\t{}", edges.len());
    println!("composed\t{composed}");
    println!("refused\t{refused}");
    println!("no_rule_for_the_relation\t{no_rule}");
    composed
}

pub fn cli(args: &[String], prefix: &[&str]) -> i32 {
    if args.iter().any(|a| a == "--help" || a == "-h") {
        usage();
        return 2;
    }
    if let Some(i) = args.iter().position(|a| a == "--module") {
        let Some(module) = args.get(i + 1) else {
            usage();
            return 2;
        };
        return match row_text(module) {
            Ok(text) => {
                print!("{text}");
                0
            }
            Err(e) => {
                eprintln!("compose: {module}: {e}");
                1
            }
        };
    }
    let (gates, sides) = match collect(prefix) {
        Ok(g) => g,
        Err(e) => {
            eprintln!("compose: {e}");
            return 1;
        }
    };
    let edges = compose::term_graph(&sides, &gates);
    if args.iter().any(|a| a == "--search") {
        let slice = args
            .iter()
            .position(|a| a == "--slice")
            .and_then(|i| Some((args.get(i + 1)?.parse::<usize>().ok()?, args.get(i + 2)?.parse::<usize>().ok()?)));
        let list_groups = args.iter().any(|a| a == "--list-groups");
        let composed = search(&gates, &edges, slice, list_groups);
        return if composed == 0 { 1 } else { 0 };
    }
    if let Some(i) = args.iter().position(|a| a == "--script") {
        let (Some(a), Some(b)) = (args.get(i + 1), args.get(i + 2)) else {
            usage();
            return 2;
        };
        let find = |name: &str| gates.iter().position(|g| g.name == name);
        let (Some(x), Some(y)) = (find(a), find(b)) else {
            eprintln!("compose: no theorem named `{a}` or `{b}`");
            return 1;
        };
        let (t1, t2) = match (
            compose::theorem(&gates[x].module, &gates[x].name),
            compose::theorem(&gates[y].module, &gates[y].name),
        ) {
            (Ok(p), Ok(q)) => (p, q),
            (Err(e), _) | (_, Err(e)) => {
                eprintln!("compose: {e}");
                return 1;
            }
        };
        println!("first\t{} [{}]\t{}", gates[x].name, gates[x].module, gates[x].statement);
        println!("second\t{} [{}]\t{}", gates[y].name, gates[y].module, gates[y].statement);
        let term_edge = edges.iter().find(|e| e.a == x && e.b == y).or_else(|| edges.iter().find(|e| e.a == y && e.b == x));
        if let Some(e) = term_edge {
            println!("shared_term\t{}", e.term);
        }
        let result = match term_edge {
            Some(e) if e.a == x => compose::script_terms(&t1, &t2),
            Some(_) => compose::script_terms(&t2, &t1),
            None => {
                let shared: Vec<String> =
                    gates[x].free.iter().filter(|v| gates[y].free.iter().any(|w| w == *v)).cloned().collect();
                if shared.is_empty() {
                    eprintln!("compose: `{a}` and `{b}` share no equation side and no free name");
                    return 1;
                }
                println!("shared\t{}", shared.join(", "));
                println!("pivot\t{}", shared[0]);
                compose::script(&t1, &t2, &shared[0])
            }
        };
        return match result {
            Ok(script) => {
                println!("rule\t{}", script.rule);
                println!("deleted\t{}", if script.deleted { "yes" } else { "no" });
                println!("statement\t{}", script.statement);
                println!("steps\t{}", script.steps);
                println!("occurrences\t{}", script.occurrences);
                println!("checked\tartifact::check replayed the text against the kernel");
                if let Some(i) = args.iter().position(|a| a == "--out") {
                    if let Some(path) = args.get(i + 1) {
                        match std::fs::write(path, &script.text) {
                            Ok(()) => println!("written\t{path}"),
                            Err(e) => {
                                eprintln!("compose: cannot write {path}: {e}");
                                return 1;
                            }
                        }
                    }
                }
                0
            }
            Err(why) => {
                println!("composed\tno");
                println!("why\t{why}");
                1
            }
        };
    }
    if let Some(i) = args.iter().position(|a| a == "--between") {
        let (Some(a), Some(b)) = (args.get(i + 1), args.get(i + 2)) else {
            usage();
            return 2;
        };
        let find = |name: &str| gates.iter().position(|g| g.name == name);
        let (Some(x), Some(y)) = (find(a), find(b)) else {
            eprintln!("compose: no theorem named `{a}` or `{b}`");
            return 1;
        };
        let components = compose::components_of(gates.len(), &edges);
        let same = components.iter().any(|c| c.contains(&x) && c.contains(&y));
        println!("same_component\t{}", if same { "yes" } else { "no" });
        let mut chain: Vec<usize> = Vec::new();
        // Walk the undirected view: a chain of compositions is a chain in the graph.
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); gates.len()];
        for e in &edges {
            adj[e.a].push(e.b);
            adj[e.b].push(e.a);
        }
        let mut prev: Vec<Option<usize>> = vec![None; gates.len()];
        let mut seen = vec![false; gates.len()];
        let mut queue = std::collections::VecDeque::new();
        seen[x] = true;
        queue.push_back(x);
        while let Some(n) = queue.pop_front() {
            for &m in &adj[n] {
                if !seen[m] {
                    seen[m] = true;
                    prev[m] = Some(n);
                    queue.push_back(m);
                }
            }
        }
        if seen[y] {
            let mut cur = y;
            chain.push(cur);
            while let Some(p) = prev[cur] {
                chain.push(p);
                cur = p;
            }
            chain.reverse();
        }
        println!("steps\t{}", chain.len().saturating_sub(1));
        for (i, g) in chain.iter().enumerate() {
            println!("  {}\t{} [{}]\t{}", i + 1, gates[*g].name, gates[*g].module, gates[*g].statement);
        }
        return if same { 0 } else { 1 };
    }
    if args.iter().any(|a| a == "--var") {
        let names: Vec<&String> = args
            .iter()
            .enumerate()
            .filter(|(i, a)| *a == "--var" && args.get(i + 1).is_some())
            .map(|(i, _)| &args[i + 1])
            .collect();
        if names.len() < 2 {
            eprintln!("compose: --var needs two names to ask about a chain");
            return 2;
        }
        let (from, to) = (names[0].as_str(), names[1].as_str());
        let with = |n: &str| -> Vec<usize> {
            (0..gates.len()).filter(|&i| gates[i].free.iter().any(|v| v == n)).collect()
        };
        let starts = with(from);
        let ends = with(to);
        println!("name\tgates");
        println!("{}\t{}", from, starts.len());
        println!("{}\t{}", to, ends.len());
        if starts.is_empty() || ends.is_empty() {
            println!(
                "chain\tnone: no theorem in the catalogue leaves `{}` free",
                if starts.is_empty() { from } else { to }
            );
            return 1;
        }
        let name_edges = compose::graph(&gates);
        let mut best: Option<(usize, usize, Vec<Link>)> = None;
        for &s in &starts {
            for &e in &ends {
                if s == e {
                    continue;
                }
                if let Some(links) = compose::path(&gates, &name_edges, s, e) {
                    if best.as_ref().map(|b| links.len() < b.2.len()).unwrap_or(true) {
                        best = Some((s, e, links));
                    }
                }
            }
        }
        return match best {
            Some((s, e, links)) => {
                println!("chain\t{} [{}] -> {} [{}]", gates[s].name, gates[s].module, gates[e].name, gates[e].module);
                println!("steps\t{}", links.len());
                for (i, l) in links.iter().enumerate() {
                    println!("  {}\t{} -> {}\tdeletes {}", i + 1, gates[l.from].name, gates[l.to].name, l.pivot);
                }
                0
            }
            None => {
                println!("chain\tnone: no chain of shared names reaches a gate with `{from}` from one with `{to}`");
                1
            }
        };
    }
    print_index(&gates, &sides, &edges);
    0
}
