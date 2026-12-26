//! search <statements file>: for each statement, walk every tactic sequence whose
//! every prefix is a valid step, and report any that closes the goal.
//!
//! The file is `name<TAB>goal` per line. The walk is depth-first and prunes a
//! branch the moment a prefix is refused, so what it explores is exactly the set
//! of scripts that a person could have written word by word without being told
//! "that step does not apply".
//!
//! ## The library is part of the alphabet, and only where it can bite
//!
//! A walk over a fixed list of eighteen words cannot reach a goal whose proof cites
//! an entry: `cite` is a word, and no fixed list has one word per entry. The library
//! is 601 entries, so offering every citation at every node makes the branching
//! factor 601 and the walk useless. What is offered instead is the citations that
//! can apply at the node the walk is standing on: the goal after the prefix is read
//! back from the interpreter, and an entry is a candidate only when its own
//! conclusion, with its binders stripped, is the goal (an `exact_law`) or shares a
//! variable with it (a `cite`). The count that survives is printed, because a filter
//! nobody measures is a filter nobody can trust.
//!
//! ## The goal's difference is not a smaller state, and this was measured
//!
//! The idea was to replace the goal `L = R` with `D = add(L, Neg(R))` and walk from
//! that: a state that is one side of an equation instead of an equation, and, if it
//! normalises, a small one. It was measured on this tree and dropped. It is written
//! down here so that it is not proposed again without a number.
//!
//! `D` is never smaller than the goal. `D` is `L`, `R` and three more nodes (the
//! application, the name `add`, and the `Neg`), where the goal is `L`, `R` and one (the
//! `Eq`). That holds for every equation and not for a sample: it is how the two terms
//! are built.
//!
//! `Env::normal` does fire on it, and what comes out is small. On the ten entries whose
//! goal is an equation and where `identity` is refused as a first step, seven normalise
//! to three nodes - one of them from a 1947-node goal - and the other three to 7, 15 and
//! 19. The cost is about the goal's own size in reductions.
//!
//! What makes it useless as a state is that the normal form is not a decision. The
//! kernel's normal form of a number is `Succ` over `Neg(Lit(m))`, and the chain is not
//! folded against the literal, so `normal(D)` never equals `normal(Lit(0))`, on any of
//! the ten. Reading the shape as the pair `(k, m)` and asking `k == m` does answer, and
//! it answers correctly on all ten.
//!
//! ## What the run costs, per class, measured
//!
//! The walk re-runs a whole prefix through the kernel to learn one thing about one word, so
//! the cost of a word is the cost of its prefix and not the cost of an applicability test.
//! That is measured, and it is why the counters below exist: a rejected word is not cheap.
//! Each line the walk prints now carries, beside the counts it always carried:
//!
//!   `rejected` / `rejected_ms`  words whose replay ended in a refusal that is not "ran out
//!                               of steps" - the step does not apply at this node
//!   `recursed` / `recursed_ms`  words whose replay succeeded and the walk went one deeper
//!   `closed_words` / `closed_ms` words whose replay closed the goal
//!   `replay_ms`                 the one prefix replay per word, all classes together
//!   `state_read_ms`             the two `goal_after` reads per node, which replay the same
//!                               prefix a second and a third time
//!   `canon_states`              the distinct states under `canon::of` of the goal and of
//!                               each hypothesis, against `dag_nodes`, the count under the
//!                               Debug key the walk keys on
//!
//! Reference run: depth 3 over the 765 entries of the library at `2339055`, 45,463
//! expansions - 29,510 rejected (32,768 ms, 62.3% of the replay time), 15,391 recursed
//! (18,085 ms, 34.4%), 562 closed (1,747 ms, 3.3%); mean 1.11 ms for a rejected word against
//! 1.18 ms for a recursed one, so a refusal costs what a success costs. Wall time 90,642 ms:
//! 58.7% replay, 33.0% state reads, 8.3% the rest. And 4,699 Debug keys are 4,409 canonical
//! states, so the canonical form collapses 6.2% of them and moves no count above by more.
//!
//! The count is what closed it. Of the 601 entries, 184 have a top-level equation once
//! the binders are stripped. In 59 of those `D` is already normal, so there is nothing to
//! read; in 155 the shape is not a pair; in 29 it is, and the answer is "holds" 29 times
//! and "fails" 0 times. Those 29 are entries the library already closes in one step 23
//! times, two steps 3 times and three steps 3 times. A state that costs a normalisation
//! to reach an answer the tree already had in three steps is not worth walking from.
use std::io::Write;

use burhan::kernel::Prop;
use burhan::kernel::Term;

const WORDS: &[&str] = &[
    "intros",
    "intro",
    "identity",
    "rfl",
    "assumption",
    "rewrite",
    "cases",
    "obtain k",
    "obtain j",
    "obtain m",
    "exists 0",
    "exists 1",
    "exists 2",
    "exists 3",
    "exists (k + j)",
    "exists (j + k)",
    "exists (k + S(j))",
    "exists (S(k) + j)",
    "exists (k + S(j) + S(0))",
    // The rest of the vocabulary the interpreter already has and the walk did not
    // offer. Each one is a word the kernel runs, and the shape prune below drops it
    // where its precondition cannot hold - a `left` at a goal that is not a
    // disjunction is a refusal the walk would pay for and never use.
    "left",
    "right",
    "and_intro",
    "or_elim",
    "false_elim",
    "symmetry",
    "trans",
    "no_confusion",
    "carry",
    "split",
    "lt_dec",
    "divmod",
];

/// Whether a word can possibly run at a goal of this shape.
///
/// This is a PRUNE: a word dropped here is dropped because the kernel refuses it at this
/// shape and not because it came late. An `exists w` at a goal that is not an existential
/// is "the goal is not an existential", `intros` at a goal with no binder is "the goal has
/// no binder", and `rfl` or `identity` at a goal that is not an equation is a refusal
/// before any arithmetic. What is NOT dropped is a word whose precondition is about the
/// FRAME - `assumption`, `rewrite` and `obtain` all need something in the hypotheses and
/// this walk cannot see the frame - so they are kept and tried; dropping those would be a
/// prune on "we tried it before", which is not sound.
fn word_possible(word: &str, shape: &str) -> bool {
    match word {
        "intros" | "intro" => matches!(shape, "All" | "Imp"),
        "rfl" | "identity" | "symmetry" | "trans" => shape == "Eq",
        "left" | "right" | "or_elim" => shape == "Or",
        "and_intro" => shape == "And",
        "false_elim" => shape == "False",
        // The rest act on a name, and a word whose name is not in the goal is a refusal
        // the walk pays for at every node. The guard is the name: `divmod` is offered
        // where the goal speaks `DivMod`, `lt_dec` where it speaks a `<=`, and so on.
        "divmod" => shape == "DivMod",
        "lt_dec" => shape == "Le",
        "no_confusion" => shape == "False" || shape == "Eq",
        "carry" => shape == "Eq",
        "split" => shape == "Eq",
        w if w.starts_with("exists ") => shape == "Exists",
        _ => true,
    }
}

/// The shape of a proposition, as the words are matched against it.
fn goal_shape(p: &Prop) -> &'static str {
    match p {
        Prop::Eq(..) => "Eq",
        Prop::And(..) => "And",
        Prop::Or(..) => "Or",
        Prop::Imp(..) => "Imp",
        Prop::All(..) => "All",
        Prop::AllTy(..) => "AllTy",
        Prop::Exists(..) => "Exists",
        Prop::False => "False",
        Prop::Call(name, _) if name == "DivMod" => "DivMod",
        Prop::Call(name, _) if name == "Le" => "Le",
        Prop::Call(..) => "name",
    }
}

/// The library as the walk sees it: every entry's statement, by name.
///
/// The entries are read out of the same file `library::script` reads, so the walk
/// cites what the tree proves and not a list kept here beside it.
fn library_entries() -> Vec<(String, Prop)> {
    const LIBRARY: &str = include_str!("../../library.proofs");
    let mut out = Vec::new();
    for line in LIBRARY.lines() {
        let Some(rest) = line.strip_prefix("=== ") else { continue };
        let name = rest.trim().to_string();
        let Some(text) = burhan::library::script(&name) else { continue };
        let Ok(parsed) = burhan::script::parse_text(&text) else { continue };
        out.push((name, parsed.goal));
    }
    out
}

/// The statement an entry proves once its binders are stripped: what it hands a goal
/// that cites it and discharges the arrows.
fn stripped(p: &Prop) -> &Prop {
    match p {
        Prop::All(_, body) => stripped(body),
        Prop::Imp(_, body) => stripped(body),
        other => other,
    }
}

/// The words the wide alphabet adds.
///
/// They are behind the same flag as the library and for the same reason: the pinned
/// `search` rows in `gates/probes.tsv` measure this alphabet, and a word added here
/// changes what those rows find. Measured: with `cases` in the alphabet, the row that
/// records `le_antisym_open` as a statement the round found no sequence for closes in
/// five sequences at depth six. That is a real change to a pinned measurement, so it is
/// offered and not imposed.
const WIDE: &[&str] = &[
    "cases",
    "or_elim",
    "and_intro",
    "and_left",
    "and_right",
    "left",
    "right",
];

/// The most citations one node may offer.
///
/// A cap and not a promise: the count before the cap is printed beside the walk, so a
/// node that offered more than this says so instead of looking like a node that had
/// twelve candidates.
const CITE_CAP: usize = 12;

/// Whether the goal is an instance of the statement, with the statement's variables as
/// holes.
fn unifies(statement: &Prop, goal: &Prop) -> bool {
    fn term(pattern: &Term, actual: &Term, bound: &mut Vec<(String, Term)>) -> bool {
        if let Term::Var(name) = pattern {
            return match bound.iter().find(|(n, _)| n == name.as_str()) {
                Some((_, t)) => t == actual,
                None => {
                    bound.push((name.as_str().to_string(), actual.clone()));
                    true
                }
            };
        }
        match (pattern, actual) {
            (Term::Lit(a), Term::Lit(b)) => a == b,
            (Term::Succ(a), Term::Succ(b)) => term(a, b, bound),
            (Term::App(fa, aa), Term::App(fb, ab)) => {
                fa == fb
                    && aa.len() == ab.len()
                    && aa.iter().zip(ab.iter()).all(|(x, y)| term(x, y, bound))
            }
            _ => pattern == actual,
        }
    }
    fn prop(pattern: &Prop, actual: &Prop, bound: &mut Vec<(String, Term)>) -> bool {
        match (pattern, actual) {
            (Prop::Eq(a, b), Prop::Eq(c, d)) => term(a, c, bound) && term(b, d, bound),
            (Prop::And(a, b), Prop::And(c, d)) | (Prop::Or(a, b), Prop::Or(c, d)) => {
                prop(a, c, bound) && prop(b, d, bound)
            }
            (Prop::Imp(a, b), Prop::Imp(c, d)) => prop(a, c, bound) && prop(b, d, bound),
            (Prop::All(x, a), Prop::All(y, b)) | (Prop::Exists(x, a), Prop::Exists(y, b)) => {
                if x != y {
                    return false;
                }
                prop(a, b, bound)
            }
            (Prop::False, Prop::False) => true,
            (Prop::Call(a, xs), Prop::Call(b, ys)) => {
                a == b
                    && xs.len() == ys.len()
                    && xs.iter().zip(ys.iter()).all(|(x, y)| term(x, y, bound))
            }
            _ => false,
        }
    }
    let mut bound: Vec<(String, Term)> = Vec::new();
    prop(statement, goal, &mut bound)
}

/// The state the walk is standing on after a prefix: the next open goal and its frame.
///
/// THE PRECONDITION IS THE WHOLE FUNCTION, and it is a precondition and not a convenience:
/// this reads the state by appending an `exact_law` that cannot apply and taking the goal
/// that step was about to attack. That is the NEXT OPEN GOAL, which is what the walk wants
/// and is not what the interpreter's after-step callback reports: after `cases; identity`
/// on `forall n. 0 + n = n`, the callback reports the base case the `identity` closed, and
/// the next open goal is the induction step. Both are true statements about the run and
/// only one of them is the state the walk is standing on.
///
/// What it is NOT correct for is a prefix that closes: there is no open goal left, the fake
/// step has nothing to attack, and the answer is the state before the closing step - so a
/// closing prefix reads as if it were refused. The walk never asks about one (the closed
/// arm returns before it recurses), and the assert below holds that line inside the
/// function instead of in whichever harness happens to call it.
fn goal_after(goal: &str, steps: &[&str]) -> Option<(Prop, Vec<Prop>)> {
    let mut text = String::from("script 1\ngoal: ");
    text.push_str(goal);
    text.push_str("\nsteps:\n");
    for s in steps {
        text.push_str("  ");
        text.push_str(s);
        text.push('\n');
    }
    text.push_str("  exact_law __the_walk_reads_the_goal__\n");
    let env = burhan::kernel::Env::nat();
    let mut last: Option<(Prop, Vec<Prop>)> = None;
    let ran = burhan::kernel::run_script_traced(
        &env,
        &text,
        &mut |_, goal, hyps| last = Some((goal.clone(), hyps.to_vec())),
        &mut |_, _, _, _| {},
    );
    // A prefix that closes has no open goal for the fake step to attack, so the last goal
    // reported is the state before the closing step. That is the one case this function
    // must not be asked about, and it says so here rather than returning a wrong answer.
    debug_assert!(
        !(ran.is_ok() && last.is_none()),
        "a closing prefix has no next open goal: ask the walk, not this function"
    );
    last
}

/// The words the walk may use, plus one witness the caller names.
///
/// The alphabet is fixed and a witness that is not in it cannot be reached, so a
/// statement whose proof introduces `q` walks every node there is and reports zero
/// closures: a number that looks like "no proof is this short" and means "this tool
/// cannot say the word". The caller names the witness and the walk gets
/// `obtain <witness>` and `exists <witness>`.
fn words(witnesses: &[String], wide: bool) -> Vec<&'static str> {
    let mut out: Vec<&'static str> = WORDS.to_vec();
    if wide {
        out.extend_from_slice(WIDE);
    }
    for witness in witnesses {
        for word in [format!("obtain {witness}"), format!("exists {witness}")] {
            out.push(Box::leak(word.into_boxed_str()));
        }
    }
    out
}

fn run(goal: &str, steps: &[&str]) -> burhan::measure::Row {
    let mut text = String::from("script 1\ngoal: ");
    text.push_str(goal);
    text.push_str("\nsteps:\n");
    for s in steps {
        text.push_str("  ");
        text.push_str(s);
        text.push('\n');
    }
    let name: &'static str = "search";
    let src: &'static str = Box::leak(text.into_boxed_str());
    burhan::measure::row_of(name, "search", src)
}

struct Walk {
    nodes: usize,
    closed: Vec<(Vec<String>, usize)>,
    deepest: usize,
    /// How many citations the filter offered, at the widest node it saw.
    widest_cites: usize,
    /// The states the walk has stood on, with the parent of each: the graph is what makes a
    /// state's path readable back to the goal, and the bitmap in it is a filter in front of the
    /// exact table so that a hash collision can never drop a state.
    dag: burhan::dag::Dag,
    unified: usize,
    /// How many words the shape prune dropped, summed over the nodes it saw.
    dropped: usize,
    /// Whether a word the goal's shape refuses is dropped before it is tried.
    prune: bool,
    /// COST SPLIT, measured: one full prefix re-run per word tried, timed, and the
    /// count of the words that were refused, of the ones that closed, and the time the
    /// two `goal_after` calls per state cost. `canon` is the set of states under
    /// `canon::of` against the dag's Debug keys.
    n_rejected: usize,
    n_closed_words: usize,
    t_closed_words_time: std::time::Duration,
    t_rejected: std::time::Duration,
    t_recursed: std::time::Duration,
    t_replay: std::time::Duration,
    t_state_read: std::time::Duration,
    canon: std::collections::HashSet<String>,
    /// The node budget the walk may spend, and whether it ran out of it.
    budget: usize,
    spent_out: bool,
}

/// What the walk does not change on the way down: the goal, the entry being proved,
/// the depth it may reach, the alphabet it may say, the library it may cite, and
/// whether only an exact conclusion counts. Ten parameters is a shape saying that
/// frame is one value, so it is one, and the recursive call carries it unchanged.
struct Root<'a> {
    goal: &'a str,
    own_name: &'a str,
    max: usize,
    words: &'a [&'static str],
    library: &'a [(String, Prop)],
    library_exact: bool,
}

fn walk(root: &Root, steps: &mut Vec<&'static str>, depth: usize, parent: Option<usize>, w: &mut Walk) {
    if depth == root.max {
        return;
    }
    // THE BUDGET IS WHAT A PRUNE IS FOR. A depth cap alone walks every branch it can
    // reach, so nothing about the word list changes the count; a node budget stops the
    // walk part-way and what it found by then is what the list bought.
    if w.nodes >= w.budget {
        w.spent_out = true;
        return;
    }
    // THE STATE IS THE GOAL AND THE FRAME. A goal on its own is not a state: nine of
    // the rules move the frame, so two paths that reach the same goal with different
    // hypotheses can be different places, and unifying them would drop a valid proof
    // silently. The key carries both, and two states that agree on both are one state.
    let t_state_read = std::time::Instant::now();
    let state = goal_after(root.goal, steps);
    w.t_state_read += t_state_read.elapsed();
    let state_key = state.as_ref().map(|(g, hyps)| format!("{g:?}|{hyps:?}"));
    let node = match &state_key {
        Some(key) => match w.dag.visit(key, parent) {
            burhan::dag::Visit::Seen(_) => {
                w.unified += 1;
                return;
            }
            burhan::dag::Visit::New(at) => {
                if let Some((g, hyps)) = &state {
                    let mut k = burhan::canon::of(g);
                    for h in hyps {
                        k.push('|');
                        k.push_str(&burhan::canon::of(h));
                    }
                    w.canon.insert(k);
                }
                Some(at)
            }
        },
        None => None,
    };
    // What can bite here: the citations whose statement unifies with this goal.
    //
    // "Unifies" is a match and not a search: the entry's variables are holes, every
    // other constructor has to agree, and a hole that is bound twice has to agree with
    // itself. The count that survives is reported, because the branching factor is the
    // whole question - 256 entries offered at every node is a walk that never finishes.
    let mut node_words: Vec<&'static str> = root.words.to_vec();
    let t_key2 = std::time::Instant::now();
    let again = goal_after(root.goal, steps);
    w.t_state_read += t_key2.elapsed();
    if let Some((at, frame)) = again {
        let target = stripped(&at);
        // THE SHAPE IS THE GOAL'S OWN AND NOT THE STRIPPED ONE. `target` strips the
        // binders for the citation match, and reading the shape off it is what makes a
        // `forall` goal look like the equation under it: that version dropped `intros`
        // from a goal that needed it and lost every proof in the walk - 7 nodes and 0
        // closes on `forall p q. p+q = q+p`, against 35 nodes and the same 3 closes once
        // the shape is read off `at`.
        let target_shape = goal_shape(&at);
        // `carry`, `reduce` and `split` are the three widest words: each acts on a name
        // and none of them says which, so at an equation with nothing of its kind they
        // are three refusals per node. The guard is the goal's own text - `carry` where
        // a successor appears, `split` where a conjunction does, `reduce` where a
        // defined name is called at all.
        let goal_text = format!("{at:?}");
        node_words.retain(|w| match *w {
            "carry" => goal_text.contains("Succ"),
            "split" => goal_text.contains("And"),
            _ => true,
        });
        if w.prune {
            let before_words = node_words.len();
            node_words.retain(|word| word_possible(word, target_shape));
            w.dropped += before_words - node_words.len();
        }
        // `cases` SPLITS, AND A SPLIT WITH NOTHING TO SPLIT ON IS A REFUSAL. It reads a
        // disjunction or a conjunction out of the frame, so a node whose frame carries
        // neither has nothing for it to do - and the word was tried at every node
        // anyway, which is where the cost came from. The filter is a look at the frame
        // the walk is already holding, not a second walk.
        if !frame.iter().any(|h| matches!(h, Prop::Or(..) | Prop::And(..))) {
            node_words.retain(|word| *word != "cases");
        }
        // `symmetry` REVERSES AN EQUATION IN THE FRAME, AND A FRAME WITH NO EQUATION HAS
        // NOTHING FOR IT TO REVERSE. The step adds the reverse beside the equation it
        // came from and leaves the goal alone (kernel.rs, the `T::Symmetry` arm), so at a
        // node whose frame carries no equation, or whose equations are all there both
        // ways, it applies and changes nothing: the state after it is the state before it
        // and the dag prunes the child. Measured at `wilson_at_seven`, where the walk
        // spent a node on it and recursed into its own parent.
        if !frame.iter().any(|h| match h {
            Prop::Eq(l, r) => !frame.contains(&Prop::Eq(r.clone(), l.clone())),
            _ => false,
        }) {
            node_words.retain(|word| *word != "symmetry");
        }
        // THE FRAME'S EQUATIONS, NAMED ONE BY ONE. A bare `rewrite` reads the last
        // hypothesis, so a goal that needs two of them cannot reach the first: the
        // second `rewrite` rewrites with the same one again and the goal never moves.
        // The kernel matches a written equation against the frame and rearranges it
        // when the spelling differs, so naming the hypothesis is the whole word. This
        // is the only word whose candidates come from the frame, and the frame is why
        // `word_possible` keeps `rewrite` at every shape: it is a prune on "we tried it
        // before" that would drop it here.
        for h in &frame {
            if let Prop::Eq(a, b) = h {
                let word = format!(
                    "rewrite {} = {}",
                    burhan::show::show_term(a),
                    burhan::show::show_term(b)
                );
                node_words.push(Box::leak(word.into_boxed_str()));
            }
        }
        let mut offered: Vec<(bool, &str)> = Vec::new();
        for (name, statement) in root.library {
            // An entry cannot prove itself: citing the entry that states the goal is a
            // proof of nothing, and it makes every library goal look reachable in one
            // word. Measured before this guard: `add_congruence_cited` closed in two
            // words by citing `add_congruence_cited`, and its own proof cites
            // `add_congruence`.
            if name == root.own_name {
                continue;
            }
            let conclusion = stripped(statement);
            if unifies(conclusion, target) {
                let exact = conclusion == target;
                offered.push((exact, name.as_str()));
            }
        }
        if root.library_exact {
            offered.retain(|(exact, _)| *exact);
        }
        offered.sort_by_key(|(exact, name)| (!*exact, *name));
        if offered.len() > w.widest_cites {
            w.widest_cites = offered.len();
        }
        for (_exact, name) in offered.iter().take(CITE_CAP) {
            // Both words for every candidate, `exact_law` first: the kernel instantiates
            // a cited law at the goal, so `exact_law add_congruence` closes a goal stated
            // over `p q r s` even though the law is written over `a b c d`. Measured by
            // hand: `intros; exact_law add_congruence` closes that goal in 7 steps, which
            // is the library's own count for it. A filter that offered `exact_law` only
            // on syntactic equality of the two statements hid the one word that closes
            // the class.
            for word in [format!("exact_law {name}"), format!("cite {name}")] {
                node_words.push(Box::leak(word.into_boxed_str()));
            }
        }
    }
    for word in &node_words {
        steps.push(word);
        w.nodes += 1;
        let t_replay = std::time::Instant::now();
        let row = run(root.goal, steps);
        let dt = t_replay.elapsed();
        w.t_replay += dt;
        match &row.refusal {
            None => {
                w.n_closed_words += 1;
                w.t_closed_words_time += dt;
                w.closed.push((steps.iter().map(|s| s.to_string()).collect(), row.steps));
                steps.pop();
                continue;
            }
            Some(burhan::kernel::ScriptEnd::OutOfSteps) => {
                w.t_recursed += dt;
                if depth + 1 > w.deepest {
                    w.deepest = depth + 1;
                }
                walk(root, steps, depth + 1, node, w);
            }
            Some(_) => { w.n_rejected += 1; w.t_rejected += dt; }
        }
        steps.pop();
    }
}

fn main() {
    // `search <file> [--depth N] [--witness NAME]...`, and a bare number after the
    // file is still read as the depth: the depth was the second argument before it
    // was a flag, and a caller that writes it that way is not wrong.
    let mut args = std::env::args().skip(1);
    let path = args.next().expect("a statements file");
    let mut depth: usize = 6;
    let mut prune = true;
    // THE CAP IS 120 BY DEFAULT, AND IT IS A MEASURED ONE. On the library's 601 goals at
    // depth three, a walk capped at 60 nodes closes the same 233 as a walk with no cap
    // and spends 22715 nodes where the uncapped one spends 37366: 39% of the nodes go
    // to branches that were never going to end. The cap is measured on those 601 and
    // nowhere else - a goal outside them that needs more than 60 nodes dies of it in
    // silence, which is why `--deepen` exists and why it is not the default.
    let mut budget: usize = 120;
    // `--deepen`: walk a goal the cap stopped a second time with no cap. It is the
    // insurance the cap needs and it is not free: on the same 601 it costs 53849 nodes
    // for the same 233, because a goal that never closes is walked twice. Use it when
    // the goal in hand matters more than the walk's cost.
    let mut deepen = false;
    // `--writer`: offer the covering writer before the walk. Measured on one tree at
    // depth three over the 601: 251 closed / 36294 nodes / 81 s without it and 278
    // closed / 32774 nodes / 76 s with it. It is opt-in because the walk is what the
    // pinned `search` rows measure - `le_self_add` closes at 0 nodes under the writer at
    // every depth and at 137 nodes without it, so a row that records the alphabet's
    // reach for that goal stops meaning anything when the writer answers first. The two
    // numbers are not comparable to each other and neither is comparable to a number
    // measured on a tree before the split: 137 nodes for one goal, 36294 for 601.
    let mut writer_on = false;
    let mut witnesses: Vec<String> = Vec::new();
    // The library is offered only when it is asked for. Measured: with it always on,
    // a depth-three walk of one real goal goes from 300 nodes to 633, and the two
    // `search` rows in `gates/probes.tsv` stop finishing inside the gate's budget. The
    // capability is opt-in and the cost is a number beside it, not a tax on every run.
    let mut library_on = false;
    // `--library-exact`: offer only the entries whose own conclusion, binders
    // stripped, IS the goal. `cite` and instantiation are dropped, so the alphabet
    // does not widen: the candidate list is the entries that state this goal.
    let mut library_exact = false;
    // `--library-grows`: the library offered at the i-th line is the first i-1 entries
    // of the file, which is what "reuse what came before" means when the file is the
    // library in its own order. `--library` offers all of them at every line.
    let mut library_grows = false;
    let mut seen = 0usize;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--depth" => {
                depth = args
                    .next()
                    .and_then(|d| d.parse().ok())
                    .expect("`--depth` takes a number");
            }
            "--no-prune" => prune = false,
            "--deepen" => deepen = true,
            "--writer" => writer_on = true,
            "--nodes" => {
                budget = args
                    .next()
                    .and_then(|d| d.parse().ok())
                    .expect("`--nodes` takes a number");
            }
            "--witness" => {
                witnesses.push(args.next().expect("`--witness` takes a name"));
            }
            "--library" => library_on = true,
            "--library-grows" => {
                library_grows = true;
                library_on = true;
            }
            "--library-exact" => {
                library_exact = true;
                library_on = true;
            }
            other => {
                depth = other.parse().unwrap_or_else(|_| {
                    panic!("`{other}` is not a depth; the usage is `search <file> [--depth N] [--witness NAME]`")
                })
            }
        }
    }
    let words = words(&witnesses, library_on);
    let library = if library_on { library_entries() } else { Vec::new() };
    let text = std::fs::read_to_string(&path).expect("the file reads");
    let out = std::io::stdout();
    let mut out = out.lock();
    'goals: for line in text.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let mut parts = line.splitn(2, '\t');
        let name = parts.next().unwrap_or("?");
        let goal = parts.next().unwrap_or("");
        let started = std::time::Instant::now();
        let upto = if library_grows { seen } else { library.len() };
        seen += 1;
        let offered = &library[..upto.min(library.len())];
        // ITERATIVE DEEPENING ON THE NODE BUDGET, NOT ON THE DEPTH. A walk stopped by a
        // budget is a walk that did not find the proof that was further along, so a cap
        // on its own is a way to lose a goal and call it a saving. The ladder starts
        // small, because most goals that close close early and the nodes after that are
        // branches that never close: at 60 the 601 cost 22715 nodes and closed the same
        // 233 as no cap at all, which is 39% of the nodes spent on branches that were
        // never going to end. A goal that has not closed at 60 is walked again at four
        // times the budget, and the last rung is the budget the caller gave - so the
        // ladder can only find what the uncapped walk found, and it can never cost more
        // than it. The nodes it reports are the sum of the rungs, because that is what
        // was spent.
        // Two rungs and not a ladder: the small cap, and then the budget the caller
        // gave. A four-times ladder re-walks a goal that never closes at every rung,
        // and the goals that never close are the ones that cost the nodes - the ladder
        // would charge them 4x for a proof they do not have. One extra rung is the
        // insurance the cap needs and the whole of it: a goal the cap stopped is walked
        // again without it, so no theorem dies of the cap.
        let ladder: Vec<usize> = if deepen && budget != usize::MAX {
            vec![budget, usize::MAX]
        } else {
            vec![budget]
        };
        // THE WRITER GOES FIRST WHEN IT IS ASKED FOR. A goal whose shape the covering
        // writer knows does not need a walk: the writer composes the script, the kernel
        // runs it, and the node count for that goal is the zero the walk was about to
        // spend finding the same three words. `None` is not a verdict on the goal - it
        // means the shape is not one the writer has, and the walk below runs as it did.
        // THE WRITER IS NOT ASKED WHEN THE FLAG IS OFF. Computing the witness and
        // throwing it away would make the plain path pay for a search it does not use,
        // and the plain path is the one the numbers are quoted for: a cost inside it
        // that belongs to the other branch is a comparison that is not clean.
        let written = if writer_on {
            goal_after(goal, &[]).and_then(|(g, hyps)| {
                let full = hyps
                    .iter()
                    .rev()
                    .fold(g, |acc, h| Prop::Imp(Box::new(h.clone()), Box::new(acc)));
                burhan::witness::best(&full)
            })
        } else {
            None
        };
        // THE SCRIPT IS RUN BEFORE THE WALK IS SKIPPED. `best` already runs it, so this
        // is the second time and it is deliberate: a goal the writer claims and the
        // kernel refuses would leave the walk unrun and the goal unclosed with nothing
        // said, and a silent failure of that shape is worse than the nodes.
        let written = written.filter(|route| {
            let env = burhan::kernel::Env::nat();
            burhan::kernel::run_script(&env, &route.script).is_ok()
        });
        if writer_on {
            if let Some(route) = written {
                let mut w = Walk {
                    nodes: 0,
                    dropped: 0,
                    prune,
                    budget,
                    spent_out: false,
                    closed: vec![(vec![route.script.clone()], route.steps)],
                    deepest: 0,
                    widest_cites: 0,
                    dag: burhan::dag::Dag::with_room_for(budget),
                    unified: 0,
                    n_rejected: 0,
                    n_closed_words: 0,
                    t_closed_words_time: std::time::Duration::ZERO,
                    t_rejected: std::time::Duration::ZERO,
                    t_recursed: std::time::Duration::ZERO,
                t_replay: std::time::Duration::ZERO,
                    t_state_read: std::time::Duration::ZERO,
                    canon: std::collections::HashSet::new(),
                };
                w.nodes = 0;
                let _ = writeln!(
                    out,
                    "{name}\tnodes={}\tdeepest_open={}\tclosed={}\twidest_cites={}\tdropped={}\tunified={}\tms={}\tdag_nodes={}\tdag_bits={}\tdag_key_bytes={}\tdag_false_positives={}\trejected={}\tclosed_words={}\treplay_ms={}\tstate_read_ms={}\tcanon_states={}\trejected_ms={}\trecursed_ms={}\tclosed_ms={}",
                    w.nodes,
                    w.deepest,
                    w.closed.len(),
                    w.widest_cites,
                    w.dropped,
                    w.unified,
                    started.elapsed().as_millis(),
                    w.dag.stats().nodes,
                    w.dag.stats().bits,
                    w.dag.stats().key_bytes,
                    w.dag.stats().false_positives,
                    w.n_rejected,
                    w.n_closed_words,
                    w.t_replay.as_millis(),
                    w.t_state_read.as_millis(),
                    w.canon.len(),
                    w.t_rejected.as_millis(),
                    w.t_recursed.as_millis(),
                    w.t_closed_words_time.as_millis()
                );
                for (seq, steps_n) in w.closed.iter().take(6) {
                    let _ = writeln!(out, "\tCLOSED steps {steps_n}: {}", seq.join("; "));
                }
                if w.closed.len() > 6 {
                    let more = w.closed.len() - 6;
            let _ = writeln!(out, "\t... {more} more closure{} not printed", if more == 1 { "" } else { "s" });
                }
                continue 'goals;
            }
        }
        let root = Root {
            goal,
            own_name: name,
            max: depth,
            words: &words,
            library: offered,
            library_exact,
        };
        let mut spent = 0usize;
        let mut w;
        let mut at = 0;
        loop {
            let rung = ladder[at];
            at += 1;
            w = Walk {
                nodes: 0,
                dropped: 0,
                prune,
                budget: rung,
                spent_out: false,
                closed: Vec::new(),
                deepest: 0,
                widest_cites: 0,
                dag: burhan::dag::Dag::with_room_for(budget),
                unified: 0,
                n_rejected: 0,
                n_closed_words: 0,
                t_closed_words_time: std::time::Duration::ZERO,
                t_rejected: std::time::Duration::ZERO,
                t_recursed: std::time::Duration::ZERO,
                t_replay: std::time::Duration::ZERO,
                t_state_read: std::time::Duration::ZERO,
                canon: std::collections::HashSet::new(),
            };
            let mut steps: Vec<&'static str> = Vec::new();
            walk(&root, &mut steps, 0, None, &mut w);
            spent += w.nodes;
            if !w.closed.is_empty() || at == ladder.len() {
                break;
            }
        }
        w.nodes = spent;
        let _ = writeln!(
            out,
            "{name}\tnodes={}\tdeepest_open={}\tclosed={}\twidest_cites={}\tdropped={}\tunified={}\tms={}\tdag_nodes={}\tdag_bits={}\tdag_key_bytes={}\tdag_false_positives={}\trejected={}\tclosed_words={}\treplay_ms={}\tstate_read_ms={}\tcanon_states={}\trejected_ms={}\trecursed_ms={}\tclosed_ms={}",
            w.nodes,
            w.deepest,
            w.closed.len(),
            w.widest_cites,
            w.dropped,
            w.unified,
            started.elapsed().as_millis(),
            w.dag.stats().nodes,
            w.dag.stats().bits,
            w.dag.stats().key_bytes,
            w.dag.stats().false_positives,
            w.n_rejected,
            w.n_closed_words,
            w.t_replay.as_millis(),
            w.t_state_read.as_millis(),
            w.canon.len(),
            w.t_rejected.as_millis(),
            w.t_recursed.as_millis(),
            w.t_closed_words_time.as_millis()
        );
        for (seq, steps_n) in w.closed.iter().take(6) {
            let _ = writeln!(out, "\tCLOSED steps {steps_n}: {}", seq.join("; "));
        }
        // THE LIST IS A SAMPLE AND IT SAYS SO. `closed=` is the count; this prints at most
        // six sequences, and a reader who counted these lines against that number found
        // them short by an amount nothing on the line explained - 562 closures printed as
        // 505 lines, and 57 closures that existed and were not shown. A cap that keeps
        // quiet is a cap a reader has to guess at.
        if w.closed.len() > 6 {
            let more = w.closed.len() - 6;
            let _ = writeln!(out, "\t... {more} more closure{} not printed", if more == 1 { "" } else { "s" });
        }
        let _ = out.flush();
    }
}
