//! How much of the tree's library the source language can already write.
//!
//! Run: cargo run -p burhan --example source-census
//!
//! The roadmap's third stage closes on a number: the census grows by theorems
//! that are written in a `.burhan` file instead of as a Rust function. This is
//! the measurement behind that number, taken on the library as it stands.
//!
//! It is a ceiling and not a plan. A theorem counts here when its statement can
//! be written in the source grammar at all - an equation between natural-number
//! terms, under `Nat` binders - and when `by auto` closes it. A theorem about a
//! quotient, a division with its remainder, or a list is out of the grammar
//! before the prover is asked, and the count says so in its own column rather
//! than hiding it in a failure.
use burhan::kernel::{Expr, Prop};
use burhan::prove::{check_module, Limits};

/// A kernel term in the source syntax, or nothing when the term has a shape the
/// source grammar does not write.
fn term(e: &Expr) -> Option<String> {
    match e {
        Expr::Var(v) => Some(v.clone()),
        Expr::Lit(n) => Some(n.to_string()),
        Expr::Add(a, b) => Some(format!("({} + {})", term(a)?, term(b)?)),
        Expr::Mul(a, b) => Some(format!("({} * {})", term(a)?, term(b)?)),
        Expr::Succ(a) => Some(format!("S({})", term(a)?)),
        Expr::App(_, _) | Expr::Apply(_, _) | Expr::Sym(_, _) => None,
    }
}

/// A kernel proposition as a source statement, with the binders it needs.
fn statement(p: &Prop) -> Option<(Vec<String>, String)> {
    match p {
        Prop::All(name, body) => {
            let (mut binders, text) = statement(body)?;
            binders.insert(0, name.clone());
            Some((binders, text))
        }
        Prop::Eq(a, b) => Some((Vec::new(), format!("{} = {}", term(a)?, term(b)?))),
        // `p -> q` is in the grammar already; what the census could not write was
        // the arrow. Both sides have to be closed statements of their own, since
        // a binder under an arrow scopes only its own side and the renderer has
        // one binder list for the whole theorem.
        Prop::Imp(p, q) => {
            let (binders_p, text_p) = statement(p)?;
            let (binders_q, text_q) = statement(q)?;
            if !binders_p.is_empty() || !binders_q.is_empty() {
                return None;
            }
            Some((Vec::new(), format!("({text_p} -> {text_q})")))
        }
        Prop::ZEq(a, b, c, d) => Some((
            Vec::new(),
            format!("{} - {} = {} - {}", term(a)?, term(b)?, term(c)?, term(d)?),
        )),
        Prop::Le(a, b, k) => Some((
            Vec::new(),
            format!("{} <= {} (witness {})", term(a)?, term(b)?, term(k)?),
        )),
        _ => {
            sigha_base::law!(catchall);
            None
        }
    }
}

/// Does the statement name a symbol of an inductive environment anywhere? Those
/// are the statements that needed `Expr::Sym` before they could be written.
fn has_symbol(p: &Prop) -> bool {
    fn term(e: &Expr) -> bool {
        match e {
            Expr::Var(_) | Expr::Lit(_) => false,
            Expr::Succ(a) => term(a),
            Expr::Add(a, b) | Expr::Mul(a, b) => term(a) || term(b),
            Expr::App(_, args) | Expr::Sym(_, args) => {
                !args.is_empty() || matches!(e, Expr::Sym(_, _)) || args.iter().any(term)
            }
            Expr::Apply(f, args) => term(f) || args.iter().any(term),
        }
    }
    match p {
        Prop::All(_, b) => has_symbol(b),
        Prop::Eq(a, b) => term(a) || term(b),
        _ => false,
    }
}

/// Every proposition shape a statement uses, as a set of names.
///
/// `Eq` and the quantifier are the two the grammar already writes, so they are
/// not blockers and do not appear. Everything else is a shape the source
/// language has no syntax for, and the set is what a statement is waiting on.
fn shapes(p: &Prop, out: &mut Vec<&'static str>) {
    fn push(out: &mut Vec<&'static str>, name: &'static str) {
        if !out.contains(&name) {
            out.push(name);
        }
    }
    match p {
        Prop::Eq(_, _) => {}
        Prop::Le(_, _, _) => push(out, "Le"),
        Prop::DivMod(_, _, _, _, _) => push(out, "DivMod"),
        Prop::Ceil(_, _, _, _, _, _) => push(out, "Ceil"),
        Prop::ZEq(_, _, _, _) => push(out, "ZEq"),
        Prop::Pow(_, _, _) => push(out, "Pow"),
        Prop::Exists(_, body) => {
            push(out, "Exists");
            shapes(body, out);
        }
        Prop::Imp(a, b) => {
            push(out, "Imp");
            shapes(a, out);
            shapes(b, out);
        }
        Prop::Or(a, b) => {
            push(out, "Or");
            shapes(a, out);
            shapes(b, out);
        }
        Prop::And(a, b) => {
            push(out, "And");
            shapes(a, out);
            shapes(b, out);
        }
        Prop::False => push(out, "False"),
        Prop::All(_, body) | Prop::AllOf(_, _, body) => shapes(body, out),
    }
}

fn main() {
    let sources_only = std::env::args().any(|a| a == "--sources");
    let mut written = 0usize;
    let mut solved = 0usize;
    let mut closed: Vec<String> = Vec::new();
    let mut unsolved: Vec<String> = Vec::new();
    let mut outside: Vec<String> = Vec::new();
    let mut symbolic: Vec<String> = Vec::new();
    for (module, list) in burhan::catalogue::MODULES {
        let theorems = list().unwrap_or_else(|e| panic!("the {module} list builds: {e:?}"));
        for (name, theorem) in theorems {
            written += 1;
            // A theorem proved under hypotheses is a theorem about the arrow, and
            // the census used to read its conclusion alone - which is a different
            // and usually false statement. `thm.hyps()` is the list the kernel
            // holds, so the arrow is written from that and not from a guess.
            let mut full = theorem.concl().clone();
            for hypothesis in theorem.hyps().iter().rev() {
                full = Prop::Imp(Box::new(hypothesis.clone()), Box::new(full));
            }
            if has_symbol(&full) {
                symbolic.push(name.to_string());
            }
            let Some((binders, text)) = statement(&full) else {
                outside.push(name.to_string());
                continue;
            };
            let mut free = burhan::peano::free_vars(&full);
            free.retain(|v| !binders.contains(v));
            let mut all = binders.clone();
            all.extend(free);
            let binder = if all.is_empty() {
                String::new()
            } else {
                format!("({} : Nat) ", all.join(" "))
            };
            let source = format!("burhan 1\ntheorem {name} {binder}: {text} := by auto");
            let started = std::time::Instant::now();
            if sources_only {
                println!("{name}\t{}", source.replace('\n', "\\n"));
                continue;
            }
            // A budget, and a stated one: the prover's default spends up to a
            // minute on a goal it cannot close, and this walks 96 statements.
            let outcome = check_module(&source, Limits { depth: 4, budget: 200 });
            let took = started.elapsed().as_millis();
            if took > 200 {
                eprintln!("slow: {name} {took} ms");
            }
            match outcome {
                Ok(checked) if checked.outcomes.first().is_some_and(|o| o.solved()) => {
                    solved += 1;
                    closed.push(name.to_string());
                }
                Ok(_) => unsolved.push(name.to_string()),
                Err(error) => unsolved.push(format!("{name} ({})", error.message)),
            }
        }
    }
    // The other half of the language, and the half the theorem count cannot see:
    // a definition is not a theorem, so a census that counts theorems says zero
    // about `def` however many the files carry.
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/proofs");
    let mut files = 0usize;
    let mut definitions = 0usize;
    let mut proposition_definitions = 0usize;
    let mut file_theorems = 0usize;
    let mut proved_in_files = 0usize;
    if let Ok(entries) = std::fs::read_dir(dir) {
        let mut paths: Vec<_> = entries
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|x| x == "burhan"))
            .collect();
        paths.sort();
        for path in paths {
            let Ok(text) = std::fs::read_to_string(&path) else { continue };
            let Ok(checked) = check_module(&text, Limits { depth: 4, budget: 200 }) else {
                println!("file {} does not check", path.display());
                continue;
            };
            files += 1;
            definitions += checked.definitions.len();
            proposition_definitions += checked.propositions.len();
            file_theorems += checked.outcomes.len();
            proved_in_files += checked.outcomes.iter().filter(|o| o.solved()).count();
        }
    }
    println!(
        "definitions written in burhan files: {definitions} in {files} file(s), \
         {proposition_definitions} of them with a proposition body"
    );
    println!("theorems written in burhan files: {proved_in_files} of {file_theorems} proved");

    println!("registered theorems: {written}");
    println!("statements that name a symbol of an inductive environment: {} {symbolic:?}", symbolic.len());
    println!("outside the source grammar: {} {:?}", outside.len(), outside);
    println!("in the grammar, closed by `by auto`: {solved} {closed:?}");
    // The shape split: what each statement outside the grammar is waiting on.
    let mut groups: Vec<(Vec<&'static str>, Vec<String>)> = Vec::new();
    for (module, list) in burhan::catalogue::MODULES {
        for (name, theorem) in list().unwrap_or_else(|e| panic!("the {module} list builds: {e:?}")) {
            let mut set = Vec::new();
            shapes(theorem.concl(), &mut set);
            if set.is_empty() || !outside.iter().any(|n| n == name) {
                continue;
            }
            match groups.iter_mut().find(|(k, _)| *k == set) {
                Some((_, names)) => names.push(name.to_string()),
                None => groups.push((set, vec![name.to_string()])),
            }
        }
    }
    groups.sort_by_key(|(_, names)| std::cmp::Reverse(names.len()));
    println!("--- the {} outside, by the shapes their statement uses ---", outside.len());
    for (set, names) in &groups {
        println!("{:>2}  {:?}", names.len(), set);
        println!("    {names:?}");
    }
    for shape in ["Le", "ZEq", "DivMod", "Ceil", "Pow", "Exists"] {
        let alone = groups
            .iter()
            .filter(|(set, _)| set.len() == 1 && set[0] == shape)
            .map(|(_, names)| names.len())
            .sum::<usize>();
        let with_others = groups
            .iter()
            .filter(|(set, _)| set.contains(&shape))
            .map(|(_, names)| names.len())
            .sum::<usize>();
        println!("{shape}: alone {alone}, alone-or-with-others {with_others}");
    }
    println!("in the grammar, not closed: {} {:?}", unsolved.len(), unsolved);
}
