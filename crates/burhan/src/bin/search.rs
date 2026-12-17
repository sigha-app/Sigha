//! search <statements file>: for each statement, walk every tactic sequence whose
//! every prefix is a valid step, and report any that closes the goal.
//!
//! The file is `name<TAB>goal` per line. The walk is depth-first and prunes a
//! branch the moment a prefix is refused, so what it explores is exactly the set
//! of scripts that a person could have written word by word without being told
//! "that step does not apply".
use std::io::Write;

const WORDS: &[&str] = &[
    "intros",
    "intro",
    "identity",
    "rfl",
    "assumption",
    "rewrite",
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
];

/// The words the walk may use, plus one witness the caller names.
///
/// The alphabet is fixed and a witness that is not in it cannot be reached, so a
/// statement whose proof introduces `q` walks every node there is and reports zero
/// closures: a number that looks like "no proof is this short" and means "this tool
/// cannot say the word". The caller names the witness and the walk gets
/// `obtain <witness>` and `exists <witness>`.
fn words(witnesses: &[String]) -> Vec<&'static str> {
    let mut out: Vec<&'static str> = WORDS.to_vec();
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
    let name: &'static str = Box::leak("search".to_string().into_boxed_str());
    let src: &'static str = Box::leak(text.clone().into_boxed_str());
    burhan::measure::row_of(name, "search", src)
}

struct Walk {
    nodes: usize,
    closed: Vec<(Vec<String>, usize)>,
    deepest: usize,
}

fn walk(
    goal: &str,
    steps: &mut Vec<&'static str>,
    depth: usize,
    max: usize,
    words: &[&'static str],
    w: &mut Walk,
) {
    if depth == max {
        return;
    }
    for word in words {
        steps.push(word);
        w.nodes += 1;
        let row = run(goal, steps);
        match &row.refusal {
            None => {
                w.closed.push((steps.iter().map(|s| s.to_string()).collect(), row.steps));
                steps.pop();
                continue;
            }
            Some(why) if why.contains("ran out of steps") => {
                if depth + 1 > w.deepest {
                    w.deepest = depth + 1;
                }
                walk(goal, steps, depth + 1, max, words, w);
            }
            Some(_) => {}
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
    let mut witnesses: Vec<String> = Vec::new();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--depth" => {
                depth = args
                    .next()
                    .and_then(|d| d.parse().ok())
                    .expect("`--depth` takes a number");
            }
            "--witness" => {
                witnesses.push(args.next().expect("`--witness` takes a name"));
            }
            other => {
                depth = other.parse().unwrap_or_else(|_| {
                    panic!("`{other}` is not a depth; the usage is `search <file> [--depth N] [--witness NAME]`")
                })
            }
        }
    }
    let words = words(&witnesses);
    let text = std::fs::read_to_string(&path).expect("the file reads");
    let out = std::io::stdout();
    let mut out = out.lock();
    for line in text.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let mut parts = line.splitn(2, '\t');
        let name = parts.next().unwrap_or("?");
        let goal = parts.next().unwrap_or("");
        let mut w = Walk {
            nodes: 0,
            closed: Vec::new(),
            deepest: 0,
        };
        let mut steps: Vec<&'static str> = Vec::new();
        walk(goal, &mut steps, 0, depth, &words, &mut w);
        let _ = writeln!(
            out,
            "{name}\tnodes={}\tdeepest_open={}\tclosed={}",
            w.nodes,
            w.deepest,
            w.closed.len()
        );
        for (seq, steps_n) in w.closed.iter().take(6) {
            let _ = writeln!(out, "\tCLOSED steps {steps_n}: {}", seq.join("; "));
        }
        let _ = out.flush();
    }
}
