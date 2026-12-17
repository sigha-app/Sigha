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

fn walk(goal: &str, steps: &mut Vec<&'static str>, depth: usize, max: usize, w: &mut Walk) {
    if depth == max {
        return;
    }
    for word in WORDS {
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
                walk(goal, steps, depth + 1, max, w);
            }
            Some(_) => {}
        }
        steps.pop();
    }
}

fn main() {
    let path = std::env::args().nth(1).expect("a statements file");
    let depth: usize = std::env::args()
        .nth(2)
        .and_then(|d| d.parse().ok())
        .unwrap_or(6);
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
        walk(goal, &mut steps, 0, depth, &mut w);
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
