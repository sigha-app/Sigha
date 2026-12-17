//! why <statements file> [prefix words...]: for each statement, run `intros` (or the
//! prefix given), then try each word of the vocabulary at that state and print the
//! refusal the kernel gives, verbatim. This is the "what does it actually need"
//! half of a verdict: the state the goal is stuck in, and what every word says
//! about it.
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
    "exists 0",
    "exists 1",
    "exists 2",
    "exists 3",
    "exists (k + j)",
    "exists (j + k)",
    "exists (k + S(j))",
    "exists (S(k) + j)",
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
    let name: &'static str = Box::leak("why".to_string().into_boxed_str());
    let src: &'static str = Box::leak(text.clone().into_boxed_str());
    burhan::measure::row_of(name, "why", src)
}

fn main() {
    let mut args = std::env::args().skip(1);
    let path = args.next().expect("a statements file");
    let prefix: Vec<&'static str> = args.map(|a| Box::leak(a.into_boxed_str()) as &'static str).collect();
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
        let base = run(goal, &prefix);
        let _ = writeln!(out, "== {name}");
        match &base.refusal {
            None => {
                let _ = writeln!(out, "  PREFIX CLOSED: steps {} : {}", base.steps, base.statement);
                continue;
            }
            Some(why) => {
                let _ = writeln!(out, "  after {}: {why}", prefix.join("; "));
            }
        }
        for w in WORDS {
            let mut steps = prefix.clone();
            steps.push(w);
            let row = run(goal, &steps);
            match &row.refusal {
                None => {
                    let _ = writeln!(out, "  +{w:<20} CLOSED steps {}", row.steps);
                }
                Some(why) => {
                    let _ = writeln!(out, "  +{w:<20} {why}");
                }
            }
        }
        let _ = out.flush();
    }
}
