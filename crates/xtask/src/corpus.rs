//! `cargo xtask corpus --vocab`: the vocabulary the corpus builder derives.
//!
//! The builder started life as `tools/build_new_corpus.py`, the only Python in a tree whose
//! premise is that there is none. This is its Rust port, written in the order the pieces can be
//! checked rather than the order the Python runs: the vocabulary derivation first, because it is
//! a pure function of `crates/burhan/library.proofs` and the names it produces are a file the
//! lane already has, so the port can be held against it byte for byte before anything else is
//! written.
//!
//! Four scanners, which are four regexes in the Python and four passes here because the tree has
//! no dependencies: a cited entry (`cite <name>` in a step), a tactic (the first word of any
//! other step line when it is `[a-z_]+`), a predicate (a capitalised identifier before `(`), and
//! a function (three or more characters, lowercase first, before `(`).

const LIBRARY: &str = "crates/burhan/library.proofs";
const USAGE: &str = "usage: cargo xtask corpus --vocab";

/// The four name sets, kept apart because the Python prints them apart and the counts are the
/// only record of which scanner found what.
#[derive(Default)]
pub struct Names {
    pub cited: Vec<String>,
    pub tactics: Vec<String>,
    pub predicates: Vec<String>,
    pub functions: Vec<String>,
}

impl Names {
    /// Every name, sorted, deduplicated across the four scanners.
    pub fn all(&self) -> Vec<String> {
        let mut all: Vec<String> = self
            .cited
            .iter()
            .chain(&self.tactics)
            .chain(&self.predicates)
            .chain(&self.functions)
            .cloned()
            .collect();
        all.sort();
        all.dedup();
        all
    }
}

/// The names in the library, by scanner.
pub fn names_in(text: &str) -> Names {
    let mut names = Names::default();
    let mut in_steps = false;
    for line in text.lines() {
        if line.starts_with("steps:") {
            in_steps = true;
            continue;
        }
        if line.starts_with("===") {
            in_steps = false;
        }
        if let Some(goal) = line.strip_prefix("goal:") {
            for name in identifiers_before_paren(goal) {
                if name.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                    names.predicates.push(name);
                } else if name.len() >= 3 {
                    names.functions.push(name);
                }
            }
        }
        if in_steps && line.trim_start().starts_with("cite ") {
            if let Some(name) = line.trim().strip_prefix("cite ").and_then(|rest| rest.split_whitespace().next()) {
                names.cited.push(name.to_string());
            }
        }
        if in_steps && line.starts_with("  ") && !line.trim().is_empty() {
            if let Some(word) = line.trim().split_whitespace().next() {
                if !word.is_empty() && word.chars().all(|c| c.is_ascii_lowercase() || c == '_') {
                    names.tactics.push(word.to_string());
                }
            }
        }
    }
    for set in [&mut names.cited, &mut names.tactics, &mut names.predicates, &mut names.functions] {
        set.sort();
        set.dedup();
    }
    names
}

/// Every identifier in `text` that is followed by `(`, spaces allowed between.
fn identifiers_before_paren(text: &str) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut at = 0;
    while at < chars.len() {
        if !chars[at].is_ascii_alphabetic() {
            at += 1;
            continue;
        }
        let start = at;
        while at < chars.len() && (chars[at].is_ascii_alphanumeric() || chars[at] == '_') {
            at += 1;
        }
        let name: String = chars[start..at].iter().collect();
        let mut look = at;
        while look < chars.len() && chars[look] == ' ' {
            look += 1;
        }
        if look < chars.len() && chars[look] == '(' {
            out.push(name);
        }
    }
    out
}

pub fn run(args: &[String]) -> i32 {
    match args.first().map(String::as_str) {
        Some("--vocab") => {}
        _ => {
            eprintln!("{USAGE}");
            return 2;
        }
    }
    let text = match std::fs::read_to_string(LIBRARY) {
        Ok(text) => text,
        Err(error) => {
            eprintln!("corpus: cannot read {LIBRARY}: {error}");
            return 1;
        }
    };
    let names = names_in(&text);
    let all = names.all();
    println!(
        "corpus: vocab {} = 256 bytes + {} names (cited {}, tactics {}, predicates {}, functions {})",
        256 + all.len(),
        all.len(),
        names.cited.len(),
        names.tactics.len(),
        names.predicates.len(),
        names.functions.len()
    );
    for name in &all {
        println!("{name}");
    }
    0
}
