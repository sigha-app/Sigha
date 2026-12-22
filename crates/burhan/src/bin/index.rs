//! Every closed entry of the library, what it says, and a search by meaning.
//!
//!     burhan-index --build        write docs/ENTRIES.md
//!     burhan-index "square root"  the entries whose words match, best first
//!
//! WHY THIS EXISTS: three times in one night a step was reported "not stated"
//! because the search looked for the step's name and the entries are named for the
//! mathematics. `sqrt_exists_bound` is the integer square root; `max2_exists` is the
//! choice of the largest. A name is not a meaning, so this index carries the meaning
//! beside the name and answers a phrase instead of a word.
//!
//! WHAT IS DERIVED AND WHAT IS NOT: the `says` column is a mechanical rendering of
//! the entry's own goal line - binders counted, arrows split, the conclusion
//! classified by its head - and never a paraphrase from memory. The `for` column is
//! the first sentence of the entry's own `source:` line, cut at a sentence end. When
//! the goal cannot be classified the row says `unclassified` rather than guessing.

use std::collections::BTreeMap;

const LIBRARY: &str = include_str!("../../library.proofs");

struct Entry {
    name: String,
    state: String,
    goal: String,
    source: String,
}

fn entries() -> Vec<Entry> {
    let mut out = Vec::new();
    for block in LIBRARY.split("\n=== ").skip(1) {
        let mut lines = block.lines();
        let name = lines.next().unwrap_or("").trim().to_string();
        let mut state = String::new();
        let mut goal = String::new();
        let mut source = String::new();
        for line in block.lines() {
            if let Some(rest) = line.strip_prefix("state: ") {
                state = rest.split_whitespace().next().unwrap_or("").to_string();
            } else if let Some(rest) = line.strip_prefix("goal: ") {
                goal = rest.trim().to_string();
            } else if let Some(rest) = line.strip_prefix("source: ") {
                source = rest.trim().to_string();
            }
        }
        out.push(Entry { name, state, goal, source });
    }
    out
}

/// The conclusion of a goal: the last part after the arrows, with the binders gone.
fn conclusion(goal: &str) -> &str {
    let mut rest = goal.trim();
    while let Some(i) = rest.find(". ") {
        if rest[..i].trim_start().starts_with("forall") || rest[..i].trim_start().starts_with("exists") {
            rest = rest[i + 2..].trim_start();
        } else {
            break;
        }
    }
    match rest.rfind("->") {
        Some(i) => rest[i + 2..].trim(),
        None => rest,
    }
}

/// What the entry says, derived from the goal and nothing else.
fn says(goal: &str) -> String {
    if goal.is_empty() {
        return "unclassified".to_string();
    }
    let vars = goal.matches("forall ").count();
    let concl = conclusion(goal);
    let kind = if concl.starts_with("exists ") {
        "a witness exists for"
    } else if concl.contains("/\\") {
        "a conjunction holds"
    } else if concl.contains('=') {
        "an equation holds"
    } else if concl.starts_with("IsRho2") || concl.contains('(') {
        "a definition is satisfied"
    } else {
        "unclassified"
    };
    let short: String = concl.chars().take(150).collect();
    format!("{vars} variable(s); {kind}: {short}")
}

/// The first sentence of the source line, cut at a full stop or a dash.
fn purpose(source: &str) -> String {
    let mut cut = source.len();
    for (i, ch) in source.char_indices() {
        if ch == '.' && i + 1 < source.len() && source[i + 1..].starts_with(' ') {
            cut = i;
            break;
        }
    }
    let s: String = source[..cut.min(source.len())].chars().take(160).collect();
    s.trim().to_string()
}


/// The concepts the names do not carry.
///
/// A name is not a meaning: `sqrt_exists_bound` is the integer square root and the
/// word "root" is nowhere in it. Each row is a phrase a person would type and the
/// fragments that stand for it in the library's own text. The list is short on
/// purpose - a synonym table nobody reads is a table nobody corrects - and a phrase
/// that is not here still falls through to the plain word match.
const CONCEPTS: &[(&[&str], &[&str])] = &[
    (&["square", "root"], &["sqrt", "k*k + r = n", "root"]),
    (&["root"], &["sqrt", "root"]),
    (&["max"], &["max2", "Max2"]),
    (&["largest"], &["max2", "Max2"]),
    (&["min"], &["min_exists", "min_le", "min3"]),
    (&["division", "divide", "quotient"], &["divmod", "euclidean_division", "quotient", "q*S(b)"]),
    (&["gcd"], &["gcd", "bezout"]),
    (&["norm"], &["norm", "Norm"]),
    (&["determinant"], &["det", "wedge"]),
    (&["rotation"], &["rope", "rotation_norm", "rotate"]),
    (&["induction"], &["induction", "nat_strong_ind"]),
    (&["order", "compare"], &["le_total", "Le(", "le_intro"]),
    (&["sum", "squares"], &["sum_of_squares", "two_squares"]),
    (&["matrix"], &["mul2", "mul3", "matrix"]),
    (&["exponential"], &["exp"]),
];

/// The fragments a phrase stands for: the phrase's own words plus every concept it
/// names.
fn expand(phrase: &str) -> Vec<String> {
    let mut out: Vec<String> = phrase.split_whitespace().map(|s| s.to_string()).collect();
    for (words, fragments) in CONCEPTS {
        if words.iter().all(|w| phrase.contains(w)) {
            for f in *fragments {
                out.push(f.to_string());
            }
        }
    }
    out
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let all = entries();
    if args.is_empty() || args[0] == "--help" {
        eprintln!("usage: burhan-index --build | burhan-index <phrase>");
        std::process::exit(2);
    }
    if args[0] == "--build" {
        let mut out = String::from(
            "# Every entry, what it says, and what it is for\n\n\
             Generated by `burhan-index --build` from `crates/burhan/library.proofs`.\n\
             The `says` column is derived from the entry's own goal line, not written by\n\
             hand; the `for` column is the first sentence of its own `source:` line. A row\n\
             that could not be classified says `unclassified` instead of guessing.\n\n\
             Search it by meaning with `burhan-index \"a phrase\"`.\n\n\
             One entry is not in this table: `real_lift_identity` is `state: closed-layer`,\n\
             closed with the quotient layer's rules in the environment, and this generator\n\
             builds the base environment. It is the only entry whose state is not `closed`.\n\n\
             | entry | says | for |\n|---|---|---|\n",
        );
        let mut unclassified = 0;
        for e in all.iter().filter(|e| e.state == "closed") {
            let s = says(&e.goal);
            if s.contains("unclassified") {
                unclassified += 1;
            }
            out.push_str(&format!(
                "| `{}` | {} | {} |\n",
                e.name,
                s.replace('|', "\\|"),
                purpose(&e.source).replace('|', "\\|")
            ));
        }
        println!("{out}");
        eprintln!(
            "{} closed entries, {unclassified} unclassified",
            all.iter().filter(|e| e.state == "closed").count()
        );
        return;
    }
    let phrase = args.join(" ").to_lowercase();
    let words: Vec<String> = expand(&phrase);
    let mut scored: Vec<(usize, &Entry)> = Vec::new();
    for e in all.iter().filter(|e| e.state == "closed") {
        let hay = format!("{} {} {}", e.name, e.source, e.goal).to_lowercase();
        let mut score = 0;
        for w in &words {
            let w = w.to_lowercase();
            if e.name.to_lowercase().contains(&w) {
                score += 5;
            }
            if hay.contains(&w) {
                score += 2;
            }
        }
        if score > 0 {
            scored.push((score, e));
        }
    }
    scored.sort_by(|a, b| b.0.cmp(&a.0));
    if scored.is_empty() {
        println!("nothing matches `{phrase}`");
        return;
    }
    let mut by_name: BTreeMap<&str, usize> = BTreeMap::new();
    for (score, e) in scored.iter().take(10) {
        by_name.insert(&e.name, *score);
        println!("{}  (score {})\n    says: {}\n    for:  {}\n", e.name, score, says(&e.goal), purpose(&e.source));
    }
    eprintln!("{} entries matched, {} shown", scored.len(), scored.len().min(10));
}
