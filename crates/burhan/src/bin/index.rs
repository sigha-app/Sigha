//! Every closed entry of the library, what it says, and a search by meaning.
//!
//!     burhan-index --build        write docs/ENTRIES.md
//!     burhan-index --fixture      the lookups this index is required to answer
//!     burhan-index --inventory    the definition table and the entries that name each row
//!     burhan-index "square root"  the entries whose words match, best first
//!
//! WHY THIS EXISTS: three times in one night a step was reported "not stated"
//! because the search looked for the step's name and the entries are named for the
//! mathematics. `sqrt_exists_bound` is the integer square root; `max2_exists` is the
//! choice of the largest. A name is not a meaning, so this index carries the meaning
//! beside the name and answers a phrase instead of a word.
//!
//! WHERE A MATCH COUNTS: a match in the entry's own note scores five, in its name
//! four, in its goal three. The note outweighs the name because that is where this
//! library keeps its mathematics: `dimension_law_doubled_gram`'s note says "THE
//! DISCRIMINANT IS FOUR TIMES A DETERMINANT", and not one of the ten entries that
//! state the discriminant has the word in its name.
//!
//! A CONCEPT FIRES ON WHOLE WORDS. The first version matched a concept's trigger as
//! a substring of the phrase, so "discriminant" contained "min" and
//! `burhan-index "discriminant"` answered with a tropical minimum. Tokens are
//! compared after one plural `s` is dropped, and nothing else.
//!
//! WHAT IS DERIVED AND WHAT IS NOT: the `says` column is a mechanical rendering of
//! the entry's own goal line - binders counted, arrows split, the conclusion
//! classified by its head - and never a paraphrase from memory. The `for` column is
//! the first sentence of the entry's own `source:` line, cut at a sentence end. When
//! the goal cannot be classified the row says `unclassified` rather than guessing.

use std::collections::BTreeMap;

const LIBRARY: &str = include_str!("../../library.proofs");

/// A phrase match in the entry's own note: the mathematics lives there.
const W_SOURCE: usize = 5;
/// A phrase match in the entry's name.
const W_NAME: usize = 4;
/// A phrase match in the entry's goal.
const W_GOAL: usize = 3;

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

/// The sentence of an entry's own note that marks a statement as absent.
///
/// The marker is the note's own words, so the section in `docs/ENTRIES.md` is a
/// quotation and not a summary: an entry that measures an absence says so itself.
fn absence(source: &str) -> Option<String> {
    let marker = "NOT IN THIS LIBRARY";
    let i = source.find(marker)?;
    let start = source[..i].rfind(". ").map(|j| j + 2).unwrap_or(0);
    let end = source[i..].find(". ").map(|j| i + j + 1).unwrap_or(source.len());
    Some(source[start..end].trim().to_string())
}

/// The concepts the names do not carry.
///
/// A name is not a meaning: `sqrt_exists_bound` is the integer square root and the
/// word "root" is nowhere in it. Each row is a phrase a person would type and the
/// fragments that stand for it in the library's own text. A row fires when every one
/// of its words is a whole word of the phrase, so "discriminant" cannot fire "min".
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
    (&["discriminant"], &["discriminant", "4*a*c", "4*a*c - b*b", "d + b*b", "four times a determinant", "doubled gram"]),
    (&["form", "discriminant"], &["discriminant", "4*a*c", "4*a*c - b*b"]),
    (&["d"], &["discriminant", "4*a*c", "4*a*c - b*b"]),
    (&["quadratic", "form"], &["quadratic form", "binary form", "4*a*c - b*b", "reduced form"]),
    (&["reduced", "form"], &["reduced_form", "reduced form", "reduced binary form", "3*a*a + b*b"]),
    (&["gram"], &["gram_det", "gram", "det"]),
    (&["split"], &["split", "ramified", "inert", "not a sum of two squares", "sum of two squares"]),
    (&["split", "prime"], &["split", "ramified", "inert", "prime"]),
    (&["inert"], &["inert", "inertness", "does not split", "not a sum of two squares"]),
    (&["ramified"], &["ramified"]),
    (&["square", "mod"], &["square mod", "residue", "remainder"]),
    (&["residue"], &["residue", "remainder", "divmod"]),
];

/// One plural `s` dropped, and nothing else.
fn stem(word: &str) -> String {
    let w = word.to_lowercase();
    if w.chars().count() > 3 && w.ends_with('s') && !w.ends_with("ss") {
        w[..w.len() - 1].to_string()
    } else {
        w
    }
}

/// The phrase as whole words, lowercased and stemmed.
fn tokens(phrase: &str) -> Vec<String> {
    phrase
        .split_whitespace()
        .map(|w| w.trim_matches(|c: char| !c.is_alphanumeric() && c != '*' && c != '_'))
        .filter(|w| !w.is_empty())
        .map(stem)
        .collect()
}

/// The fragments a phrase stands for: its own words plus every concept it names.
fn expand(phrase: &str) -> Vec<String> {
    let toks = tokens(phrase);
    let mut out: Vec<String> = toks.iter().filter(|t| t.chars().count() >= 2).cloned().collect();
    for (words, fragments) in CONCEPTS {
        let fires = words.iter().all(|w| {
            let w = stem(w);
            toks.iter().any(|t| *t == w)
        });
        if fires {
            for f in *fragments {
                out.push(f.to_lowercase());
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

/// How well one entry answers a phrase: the note first, then the name, then the goal.
fn score_of(e: &Entry, words: &[String]) -> usize {
    let name = e.name.to_lowercase();
    let source = e.source.to_lowercase();
    let goal = e.goal.to_lowercase();
    let mut score = 0;
    for w in words {
        if w.chars().count() < 2 {
            continue;
        }
        if name.contains(w.as_str()) {
            score += W_NAME;
        }
        if source.contains(w.as_str()) {
            score += W_SOURCE;
        }
        if goal.contains(w.as_str()) {
            score += W_GOAL;
        }
    }
    score
}

/// Every closed entry that matches, best first, ties broken by name.
fn search(phrase: &str, all: &[Entry]) -> Vec<(usize, String)> {
    let words = expand(phrase);
    let mut scored: Vec<(usize, String)> = Vec::new();
    for e in all.iter().filter(|e| e.state == "closed") {
        let score = score_of(e, &words);
        if score > 0 {
            scored.push((score, e.name.clone()));
        }
    }
    scored.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    scored
}

/// The ten entries that state the discriminant, found by parsing their goals.
const DISCRIMINANT_ENTRIES: &[&str] = &[
    "dimension_law_four_ac_is_d_plus_b_squared",
    "dimension_law_denominator_is_square_plus_d",
    "dimension_law_doubled_gram",
    "lagrange_doubled_area",
    "gauss_reduction",
    "gauss_reduction_inverse",
    "dimension_law_bound",
    "dimension_law_k_bound_four",
    "dimension_law_law_without_rho",
    "reduced_form_disc_bound",
];

fn top(ranked: &[(usize, String)], n: usize) -> Vec<String> {
    ranked.iter().take(n).map(|(_, name)| name.clone()).collect()
}

/// The fixture's checks, without the printing, so a test can read them.
fn fixture_checks(all: &[Entry]) -> Vec<(String, bool)> {
    let mut checks: Vec<(String, bool)> = Vec::new();
    let disc = search("discriminant", all);
    for name in DISCRIMINANT_ENTRIES {
        checks.push((
            format!("discriminant: `{name}` in the first twenty"),
            top(&disc, 20).iter().any(|n| n == name),
        ));
    }
    checks.push((
        "discriminant: `dimension_law_doubled_gram` in the first three".to_string(),
        top(&disc, 3).iter().any(|n| n == "dimension_law_doubled_gram"),
    ));
    checks.push((
        "discriminant: `min3_le_first` not in the first ten".to_string(),
        !top(&disc, 10).iter().any(|n| n == "min3_le_first"),
    ));
    let split = search("which primes split", all);
    checks.push((
        "which primes split: `eisenstein_gaussian_prime_remainder_law` in the first ten".to_string(),
        top(&split, 10).iter().any(|n| n == "eisenstein_gaussian_prime_remainder_law"),
    ));
    checks.push((
        "which primes split: `parallelogram_law` not in the first ten".to_string(),
        !top(&split, 10).iter().any(|n| n == "parallelogram_law"),
    ));
    checks.push((
        "which primes split: the remainder law in the first three".to_string(),
        top(&split, 3)
            .iter()
            .any(|n| n == "eisenstein_gaussian_prime_remainder_law"),
    ));
    let law = search("splitting law", all);
    checks.push((
        "splitting law: `parallelogram_law` not in the first ten".to_string(),
        !top(&law, 10).iter().any(|n| n == "parallelogram_law"),
    ));
    let root = search("square root", all);
    checks.push((
        "square root: `sqrt_exists_bound` in the first three".to_string(),
        top(&root, 3).iter().any(|n| n == "sqrt_exists_bound"),
    ));
    let mx = search("max of two", all);
    checks.push((
        "max of two: `max2_upper` in the first three".to_string(),
        top(&mx, 3).iter().any(|n| n == "max2_upper"),
    ));
    let gram = search("gram determinant", all);
    checks.push((
        "gram determinant: `gram_det_equals_wedge_norm` in the first five".to_string(),
        top(&gram, 5).iter().any(|n| n == "gram_det_equals_wedge_norm"),
    ));
    let reduced = search("reduced form", all);
    checks.push((
        "reduced form: `reduced_form_disc_bound` in the first five".to_string(),
        top(&reduced, 5).iter().any(|n| n == "reduced_form_disc_bound"),
    ));
    let inert = search("inert", all);
    checks.push((
        "inert: `circle_radius_three` or the remainder law in the first ten".to_string(),
        top(&inert, 10)
            .iter()
            .any(|n| n == "circle_radius_three" || n == "eisenstein_gaussian_prime_remainder_law"),
    ));
    checks
}

/// The lookups this index is required to answer, printed with pass or fail.
fn fixture(all: &[Entry]) -> i32 {
    for phrase in [
        "discriminant",
        "which primes split",
        "splitting law",
        "square root",
        "max of two",
        "gram determinant",
        "reduced form",
        "inert",
    ] {
        let ranked = search(phrase, all);
        println!("== \"{phrase}\": {} entries matched", ranked.len());
        for (i, (score, name)) in ranked.iter().take(5).enumerate() {
            println!("   {}. {name}  {score}", i + 1);
        }
        println!();
    }
    let checks = fixture_checks(all);
    let mut failed = 0;
    for (label, ok) in &checks {
        println!("{}  {label}", if *ok { "PASS" } else { "FAIL" });
        if !ok {
            failed += 1;
        }
    }
    println!(
        "\n{} checks, {} passed, {} failed",
        checks.len(),
        checks.len() - failed,
        failed
    );
    if failed > 0 {
        1
    } else {
        0
    }
}

fn build(all: &[Entry]) {
    let mut out = String::from(
        "# Every entry, what it says, and what it is for\n\n\
         Generated by `burhan-index --build` from `crates/burhan/library.proofs`.\n\
         The `says` column is derived from the entry's own goal line, not written by\n\
         hand; the `for` column is the first sentence of its own `source:` line. A row\n\
         that could not be classified says `unclassified` instead of guessing.\n\n\
         Search it by meaning with `burhan-index \"a phrase\"`, and check the lookups it\n\
         must answer with `burhan-index --fixture`.\n\n\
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
    let mut absent = 0;
    let mut rows = String::new();
    for e in all.iter().filter(|e| e.state == "closed") {
        if let Some(sentence) = absence(&e.source) {
            absent += 1;
            rows.push_str(&format!("| `{}` | {} |\n", e.name, sentence.replace('|', "\\|")));
        }
    }
    out.push_str(
        "\n## What this library does not say\n\n\
         A row is here when an entry's own note marks a statement as absent with the\n\
         words `NOT IN THIS LIBRARY`. The second column is that sentence, quoted from the\n\
         note and not paraphrased, so the absence travels with the entry that measured it.\n\n\
         | entry | the absence, in the entry's own words |\n|---|---|\n",
    );
    out.push_str(&rows);
    out.push_str(
        "\nThe `eisenstein_gaussian_prime_remainder_law` row is the one most likely to be\n\
         asserted by accident: nothing here proves that a prime splits exactly when the\n\
         discriminant is a square mod it, so a split claim has to bring its square root\n\
         with it.\n",
    );
    println!("{out}");
    eprintln!(
        "{} closed entries, {unclassified} unclassified, {absent} absence notes",
        all.iter().filter(|e| e.state == "closed").count()
    );
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let all = entries();
    if args.is_empty() || args[0] == "--help" {
        eprintln!("usage: burhan-index --build | --fixture | --inventory | <phrase>");
        std::process::exit(2);
    }
    if args[0] == "--build" {
        build(&all);
        return;
    }
    if args[0] == "--inventory" {
        let table = burhan::inventory::table_text(LIBRARY);
        if !args.iter().any(|a| a == "--write") {
            print!("{table}");
            return;
        }
        // `--write`: the block goes into the page instead of onto the screen. The page
        // carries the table between two markers, and a page a person has to paste into is
        // a page that goes stale the first time nobody does - which is what happened to
        // this table before it had markers.
        const PAGE: &str = "docs/INVENTORY.md";
        let page = match std::fs::read_to_string(PAGE) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("burhan-index: cannot read {PAGE}: {e}");
                std::process::exit(1);
            }
        };
        let begin = "<!-- inventory:begin -->";
        let end = "<!-- inventory:end -->";
        let (Some(at), Some(to)) = (page.find(begin), page.find(end)) else {
            eprintln!("burhan-index: {PAGE} has no `{begin}` .. `{end}` pair to write between");
            std::process::exit(1);
        };
        if to < at {
            eprintln!("burhan-index: {PAGE}: the end marker is before the begin marker");
            std::process::exit(1);
        }
        let mut out = String::with_capacity(page.len() + table.len());
        out.push_str(&page[..at + begin.len()]);
        out.push('\n');
        out.push_str(table.trim_end());
        out.push('\n');
        out.push_str(&page[to..]);
        if out == page {
            println!("burhan-index: {PAGE} already states the table this library gives");
            return;
        }
        if let Err(e) = std::fs::write(PAGE, &out) {
            eprintln!("burhan-index: cannot write {PAGE}: {e}");
            std::process::exit(1);
        }
        println!("burhan-index: wrote the table into {PAGE}");
        return;
    }
    if args[0] == "--fixture" {
        std::process::exit(fixture(&all));
    }
    let phrase = args.join(" ").to_lowercase();
    let ranked = search(&phrase, &all);
    if ranked.is_empty() {
        println!("nothing matches `{phrase}`");
        return;
    }
    let mut by_name: BTreeMap<&str, &Entry> = BTreeMap::new();
    for e in &all {
        by_name.insert(e.name.as_str(), e);
    }
    for (i, (score, name)) in ranked.iter().take(10).enumerate() {
        let e = by_name[name.as_str()];
        println!(
            "{}. {}  (score {})\n    says: {}\n    for:  {}\n",
            i + 1,
            name,
            score,
            says(&e.goal),
            purpose(&e.source)
        );
    }
    eprintln!("{} entries matched, {} shown", ranked.len(), ranked.len().min(10));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_required_lookup_answers() {
        let all = entries();
        let failed: Vec<String> = fixture_checks(&all)
            .into_iter()
            .filter(|(_, ok)| !ok)
            .map(|(label, _)| label)
            .collect();
        assert!(failed.is_empty(), "failed lookups: {failed:?}");
    }
}
