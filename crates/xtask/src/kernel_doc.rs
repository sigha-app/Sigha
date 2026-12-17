//! `cargo xtask kernel-doc` - `docs/kernel.md`, rendered from the tree.
//!
//! The document states numbers: how many rules the kernel has, how many of them
//! the kernel's rule list names, how many of those are the power lane, which line each
//! of `refl`, `sym` and `trans` is on, and where `strong_induction` lives. Every
//! one of those has moved at least once, and the kernel is moving fastest of
//! anything in the tree - so a document carrying a number nobody recomputes is a
//! document that goes wrong without saying so.
//!
//! The prose lives in `crates/burhan/docs/kernel-template.md` and the numbers are
//! filled here, from the tree:
//!
//! - the rule counts are the lengths of `kernel::ARITHMETIC`, `kernel::LOGIC` and
//!   `kernel::NUMERAL`, which are `pub const` because the test that pins every
//!   rule name reads the same three lists;
//! - there is no `TRUSTED` count: the list was the four arithmetic axioms, and it
//!   left with the library at `333e7b89`. A page that states a number it cannot
//!   derive is the thing this command exists to stop;
//! - a line number is the line the `pub fn` is on, found by reading the file;
//!   `peano::strong_induction` had one until the theorem left the tree, and a
//!   number whose function is not there is a number that would be invented.
//!
//! Nothing is measured twice and nothing is proved again. The whole check is two
//! source reads, three `len()`s and a string comparison, and it runs in about a
//! second - which is the point: a document gate that costs minutes is a gate
//! somebody turns off.
//!
//! `--check` is the gate: it renders the template and refuses when the checked-in
//! page differs, naming the first line that does. `--write` is the only correct
//! writer for the page; editing it by hand is what this exists to stop.

use std::path::Path;

const USAGE: &str = "usage: cargo xtask kernel-doc [--check] [--write]";

/// The prose, with a `{{name}}` where a number goes.
const TEMPLATE: &str = "crates/burhan/docs/kernel-template.md";

/// The rendered page. Generated, and never edited.
const PAGE: &str = "docs/kernel.md";

/// The source a line number is read from, and the functions the document names.
const KERNEL_SRC: &str = "crates/burhan/src/kernel.rs";

/// The line the generator appends, naming the commit the numbers were read at.
///
/// It is emitted here and not written in the template, because a person writing
/// it would write it once and it would be wrong the next day - and the point of
/// the line is that a reader can tell a stale page from a wrong one. `--check`
/// compares every line above this one and only requires that this line is
/// present: the commit it names is allowed to be behind, and the numbers are not.
const STAMP: &str = "_Generated from the tree at `";

fn stamp(sha: &str) -> String {
    format!(
        "{STAMP}{sha}`; every line above this one is compared by `cargo xtask kernel-doc --check`._\n"
    )
}

/// The page without its generated-at line, when it carries one.
fn unstamped(page: &str) -> Option<&str> {
    let trimmed = page.trim_end_matches('\n');
    let start = trimmed.rfind('\n').map(|i| i + 1).unwrap_or(0);
    if trimmed[start..].starts_with(STAMP) {
        Some(&trimmed[..start])
    } else {
        None
    }
}

fn head_sha(root: &Path) -> Result<String, String> {
    let out = std::process::Command::new("git")
        .args(["rev-parse", "--short", "HEAD"])
        .current_dir(root)
        .output()
        .map_err(|e| format!("cannot run git: {e}"))?;
    if !out.status.success() {
        return Err("git rev-parse HEAD failed".to_string());
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

pub fn run(args: &[String]) -> i32 {
    if args.iter().any(|a| a == "--help" || a == "-h") {
        eprintln!("{USAGE}");
        eprintln!("  --check   render the template and refuse when {PAGE} differs");
        eprintln!("  --write   write {PAGE} from the template and the tree");
        return 2;
    }
    let check = args.iter().any(|a| a == "--check");
    let write = args.iter().any(|a| a == "--write");
    if !check && !write {
        eprintln!("{USAGE}");
        return 2;
    }
    let Some(root) = crate::repo_root() else {
        eprintln!("kernel-doc: not inside the repository");
        return 2;
    };
    let numbers = match numbers(&root) {
        Ok(numbers) => numbers,
        Err(why) => {
            eprintln!("kernel-doc: {why}");
            return 1;
        }
    };
    let template = match std::fs::read_to_string(root.join(TEMPLATE)) {
        Ok(text) => text,
        Err(e) => {
            eprintln!("kernel-doc: cannot read {TEMPLATE}: {e}");
            return 1;
        }
    };
    let rendered = match render(&template, &numbers) {
        Ok(page) => page,
        Err(why) => {
            eprintln!("kernel-doc: {why}");
            return 1;
        }
    };
    let sha = match head_sha(&root) {
        Ok(sha) => sha,
        Err(why) => {
            eprintln!("kernel-doc: {why}");
            return 1;
        }
    };
    let wanted = format!("{rendered}{}", stamp(&sha));
    let path = root.join(PAGE);
    let current = std::fs::read_to_string(&path).unwrap_or_default();
    if write {
        if current == wanted {
            println!("kernel-doc: {PAGE} is the tree's, nothing to write");
            return 0;
        }
        if let Err(e) = std::fs::write(&path, wanted.as_bytes()) {
            eprintln!("kernel-doc: cannot write {PAGE}: {e}");
            return 1;
        }
        println!("kernel-doc: wrote {PAGE}, {} lines", wanted.lines().count());
        return 0;
    }
    // The page's last line names the commit it was generated at, and the commit
    // is allowed to be behind. Everything above it is not: the numbers are the
    // tree's or the check is red.
    let Some(body) = unstamped(&current) else {
        eprintln!(
            "kernel-doc: {PAGE} does not end with the generated-at line, so nobody can tell what \
             it was rendered from; run `cargo xtask kernel-doc --write`"
        );
        return 1;
    };
    if body == rendered {
        let mut line = String::new();
        for (name, value) in &numbers {
            line.push_str(&format!(" {name}={value}"));
        }
        println!("kernel-doc: {PAGE} is the tree's, and the numbers are{}", line);
        return 0;
    }
    for (n, (have, want)) in body.lines().zip(rendered.lines()).enumerate() {
        if have != want {
            eprintln!("kernel-doc: {PAGE}:{} differs", n + 1);
            eprintln!("kernel-doc:   in the file: {have}");
            eprintln!("kernel-doc:   in the tree: {want}");
            break;
        }
    }
    if body.lines().count() != rendered.lines().count() {
        eprintln!(
            "kernel-doc: {PAGE} has {} lines and the tree renders {}",
            body.lines().count(),
            rendered.lines().count()
        );
    }
    eprintln!("kernel-doc: run `cargo xtask kernel-doc --write`");
    1
}

/// Every number the template asks for, read from the tree.
///
/// The counts come from the lists the crate already carries; the line numbers are
/// found by reading the two source files. No proof is run and no module is
/// measured.
fn numbers(root: &Path) -> Result<Vec<(&'static str, String)>, String> {
    let kernel_src = read(root, KERNEL_SRC)?;
    let rules = rules_in(&kernel_src);
    let derived = derived_in(&kernel_src, &rules);
    Ok(vec![
        ("rules", rules.len().to_string()),
        ("derived", derived.len().to_string()),
        ("refl_line", line_of(&kernel_src, "pub fn refl(", KERNEL_SRC)?),
        ("sym_line", line_of(&kernel_src, "pub fn sym(", KERNEL_SRC)?),
        ("trans_line", line_of(&kernel_src, "pub fn trans(", KERNEL_SRC)?),
    ])
}

/// The rules the checker actually applies, read from the checker.
///
/// Not from a constant: the page used to count `ARITHMETIC`, `LOGIC` and
/// `NUMERAL`, and that census was twenty names of which sixteen were rules, four
/// were consequences built out of rules, and one rule - `identity` - was missing
/// altogether. A rule is a place a `Thm` is built: a `conclude(env, "NAME", ..)`
/// call, and `assume`, which builds its `Thm` directly. Everything else in that
/// file that returns a `Thm` is a function of the rules, and the page says how
/// many of those there are separately.
fn rules_in(src: &str) -> Vec<String> {
    let lines: Vec<&str> = src.lines().collect();
    let mut out: Vec<String> = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let found = if line.contains("conclude(") {
            // The name is the first string literal in the call, which may be on the
            // next line: `conclude(\n    env,\n    "exists_elim",`.
            lines[i..(i + 5).min(lines.len())]
                .iter()
                .find_map(|l| quoted_name(l))
        } else if line.contains("rules.insert(\"") {
            quoted_name(line)
        } else {
            None
        };
        if let Some(name) = found
            && !out.contains(&name)
        {
            out.push(name);
        }
    }
    out
}

/// The first `"name"` on a line, when it is a bare identifier.
fn quoted_name(line: &str) -> Option<String> {
    let start = line.find('"')?;
    let rest = &line[start + 1..];
    let end = rest.find('"')?;
    let name = &rest[..end];
    if !name.is_empty() && name.chars().all(|c| c.is_ascii_lowercase() || c == '_' || c.is_ascii_digit()) {
        Some(name.to_string())
    } else {
        None
    }
}

/// The functions in the kernel that return a `Thm` and are not rules: they are
/// built out of rules, and the page counts them apart so that the two numbers
/// cannot be read as one.
fn derived_in(src: &str, rules: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    for line in src.lines() {
        let Some(rest) = line.strip_prefix("pub fn ") else { continue };
        if !line.contains("-> Result<Thm, Error>") {
            continue;
        }
        let name = rest.split(['(', '<']).next().unwrap_or("").to_string();
        if !name.is_empty() && !rules.contains(&name) {
            out.push(name);
        }
    }
    out
}

fn read(root: &Path, path: &str) -> Result<String, String> {
    std::fs::read_to_string(root.join(path)).map_err(|e| format!("cannot read {path}: {e}"))
}

/// The 1-based line a `pub fn` starts on.
///
/// The name and its opening parenthesis, so that `refl` does not match
/// `refl_at` and a mention in a comment does not match at all: a doc line says
/// "`refl`, `sym` and `trans` are kernel functions" and that line is not the
/// definition.
fn line_of(source: &str, needle: &str, path: &str) -> Result<String, String> {
    source
        .lines()
        .position(|line| line.trim_start().starts_with(needle))
        .map(|index| (index + 1).to_string())
        .ok_or_else(|| format!("{path} has no line starting with `{needle}`"))
}

/// The template with every `{{name}}` replaced, or the name that has no number.
fn render(template: &str, numbers: &[(&'static str, String)]) -> Result<String, String> {
    let mut out = template.to_string();
    for (name, value) in numbers {
        out = out.replace(&format!("{{{{{name}}}}}"), value);
    }
    if let Some(at) = out.find("{{") {
        let rest = &out[at..];
        let end = rest.find("}}").map(|i| i + 2).unwrap_or(rest.len().min(40));
        return Err(format!(
            "the template asks for `{}`, and no number in the tree answers it",
            &rest[..end]
        ));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The numbers in the page are the tree's, not literals.
    ///
    /// The defect this is written for is the one the document already carries:
    /// `docs/kernel.md` said "29 of 42 rules" and `kernel.rs` said the same in a
    /// comment, and a comment is where a count goes to stop being true. A test
    /// that reads both sides is the only thing that keeps them together.
    ///
    /// The counts changed shape at 333e7b89: the page counts the rules the checker
    /// applies, read from `conclude(env, "NAME", ..)` in `kernel.rs`, and not the
    /// three census constants it used to count. The test was still reading
    /// `ARITHMETIC`, `LOGIC`, `NUMERAL` and `TRUSTED`, so it read a page nobody
    /// renders and a constant the crate no longer has.
    #[test]
    fn the_numbers_are_the_tree() {
        let root = crate::repo_root().expect("the tests run inside the repository");
        let numbers = numbers(&root).expect("the tree is readable");
        let get = |key: &str| {
            numbers
                .iter()
                .find(|(name, _)| *name == key)
                .map(|(_, value)| value.clone())
                .unwrap_or_else(|| panic!("no number called {key}"))
        };
        let src = read(&root, KERNEL_SRC).expect("the kernel is readable");
        let rules = rules_in(&src);
        assert_eq!(get("rules").parse::<usize>().unwrap(), rules.len());
        assert_eq!(
            get("derived").parse::<usize>().unwrap(),
            derived_in(&src, &rules).len()
        );
        for (key, needle) in [
            ("refl_line", "pub fn refl("),
            ("sym_line", "pub fn sym("),
            ("trans_line", "pub fn trans("),
        ] {
            let number: usize = get(key).parse().unwrap();
            let line = src.lines().nth(number - 1).unwrap_or("");
            assert!(line.contains(needle), "{key} is {number}, and that line is `{line}`");
        }
    }

    /// The template is prose plus placeholders, and every placeholder has a
    /// number: a rendered page with `{{` left in it is a page that shipped a hole.
    #[test]
    fn every_placeholder_is_filled() {
        let root = crate::repo_root().expect("the tests run inside the repository");
        let numbers = numbers(&root).expect("the tree is readable");
        let template = std::fs::read_to_string(root.join(TEMPLATE)).expect("the template is there");
        assert!(template.contains("{{"), "the template has a number to fill");
        let page = render(&template, &numbers).expect("every placeholder has a number");
        assert!(!page.contains("{{"), "nothing is left unfilled");
    }

    /// A placeholder the tree does not answer is an error and not an empty
    /// string: a page that renders `of  rules` is worse than one that refuses.
    #[test]
    fn a_placeholder_with_no_number_is_refused() {
        let numbers = vec![("trusted", "29".to_string())];
        let err = render("names {{trusted}} of {{rules}} rules", &numbers)
            .expect_err("`rules` has no number here");
        assert!(err.contains("rules"), "the refusal names the hole: {err}");
    }

    /// A mention in prose is not a definition: the line number is the `pub fn`.
    #[test]
    fn a_line_number_is_the_definition_and_not_a_mention() {
        let source = "//! `refl` is a rule\nfn something() {}\npub fn refl(e: &Expr) -> Result<Thm, Error> {\n";
        assert_eq!(line_of(source, "pub fn refl(", "test.rs").unwrap(), "3");
        assert!(line_of("fn nothing_here() {}", "pub fn refl(", "test.rs").is_err());
    }
}
