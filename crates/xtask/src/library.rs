//! `cargo xtask library --check|--write`: the library page.
//!
//! `docs/burhan-library.md` is the entries in `crates/burhan/library.proofs` and
//! nothing else: every proof in this tree is a script in that one file, so that file
//! is the library and the page is a rendering of it. Name, the statement the entry
//! writes, the cost its `state:` line records, and where the entry came from.
//!
//! The page this replaced was rendered from a `pub fn derived(` registry in
//! `crates/burhan/src`, and that registry left with the hand-built theorems at
//! 333e7b89. The generator then refused to write, and the page was maintained by
//! hand for a day - a page only a person can update drifts and nobody notices. It
//! reads the library now, so the page cannot say anything the library does not.
//!
//! `--check` renders and compares byte for byte; it runs inside `cargo xtask tables
//! --check`. `--write` writes it, and is never run in CI: a workflow that
//! regenerated the page would hide the change instead of failing on it.

use std::path::{Path, PathBuf};

/// The page, and the library it renders, from the repository root.
const PAGE: &str = "docs/burhan-library.md";
const LIBRARY: &str = "crates/burhan/library.proofs";

/// One entry, as the library writes it.
#[derive(Debug)]
struct Entry {
    name: String,
    source: String,
    state: String,
    goal: String,
}

fn repo_root() -> Result<PathBuf, String> {
    let mut dir = std::env::current_dir().map_err(|e| format!("cannot read the working directory: {e}"))?;
    loop {
        if dir.join("crates").join("burhan").is_dir() && dir.join(".git").exists() {
            return Ok(dir);
        }
        if !dir.pop() {
            return Err("no repository root above the working directory".to_string());
        }
    }
}

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

/// The entries, in the order the library lists them.
fn entries(text: &str) -> Result<Vec<Entry>, String> {
    let mut out: Vec<Entry> = Vec::new();
    let mut current: Option<Entry> = None;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("=== ") {
            if let Some(done) = current.take() {
                out.push(done);
            }
            current = Some(Entry {
                name: rest.trim().to_string(),
                source: String::new(),
                state: String::new(),
                goal: String::new(),
            });
            continue;
        }
        let Some(entry) = current.as_mut() else {
            continue;
        };
        if let Some(rest) = line.strip_prefix("source: ") {
            entry.source = rest.trim().to_string();
        } else if let Some(rest) = line.strip_prefix("state: ") {
            entry.state = rest.trim().to_string();
        } else if let Some(rest) = line.strip_prefix("goal: ") {
            entry.goal = rest.trim().to_string();
        }
    }
    if let Some(done) = current {
        out.push(done);
    }
    if out.is_empty() {
        return Err(format!("{LIBRARY} has no entries"));
    }
    for entry in &out {
        if entry.state.is_empty() {
            return Err(format!("`{}` has no state line, so the page has no cost to print", entry.name));
        }
        // An entry that was refused states no goal, because there is no script to
        // read one out of: the refusal is the row, and the page prints it rather
        // than an empty statement.
        if entry.goal.is_empty() && !entry.state.starts_with("refused") {
            return Err(format!("`{}` states no goal and is not a refusal, so the page would print an empty row", entry.name));
        }
    }
    Ok(out)
}

/// `kernel_steps=N` and `aux_vars=N` out of a state line.
fn counted(state: &str, key: &str) -> Option<usize> {
    state
        .split_whitespace()
        .find_map(|w| w.strip_prefix(key))
        .and_then(|v| v.trim_end_matches(',').parse().ok())
}

fn render(entries: &[Entry]) -> String {
    let steps: usize = entries
        .iter()
        .filter_map(|e| counted(&e.state, "steps="))
        .sum();
    let aux: usize = entries
        .iter()
        .filter_map(|e| counted(&e.state, "aux_vars="))
        .sum();
    let mut page = String::new();
    page.push_str("# The burhan library\n\n");
    page.push_str(&format!(
        "{} entries, {} kernel steps and {} auxiliary variables over all of them.\n\n",
        entries.len(),
        steps,
        aux
    ));
    page.push_str(
        "Every proof in this tree is a script in `crates/burhan/library.proofs`, and this\n\
         page is that file rendered: nothing here is written by hand, and `cargo xtask\n\
         library --check` fails when the two disagree. The statement is the one the entry\n\
         writes; `cargo xtask probes --check` runs the entry and compares that statement\n\
         with the theorem the kernel builds, and the `state:` line with what it cost.\n\n",
    );
    page.push_str("| entry | state | statement | kernel steps | auxiliary variables | source |\n");
    page.push_str("| --- | --- | --- | --- | --- | --- |\n");
    for entry in entries {
        let steps = counted(&entry.state, "steps=")
            .map(|n| n.to_string())
            .unwrap_or_else(|| "not counted".to_string());
        let aux = counted(&entry.state, "aux_vars=")
            .map(|n| n.to_string())
            .unwrap_or_else(|| "not counted".to_string());
        let source = if entry.source.is_empty() {
            "-".to_string()
        } else {
            format!("`{}`", entry.source)
        };
        let statement = if entry.goal.is_empty() {
            "-".to_string()
        } else {
            format!("`{}`", entry.goal)
        };
        page.push_str(&format!(
            "| `{}` | `{}` | {} | {} | {} | {} |\n",
            entry.name, entry.state, statement, steps, aux, source
        ));
    }
    page
}

/// The first lines that differ, so a red check says what moved.
fn diff(existing: &str, wanted: &str) -> String {
    for (i, (a, b)) in existing.lines().zip(wanted.lines()).enumerate() {
        if a != b {
            return format!("line {}:\n  the page: {a}\n  the library: {b}", i + 1);
        }
    }
    format!(
        "the page has {} lines and the library renders {}",
        existing.lines().count(),
        wanted.lines().count()
    )
}

pub fn run(args: &[String]) -> i32 {
    let mut check = false;
    let mut write = false;
    for a in args {
        match a.as_str() {
            "--check" => check = true,
            "--write" => write = true,
            "--help" | "-h" => {
                eprintln!("xtask library --check    render `{PAGE}` from `{LIBRARY}` and compare it byte for byte");
                eprintln!("xtask library --write    write it (never in CI: a regenerated page hides a change)");
                return 0;
            }
            other => {
                eprintln!("xtask library: unknown argument `{other}`");
                return 2;
            }
        }
    }
    if !check && !write {
        eprintln!("xtask library: pass --check or --write");
        return 2;
    }
    let root = match repo_root() {
        Ok(r) => r,
        Err(e) => {
            eprintln!("xtask library: {e}");
            return 2;
        }
    };
    let text = match read(&root.join(LIBRARY)) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("xtask library: {e}");
            return 1;
        }
    };
    let page = match entries(&text) {
        Ok(e) => render(&e),
        Err(e) => {
            eprintln!("xtask library: {e}");
            return 1;
        }
    };
    let path = root.join(PAGE);
    if write {
        if let Err(e) = std::fs::write(&path, &page) {
            eprintln!("xtask library: {}: {e}", path.display());
            return 1;
        }
        println!("wrote {PAGE}: {} lines from {LIBRARY}", page.lines().count());
        return 0;
    }
    match read(&path) {
        Ok(existing) if existing == page => {
            println!("{PAGE}: {} lines, every row from the library", page.lines().count());
            0
        }
        Ok(existing) => {
            eprintln!("{PAGE} does not match the library: run `cargo xtask library --write` and read the change");
            eprintln!("{}", diff(&existing, &page));
            1
        }
        Err(e) => {
            eprintln!("xtask library: {e}");
            1
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE: &str = "=== one\nsource: a critic\nstate: closed steps=5 aux_vars=2\nscript 1\ngoal: forall a. a = a\nsteps:\n  intros\n  rfl\n\n=== two\nstate: closed steps=7 aux_vars=4\nscript 1\ngoal: forall a. exists k. a + k = a\nsteps:\n  intros\n";

    /// Every row carries the entry's own statement and its own cost, and the totals
    /// are the rows added up: a page whose header disagrees with its table is the
    /// defect the old page shipped.
    #[test]
    fn the_page_is_the_entries_and_the_totals_are_the_rows() {
        let entries = entries(SAMPLE).expect("the sample reads");
        let page = render(&entries);
        assert!(page.contains("2 entries, 12 kernel steps and 6 auxiliary variables"), "{page}");
        assert!(
            page.contains("| `one` | `closed steps=5 aux_vars=2` | `forall a. a = a` | 5 | 2 | `a critic` |"),
            "{page}"
        );
        assert!(
            page.contains("| `two` | `closed steps=7 aux_vars=4` | `forall a. exists k. a + k = a` | 7 | 4 | - |"),
            "{page}"
        );
    }

    /// An entry with no state line is a row with no cost, and the generator refuses
    /// rather than printing `not counted` as if it were a number.
    #[test]
    fn an_entry_with_no_state_is_refused() {
        let text = "=== bare\nscript 1\ngoal: forall a. a = a\nsteps:\n  rfl\n";
        let error = entries(text).expect_err("a state line is required");
        assert!(error.contains("state line"), "{error}");
    }
}
