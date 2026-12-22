//! `cargo xtask trust-rules`: every name the kernel accepts without proving it, by name
//! and by where it came from.
//!
//! Two people counted this by hand and got two numbers, which is the whole argument for
//! the tool: a count that two careful readers disagree about is not a measurement. So the
//! names are read from the source and from the lists, the union is printed with the place
//! each name came from, and the total is compared with `gates/trust.tsv`.
//!
//! A name can arrive three ways:
//!
//! - a `conclude(env, "X", ...)` call site: the kernel asserting a conclusion it did not
//!   derive;
//! - a `conclude_citation(env, "X", ...)` call site: the same, for a conclusion cited
//!   from the library rather than built;
//! - one of the three lists (`ARITHMETIC`, `LOGIC`, `NUMERAL`), which name the rules a
//!   script may write.
//!
//! The union is what the tool prints. It is deliberately not a filtered set: a name that
//! is in a list and has no call site is a rule that is either derived or cited, and the
//! tool's job is to show which, not to decide.

use std::collections::BTreeMap;
use std::path::Path;

const KERNEL: &str = "crates/burhan/src/kernel.rs";
const RATCHET: &str = "gates/trust.tsv";
const LISTS: [&str; 3] = ["ARITHMETIC", "LOGIC", "NUMERAL"];

pub fn run(args: &[String]) -> i32 {
    let mut write = false;
    let mut check = true;
    for a in args {
        match a.as_str() {
            "--write" => {
                write = true;
                check = false;
            }
            "--check" => check = true,
            other => {
                eprintln!("trust-rules: `{other}` is not an argument this takes");
                return 2;
            }
        }
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let names = match walk(&root) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("trust-rules: {e}");
            return 1;
        }
    };
    if names.is_empty() {
        eprintln!("trust-rules: no name came from anywhere, and a kernel with no rule is not a kernel");
        return 1;
    }
    println!("trust-rules: {} name(s)", names.len());
    for (name, places) in &names {
        println!("trust-rules:   {name}\t{}", places.join(", "));
    }
    if write {
        return match write_pin(&root, names.len()) {
            Ok(()) => {
                println!("trust-rules: {RATCHET} records {} name(s)", names.len());
                0
            }
            Err(e) => {
                eprintln!("trust-rules: {e}");
                1
            }
        };
    }
    if !check {
        return 0;
    }
    let pinned = match pin(&root) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("trust-rules: {e}");
            return 1;
        }
    };
    if pinned != names.len() {
        eprintln!(
            "trust-rules: {RATCHET} pins {pinned} and the source names {}; the names above are the ones the tool read, and `--write` records the count the source gives",
            names.len()
        );
        return 1;
    }
    println!("trust-rules: {pinned} name(s), the same number {RATCHET} pins");
    0
}

/// Every name, with the places it was found: a call site with its line, or the list.
pub fn walk(root: &Path) -> Result<BTreeMap<String, Vec<String>>, String> {
    let text = std::fs::read_to_string(root.join(KERNEL))
        .map_err(|e| format!("{KERNEL} could not be read: {e}"))?;
    let mut out: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (marker, label) in [("conclude(", "conclude"), ("conclude_citation(", "citation")] {
        let mut from = 0usize;
        while let Some(at) = text[from..].find(marker) {
            let open = from + at;
            from = open + marker.len();
            let line = text[..open].matches('\n').count() + 1;
            let line_start = text[..open].rfind('\n').map(|i| i + 1).unwrap_or(0);
            // The function's own definition is not a call site.
            if text[line_start..open].trim_end().ends_with("fn") {
                continue;
            }
            let Some(q) = text[from..].find('"') else { continue };
            let lit = from + q + 1;
            let Some(end) = text[lit..].find('"') else { continue };
            let name = &text[lit..lit + end];
            if name.is_empty() || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                continue;
            }
            out.entry(name.to_string())
                .or_default()
                .push(format!("{label}:{line}"));
        }
    }
    for list in LISTS {
        let marker = format!("pub const {list}: &[&str] = &[");
        let start = text
            .find(&marker)
            .ok_or_else(|| format!("{KERNEL} has no `{list}` list; a missing list is not zero rules"))?
            + marker.len();
        let rest = &text[start..];
        let end = rest
            .find(']')
            .ok_or_else(|| format!("{KERNEL}: the `{list}` list is not closed"))?;
        for name in rest[..end].split('"').skip(1).step_by(2) {
            out.entry(name.to_string())
                .or_default()
                .push(format!("list {list}"));
        }
    }
    Ok(out)
}

/// The `kernel_rules` number `gates/trust.tsv` records.
fn pin(root: &Path) -> Result<usize, String> {
    let text = std::fs::read_to_string(root.join(RATCHET))
        .map_err(|e| format!("{RATCHET} could not be read: {e}"))?;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("kernel_rules\t") {
            let n = rest.split('\t').next().unwrap_or("");
            return n
                .trim()
                .parse()
                .map_err(|_| format!("{RATCHET}: `{n}` is not a count"));
        }
    }
    Err(format!("{RATCHET} has no `kernel_rules` row"))
}

/// Record the count, keeping the row's sentence.
fn write_pin(root: &Path, n: usize) -> Result<(), String> {
    let path = root.join(RATCHET);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{RATCHET} could not be read: {e}"))?;
    let mut out: Vec<String> = Vec::new();
    let mut found = false;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("kernel_rules\t") {
            let mut parts = rest.splitn(2, '\t');
            let _ = parts.next();
            let sentence = parts.next().unwrap_or("");
            out.push(format!("kernel_rules\t{n}\t{sentence}"));
            found = true;
        } else {
            out.push(line.to_string());
        }
    }
    if !found {
        return Err(format!("{RATCHET} has no `kernel_rules` row"));
    }
    let mut body = out.join("\n");
    if text.ends_with('\n') {
        body.push('\n');
    }
    std::fs::write(&path, body).map_err(|e| format!("{RATCHET} could not be written: {e}"))
}
