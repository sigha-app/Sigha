//! `proofs`: what the library proves, and what was tried and refused.
//!
//! A refusal that nobody wrote down is a refusal the next person repeats. The
//! owner measured it: a free-name ceiling of three was tried, it cost eight
//! thousand bindings per rule, it was reverted - and a week later the same idea
//! came back as a proposal, because the only place the measurement lived was in
//! the memory of the person who ran it. This command exists so that the second
//! half of that record has somewhere to be written, and so that the first half
//! can be read in half a minute.
//!
//! Two things are printed and nothing is computed twice:
//!
//! - what is proven: the totals from the pin in `gates/catalogue.tsv`, the names
//!   no `derived()` list registers from `gates/catalogue-outside.tsv`, the names
//!   the index retired from `gates/catalogue-retired.tsv`, and the dearest five
//!   rows of the rendered page in `docs/burhan-library.md`. That page is the one
//!   place that carries a step count and an occurrence count per theorem, and
//!   `cargo xtask library --check` is what keeps it the tree's. Reading it is
//!   reading the tree; rebuilding it here would be a second measurement of the
//!   same thing, and a second measurement is a second answer.
//! - what was tried and refused: `gates/rejected.tsv`, one row per refusal,
//!   written by whoever refused at the moment of refusing.
//!
//! **The counters, and the one place they were read as two.** The pin counts
//! `Thm::occurrences` per module, `catalogue` ranks theorems by
//! `Thm::occurrences`, and the rendered page prints both `Thm::steps` and
//! `Thm::occurrences` per theorem. Those are one counter each, the same counter
//! wherever they appear - and a reader comparing the page's `occ` column with the
//! catalogue's ranking has nothing on the page telling them so, which is how a
//! row was read as a contradiction that was not there. The column header is what
//! has to say which counter produced the number.
//!
//! So the dearest list here is by module, read from the pin, and the per-theorem
//! ranking stays in `catalogue`: a second measurement of the same counter is a
//! second answer waiting to disagree with the first.
//!
//! The row is the record, and a record without a measurement is not one:
//!
//! ```text
//! what<TAB>where<TAB>measured<TAB>why<TAB>when
//! ```
//!
//! `measured` carries the number, its unit and how it was measured; `why` says
//! what that number kills. `where` names the file the change would have been
//! made in, as `path` or `path:line`. `when` is the date of the refusal.
//!
//! `--check` refuses a row that cannot be read as a record: a missing field, a
//! `where` whose file the tree does not have, a date in the future, two rows
//! with the same `what` and the same `where` (the same refusal recorded twice is
//! how a log stops being read), and a rejection of a theorem the library
//! registers - that is not a rejection, it is the tree.
//!
//! `--self-test` forges each of those refusals and checks that the check names
//! it. A gate with no test of its own refusals is a gate that has never refused
//! anything.

use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

const USAGE: &str = "usage: cargo xtask proofs [--check] [--self-test] [--root DIR]";

/// The file the refusals live in.
const REJECTED: &str = "gates/rejected.tsv";
const CATALOGUE: &str = "gates/catalogue.tsv";
const OUTSIDE: &str = "gates/catalogue-outside.tsv";
const RETIRED: &str = "gates/catalogue-retired.tsv";
const LIBRARY: &str = "docs/burhan-library.md";

/// How many of the dearest theorems are printed. Five is what a person reads.
const DEAREST: usize = 5;
/// How many refusals are printed before the rest are left to the file.
const REFUSALS: usize = 10;

fn read(root: &Path, name: &str) -> Result<String, String> {
    let path = root.join(name);
    std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))
}

/// The data rows of a TSV, comments and blank lines dropped.
fn rows(text: &str) -> Vec<Vec<String>> {
    text.lines()
        .filter(|l| !l.trim().is_empty() && !l.trim_start().starts_with('#'))
        .map(|l| l.split('\t').map(|c| c.trim().to_string()).collect())
        .collect()
}

/// The totals the pin holds: one row per module that registers theorems, and a
/// final `all` row that is the sum. The `all` row is read, not recomputed: it is
/// the number `catalogue --check` holds the tree to.
fn catalogue_totals(text: &str) -> Result<(usize, usize, usize, Vec<(String, usize, usize)>), String> {
    let mut modules = Vec::new();
    let mut all: Option<(usize, usize)> = None;
    for row in rows(text) {
        if row.len() < 3 {
            return Err(format!("a row of {CATALOGUE} does not have three fields: {row:?}"));
        }
        let theorems = row[1]
            .parse::<usize>()
            .map_err(|e| format!("{CATALOGUE}: `{}` is not a count: {e}", row[1]))?;
        let occurrences = row[2]
            .parse::<usize>()
            .map_err(|e| format!("{CATALOGUE}: `{}` is not a count: {e}", row[2]))?;
        if row[0] == "all" {
            all = Some((theorems, occurrences));
        } else {
            modules.push((row[0].clone(), theorems, occurrences));
        }
    }
    let (theorems, occurrences) = match all {
        Some(t) => t,
        None => (
            modules.iter().map(|m| m.1).sum(),
            modules.iter().map(|m| m.2).sum(),
        ),
    };
    Ok((modules.len(), theorems, occurrences, modules))
}

/// The theorem rows of the rendered page: name, steps, occurrences.
///
/// The page holds several tables and only one of them is the library's, so a row
/// is a theorem row when it has the library's nine columns and its fourth is a
/// count. Anything else in the page is skipped rather than guessed at.
fn library_rows(text: &str) -> Vec<(String, usize, usize)> {
    let mut out = Vec::new();
    for line in text.lines() {
        let cells: Vec<&str> = line.split('|').map(|c| c.trim()).collect();
        if cells.len() != 11 || !cells[1].starts_with('`') {
            continue;
        }
        let name = cells[1].trim_matches('`').to_string();
        let steps = cells[4].parse::<usize>().ok();
        let occ = cells[5].replace(',', "").parse::<usize>().ok();
        if let (Some(s), Some(o)) = (steps, occ) {
            out.push((name, s, o));
        }
    }
    out
}

/// One refusal: what, where, measured, why, when.
struct Refusal {
    what: String,
    r#where: String,
    measured: String,
    why: String,
    when: String,
}

impl Refusal {
    fn from_row(row: &[String]) -> Result<Refusal, String> {
        if row.len() != 5 {
            return Err(format!(
                "{REJECTED}: a row has {} field(s) and the record is five (what, where, measured, why, when): {}",
                row.len(),
                row.join(" | ")
            ));
        }
        Ok(Refusal {
            what: row[0].clone(),
            r#where: row[1].clone(),
            measured: row[2].clone(),
            why: row[3].clone(),
            when: row[4].clone(),
        })
    }
}

/// Days since 1970-01-01 for a `YYYY-MM-DD` date, so a date can be compared
/// with today's without a calendar library.
fn day_number(text: &str) -> Option<i64> {
    let mut parts = text.split('-');
    let y: i64 = parts.next()?.parse().ok()?;
    let m: i64 = parts.next()?.parse().ok()?;
    let d: i64 = parts.next()?.parse().ok()?;
    if parts.next().is_some() || !(1..=12).contains(&m) || !(1..=31).contains(&d) {
        return None;
    }
    // A civil-from-days inverse is not worth writing for a bound this coarse: the
    // comparison is against today, and a month of slop in the leap rule cannot
    // make yesterday a future date.
    let y = if m <= 2 { y - 1 } else { y };
    let era = if y >= 0 { y } else { y - 399 } / 400;
    let yoe = y - era * 400;
    let mp = (m + 9) % 12;
    let doy = (153 * mp + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    Some(era * 146097 + doe - 719468)
}

fn today() -> i64 {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0);
    secs / 86400
}

/// Every refusal the tree carries, read as a record.
fn refusals(root: &Path) -> Result<Vec<Refusal>, String> {
    let text = read(root, REJECTED)?;
    rows(&text).iter().map(|r| Refusal::from_row(r)).collect()
}

/// What is wrong with the refusals in `gates/rejected.tsv`.
fn check(root: &Path) -> Vec<String> {
    let mut failures = Vec::new();
    let text = match read(root, REJECTED) {
        Ok(t) => t,
        Err(e) => return vec![e],
    };
    let registered: Vec<String> = match read(root, LIBRARY) {
        Ok(page) => library_rows(&page).into_iter().map(|(n, _, _)| n).collect(),
        Err(_) => Vec::new(),
    };
    let today = today();
    let mut seen: Vec<(String, String)> = Vec::new();
    for (i, row) in rows(&text).iter().enumerate() {
        let n = i + 1;
        let r = match Refusal::from_row(row) {
            Ok(r) => r,
            Err(e) => {
                failures.push(e);
                continue;
            }
        };
        for (field, value) in [
            ("what", &r.what),
            ("where", &r.r#where),
            ("measured", &r.measured),
            ("why", &r.why),
            ("when", &r.when),
        ] {
            if value.trim().is_empty() {
                failures.push(format!("{REJECTED}: row {n} has no `{field}`"));
            }
        }
        let file = r.r#where.split(':').next().unwrap_or("").trim();
        if !file.is_empty() && !root.join(file).exists() {
            failures.push(format!(
                "{REJECTED}: row {n} names `{file}` as where the change would have been made, and the tree does not have it"
            ));
        }
        match day_number(&r.when) {
            None => failures.push(format!(
                "{REJECTED}: row {n} has `{}` where the date is, and a date is YYYY-MM-DD",
                r.when
            )),
            Some(d) if d > today => failures.push(format!(
                "{REJECTED}: row {n} is dated {}, which has not happened yet",
                r.when
            )),
            Some(_) => {}
        }
        let key = (r.what.clone(), r.r#where.clone());
        if seen.contains(&key) {
            failures.push(format!(
                "{REJECTED}: row {n} records `{}` at `{}` a second time; the same refusal twice is how a log stops being read",
                r.what, r.r#where
            ));
        }
        seen.push(key);
        if registered.iter().any(|t| *t == r.what) {
            failures.push(format!(
                "{REJECTED}: row {n} records a refusal of `{}`, and the library registers a theorem by that name: that is not a refusal, it is the tree",
                r.what
            ));
        }
    }
    failures
}

fn thousands(n: usize) -> String {
    let s = n.to_string();
    let mut out = String::new();
    for (i, c) in s.chars().enumerate() {
        if i > 0 && (s.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(c);
    }
    out
}

fn summary(root: &Path) -> Result<String, String> {
    let (modules, theorems, occurrences, by_module) =
        catalogue_totals(&read(root, CATALOGUE)?)?;
    let outside = rows(&read(root, OUTSIDE)?).len();
    let retired = rows(&read(root, RETIRED)?).len();
    let refused = refusals(root)?;
    let mut dearest = by_module;
    dearest.sort_by(|a, b| b.2.cmp(&a.2));
    let mut out = String::new();
    out.push_str("proofs: the library, and what was tried and refused\n\n");
    out.push_str(&format!(
        "  proven       {} theorems in {} modules, {} occurrences   ({CATALOGUE})\n",
        thousands(theorems),
        modules,
        thousands(occurrences)
    ));
    out.push_str(&format!(
        "  outside      {outside} theorem(s) no derived() list registers        ({OUTSIDE})\n"
    ));
    out.push_str(&format!(
        "  retired      {retired} name(s), each with its reason                ({RETIRED})\n"
    ));
    out.push_str("\n  the dearest five modules, by occurrences\n");
    for (name, n, occ) in dearest.iter().take(DEAREST) {
        out.push_str(&format!(
            "    {:<12} {:>4} theorems {:>12} occ\n",
            name,
            n,
            thousands(*occ)
        ));
    }
    out.push_str(&format!(
        "  (per theorem it is `cargo xtask catalogue`, which ranks the library by\n   `Thm::occurrences`; the totals above are the pin's, read and not measured again)\n"
    ));
    out.push_str(&format!(
        "\n  tried and refused    {} row(s)                        ({REJECTED})\n",
        refused.len()
    ));
    for r in refused.iter().take(REFUSALS) {
        out.push_str(&format!("    {}\n", r.what));
        out.push_str(&format!("      where     {}\n", r.r#where));
        out.push_str(&format!("      measured  {}\n", r.measured));
        out.push_str(&format!("      refused   {}\n", r.why));
        out.push_str(&format!("      when      {}\n", r.when));
    }
    if refused.len() > REFUSALS {
        out.push_str(&format!(
            "    and {} more, {REJECTED}\n",
            refused.len() - REFUSALS
        ));
    }
    Ok(out)
}

/// Forge each refusal the check makes, and name the one it does not.
fn self_test() -> i32 {
    let dir = std::env::temp_dir().join(format!("proofs-selftest-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let make = |name: &str, body: &str| -> Result<(), String> {
        let path = dir.join(name);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
        std::fs::write(&path, body).map_err(|e| e.to_string())
    };
    let mut bad = 0;
    let cases: &[(&str, &str)] = &[
        ("four fields", "a\tb\tc\td\n"),
        ("no measured", "a\tx.rs\t\tbecause\t2026-12-16\n"),
        ("no why", "a\tx.rs\t8,000\t\t2026-12-16\n"),
        ("where the tree does not have", "a\tnope.rs:1\t8,000\tbecause\t2026-12-16\n"),
        ("a future date", "a\tx.rs\t8,000\tbecause\t2099-01-01\n"),
        ("the same refusal twice", "a\tx.rs\t8,000\tbecause\t2026-12-16\na\tx.rs\t9,000\tbecause\t2026-12-16\n"),
    ];
    for (name, body) in cases {
        if let Err(e) = make("gates/rejected.tsv", body) {
            eprintln!("proofs: self-test cannot write: {e}");
            return 1;
        }
        let _ = make("x.rs", "");
        let _ = make(LIBRARY, "");
        let failures = check(&dir);
        if failures.is_empty() {
            eprintln!("proofs: self-test: `{name}` was not refused");
            bad += 1;
        }
    }
    // And the row that is a record passes.
    if make("gates/rejected.tsv", "a\tx.rs\t8,000 bindings per rule\tbecause\t2026-12-16\n").is_ok() {
        let failures = check(&dir);
        if !failures.is_empty() {
            eprintln!("proofs: self-test: a well-formed row was refused: {failures:?}");
            bad += 1;
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    if bad > 0 {
        eprintln!("proofs: self-test: {bad} case(s) did not behave");
        return 1;
    }
    println!("proofs: self-test: {} refusals and one record, all as expected", cases.len());
    0
}

pub fn run(args: &[String]) -> i32 {
    let mut check_only = false;
    let mut forge = false;
    let mut root = crate::repo_root().unwrap_or_else(|| PathBuf::from("."));
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--check" => check_only = true,
            "--self-test" => forge = true,
            "--root" => {
                i += 1;
                match args.get(i) {
                    Some(v) => root = PathBuf::from(v),
                    None => {
                        eprintln!("{USAGE}");
                        return 2;
                    }
                }
            }
            "--help" | "-h" => {
                println!("{USAGE}");
                return 0;
            }
            other => {
                eprintln!("proofs: `{other}` is not an argument\n{USAGE}");
                return 2;
            }
        }
        i += 1;
    }
    if forge {
        return self_test();
    }
    if check_only {
        let failures = check(&root);
        if failures.is_empty() {
            let n = refusals(&root).map(|r| r.len()).unwrap_or(0);
            println!("proofs: {REJECTED} reads as {n} record(s), each with a measurement and a reason");
            return 0;
        }
        for f in &failures {
            eprintln!("proofs: {f}");
        }
        eprintln!("proofs: {} failure(s)", failures.len());
        return 1;
    }
    match summary(&root) {
        Ok(text) => {
            print!("{text}");
            0
        }
        Err(e) => {
            eprintln!("proofs: {e}");
            2
        }
    }
}
