//! `macro-check`: compare a row a macro generated against the row that was written by
//! hand, and say whether they are the same row.
//!
//! WHY THIS EXISTS: a macro that writes a library row has to write the row the library
//! would have carried - the same statement, the same step count, the same auxiliary
//! variables. If it writes a different one, the macro is wrong and the row hides it,
//! because a row that closes is a row nobody looks at again.
//!
//! THREE MODES, and none of them writes anything:
//!
//! ```text
//! macro-check rows OLD.tsv NEW.tsv
//!     Every row of the gate, before and after. Reports the rows added, the rows
//!     removed, and - the one that matters - every row whose NUMBER changed. A row
//!     that was written by hand and measured once may not change its numbers because
//!     a macro started generating it; that is the defect this mode is for.
//!
//! macro-check goal "TEXT" "TEXT"
//!     Two statements compared as PROPOSITIONS and not as text, the way the gate's
//!     `goal` rows compare: `forall a. forall b. p` and `forall a b. p` are one
//!     statement, and a macro that spells a binder differently is not wrong.
//!
//! macro-check entry NAME [NAME...]
//!     Runs a library entry and prints what the gate would record for it - steps and
//!     auxiliary variables - beside the `state:` line the entry itself claims. Given
//!     two names it compares them: the written one and the generated one.
//! ```
//!
//! WHAT IT DOES NOT DO: it does not decide that a generated row is *right*, only that it
//! is the same row as the written one. A row that is wrong in both is still wrong.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

fn usage() -> ! {
    eprintln!("usage: macro-check rows OLD.tsv NEW.tsv");
    eprintln!("       macro-check goal \"TEXT\" \"TEXT\"");
    eprintln!("       macro-check entry NAME [NAME...]");
    std::process::exit(2)
}

/// One row of `gates/probes.tsv`: name, kind, steps, outcome.
type Row = (String, String, String, String);

fn read_rows(path: &Path) -> Result<Vec<Row>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() < 5 {
            return Err(format!("{}:{}: {} fields, expected at least 5", path.display(), n + 1, f.len()));
        }
        out.push((
            f[0].to_string(),
            f[1].to_string(),
            f[3].to_string(),
            f[4].to_string(),
        ));
    }
    Ok(out)
}

fn rows_mode(old: &Path, new: &Path) -> i32 {
    let before = match read_rows(old) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("macro-check: {e}");
            return 2;
        }
    };
    let after = match read_rows(new) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("macro-check: {e}");
            return 2;
        }
    };
    let b: BTreeMap<&str, &Row> = before.iter().map(|r| (r.0.as_str(), r)).collect();
    let a: BTreeMap<&str, &Row> = after.iter().map(|r| (r.0.as_str(), r)).collect();

    let mut added = 0;
    let mut changed = 0;
    let mut removed = 0;
    for (name, row) in &a {
        match b.get(name) {
            None => added += 1,
            Some(old) => {
                if old.2 != row.2 || old.3 != row.3 {
                    changed += 1;
                    println!(
                        "CHANGED {name}: steps {} -> {}, outcome {:?} -> {:?}",
                        if old.2.is_empty() { "-" } else { &old.2 },
                        if row.2.is_empty() { "-" } else { &row.2 },
                        old.3,
                        row.3
                    );
                }
            }
        }
    }
    for name in b.keys() {
        if !a.contains_key(name) {
            removed += 1;
            println!("REMOVED {name}");
        }
    }
    println!(
        "rows: {} before, {} after - {added} added, {removed} removed, {changed} changed",
        before.len(),
        after.len()
    );
    if changed > 0 || removed > 0 {
        println!("A ROW THAT WAS WRITTEN BY HAND CHANGED. The macro is not writing the same row.");
        return 1;
    }
    0
}

fn goal_mode(left: &str, right: &str) -> i32 {
    let l = burhan::script::parse_goal(left);
    let r = burhan::script::parse_goal(right);
    match (l, r) {
        (Ok(l), Ok(r)) => {
            if l == r {
                println!("same proposition: {}", burhan::show::show(&l));
                0
            } else {
                println!("DIFFERENT propositions:");
                println!("  left:  {}", burhan::show::show(&l));
                println!("  right: {}", burhan::show::show(&r));
                1
            }
        }
        (Err(e), _) => {
            println!("the left statement does not read: {e:?}");
            2
        }
        (_, Err(e)) => {
            println!("the right statement does not read: {e:?}");
            2
        }
    }
}

/// The `state:` line an entry carries, read from the library file itself.
///
/// `library::script` hands back the script and not the header, so the numbers an entry
/// claims are read here, the way the gate reads them.
fn state_of(name: &str) -> Option<(usize, usize)> {
    let text = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/library.proofs")).ok()?;
    let marker = format!("=== {name}");
    let mut inside = false;
    for line in text.lines() {
        if line.starts_with("=== ") {
            inside = line.trim_end() == marker;
            continue;
        }
        if inside {
            if let Some(rest) = line.strip_prefix("state:") {
                let mut steps = None;
                let mut aux = None;
                for tok in rest.split_whitespace() {
                    if let Some(v) = tok.strip_prefix("steps=") {
                        steps = v.parse().ok();
                    }
                    if let Some(v) = tok.strip_prefix("aux_vars=") {
                        aux = v.parse().ok();
                    }
                }
                return match (steps, aux) {
                    (Some(s), Some(a)) => Some((s, a)),
                    _ => None,
                };
            }
        }
    }
    None
}

/// The sibling binary the gate runs a script through, so this tool measures the way the
/// gate measures and not some other way.
fn script_binary() -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?;
    let dir = exe.parent()?;
    let candidate = dir.join("burhan-script");
    if candidate.exists() {
        Some(candidate)
    } else {
        None
    }
}

/// Run one library entry and return (steps, aux) as the gate's binary reports them.
fn measure(binary: &Path, text: &str) -> Result<(String, String), String> {
    let dir = std::env::temp_dir().join(format!("macro-check-{}.script", std::process::id()));
    std::fs::write(&dir, text).map_err(|e| format!("writing the script: {e}"))?;
    let out = Command::new(binary)
        .arg(&dir)
        .output()
        .map_err(|e| format!("running {}: {e}", binary.display()))?;
    let _ = std::fs::remove_file(&dir);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let last = stdout
        .lines()
        .chain(stderr.lines())
        .last()
        .unwrap_or("")
        .to_string();
    let field = |name: &str| -> Option<String> {
        last.split('\t')
            .flat_map(|s| s.split_whitespace())
            .find_map(|tok| tok.strip_prefix(name)?.strip_prefix('=').map(|v| v.to_string()))
    };
    match (field("kernel_steps"), field("aux_vars")) {
        (Some(s), Some(a)) => Ok((s, a)),
        _ => Err(last),
    }
}

fn entry_mode(names: &[String]) -> i32 {
    let binary = match script_binary() {
        Some(b) => b,
        None => {
            eprintln!("macro-check: burhan-script is not beside this binary; build the bins");
            return 2;
        }
    };
    let mut measured: Vec<(&str, String, String)> = Vec::new();
    let mut bad = 0;
    for name in names {
        let text = match burhan::library::script(name) {
            Some(t) => t,
            None => {
                println!("{name}: NOT IN THE LIBRARY (the row is generated at first use: run the scenario, then compare)");
                bad += 1;
                continue;
            }
        };
        let claimed = state_of(name);
        match measure(&binary, &text) {
            Ok((steps, aux)) => {
                let claim = match &claimed {
                    Some((s, a)) => format!("steps={s} aux_vars={a}"),
                    None => "no state line".to_string(),
                };
                let agrees = match &claimed {
                    Some((s, a)) => *s == steps.parse::<usize>().unwrap_or(usize::MAX)
                        && *a == aux.parse::<usize>().unwrap_or(usize::MAX),
                    None => false,
                };
                println!(
                    "{name}: measured steps={steps} aux_vars={aux} | the entry says {claim} | {}",
                    if agrees { "agrees" } else { "DISAGREES" }
                );
                if !agrees {
                    bad += 1;
                }
                measured.push((name.as_str(), steps, aux));
            }
            Err(e) => {
                println!("{name}: refused or failed: {e}");
                bad += 1;
            }
        }
    }
    if measured.len() == 2 {
        let (n1, s1, a1) = &measured[0];
        let (n2, s2, a2) = &measured[1];
        let same = s1 == s2 && a1 == a2;
        println!(
            "{}: {n1} ({s1}/{a1}) and {n2} ({s2}/{a2}) {}",
            if same { "SAME ROW" } else { "DIFFERENT ROWS" },
            if same { "match" } else { "do not match" }
        );
        if !same {
            bad += 1;
        }
    }
    if bad > 0 {
        1
    } else {
        0
    }
}

fn main() {
    // Once, before any entry is looked up: a binary built against another library answers
    // about that library, and "no such entry" is the wrong sentence for it.
    burhan::library::refuse_if_stale();
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        usage();
    }
    let code = match args[0].as_str() {
        "rows" if args.len() == 3 => rows_mode(Path::new(&args[1]), Path::new(&args[2])),
        "goal" if args.len() == 3 => goal_mode(&args[1], &args[2]),
        "entry" if args.len() >= 2 => entry_mode(&args[1..]),
        _ => usage(),
    };
    std::process::exit(code);
}
