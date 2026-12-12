//! The live Clippy count must match the checked-out ledger and must not grow
//! against the ledger in CI's base commit. A changed ceiling is not evidence.

use crate::clippy_sites::Site;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

const TABLE: &str = "gates/lints.tsv";
// The one base allowed to have no ledger. No other missing table is accepted.
const BOOTSTRAP: &str = "594601dafd4180ccd4013a42a46cf5c389829746";
const ARITHMETIC: &str = "clippy::arithmetic_side_effects";
const HEADER: &str = "crate\tlint\tsites";
pub(crate) const LINTS: [&str; 8] = [
    "clippy::as_conversions",
    "clippy::cast_possible_truncation",
    "clippy::cast_sign_loss",
    "clippy::cast_possible_wrap",
    "clippy::unwrap_used",
    "clippy::expect_used",
    "clippy::disallowed_methods",
    "clippy::disallowed_types",
];

type Key = (String, String);
type Ledger = BTreeMap<Key, usize>;

struct Table {
    counts: Ledger,
    denies: BTreeSet<Key>,
}

pub(crate) fn is_policy_lint(code: &str) -> bool {
    LINTS.contains(&code)
}

fn ledger(text: &str, source: &str) -> Result<Table, String> {
    let mut lines = text
        .lines()
        .enumerate()
        .filter(|(_, l)| !l.is_empty() && !l.starts_with('#'));
    if lines.next().map(|(_, l)| l) != Some(HEADER) {
        return Err(format!("{source}: expected header {HEADER:?}"));
    }
    let mut rows = Ledger::new();
    let mut denies = BTreeSet::new();
    let mut seen = BTreeSet::new();
    for (i, line) in lines {
        let fields: Vec<_> = line.split('\t').collect();
        let [krate, lint, sites] = fields.as_slice() else {
            return Err(format!(
                "{source}:{}: expected crate, lint and sites",
                i + 1
            ));
        };
        if krate.is_empty() || (!is_policy_lint(lint) && *lint != ARITHMETIC) {
            return Err(format!("{source}:{}: unknown lint or empty crate", i + 1));
        }
        let key = (krate.to_string(), lint.to_string());
        if !seen.insert(key.clone()) {
            return Err(format!(
                "{source}:{}: duplicate row for {krate} {lint}",
                i + 1
            ));
        }
        if *sites == "deny" {
            denies.insert(key.clone());
        }
        if *lint == ARITHMETIC {
            if *sites != "deny" {
                return Err(format!(
                    "{source}:{}: {lint} is not measured; only deny is allowed",
                    i + 1
                ));
            }
            continue;
        }
        let n = if *sites == "deny" {
            0
        } else if sites.is_empty() || !sites.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!(
                "{source}:{}: expected a numeric site count or deny, got {sites:?}",
                i + 1
            ));
        } else {
            sites
                .parse()
                .map_err(|_| format!("{source}:{}: site count out of range", i + 1))?
        };
        rows.insert(key, n);
    }
    if rows.is_empty() {
        return Err(format!("{source}: no site counts"));
    }
    Ok(Table {
        counts: rows,
        denies,
    })
}

fn members(root: &Path) -> Result<BTreeMap<String, String>, String> {
    let mut members = BTreeMap::new();
    for path in crate::claims::workspace_members(root)? {
        let manifest = root.join(&path).join("Cargo.toml");
        let text = std::fs::read_to_string(&manifest)
            .map_err(|e| format!("{}: {e}", manifest.display()))?;
        let name = text
            .lines()
            .map(str::trim)
            .skip_while(|line| *line != "[package]")
            .skip(1)
            .take_while(|line| !line.starts_with('['))
            .filter_map(|line| line.split_once('='))
            .find_map(|(key, val)| (key.trim() == "name").then_some(val))
            .and_then(|val| val.trim().strip_prefix('"'))
            .and_then(|val| val.split_once('"'))
            .map(|(name, _)| name.to_string())
            .filter(|name| !name.is_empty())
            .ok_or_else(|| format!("{}: missing package name", manifest.display()))?;
        members.insert(path, name);
    }
    Ok(members)
}

/// Whether this branch adds `gates/lints.tsv` against `sha`.
///
/// A base with no table is only acceptable in one case: the branch that introduces
/// the table. Anything else - a base that has the table and a branch that dropped it,
/// or a base that never had one - is refused, and this is what tells the two apart.
/// A branch that deletes the table shows up here as `D`, not `A`.
fn adds_the_table(root: &Path, sha: &str) -> Result<bool, String> {
    let out = Command::new("git")
        .args(["diff", "--name-status", &format!("{sha}..HEAD"), "--", TABLE])
        .current_dir(root)
        .output()
        .map_err(|e| format!("diff {sha}..HEAD: {e}"))?;
    if !out.status.success() {
        return Ok(false);
    }
    let text = String::from_utf8_lossy(&out.stdout);
    Ok(text
        .lines()
        .any(|line| line.starts_with("A\t") || line.starts_with("A ")))
}

pub(crate) struct Policy {
    members: BTreeMap<String, String>,
    current: Table,
    base: Option<Table>,
    scope: &'static str,
}

impl Policy {
    pub(crate) fn load(root: &Path, base: Option<&str>) -> Result<Self, String> {
        let current =
            std::fs::read_to_string(root.join(TABLE)).map_err(|e| format!("{TABLE}: {e}"))?;
        let (base, scope) = if let Some(sha) = base {
            if sha.len() != 40 || !sha.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err("--base must be a full Git commit SHA".into());
            }
            let ancestor = Command::new("git")
                .args(["merge-base", "--is-ancestor", sha, "HEAD"])
                .current_dir(root)
                .output()
                .map_err(|e| format!("cannot check base {sha}: {e}"))?;
            if !ancestor.status.success() {
                return Err(format!(
                    "base {sha} is unavailable or not an ancestor of HEAD"
                ));
            }
            let out = Command::new("git")
                .args(["show", &format!("{sha}:{TABLE}")])
                .current_dir(root)
                .output()
                .map_err(|e| format!("read {sha}:{TABLE}: {e}"))?;
            if out.status.success() {
                let text =
                    String::from_utf8(out.stdout).map_err(|e| format!("base {TABLE}: {e}"))?;
                (
                    Some(ledger(&text, &format!("{sha}:{TABLE}"))?),
                    "compared with base",
                )
            } else if sha == BOOTSTRAP {
                (
                    None,
                    "bootstrap: the initial base has no table, checked live counts only",
                )
            } else if adds_the_table(root, &sha)? {
                (
                    None,
                    "no ceiling: gates/lints.tsv is added by this branch, so the base has no \
                     table to compare with, and the live counts are checked on their own",
                )
            } else {
                return Err(format!(
                    "could not read {sha}:{TABLE}; refusing to skip comparison: {}",
                    String::from_utf8_lossy(&out.stderr).trim()
                ));
            }
        } else {
            (
                None,
                "local check only; pass --base to compare with the prior ledger",
            )
        };
        Ok(Self {
            members: members(root)?,
            current: ledger(&current, TABLE)?,
            base,
            scope,
        })
    }

    pub(crate) fn check_denies(&self, root: &Path) -> Result<usize, String> {
        let mut declarations = BTreeSet::new();
        for (path, name) in &self.members {
            let manifest = root.join(path).join("Cargo.toml");
            let text = std::fs::read_to_string(&manifest)
                .map_err(|e| format!("{}: {e}", manifest.display()))?;
            for lint in manifest_denies(&text, name)? {
                declarations.insert((name.clone(), lint));
            }
        }
        let names = self.members.values().collect();
        compare_denies(
            &self.current.denies,
            &declarations,
            self.base.as_ref().map(|base| &base.denies),
            &names,
        )?;
        Ok(declarations.len())
    }

    pub(crate) fn check(&self, sites: &[Site]) -> Result<String, String> {
        let mut measured = Ledger::new();
        for krate in self.members.values() {
            for lint in LINTS {
                measured.insert((krate.clone(), lint.into()), 0);
            }
        }
        for (file, _, lint, _) in sites.iter().filter(|s| is_policy_lint(&s.2)) {
            let owner = self
                .members
                .iter()
                .filter(|(path, _)| {
                    path.as_str() != "."
                        && file
                            .strip_prefix(path.as_str())
                            .is_some_and(|rest| rest.starts_with('/'))
                })
                .max_by_key(|(path, _)| path.len())
                .map(|(_, name)| name)
                .or_else(|| self.members.get("."));
            let Some(owner) = owner else {
                return Err(format!("{file}: no workspace owner for {lint}"));
            };
            *measured.entry((owner.clone(), lint.clone())).or_default() += 1;
        }
        compare(
            &self.current.counts,
            &measured,
            self.base.as_ref().map(|base| &base.counts),
        )?;
        Ok(format!(
            "{} package/lint cells; {} sites; {}",
            measured.len(),
            measured.values().sum::<usize>(),
            self.scope
        ))
    }
}

// Use the repository's direct `[lints.clippy]` string rows. For a managed
// lint, refuse other value forms instead of guessing their effective level.
fn manifest_denies(text: &str, krate: &str) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    let mut in_clippy = false;
    for line in text.lines().map(str::trim) {
        let line = line.split('#').next().unwrap_or("").trim();
        if line.starts_with('[') {
            in_clippy = line == "[lints.clippy]";
            continue;
        }
        if !in_clippy {
            continue;
        }
        let Some((key, value)) = line.split_once('=') else {
            continue;
        };
        let lint = format!(
            "clippy::{}",
            key.trim().trim_matches(['\"', '\'']).replace('-', "_")
        );
        if !is_policy_lint(&lint) && lint != ARITHMETIC {
            continue;
        }
        match value.trim() {
            "\"deny\"" | "'deny'" => out.push(lint),
            "\"allow\"" | "'allow'" | "\"warn\"" | "'warn'" => {}
            _ => {
                return Err(format!(
                    "{krate} {lint}: use a direct lint level in [lints.clippy]"
                ));
            }
        }
    }
    Ok(out)
}

fn compare_denies(
    expected: &BTreeSet<Key>,
    actual: &BTreeSet<Key>,
    base: Option<&BTreeSet<Key>>,
    members: &BTreeSet<&String>,
) -> Result<(), String> {
    let mut errors = Vec::new();
    for (krate, lint) in expected.difference(actual) {
        errors.push(format!(
            "{krate} {lint}: {TABLE} says deny, but Cargo.toml does not deny it"
        ));
    }
    for (krate, lint) in actual.difference(expected) {
        errors.push(format!(
            "{krate} {lint}: Cargo.toml denies it, but {TABLE} has no deny row"
        ));
    }
    if let Some(base) = base {
        for (krate, lint) in base
            .difference(expected)
            .filter(|(krate, _)| members.contains(krate))
        {
            errors.push(format!("{krate} {lint}: base denies it; removing the declaration and ledger row together is not allowed"));
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors.join("\n"))
    }
}

fn compare(current: &Ledger, measured: &Ledger, base: Option<&Ledger>) -> Result<(), String> {
    let mut errors = Vec::new();
    for ((krate, lint), live) in measured {
        let key = (krate.clone(), lint.clone());
        match current.get(&key) {
            Some(n) if n == live => {}
            Some(n) => errors.push(format!(
                "{krate} {lint}: branch records {n}, measured {live}"
            )),
            None => errors.push(format!(
                "{krate} {lint}: missing branch row (measured {live})"
            )),
        }
        if let Some(old) = base.and_then(|b| b.get(&key))
            && live > old
        {
            errors.push(format!("{krate} {lint}: measured {live} exceeds base {old}; updating the branch row does not raise the limit"));
        }
    }
    for (krate, lint) in current.keys().filter(|key| !measured.contains_key(*key)) {
        errors.push(format!(
            "{krate} {lint}: branch row has no matching workspace member"
        ));
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors.join("\n"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    const ROWS: &str = "crate\tlint\tsites\nreader\tclippy::expect_used\t";

    fn row(n: usize) -> Ledger {
        ledger(&format!("{ROWS}{n}"), "test")
            .unwrap_or_else(|why| panic!("{why}"))
            .counts
    }

    #[test]
    fn lower_is_allowed_only_if_the_branch_row_follows() {
        assert!(compare(&row(1), &row(1), Some(&row(2))).is_ok());
        assert!(compare(&row(2), &row(1), Some(&row(2))).is_err());
    }

    #[test]
    fn increasing_the_branch_row_does_not_raise_the_base() {
        assert!(compare(&row(3), &row(3), Some(&row(2))).is_err());
    }

    fn git(dir: &Path, args: &[&str]) {
        let out = Command::new("git")
            .args(args)
            .current_dir(dir)
            .output()
            .unwrap_or_else(|e| panic!("git {args:?}: {e}"));
        assert!(
            out.status.success(),
            "git {args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    fn temp_repo(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("lint-ratchet-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("temp dir");
        git(&dir, &["init", "-q"]);
        git(&dir, &["config", "user.email", "test@example.invalid"]);
        git(&dir, &["config", "user.name", "test"]);
        dir
    }

    fn commit(dir: &Path, message: &str) -> String {
        git(dir, &["add", "-A"]);
        git(dir, &["commit", "-q", "-m", message]);
        let out = Command::new("git")
            .args(["rev-parse", "HEAD"])
            .current_dir(dir)
            .output()
            .expect("rev-parse");
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    }

    #[test]
    fn a_branch_that_deletes_the_table_is_refused() {
        let dir = temp_repo("deletes");
        std::fs::create_dir_all(dir.join("gates")).expect("gates");
        std::fs::write(dir.join(TABLE), format!("{ROWS}1")).expect("write");
        let with_the_table = commit(&dir, "with the table");
        std::fs::remove_file(dir.join(TABLE)).expect("remove");
        commit(&dir, "without the table");

        // The table is gone from the tree: the live counts cannot be read, so the
        // gate fails before it can compare anything.
        assert!(
            Policy::load(&dir, None).is_err(),
            "a tree with no table must not load"
        );
        // And a branch that deletes the table is `D`, not `A`: it does not get the
        // "the base has no table" allowance.
        assert_eq!(
            adds_the_table(&dir, &with_the_table).unwrap(),
            false,
            "a deletion is not an addition"
        );
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn a_branch_that_adds_the_table_is_the_only_base_without_one_allowed() {
        let dir = temp_repo("adds");
        std::fs::write(dir.join("README"), "base").expect("write");
        let base = commit(&dir, "base without the table");
        std::fs::create_dir_all(dir.join("gates")).expect("gates");
        std::fs::write(dir.join(TABLE), format!("{ROWS}1")).expect("write");
        commit(&dir, "adds the table");
        assert_eq!(adds_the_table(&dir, &base).unwrap(), true);

        // A base that never had the table, on a branch that does not add it either,
        // is refused: the file is on disk but not in the branch.
        let second = temp_repo("stray");
        std::fs::write(second.join("README"), "base").expect("write");
        let stray_base = commit(&second, "base");
        std::fs::create_dir_all(second.join("gates")).expect("gates");
        std::fs::write(second.join(TABLE), format!("{ROWS}1")).expect("write");
        assert_eq!(adds_the_table(&second, &stray_base).unwrap(), false);
        std::fs::remove_dir_all(&dir).ok();
        std::fs::remove_dir_all(&second).ok();
    }

    #[test]
    fn dash_duplicate_and_missing_rows_are_refused() {
        assert!(ledger(&format!("{ROWS}-"), "test").is_err());
        assert!(ledger(&format!("{ROWS}1\nreader\tclippy::expect_used\t1"), "test").is_err());
        assert!(compare(&Ledger::new(), &row(1), Some(&row(2))).is_err());
    }
}
