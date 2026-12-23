//! `provenance`: the three lines an entry carries about where it came from.
//!
//! The library entered the tree in one commit, so nothing records how long a proof took to
//! find, and the `steps=` a state line carries is the cost on *today's* library. Those are
//! two different numbers, and without the second one written down the first one silently
//! becomes a today number - which is what happened to every entry older than this tool.
//!
//! Three lines go after `state:`, and each one is measured, never typed:
//!
//! ```text
//! born: <short sha> <date>
//! cost_at_birth: steps=<n> aux=<n> witness=<n>
//! lib: entries=<n> hash=<first 12 hex of the library's sha256 at birth>
//! ```
//!
//! `born` is the last commit that changed the entry, read from git: the commit whose diff
//! first added the `=== name` line when the entry has not changed since, and the fix when it
//! has. The birth moves with the entry, because the line's claim is that the entry **as it
//! reads now** builds at that commit. A birth fixed at the first commit that added the name
//! would make an entry added broken impossible to repair - the check would forbid the repair
//! instead of the lie.
//! `cost_at_birth` is the entry measured **as it was in that commit**, by taking the
//! library file from that commit and running the entry's script. `lib` is the size and the
//! digest of that same file, so the denominator travels with the cost: the return on a
//! proof is `steps_at_birth / lib.entries`, and a numerator without its denominator is not
//! a measurement.
//!
//! Two things this tool does not write, because it cannot measure them:
//!
//! - `kind: target | support` is the author's intent. Nothing in the tree derives it, so a
//!   tool that filled it in would be inventing a fact about why a proof exists, and 654 lines
//!   of `kind: unrecorded` would be padding in a file that is otherwise measured. The tool
//!   prints the count instead: an entry with no `kind:` is one nobody has classified.
//! - `search: nodes= attempts= failed=` needs the search that found the proof to count its
//!   own nodes. No search program writes entries in this tree - they are written by hand -
//!   so there is no counter to read, and a number here would be a guess with a field name.
//!
//! `--check` measures only the entries whose text changed against a base revision, so its
//! cost is the size of the change and not the size of the library: a pull request that
//! touches one proof pays for one proof. It fails when a changed entry's `born:`,
//! `cost_at_birth:` or `lib:` line is not what the measurement says, and it fails for any
//! entry whose `born:` names a commit this repository no longer has, because a rewritten
//! history leaves every one of them pointing at nothing. `provenance` with no argument is
//! still the full measurement, and `--write` is still how the file is regenerated.
//!
//! `--write --base <rev>` regenerates only the entries the change touched, at the cost of the
//! change. It cannot vouch for the rest, so it does not pretend to: every entry's `lib:` line
//! is checked against the library at the commit the entry was born in, which is one `git show`
//! per distinct birth and no interpreter run at all. An entry whose proof moved under a line
//! nobody touched fails here instead of waiting for the next full measurement.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

/// The library file, from the repository root.
const LIBRARY: &str = "crates/burhan/library.proofs";

/// What one entry's birth says about it.
struct Birth {
    sha: String,
    date: String,
    steps: usize,
    aux: usize,
    witness: usize,
    entries: usize,
    hash: String,
}

fn git(root: &Path, args: &[&str]) -> Result<String, String> {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .output()
        .map_err(|e| format!("git {}: {e}", args.join(" ")))?;
    if !out.status.success() {
        return Err(format!(
            "git {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).to_string())
}

/// The commit that first added `=== <name>` to the library, newest first from git and then
/// taken from the end: `-S` reports every commit where the count of the string changed, and
/// the first of those in `git log` order is the most recent.
fn birth_commit(root: &Path, name: &str) -> Result<Option<(String, String)>, String> {
    let now = std::fs::read_to_string(root.join(LIBRARY))
        .map_err(|e| format!("{LIBRARY}: {e}"))?;
    let current = match entry_in(&now, name) {
        Some(entry) => entry,
        None => return Ok(None),
    };
    let needle = format!("=== {name}");
    // The commit that first added the line bounds the walk: nothing older can carry the entry,
    // so the scan stops there instead of reading every commit the library ever had.
    let added = git(root, &["log", "--format=%H", "-S", &needle, "--", LIBRARY])?;
    let oldest = added.lines().last().unwrap_or("").trim().to_string();
    if oldest.is_empty() {
        return Ok(None);
    }
    let log = git(root, &["log", "--format=%H %ad", "--date=short", "--", LIBRARY])?;
    // Newest first, and the birth is where the text changes: the newer of the first pair of
    // neighbours that disagree is the commit that produced the text the entry carries now.
    let mut newer: Option<(String, String, String)> = None;
    for line in log.lines() {
        let mut parts = line.split_whitespace();
        let sha = parts.next().unwrap_or("");
        let date = parts.next().unwrap_or("");
        if sha.is_empty() {
            continue;
        }
        let text = entry_in(&library_at(root, sha)?, name).unwrap_or_default();
        if let Some((nsha, ndate, ntext)) = &newer {
            if *ntext != text {
                return Ok(Some((nsha.clone(), ndate.clone())));
            }
        }
        let at_oldest = sha == oldest;
        newer = Some((sha.to_string(), date.to_string(), text));
        if at_oldest {
            break;
        }
    }
    let _ = current;
    Ok(newer.map(|(sha, date, _)| (sha, date)))
}

/// The library file as it was in a commit.
fn library_at(root: &Path, sha: &str) -> Result<String, String> {
    git(root, &["show", &format!("{sha}:{LIBRARY}")])
}

/// The text of one entry in a library: from its `=== name` line to the next entry.
fn entry_in(library: &str, name: &str) -> Option<String> {
    let start = library.split("=== ").find(|e| {
        e.starts_with(name)
            && e[name.len()..].starts_with('\n') || e.starts_with(&format!("{name}\r\n"))
    })?;
    Some(start.to_string())
}

/// The script of an entry: its body without the header lines the interpreter never sees.
fn script_of(entry: &str) -> String {
    entry
        .lines()
        .skip(1)
        .filter(|l| {
            !l.starts_with("source: ")
                && !l.starts_with("state: ")
                && !l.starts_with("why: ")
                && !l.starts_with("layer: ")
                && !l.starts_with("born: ")
                && !l.starts_with("cost_at_birth: ")
                && !l.starts_with("lib: ")
                && !l.starts_with("kind: ")
                && !l.starts_with("search: ")
                && !l.starts_with("recost: ")
        })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n"
}

fn count_entries(library: &str) -> usize {
    library.lines().filter(|l| l.starts_with("=== ")).count()
}

/// [`count_entries`] over bytes, so a blob read for its hash is not decoded first.
fn count_entries_bytes(library: &[u8]) -> usize {
    library.split(|b| *b == b'\n').filter(|l| l.starts_with(b"=== ")).count()
}

fn hex12(bytes: &[u8]) -> String {
    rutrix_hash::sha2::sha256(bytes).iter().take(6).map(|b| format!("{b:02x}")).collect()
}

/// Measure the entry as it was at its birth commit.
fn measure_at_birth(root: &Path, name: &str, sha: &str) -> Result<(usize, usize, usize, usize, String), String> {
    let library = library_at(root, sha)?;
    let entry = entry_in(&library, name).ok_or_else(|| format!("{name}: not in the library at {sha}"))?;
    let script = script_of(&entry);
    let env = if burhan::library::layer_on(name) {
        burhan::kernel::Env::nat_with_layer()
    } else {
        burhan::kernel::Env::nat()
    };
    let theorem = burhan::kernel::run_script(&env, &script)
        .map_err(|e| format!("{name}: the entry at {sha} does not build: {e}"))?;
    let measured = theorem.measure_line();
    let number = |key: &str| -> Option<usize> {
        measured.split_whitespace().find_map(|w| w.strip_prefix(key).and_then(|v| v.parse().ok()))
    };
    let (Some(steps), Some(aux), Some(witness)) =
        (number("kernel_steps="), number("aux_vars="), number("witness_vars="))
    else {
        return Err(format!("{name}: the measurement `{measured}` at {sha} is not three numbers"));
    };
    Ok((steps, aux, witness, count_entries(&library), hex12(library.as_bytes())))
}

/// `provenance [--write | --check [--base <rev>]]`.
///
/// The argument parsing lives here and not in `main.rs` because the wiring gate reads the
/// dispatch from the one-line `Some("name") => std::process::exit(module::run(...))` shape,
/// and an arm spread over a block reads as a subcommand that does not exist.
pub fn run(root: &Path, args: &[String]) -> i32 {
    let check = args.iter().any(|a| a == "--check");
    let write = args.iter().any(|a| a == "--write");
    let base = args
        .iter()
        .position(|a| a == "--base")
        .and_then(|i| args.get(i + 1))
        .cloned()
        .unwrap_or_else(|| "origin/main".to_string());
    // A base that is empty or all zeros is an event that carries none, and the workflow
    // prints SKIPPED for it before reaching here. Reaching here with one is a mistake, and a
    // comparison against nothing is the green line this check exists to stop.
    if check && (base.is_empty() || base.chars().all(|c| c == '0')) {
        eprintln!("provenance: --check needs a base revision, and `{base}` is none: pass --base <rev>");
        return 2;
    }
    if check && write {
        eprintln!("provenance: --check measures what changed; --write regenerates the file. One or the other");
        return 2;
    }
    if check {
        check_entry(root, &base)
    } else {
        // `--check` has a base it can default to, because a comparison against `origin/main`
        // is the same comparison a pull request makes. `--write` has no such default: writing
        // only the changed entries when the caller asked for all of them would leave the rest
        // of the file unmeasured and call it regenerated.
        let explicit = args.iter().position(|a| a == "--base").and_then(|i| args.get(i + 1)).cloned();
        measure(root, write, explicit.as_deref())
    }
}

/// Every entry in a library, by name, as the text between its `=== name` line and the next.
fn entries(library: &str) -> BTreeMap<String, String> {
    let mut out: BTreeMap<String, String> = BTreeMap::new();
    let mut current: Option<(String, String)> = None;
    for line in library.lines() {
        if let Some(rest) = line.strip_prefix("=== ") {
            if let Some((name, body)) = current.take() {
                out.insert(name, body);
            }
            current = Some((rest.trim().to_string(), String::new()));
        } else if let Some((_, body)) = current.as_mut() {
            body.push_str(line);
            body.push('\n');
        }
    }
    if let Some((name, body)) = current.take() {
        out.insert(name, body);
    }
    out
}

/// The three lines an entry should carry, exactly as `--write` would write them.
fn expected(b: &Birth) -> [String; 3] {
    [
        format!("born: {} {}", &b.sha[..12.min(b.sha.len())], b.date),
        format!("cost_at_birth: steps={} aux={} witness={}", b.steps, b.aux, b.witness),
        format!("lib: entries={} hash={}", b.entries, b.hash),
    ]
}

/// Measure the entries that changed against `base`, and refuse a line that does not match.
///
/// Only a changed entry is measured: the cost of the check is the size of the change, not
/// the size of the library. Every `born:` in the file is still held to one cheap question -
/// does this commit exist - because a rebase rewrites the shas under every line at once, and
/// a `born:` that names nothing is the lie this field exists to prevent.
fn check_entry(root: &Path, base: &str) -> i32 {
    let text = match std::fs::read_to_string(root.join(LIBRARY)) {
        Ok(text) => text,
        Err(e) => {
            eprintln!("provenance: {LIBRARY}: {e}");
            return 1;
        }
    };
    let base_text = match git(root, &["show", &format!("{base}:{LIBRARY}")]) {
        Ok(text) => text,
        Err(e) => {
            eprintln!("provenance: {base}: {e}");
            return 1;
        }
    };
    let now = entries(&text);
    let before = entries(&base_text);
    let mut problems: Vec<String> = Vec::new();
    // A sha this repository does not have cannot date anything. One `cat-file` for all of
    // them: 654 lookups in one process, and no measurement.
    let mut born: BTreeMap<String, String> = BTreeMap::new();
    for (name, body) in &now {
        if let Some(line) = body.lines().find(|l| l.starts_with("born: ")) {
            let sha = line.trim_start_matches("born: ").split_whitespace().next().unwrap_or("");
            born.insert(name.clone(), sha.to_string());
        }
    }
    let shas: Vec<&str> = born.values().map(|s| s.as_str()).filter(|s| !s.is_empty()).collect();
    if !shas.is_empty() {
        let input = format!("{}\n", shas.join("\n"));
        let mut child = match Command::new("git")
            .args(["cat-file", "--batch-check=%(objectname)"])
            .current_dir(root)
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
        {
            Ok(child) => child,
            Err(e) => {
                eprintln!("provenance: git cat-file: {e}");
                return 1;
            }
        };
        use std::io::Write;
        if let Some(stdin) = child.stdin.as_mut() {
            if let Err(e) = stdin.write_all(input.as_bytes()) {
                eprintln!("provenance: git cat-file: {e}");
                return 1;
            }
        }
        let out = match child.wait_with_output() {
            Ok(out) => out,
            Err(e) => {
                eprintln!("provenance: git cat-file: {e}");
                return 1;
            }
        };
        // `cat-file --batch-check` answers one line per input, in the order it read them.
        let answers: Vec<String> =
            String::from_utf8_lossy(&out.stdout).lines().map(|l| l.trim().to_string()).collect();
        let present: BTreeMap<&str, bool> = shas
            .iter()
            .zip(answers.iter())
            .map(|(sha, answer)| (*sha, !answer.ends_with(" missing") && !answer.is_empty()))
            .collect();
        for (name, sha) in &born {
            if !present.get(sha.as_str()).copied().unwrap_or(false) {
                problems.push(format!("{name}: born {sha} is not a commit in this repository"));
            }
        }
    }
    let changed: Vec<&String> = now
        .iter()
        .filter(|(name, body)| before.get(*name) != Some(*body))
        .map(|(name, _)| name)
        .collect();
    let mut measured = 0;
    let mut births: BTreeMap<String, Birth> = BTreeMap::new();
    for name in &changed {
        let Ok(Some((sha, date))) = birth_commit(root, name) else {
            problems.push(format!("{name}: no commit adds this entry, so it has no birth"));
            continue;
        };
        match measure_at_birth(root, name, &sha) {
            Ok((steps, aux, witness, count, hash)) => {
                measured += 1;
                let b = Birth { sha, date, steps, aux, witness, entries: count, hash };
                births.insert((*name).clone(), Birth { sha: b.sha.clone(), date: b.date.clone(), steps, aux, witness, entries: count, hash: b.hash.clone() });
                let want = expected(&b);
                let body = now.get(*name).cloned().unwrap_or_default();
                for line in want.iter() {
                    let field = line.split(':').next().unwrap_or("");
                    let have = body
                        .lines()
                        .find(|l| l.starts_with(&format!("{field}: ")))
                        .map(|l| l.trim_end().to_string());
                    match have {
                        Some(have) if &have == line => {}
                        Some(have) => problems.push(format!("{name}: {have} | measured {line}")),
                        None => problems.push(format!("{name}: {line} is missing")),
                    }
                }
            }
            Err(e) => problems.push(e),
        }
    }
    // The entries the change touched are measured at their birth. The rest are covered by the
    // one field that needs no interpreter: the `lib:` line against the library at the birth.
    // Without this, a proof that moved under a line nobody touched is invisible to every pull
    // request, because `--check` only ever looked at what changed.
    let lib_problems = verify_lib_lines(root, &text, &births);
    let lib_wrong = lib_problems.len();
    problems.extend(lib_problems);
    println!(
        "provenance: {} entries, {} changed against {base}, {measured} measured, {lib_wrong} lib \
         line(s) wrong, {} wrong",
        now.len(),
        changed.len(),
        problems.len()
    );
    if problems.is_empty() {
        return 0;
    }
    for p in problems.iter().take(20) {
        eprintln!("provenance: {p}");
    }
    if problems.len() > 20 {
        eprintln!("provenance: and {} more", problems.len() - 20);
    }
    1
}

/// Every entry's `lib:` line against the library at the commit it was born in.
///
/// The line records the size and the hash of the library at that moment, so checking it needs
/// one `git show` per distinct birth and no interpreter run. A proof that changed under a line
/// nobody touched moves the hash of every commit after it, and this is where that shows up.
/// Every `<rev>:<library>` the entries name, read in one `git cat-file --batch`.
///
/// One process and one round trip per object instead of one `git show` per entry: 653 entries
/// with 653 different birth commits cost 653 `git show` forks the other way, and that is what
/// made the sweep a minute.
fn libraries_at(root: &Path, specs: &[String]) -> Result<BTreeMap<String, Vec<u8>>, String> {
    use std::io::{BufRead, BufReader, Read, Write};
    use std::process::Stdio;
    let mut child = Command::new("git")
        .args(["cat-file", "--batch"])
        .current_dir(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("git cat-file: {e}"))?;
    {
        let stdin = child.stdin.as_mut().ok_or("git cat-file: no stdin")?;
        let mut input = String::new();
        for spec in specs {
            input.push_str(spec);
            input.push('\n');
        }
        // The requests are smaller than a pipe buffer, so writing them all before reading is
        // not a deadlock: git cannot fill its own stdout until it has read them.
        stdin.write_all(input.as_bytes()).map_err(|e| format!("git cat-file: {e}"))?;
    }
    let out = child.wait_with_output().map_err(|e| format!("git cat-file: {e}"))?;
    let mut reader = BufReader::new(&out.stdout[..]);
    let mut blobs: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    for spec in specs {
        let mut header = String::new();
        reader.read_line(&mut header).map_err(|e| format!("git cat-file: {e}"))?;
        if header.ends_with(" missing\n") || header.is_empty() {
            continue;
        }
        let size: usize = header
            .split_whitespace()
            .nth(2)
            .and_then(|v| v.parse().ok())
            .ok_or_else(|| format!("git cat-file: `{}` is not a header", header.trim()))?;
        let mut buf = vec![0u8; size + 1];
        reader.read_exact(&mut buf).map_err(|e| format!("git cat-file: {e}"))?;
        buf.truncate(size);
        // Bytes, not a String: the two things read out of this blob are a line count and a
        // hash, and neither needs a copy of the file.
        blobs.insert(spec.clone(), buf);
    }
    Ok(blobs)
}

fn verify_lib_lines(
    root: &Path,
    text: &str,
    measured: &BTreeMap<String, Birth>,
) -> Vec<String> {
    let mut declared: Vec<(String, String, String)> = Vec::new();
    let mut current = String::new();
    let mut born: Option<String> = None;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("=== ") {
            current = rest.trim().to_string();
            born = None;
        } else if let Some(rest) = line.strip_prefix("born: ") {
            born = rest.split_whitespace().next().map(|s| s.to_string());
        } else if let Some(rest) = line.strip_prefix("lib: ") {
            // AN ENTRY THIS RUN MEASURED IS NOT CHECKED HERE, because its three lines are about
            // to be rewritten from that measurement: comparing the line that is about to go with
            // the library it is about to be replaced by refuses every entry whose `born:` was
            // wrong, and a wrong `born:` is the one thing this run exists to fix. The sweep's
            // job is the entries this run did NOT measure, and that is what the comment below
            // always said it was for.
            if measured.contains_key(&current) {
                continue;
            }
            if let Some(sha) = &born {
                declared.push((current.clone(), sha.clone(), rest.trim().to_string()));
            }
        }
    }
    let mut specs: Vec<String> = Vec::new();
    for (_, sha, _) in &declared {
        let spec = format!("{sha}:{LIBRARY}");
        if !specs.contains(&spec) {
            specs.push(spec);
        }
    }
    let blobs = match libraries_at(root, &specs) {
        Ok(blobs) => blobs,
        Err(e) => return vec![e],
    };
    let mut problems = Vec::new();
    for (name, sha, have) in declared {
        let spec = format!("{sha}:{LIBRARY}");
        let Some(library) = blobs.get(&spec) else {
            problems.push(format!("{name}: the library at {sha} is not in this repository"));
            continue;
        };
        // `have` is the text after `lib: `, so the comparison is built the same way.
        let want = format!("entries={} hash={}", count_entries_bytes(library), hex12(library));
        if want != have {
            problems.push(format!("{name}: {have} | the library at {sha} says {want}"));
        }
    }
    problems
}

fn measure(root: &Path, write: bool, base: Option<&str>) -> i32 {
    let text = match std::fs::read_to_string(root.join(LIBRARY)) {
        Ok(text) => text,
        Err(e) => {
            eprintln!("provenance: {LIBRARY}: {e}");
            return 1;
        }
    };
    let names: Vec<String> = text
        .lines()
        .filter_map(|l| l.strip_prefix("=== ").map(|n| n.trim().to_string()))
        .collect();
    // Which entries already declare their `kind`. Nothing derives it, so an entry without
    // one says `unrecorded`: the field is not known, and a tool that guessed would put a
    // fact about why a proof exists into a file that is otherwise measured.
    let mut kind: BTreeMap<String, Option<String>> = BTreeMap::new();
    {
        let mut current = String::new();
        for line in text.lines() {
            if let Some(rest) = line.strip_prefix("=== ") {
                current = rest.trim().to_string();
                kind.insert(current.clone(), None);
            } else if let Some(value) = line.strip_prefix("kind: ") {
                if !current.is_empty() {
                    kind.insert(current.clone(), Some(value.trim().to_string()));
                }
            }
        }
    }
    // `kind: unrecorded` is the honest value for an entry whose author never said which of
    // the two it is, so an entry that already says it is counted, not silently passed.
    let unrecorded = |name: &str| match kind.get(name) {
        None | Some(None) => true,
        Some(Some(value)) => value == "unrecorded",
    };
    // With a base, only the entries whose text changed are measured: that is the cost of the
    // change, and the `lib:` sweep below is what covers the rest.
    let changed: Option<Vec<String>> = match base {
        Some(rev) => match git(root, &["show", &format!("{rev}:{LIBRARY}")]) {
            Ok(base_text) => {
                let before = entries(&base_text);
                let now = entries(&text);
                Some(
                    now.iter()
                        .filter(|(name, body)| before.get(*name) != Some(*body))
                        .map(|(name, _)| name.clone())
                        .collect(),
                )
            }
            Err(e) => {
                eprintln!("provenance: {rev}: {e}");
                return 1;
            }
        },
        None => None,
    };
    let mut births: BTreeMap<String, Birth> = BTreeMap::new();
    let mut failed = 0;
    for name in &names {
        if let Some(changed) = &changed {
            if !changed.contains(name) {
                continue;
            }
        }
        match birth_commit(root, name) {
            Ok(Some((sha, date))) => match measure_at_birth(root, name, &sha) {
                Ok((steps, aux, witness, entries, hash)) => {
                    births.insert(name.clone(), Birth { sha, date, steps, aux, witness, entries, hash });
                }
                Err(e) => {
                    eprintln!("provenance: {e}");
                    failed += 1;
                }
            },
            Ok(None) => {
                eprintln!("provenance: {name}: no commit adds this entry, so it has no birth");
                failed += 1;
            }
            Err(e) => {
                eprintln!("provenance: {e}");
                failed += 1;
            }
        }
    }
    match &changed {
        Some(c) => println!(
            "provenance: {} entries, {} changed against {}, {} with a birth measured",
            names.len(),
            c.len(),
            base.unwrap_or(""),
            births.len()
        ),
        None => println!("provenance: {} entries, {} with a birth measured", names.len(), births.len()),
    }
    // The `lib:` line is the one field that does not need the interpreter: the library at the
    // entry's birth commit either hashes to what the line says or it does not. That is what
    // makes a partial write safe - it covers every entry, including the ones this run did not
    // measure.
    let lib_problems = verify_lib_lines(root, &text, &births);
    println!(
        "provenance: lib lines checked against their birth commits: {} disagree",
        lib_problems.len()
    );
    if !write {
        for (name, b) in births.iter().take(5) {
            println!(
                "{name}: born {} {} cost_at_birth steps={} aux={} witness={} lib entries={} hash={}",
                b.sha, b.date, b.steps, b.aux, b.witness, b.entries, b.hash
            );
        }
        println!("provenance: nothing written (pass --write)");
        return if failed > 0 { 1 } else { 0 };
    }
    if failed > 0 {
        eprintln!("provenance: {failed} entries have no measurement, so nothing is written");
        return 1;
    }
    if !lib_problems.is_empty() {
        for p in lib_problems.iter().take(20) {
            eprintln!("provenance: {p}");
        }
        if lib_problems.len() > 20 {
            eprintln!("provenance: and {} more", lib_problems.len() - 20);
        }
        eprintln!(
            "provenance: {} entries whose proof does not hash to their `lib:` line, so nothing is written",
            lib_problems.len()
        );
        return 1;
    }
    // The lines an entry already carries, by name. A `state:` line comes before them, so they
    // cannot be collected as the writer walks the file: an entry this run did not measure has
    // to find its own three lines already here.
    let mut existing: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut current = String::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("=== ") {
            current = rest.trim().to_string();
            existing.entry(current.clone()).or_default();
        } else if line.starts_with("born: ")
            || line.starts_with("cost_at_birth: ")
            || line.starts_with("lib: ")
        {
            existing.entry(current.clone()).or_default().push(line.to_string());
        }
    }
    let mut out = String::with_capacity(text.len() + names.len() * 120);
    let mut name = String::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("=== ") {
            name = rest.trim().to_string();
            out.push_str(line);
            out.push('\n');
            continue;
        }
        // The three measured lines are regenerated below. `kind: unrecorded` is too, but a
        // `kind:` an author wrote is not ours to drop: it is the one value here the tool
        // cannot derive, so it is kept exactly as written.
        if line.starts_with("born: ")
            || line.starts_with("cost_at_birth: ")
            || line.starts_with("lib: ")
        {
            // Rewritten at the `state:` line above them, from the measurement or from `existing`.
            continue;
        }
        if line.trim_end() == "kind: unrecorded" {
            continue;
        }
        out.push_str(line);
        out.push('\n');
        if line.starts_with("state: ") {
            match births.get(&name) {
                Some(b) => {
                    for l in expected(b) {
                        out.push_str(&l);
                        out.push('\n');
                    }
                }
                None => {
                    if let Some(lines) = existing.get(&name) {
                        for l in lines {
                            out.push_str(l);
                            out.push('\n');
                        }
                    }
                }
            }
        }
    }
    if let Err(e) = std::fs::write(root.join(LIBRARY), out) {
        eprintln!("provenance: {LIBRARY}: {e}");
        return 1;
    }
    let still = names.iter().filter(|n| unrecorded(n)).count();
    println!(
        "provenance: {} entries written; {still} of {} say `kind: unrecorded`",
        births.len(),
        names.len()
    );
    0
}
