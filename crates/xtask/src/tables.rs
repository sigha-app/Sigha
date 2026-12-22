//! `cargo xtask tables --check`: every check that reads the tree against a
//! committed list, in one command.
//!
//! Seven checks have the same shape: walk the tree, compare what they found with a
//! file in git, and refuse a disagreement in both directions. They are `laws`
//! (the source-shape lists), `probes` (the probe rows, and the tree they name),
//! `fixtures` (a declared format and its sample), `checks-wired` (a check and the
//! workflow that runs it), `lanes` (the generated lane page) and `generated` (a
//! file that is a function of the tree, and must not be in it).
//!
//! The seventh is `library-page --check`: it runs every entry in the library and
//! refuses one that does not build, one whose stated steps disagree with its proof,
//! and one that no area claims. The page itself is written to `target/docs/` and not
//! committed, for the reason `generated` gives, so what is guarded is the generator
//! rather than a copy of its output. Measured on 18 December 2026 on `dfbe88df`: it
//! costs 12.2 s, and it is here rather than in a step of its own because a page the
//! owner reads is worth a guard on every pull request.
//!
//! This is a step, not an aggregate. It keeps no per-tree record, resumes
//! nothing, narrows nothing and refuses nothing: each command is still reachable
//! on its own, still prints its own lines under its own name, and still exits
//! with its own code. What it removes is six invocations in a workflow step and a
//! step summary maintained beside them. The verdict line per check is written to
//! `$GITHUB_STEP_SUMMARY` when that is set, so a red check names itself in the
//! run's summary the way a red step used to.
//!
//! They are one command because they cost the same order of time and were
//! already paying it one after another in one step. Measured on one core on
//! 12 December 2026, on `27bf695`: laws 18.0 s, matrix 3.4 s, fixtures 2.3 s,
//! checks-wired 0.9 s, lanes 0.9 s, generated 0.8 s. The checks that cost
//! minutes - `mutate`, `fuzz`, `harness-checks`, `warnings` - are not here and
//! stay commands of their own, because a step that waits on them is a step
//! nobody reads.

const CHECKS: [(&str, &str); 11] = [
    ("laws", "the source-shape lists under gates/laws/"),
    ("probes", "the probe rows, and the tree they name"),
    ("fixtures", "every declared format has a real fixture"),
    ("checks-wired", "every --check a workflow runs, or the reason it does not"),
    ("lanes", "the generated lane page is well formed"),
    ("generated", "the files a function of the tree are absent from it"),
    ("library-page", "every entry in the library is classified and its cost measured"),
    ("entry-headers", "every entry has one header and one state line, and no state line is headless"),
    ("inventory", "the definition table in docs/INVENTORY.md is what the library says today"),
    ("no-scripts", "the tree is Rust, and a scripting language is a file somebody has to run"),
    ("citations", "the count docs/INVENTORY.md quotes is the count the library gives"),
];

/// The checks that guard something the others cannot see.
///
/// `entry-headers` compares `proved` with the entries that close on the twenty-four,
/// so an entry that closes on a layer rule is not counted there: the only gate that
/// runs it is `library-page`, and an entry whose steps do not build is red there.
/// Dropping `library-page` from this list would leave every layered entry unguarded
/// while `tables` still reported all ok, so its absence is a failure and not a
/// smaller list.
const REQUIRED: [&str; 1] = ["library-page"];

const USAGE: &str = "usage: cargo xtask tables --check";

pub fn run(args: &[String]) -> i32 {
    let mut check = false;
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--check" => check = true,
            "--help" | "-h" => {
                eprintln!("{USAGE}");
                return 2;
            }
            other => {
                eprintln!("tables: unknown argument `{other}`");
                eprintln!("{USAGE}");
                return 2;
            }
        }
    }
    if !check {
        eprintln!("tables: --check is the only mode; {USAGE}");
        return 2;
    }

    for name in REQUIRED {
        if !CHECKS.iter().any(|(n, _)| *n == name) {
            eprintln!(
                "tables: `{name}` is not among the checks, and it is the only gate that runs a \
                 layered entry: `entry-headers` counts those entries out of `proved`"
            );
            return 1;
        }
    }
    let mut red: Vec<&str> = Vec::new();
    let mut verdicts: Vec<String> = Vec::new();
    for (name, what) in CHECKS {
        println!("tables: {name}: {what}");
        let code = match name {
            "laws" => crate::laws::run(&["--check".to_string()]),
            "probes" => crate::probes::run(&["--check".to_string()]),
            "fixtures" => crate::fixtures::run(&["--check".to_string()]),
            "checks-wired" => crate::wiring::run(&["--check".to_string()]),
            "citations" => crate::citations::run(&["--check".to_string()]),
            "lanes" => crate::lanes::run(&["--check".to_string()]),
            "generated" => crate::generated::run(&["--check".to_string()]),
            "library-page" => crate::library_page::run(&["--check".to_string()]),
            "entry-headers" => entry_headers(),
            "no-scripts" => no_scripts(),
            "inventory" => inventory(),
            other => {
                eprintln!("tables: `{other}` is in the list and has no command");
                return 2;
            }
        };
        if code == 0 {
            println!("tables: {name}: ok");
            verdicts.push(format!("- {name}: ok - {what}"));
        } else {
            println!("tables: {name}: red (exit {code})");
            verdicts.push(format!("- {name}: **red** (exit {code}) - {what}"));
            red.push(name);
        }
    }

    if red.is_empty() {
        println!("tables: {} checks, all ok", CHECKS.len());
    } else {
        println!(
            "tables: {} checks, {} red: {}",
            CHECKS.len(),
            red.len(),
            red.join(", ")
        );
    }
    summary(&verdicts);
    if red.is_empty() { 0 } else { 1 }
}

/// The verdict lines, in the run's summary when there is one.
///
/// The step this command replaced was read from the job summary, where a red
/// step named itself without anybody opening its log. A command that runs six
/// checks would lose that, so it writes the same lines to the same place. A file
/// it cannot write is not a failure of the check: the lines were printed above.
pub(crate) fn summary(verdicts: &[String]) {
    let Ok(path) = std::env::var("GITHUB_STEP_SUMMARY") else {
        return;
    };
    if path.is_empty() {
        return;
    }
    let mut text = String::from("### the tables\n\n");
    for line in verdicts {
        text.push_str(line);
        text.push('\n');
    }
    if let Ok(mut file) = std::fs::OpenOptions::new().create(true).append(true).open(&path) {
        use std::io::Write;
        let _ = file.write_all(text.as_bytes());
    }
}

/// One header, one state line, per entry, and one count line that says how many.
///
/// A merge that splices entries can leave a `state:` line under a header that
/// already had one: the probe gate reads the entry through its header and closes
/// it, and the trust counter reads `state:` lines and counts the duplicate, so the
/// two disagree in a way neither reports as a failure. This is the check that
/// makes them agree, and it is the one that would have caught the merge that
/// landed `covering_square` with two state lines.
///
/// The count line is the same defect one level up. Every merge that added entries
/// appended its own `# N entries.` instead of replacing the last one, so the header
/// carried `245`, `218` and `212` at once - three true statements about three
/// different trees, and a reader that took the wrong one read a number that was
/// never this file's. Exactly one count line is allowed, and its number has to be
/// the number of headers, the number of state lines and `proved` in
/// `gates/trust.tsv`: four numbers that are one number, checked here rather than
/// trusted from four places.
fn entry_headers() -> i32 {
    const PATH: &str = "crates/burhan/library.proofs";
    const TRUST: &str = "gates/trust.tsv";
    let text = match std::fs::read_to_string(PATH) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("entry-headers: cannot read {PATH}: {e}");
            return 1;
        }
    };
    let mut headers = 0usize;
    let mut states = 0usize;
    // The entries that closed on a rule of `LAYER`. They are entries like any
    // other - one header, one state line - and they are not `proved`: that number
    // is the proofs that close on the twenty-four, and an entry that needed a rule
    // the twenty-four do not hold is a proof the tree has only with the layer on.
    // The count line and the header count still count them, so the four numbers
    // are two numbers: headers = states = count, and proved = closed.
    let mut layered = 0usize;
    let mut headless: Vec<usize> = Vec::new();
    let mut counted: Vec<(usize, Option<usize>)> = Vec::new();
    let mut under_header = false;
    for (n, line) in text.lines().enumerate() {
        if line.starts_with("=== ") {
            headers += 1;
            under_header = true;
        } else if let Some(state) = line.strip_prefix("state: ") {
            states += 1;
            if state.split_whitespace().next() == Some("closed-layer") {
                layered += 1;
            }
            if !under_header {
                headless.push(n + 1);
            }
            under_header = false;
        } else if let Some(rest) = line.strip_prefix("# ")
            && let Some(number) = rest.strip_suffix(" entries.")
        {
            counted.push((n + 1, number.trim().parse::<usize>().ok()));
        }
    }
    let proved = std::fs::read_to_string(TRUST).ok().and_then(|trust| {
        trust
            .lines()
            .find_map(|l| l.strip_prefix("proved\t"))
            .and_then(|rest| rest.split('\t').next())
            .and_then(|number| number.trim().parse::<usize>().ok())
    });
    if !headless.is_empty() {
        for n in &headless {
            eprintln!("entry-headers: line {n} is a `state:` with no `===` header of its own");
        }
    }
    if headers != states {
        eprintln!(
            "entry-headers: {headers} header(s) and {states} state line(s); every entry carries one of each"
        );
    }
    let mut failed = headers != states || !headless.is_empty();
    let stated = match counted.as_slice() {
        [(_line, Some(number))] => Some(*number),
        [(line, None)] => {
            eprintln!("entry-headers: line {line} is a count line whose number is not a number");
            failed = true;
            None
        }
        [] => {
            eprintln!("entry-headers: no `# N entries.` line; the header states no count");
            failed = true;
            None
        }
        many => {
            let where_: Vec<String> = many.iter().map(|(line, _)| line.to_string()).collect();
            eprintln!(
                "entry-headers: {} count lines (lines {}); the header states one count and every merge that added entries replaced it",
                many.len(),
                where_.join(", ")
            );
            failed = true;
            None
        }
    };
    if let Some(stated) = stated {
        if stated != headers || stated != states {
            eprintln!(
                "entry-headers: the header says {stated} entries, there are {headers} header(s) and {states} state line(s)"
            );
            failed = true;
        }
        match proved {
            Some(proved) if proved == stated - layered => {}
            Some(proved) => {
                eprintln!(
                    "entry-headers: the header says {stated} entries, {layered} of them closed on the layer, and `proved` in {TRUST} is {proved}; `proved` counts the entries that close on the twenty-four"
                );
                failed = true;
            }
            None => {
                eprintln!("entry-headers: cannot read `proved` from {TRUST}");
                failed = true;
            }
        }
    }
    if failed {
        return 1;
    }
    println!(
        "entry-headers: {headers} entries, one header, one state line and one count line each, and the count is `proved`"
    );
    0
}

/// `docs/INVENTORY.md` carries the definition table between two markers, and this compares
/// it with what the library says today.
///
/// The page was counted by hand at a named commit and went stale - 606 entries and 106 named
/// definitions against a tree of 628 and 32 - which is why the numbers are printed by
/// `burhan::inventory::table_text` and checked here rather than trusted to a reader.
fn inventory() -> i32 {
    const PATH: &str = "docs/INVENTORY.md";
    const LIBRARY: &str = include_str!("../../burhan/library.proofs");
    const BEGIN: &str = "<!-- inventory:begin -->";
    const END: &str = "<!-- inventory:end -->";
    let text = match std::fs::read_to_string(PATH) {
        Ok(text) => text,
        Err(e) => {
            eprintln!("inventory: cannot read {PATH}: {e}");
            return 1;
        }
    };
    let Some(start) = text.find(BEGIN) else {
        eprintln!("inventory: {PATH} has no `{BEGIN}` marker");
        return 1;
    };
    let Some(stop) = text.find(END) else {
        eprintln!("inventory: {PATH} has no `{END}` marker");
        return 1;
    };
    let have = text[start + BEGIN.len()..stop].trim_matches('\n');
    let want = burhan::inventory::table_text(LIBRARY);
    let want = want.trim_matches('\n');
    if have == want {
        eprintln!("inventory: the definition table is what the library says today");
        return 0;
    }
    let have_lines: Vec<&str> = have.lines().collect();
    let want_lines: Vec<&str> = want.lines().collect();
    let mut shown = 0;
    for i in 0..have_lines.len().max(want_lines.len()) {
        let a = have_lines.get(i).copied().unwrap_or("<missing>");
        let b = want_lines.get(i).copied().unwrap_or("<missing>");
        if a != b {
            eprintln!("inventory: line {} is `{a}` and the library says `{b}`", i + 1);
            shown += 1;
            if shown == 5 {
                break;
            }
        }
    }
    eprintln!("inventory: {PATH} disagrees with the library; run `burhan-index --inventory` and replace the block");
    1
}

/// The tree is Rust, and a script is a file somebody has to run by hand.
///
/// The rule is the owner's and it has been broken three times in one night: the corpus builder was
/// written in Python twice while a Rust version was being written beside it. A rule stated and
/// broken three times needs a check rather than a fourth statement.
///
/// The extensions are the ones an interpreter runs - `.py`, `.sh`, `.js`, `.ts`, `.rb`, `.pl`.
/// Everything else the tree carries is data or a document, and a file that must be one of these
/// goes in `gates/scripts.txt` with the reason, so an exception is a decision somebody wrote down
/// instead of a file nobody noticed.
const SCRIPTS: &str = "gates/scripts.txt";
const SCRIPT_EXTENSIONS: [&str; 6] = ["py", "sh", "js", "ts", "rb", "pl"];

/// Every scripting-language file in the tree, as a path.
fn script_files(root: &std::path::Path) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        for entry in entries.flatten() {
            let path = entry.path();
            let name = entry.file_name().to_string_lossy().to_string();
            if path.is_dir() {
                if name == "target" || name == ".git" {
                    continue;
                }
                stack.push(path);
                continue;
            }
            let Some(extension) = path.extension().and_then(|e| e.to_str()) else { continue };
            if SCRIPT_EXTENSIONS.contains(&extension) {
                out.push(path.strip_prefix(root).unwrap_or(&path).display().to_string());
            }
        }
    }
    out.sort();
    out
}

fn no_scripts() -> i32 {
    let root = std::path::Path::new(".");
    let found = script_files(root);
    let recorded = match std::fs::read_to_string(root.join(SCRIPTS)) {
        Ok(text) => text,
        Err(error) => {
            eprintln!("no-scripts: cannot read {SCRIPTS}: {error}");
            return 1;
        }
    };
    let mut keys: Vec<&str> = Vec::new();
    for line in recorded.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let Some((key, _reason)) = line.split_once('\t') else {
            eprintln!("no-scripts: {SCRIPTS}: a row is `path<TAB>reason`: {line}");
            return 1;
        };
        keys.push(key.trim());
    }
    let mut failures = 0;
    for file in &found {
        if !keys.contains(&file.as_str()) {
            eprintln!("no-scripts: {file} is a scripting language, and this tree is Rust");
            failures += 1;
        }
    }
    for key in &keys {
        if !found.iter().any(|file| file == key) {
            eprintln!("no-scripts: {SCRIPTS} records `{key}` and the tree does not have it");
            failures += 1;
        }
    }
    if failures == 0 {
        println!(
            "no-scripts: {} scripting file(s), every one recorded with a reason",
            found.len()
        );
        return 0;
    }
    1
}
