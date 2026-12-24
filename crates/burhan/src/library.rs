//! One entry of `crates/burhan/library.proofs`, read by name.
//!
//! The library is the single source of every proof in this tree: an entry is a
//! script, and a test that runs a proof reads it here rather than carrying a second
//! copy of the text.
//!
//! What was here before this was a `rows()` index - every registered theorem
//! rebuilt through the kernel, with its module, its occurrence count and its place
//! in the call graph. It walked `catalogue::MODULES`, and the `derived()` lists
//! those modules registered left with the hand-built theorems at 333e7b89, so it
//! returned an empty vector and `examples/library.rs` wrote a file of zero rows. An
//! index that is empty looks like coverage and is not, so both went.

/// Whether what follows an entry's name is the end of that line.
///
/// `\n` alone is not the test: a Windows checkout of this file carries CRLF, and a
/// reader that insisted on `\n` found no entry at all there. That is the failure
/// three tests had on the Windows job - the entry is compiled in with
/// `include_str!`, so the bytes are the checkout's, and the checkout's line
/// endings are the platform's. Both are the end of the line, so both are accepted
/// here rather than in each reader.
fn starts_an_entry(rest: &str) -> bool {
    rest.starts_with('\n') || rest.starts_with("\r\n")
}

/// Whether a line of an entry is a header the interpreter never sees.
///
/// The set is one list in one place, because a line that one reader strips and another
/// passes to the interpreter is a script that builds in one tool and not the other. The
/// `born:`, `cost_at_birth:` and `lib:` lines are `xtask provenance`'s, and `kind:` says
/// whether a proof is a target or support, or `unrecorded` when its author never said.
pub fn is_header_line(line: &str) -> bool {
    const HEADERS: [&str; 8] = [
        "source: ",
        "state: ",
        "why: ",
        "layer: ",
        "born: ",
        "cost_at_birth: ",
        "lib: ",
        "kind: ",
    ];
    HEADERS.iter().any(|h| line.starts_with(h))
}

/// The library as this binary was built.
///
/// `include_str!` bakes the file into the executable, which is what lets a binary answer
/// without a checkout beside it and what makes a stale binary answer confidently about a
/// library that no longer exists. The build that reported `the library has no entry
/// pow_le_mono_exponent` had the entry on disk and not in itself, and the message sent
/// three people looking for a kernel defect that was not there.
pub const EMBEDDED: &str = include_str!("../library.proofs");

/// The library on disk, when this binary can see the source tree.
pub fn on_disk() -> Option<String> {
    std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/library.proofs")).ok()
}

/// Why this binary's library is not the one on disk, or `None` when it is.
///
/// A shipped binary has no source tree beside it and is not stale: `None` there is the
/// honest answer and not a pass. A checkout that does have one, and whose file disagrees
/// with the embedded text, is a binary older than the library - every lookup it makes is
/// a lookup in the wrong library, so the tools say that instead of answering.
pub fn staleness() -> Option<String> {
    let disk = on_disk()?;
    if disk == EMBEDDED {
        return None;
    }
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/library.proofs");
    let written = std::fs::metadata(path)
        .and_then(|m| m.modified())
        .map(describe)
        .unwrap_or_else(|_| "unknown".to_string());
    let built = std::env::current_exe()
        .and_then(std::fs::metadata)
        .and_then(|m| m.modified())
        .map(describe)
        .unwrap_or_else(|_| "unknown".to_string());
    Some(format!(
        "this binary is older than the library: it carries {} bytes of `{path}` and the file has {} bytes \
         (the binary was written {built}, the library {written}). Rebuild with `cargo build -p burhan --bins` \
         before reading the library, or every entry lookup answers about the library as it was at build time.",
        EMBEDDED.len(),
        disk.len()
    ))
}

/// A timestamp as a person reads it, without a date library.
fn describe(at: std::time::SystemTime) -> String {
    match at.duration_since(std::time::UNIX_EPOCH) {
        Ok(since) => format!("{}s after the epoch", since.as_secs()),
        Err(_) => "before the epoch".to_string(),
    }
}

/// Refuse to run when the embedded library is not the one on disk.
///
/// Called once at start-up and not per lookup: the comparison is a read of one file and a
/// walk of two byte slices, which is nothing once and waste on every entry.
pub fn refuse_if_stale() {
    if let Some(why) = staleness() {
        let name = std::env::args().next().unwrap_or_else(|| "burhan".to_string());
        eprintln!("{name}: {why}");
        std::process::exit(3);
    }
}

/// One entry's script, by name: the body the interpreter runs, without the header
/// lines (`===`, `source:`, `state:`, `why:`, and the provenance lines) it never sees.
pub fn script(name: &str) -> Option<String> {
    script_in(include_str!("../library.proofs"), name)
}

/// The same read over a library handed in, which is what makes the CRLF case
/// testable: `include_str!` bakes in one checkout's line endings, and the case
/// that broke is the other checkout's.
pub fn script_in(library: &str, name: &str) -> Option<String> {
    let entry = library
        .split("=== ")
        .find(|e| e.starts_with(name) && starts_an_entry(&e[name.len()..]))?;
    let body: Vec<&str> = entry.lines().skip(1).filter(|l| !is_header_line(l)).collect();
    Some(body.join("\n") + "\n")
}

/// Whether an entry asked for the layer: the `layer: on` header line.
///
/// The layer is not in the environment the library is checked in, so an entry
/// that uses a rule of `LAYER` has to say so, and this is where it says it. The
/// word is the whole of the flag: an entry without the line runs in `Env::nat()`,
/// where the twenty-four rules are and the layer is off.
pub fn layer_on(name: &str) -> bool {
    layer_on_in(include_str!("../library.proofs"), name)
}

/// The same read over a library handed in.
pub fn layer_on_in(library: &str, name: &str) -> bool {
    let Some(entry) = library
        .split("=== ")
        .find(|e| e.starts_with(name) && starts_an_entry(&e[name.len()..]))
    else {
        return false;
    };
    entry.lines().any(|l| l.trim() == "layer: on")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The header states how many entries the file carries, and nothing generates
    /// that number.
    ///
    /// It is the one number in this tree a command does not write: the generators
    /// read `library.proofs` and never count its header, so a rebase that keeps
    /// both sides' entries leaves the header stating the old count and every gate
    /// still green. It read 650 against a tree of 650 here, and the number had been
    /// typed by hand to get there.
    #[test]
    fn the_header_states_the_number_of_entries_the_file_carries() {
        let library = include_str!("../library.proofs");
        let stated: usize = library
            .lines()
            .filter_map(|line| line.strip_prefix("# "))
            .filter_map(|rest| rest.strip_suffix(" entries."))
            .filter_map(|count| count.parse().ok())
            .next()
            .expect("the header states `# N entries.`");
        let carried = library.lines().filter(|line| line.starts_with("=== ")).count();
        assert_eq!(
            stated, carried,
            "the header states {stated} entries and the file carries {carried}"
        );
    }

    /// A Windows checkout of this file carries CRLF, `include_str!` bakes in the
    /// checkout, and a reader that insisted on `\n` after the name found no entry
    /// at all there. Three tests failed on the Windows job for that and nothing
    /// else, and the same three passed on linux in the same run.
    #[test]
    fn an_entry_is_found_through_a_crlf_copy() {
        let library = include_str!("../library.proofs");
        let crlf = library.replace("\r\n", "\n").replace('\n', "\r\n");
        assert!(crlf.contains("\r\n"), "the copy is the CRLF one");
        let entry = script_in(&crlf, "add_zero").expect("the entry is found through CRLF");
        assert!(
            entry.contains("goal: forall a. a + 0 = a"),
            "the body is the entry's own: {entry}"
        );
        assert!(
            !entry.contains('\r'),
            "no carriage return reaches the interpreter: {entry:?}"
        );
    }

    /// A name that is the start of another entry's name is not that entry: the
    /// reader matches a name up to the end of its line, not a prefix.
    #[test]
    fn a_name_that_is_a_prefix_of_another_is_not_that_entry() {
        let library = include_str!("../library.proofs");
        assert!(script_in(library, "add_zero").is_some());
        assert!(script_in(library, "add_ze").is_none(), "a prefix is not a name");
    }
}
