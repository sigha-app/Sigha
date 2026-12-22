//! `xtask owned-numbers --check`: a number in a test that `build.json` owns.
//!
//! WHY THIS EXISTS: `data/new/build.json` states the numbers a corpus build measured -
//! the entries it read, the names it merged, the vocabulary it produced, the tokens the
//! proofs cost. A test that types one of them is a second record of a measurement, and
//! the next entry moves the file and leaves the test behind: `tokenize_vocab.rs` typed
//! the last id, `corpus.rs` typed three table sizes, and each one went red for a reason
//! that was not its own the moment the library grew.
//!
//! WHAT IT REFUSES, and it is deliberately dumb: every number `build.json` states, found
//! as a literal in a file under `crates/rutrix/tests/`, or as a part of an identifier
//! there (`a_vocabulary_of_2727`), is a site that has to be in `gates/laws/owned-numbers.txt`
//! with the reason it may stay. It does not look at `src/`: a number in a test is a copy
//! of a measurement, and a number in the code is the code.
//!
//! WHAT IT DOES NOT CATCH, said here rather than discovered later: a number inside a
//! longer identifier is not a site, because `u32`, `avx2` and `q4` are names and not
//! measurements; a number written as `2_727` is not read as `2727`; and a number a test
//! derives from a file it reads is the shape this gate asks for, so there is nothing to
//! catch.

use std::path::{Path, PathBuf};

const TESTS: &str = "crates/rutrix/tests";
/// The sites that may stay, each with the reason it may. A row whose site is gone is
/// stale and fails, so the list cannot outlive the test it was written for.
const EXEMPT: &str = "gates/laws/owned-numbers.txt";

fn wordish(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

/// The type suffixes a number in Rust can carry. `2727usize` is the number, and the
/// gate has to see it: the suffix is how it is written, not a different value.
const SUFFIXES: [&str; 12] = [
    "usize", "u128", "u64", "u32", "u16", "u8", "isize", "i128", "i64", "i32", "i16", "i8",
];

/// The length of the type suffix `tail` opens with, if it opens with one.
fn suffix_len(tail: &str) -> Option<usize> {
    SUFFIXES.iter().find_map(|suffix| {
        let rest = tail.strip_prefix(suffix)?;
        match rest.chars().next() {
            Some(next) if wordish(next as u8) => None,
            _ => Some(suffix.len()),
        }
    })
}

/// The sites on one line: the number, and whether it was a literal or a part of a name.
fn sites(line: &str, owned: &[(usize, String)]) -> Vec<(usize, &'static str)> {
    let bytes = line.as_bytes();
    let mut out = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        if !bytes[at].is_ascii_digit() {
            at += 1;
            continue;
        }
        let start = at;
        while at < bytes.len() && bytes[at].is_ascii_digit() {
            at += 1;
        }
        let before = if start == 0 { b' ' } else { bytes[start - 1] };
        let after = if at == bytes.len() { b' ' } else { bytes[at] };
        let Some(number) = line[start..at].parse::<usize>().ok() else {
            continue;
        };
        if !owned.iter().any(|(value, _)| *value == number) {
            continue;
        }
        // `2727usize` is the literal 2727 written with its type; `2727abc` is not a
        // number this gate can read, so it is not a site.
        let typed = match suffix_len(&line[at..]) {
            Some(len) => at + len == bytes.len() || !wordish(bytes[at + len]),
            None => false,
        };
        if !wordish(before) && before != b'.' && (!wordish(after) || typed) {
            out.push((number, "a literal"));
        } else if before == b'_' && (after == b'_' || !wordish(after)) {
            // `a_vocabulary_of_2727`: the number is the name's, and a name with a
            // measurement in it goes stale the same way the literal does.
            out.push((number, "a name"));
        }
    }
    out
}

fn owned() -> Result<Vec<(usize, String)>, String> {
    let path = Path::new(crate::corpus::BUILD_JSON);
    let text = std::fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))?;
    let mut out: Vec<(usize, String)> = Vec::new();
    let keys = crate::corpus::json_keys(&text);
    if keys.is_empty() {
        return Err(format!("{}: no numbers read out of it", path.display()));
    }
    for key in keys {
        let Some(value) = crate::corpus::json_number(&text, &key) else {
            return Err(format!("{}: `{key}` is a key with no number", path.display()));
        };
        match out.iter_mut().find(|(number, _)| *number == value) {
            Some((_, names)) => {
                names.push('/');
                names.push_str(&key);
            }
            None => out.push((value, key)),
        }
    }
    Ok(out)
}

fn test_files() -> Result<Vec<PathBuf>, String> {
    let dir = Path::new(TESTS);
    let entries = std::fs::read_dir(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
    let mut out: Vec<PathBuf> = entries
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().and_then(|e| e.to_str()) == Some("rs"))
        .collect();
    out.sort();
    if out.is_empty() {
        return Err(format!("{}: no test files", dir.display()));
    }
    Ok(out)
}

/// The rows of the exemption list: the site's key, and the reason it may stay.
fn exempt() -> Result<Vec<(String, String)>, String> {
    let text = std::fs::read_to_string(EXEMPT).map_err(|error| format!("{EXEMPT}: {error}"))?;
    let mut out = Vec::new();
    for line in text.lines() {
        if line.trim_start().starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let mut parts = line.splitn(2, '\t');
        let key = parts.next().unwrap_or("").trim().to_string();
        let reason = parts.next().unwrap_or("").trim().to_string();
        out.push((key, reason));
    }
    Ok(out)
}

pub fn run(args: &[String]) -> i32 {
    if !args.iter().any(|a| a == "--check") {
        eprintln!("usage: xtask owned-numbers --check");
        return 2;
    }
    let owned = match owned() {
        Ok(owned) => owned,
        Err(error) => {
            eprintln!("owned-numbers: {error}");
            return 2;
        }
    };
    let files = match test_files() {
        Ok(files) => files,
        Err(error) => {
            eprintln!("owned-numbers: {error}");
            return 2;
        }
    };
    let exempt = match exempt() {
        Ok(exempt) => exempt,
        Err(error) => {
            eprintln!("owned-numbers: {error}");
            return 2;
        }
    };
    for (key, reason) in &exempt {
        if reason.is_empty() {
            println!("owned-numbers: `{key}` is in {EXEMPT} with no reason");
            return 1;
        }
    }
    // A site is keyed by the file and the line as it is written, so a moved line is the
    // same site and a rewritten line is a new one.
    let mut found: Vec<(String, String, usize, &'static str)> = Vec::new();
    for path in &files {
        let text = match std::fs::read_to_string(path) {
            Ok(text) => text,
            Err(error) => {
                eprintln!("owned-numbers: {}: {error}", path.display());
                return 2;
            }
        };
        for (index, line) in text.lines().enumerate() {
            for (number, kind) in sites(line, &owned) {
                found.push((
                    format!("{}|{}", path.display(), line.trim()),
                    format!("{}:{}", path.display(), index + 1),
                    number,
                    kind,
                ));
            }
        }
    }
    let mut new: Vec<&(String, String, usize, &'static str)> = Vec::new();
    for site in &found {
        if exempt.iter().any(|(key, _)| key == &site.0) {
            continue;
        }
        new.push(site);
        let owner = owned
            .iter()
            .find(|(value, _)| value == &site.2)
            .map(|(_, names)| names.as_str())
            .unwrap_or("?");
        println!(
            "owned-numbers: {}: {} is `{owner}` in {}, written as {}",
            site.1,
            site.2,
            crate::corpus::BUILD_JSON,
            site.3
        );
    }
    let mut stale: Vec<&String> = Vec::new();
    for (key, _) in &exempt {
        if !found.iter().any(|(found_key, _, _, _)| found_key == key) {
            stale.push(key);
            println!("owned-numbers: `{key}` is in {EXEMPT} and no longer reads as a site");
        }
    }
    println!(
        "owned-numbers: {} numbers from {}, {} test files, {} sites ({} in the list, {} new), {} stale",
        owned.len(),
        crate::corpus::BUILD_JSON,
        files.len(),
        found.len(),
        exempt.len(),
        new.len(),
        stale.len()
    );
    if new.is_empty() && stale.is_empty() {
        0
    } else {
        1
    }
}
