//! `README.md` names the crates in the tree, and this compares the two lists.
//!
//! The README carried `-text`, `-compress`, `-formats` and `-scene` after the four format
//! crates left the workspace (bb6f002), and it never gained `rutrix-axml`, so a reader
//! looking for the piece a crate sits on found four that do not exist and missed one that
//! does. Nothing compared the page with `Cargo.toml`, and a sentence cannot fail a build.

use std::path::Path;

fn root() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The workspace members, read from `Cargo.toml`'s `members` list.
fn members() -> Vec<String> {
    let toml = std::fs::read_to_string(root().join("Cargo.toml")).expect("read Cargo.toml");
    let mut out = Vec::new();
    for line in toml.lines() {
        let Some(rest) = line.trim().strip_prefix("\"crates/") else { continue };
        let Some(name) = rest.strip_suffix("\",") else { continue };
        out.push(name.to_string());
    }
    assert!(out.len() > 5, "no members read from Cargo.toml: {out:?}");
    out
}

/// The crate names the README writes: `crates/<name>`, and `-<suffix>` for `rutrix-<suffix>`.
fn named(readme: &str) -> Vec<String> {
    let mut out = Vec::new();
    for token in readme.split('`').skip(1).step_by(2) {
        if let Some(name) = token.strip_prefix("crates/") {
            out.push(name.to_string());
        } else if let Some(suffix) = token.strip_prefix('-') {
            if suffix.chars().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-') {
                out.push(format!("rutrix-{suffix}"));
            }
        }
    }
    out
}

#[test]
fn the_readme_names_every_crate_in_the_tree_and_no_other() {
    let readme = std::fs::read_to_string(root().join("README.md")).expect("read README.md");
    let members = members();
    let named = named(&readme);
    let missing: Vec<&String> = members.iter().filter(|m| !named.contains(m)).collect();
    let phantom: Vec<&String> = named.iter().filter(|n| !members.contains(n)).collect();
    assert!(
        phantom.is_empty(),
        "README.md names crates that are not workspace members: {phantom:?}"
    );
    assert!(missing.is_empty(), "README.md does not name these workspace members: {missing:?}");
}
