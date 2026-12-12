//! One workspace Clippy pass for the default lint pin, existing cast ledger,
//! document check and per-package lint ratchet.

use crate::clippy_sites::{self, CAST_LINT};
use crate::lint_ratchet;

const USAGE: &str = "usage: cargo xtask clippy --check [--base <commit SHA>]";

pub fn run(args: &[String]) -> i32 {
    let mut check = false;
    let mut base = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--check" => check = true,
            "--base" if base.is_none() => {
                let Some(sha) = args.next() else {
                    eprintln!("{USAGE}");
                    return 2;
                };
                base = Some(sha.as_str());
            }
            "--help" | "-h" => {
                eprintln!("{USAGE}");
                return 2;
            }
            other => {
                eprintln!("clippy: unknown argument `{other}`");
                eprintln!("{USAGE}");
                return 2;
            }
        }
    }
    if !check {
        eprintln!("clippy: --check is the only mode; {USAGE}");
        return 2;
    }

    let Some(root) = crate::repo_root() else {
        eprintln!("lint-ratchet: could not find the repository root");
        return 2;
    };
    let policy = match lint_ratchet::Policy::load(&root, base) {
        Ok(policy) => policy,
        Err(why) => {
            eprintln!("lint-ratchet: {why}");
            return 1;
        }
    };
    let mut red: Vec<&str> = Vec::new();
    let mut verdicts: Vec<String> = Vec::new();
    match policy.check_denies(&root) {
        Ok(count) => {
            println!("lint-denies: {count} manifest declarations match {count} deny rows");
            verdicts.push(format!("- lint-denies: {count} declarations match the ledger"));
        }
        Err(why) => {
            eprintln!("lint-denies: {why}");
            verdicts.push(format!("- lint-denies: **red** - {why}"));
            crate::tables::summary(&verdicts);
            return 1;
        }
    }
    let text = match clippy_sites::capture_with(lint_ratchet::LINTS) {
        Ok(text) => text,
        Err(code) => return code,
    };

    // The count is a measurement of the tree only if cargo recompiled it: a unit
    // it left fresh is a unit whose diagnostics are not in this stream, and a
    // count of what the target directory had already built is not the pin's
    // count. `casts` has the same problem and did not check it; one check over
    // the shared stream covers both.
    let (fresh, total) = clippy_sites::units(&text);
    if fresh > 0 || total == 0 {
        eprintln!(
            "clippy: {fresh} of {total} units were fresh, so this run holds the diagnostics of {} of {total} units and not of the rest. Neither the site count nor the cast list is a measurement of the tree here. Run it cold: CARGO_TARGET_DIR=$(mktemp -d) cargo xtask clippy --check",
            total - fresh
        );
        return 1;
    }


    // The count, over the lint set the pin is written from.
    let mut sites = clippy_sites::collect(&text, &[]);
    match policy.check(&sites) {
        Ok(note) => {
            println!("lint-ratchet: {note}");
            verdicts.push(format!("- lint-ratchet: {note}"));
        }
        Err(why) => {
            eprintln!("lint-ratchet: {why}");
            verdicts.push(format!("- lint-ratchet: **red** - {why}"));
            red.push("lint-ratchet");
        }
    }
    sites.retain(|site| site.2 != CAST_LINT && !lint_ratchet::is_policy_lint(&site.2));
    clippy_sites::report(&sites, &[], false);
    match clippy_sites::pin_verdict(sites.len(), crate::gates::CLIPPY_PIN) {
        Ok(()) => {
            println!(
                "clippy-sites: {} sites, the pin is {}",
                sites.len(),
                crate::gates::CLIPPY_PIN
            );
            verdicts.push(format!(
                "- clippy-sites: ok - {} sites against a pin of {}",
                sites.len(),
                crate::gates::CLIPPY_PIN
            ));
        }
        Err(msg) => {
            eprintln!("clippy-sites: {msg}");
            verdicts.push(format!("- clippy-sites: **red** - {msg}"));
            red.push("clippy-sites");
        }
    }

    // The cast list, from the same stream: the rows the flag added are the ones
    // `casts` is about, and it reads them without running clippy again.
    if crate::casts::check_text(&text) == 0 {
        verdicts.push("- casts: ok - every narrowing cast is named, or says why it is safe".to_string());
    } else {
        verdicts.push("- casts: **red** - the list and the tree disagree".to_string());
        red.push("casts");
    }

    // The documents, against the pin the count above was measured with.
    if clippy_sites::pin_scan() == 0 {
        verdicts.push(format!(
            "- clippy-pin-scan: ok - no document states a count of its own against the pin of {}",
            crate::gates::CLIPPY_PIN
        ));
    } else {
        verdicts.push("- clippy-pin-scan: **red** - a document states a count of its own".to_string());
        red.push("clippy-pin-scan");
    }

    if red.is_empty() {
        println!("clippy: 5 checks, all ok");
    } else {
        println!("clippy: 5 checks, {} red: {}", red.len(), red.join(", "));
    }
    crate::tables::summary(&verdicts);
    if red.is_empty() { 0 } else { 1 }
}
