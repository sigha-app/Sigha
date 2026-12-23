mod build;
mod casts;
mod decisions;
mod clippy;
mod clippy_sites;
mod gates;
mod fixtures;
mod generated;
mod graph;
mod growth;
mod guard;
mod git_identity;
mod hooks;
mod prepush;
mod citations;
mod probes;
mod provenance;
mod push;
mod json;
mod lanes;
mod library_page;
mod laws;
mod prove;
mod map;
mod wiring;
mod memory;
mod mutate;
mod owned_numbers;
mod perf;
mod predictions;
mod queue;
mod scan;
mod ra_baseline;
mod ra_diagnostics;
mod ra_real;
mod shaders;
mod shot;
mod statements;
mod corpus;
mod rounds;
mod search_gaps;
mod tables;
mod tautology;
mod ignored;
mod test_count;
mod trust_rules;
mod unclosed;
mod test_errors;
mod thread_sweep;
mod trust;
mod verify;
mod workflows;
mod writers;

pub(crate) fn repo_root() -> Option<std::path::PathBuf> {
    let out = std::process::Command::new("git")
        .args(["rev-parse", "--show-toplevel"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let path = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if path.is_empty() { None } else { Some(std::path::PathBuf::from(path)) }
}

/// The newest `.rs` or `.toml` file under the workspace root, skipping build
/// output, and its modification time.
///
/// The guard used to walk `crates/xtask` only. The index `catalogue` builds is the
/// copy of `burhan` compiled into this binary, so a binary built before a change
/// under `crates/burhan/src` passed the guard and then answered about a tree
/// that was not the one on disk (issue #481).
fn newest_source(root: &std::path::Path) -> Option<(std::time::SystemTime, String)> {
    let mut newest: Option<(std::time::SystemTime, String)> = None;
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
                if name != "target" && name != ".git" && name != "node_modules" {
                    stack.push(path);
                }
                continue;
            }
            let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
            if ext != "rs" && ext != "toml" {
                continue;
            }
            let Ok(modified) = entry.metadata().and_then(|m| m.modified()) else { continue };
            if newest.as_ref().map(|(t, _)| modified > *t).unwrap_or(true) {
                newest = Some((modified, path.display().to_string()));
            }
        }
    }
    newest
}

/// The commands whose answer is compiled into the binary, and so answers about the tree the
/// binary was built from rather than the one it is run in.
///
/// `tables` reads `crates/burhan/library.proofs` through `include_str!` and `memory-graph` reads
/// `crates/xtask/data/memory-graph.edges` the same way: a binary older than either file prints
/// numbers about another tree. Everything else reads the tree when it runs, so an older binary
/// of it is not answering about another tree - it is the same code reading the same files.
///
/// `crates/xtask/tests/guard_per_command.rs` checks this list against the tree in both
/// directions: every module that compiles a file in must have its command here, and every name
/// here must be a command that exists.
pub(crate) const COMPILED_IN: &[&str] = &["tables", "memory-graph"];

/// Whether a stale binary is a refusal for this command.
///
/// The guard is per command and not per binary, because the two failures it can produce are not
/// the same failure. For a command that answers from a compiled copy, an older binary answers
/// about a tree nobody is looking at, and the refusal is the whole point (11 December: a
/// negative test passed because `./target/debug/xtask` was older than the edit it was testing).
/// For a command that reads the tree at run time the refusal is impossible to clear: cargo has
/// nothing to relink, so `cargo build -p xtask` leaves the binary's mtime alone and the same
/// refusal comes back - `ignored --write` could not record the `#[ignore]` it was run for, and
/// the advice it printed was a loop.
///
/// An unknown name is guarded: the dispatch below prints usage for one, and a guard that lets an
/// undeclared command through is the guard this exists to be.
fn refuses_on_a_stale_binary(cmd: Option<&str>) -> bool {
    match cmd {
        Some(cmd) if !COMPILED_IN.contains(&cmd) => false,
        _ => true,
    }
}

/// Prove the binary is the one the tree would build.
///
/// `cargo xtask` builds before it runs, so this is belt and braces there. It is
/// not belt and braces when the binary is run directly: on 11 December a
/// negative test passed because `./target/debug/xtask` was older than the edit
/// it was testing, and a gate that answers from a stale binary answers about a
/// tree nobody is looking at. Two things, because they fail differently: a
/// refusal stops it, and the stamp on every run makes the version visible in
/// the output somebody quotes. Which commands are refused is
/// `refuses_on_a_stale_binary`; the stamp is printed for all of them.
fn build_stamp(cmd: Option<&str>, stamp_root: Option<std::path::PathBuf>) -> Result<String, String> {
    let exe = std::env::current_exe().map_err(|e| format!("no current_exe: {e}"))?;
    let built = exe.metadata().and_then(|m| m.modified()).map_err(|e| format!("no mtime on the binary: {e}"))?;
    // `--root DIR` names the tree the command is about, and the guard has to look at that tree:
    // a command run on another tree is answering about that one, so the newest source it is
    // compared against is that tree's, not this repository's.
    let root = match stamp_root {
        Some(dir) => dir,
        None => crate::repo_root().ok_or_else(|| "not inside the repository".to_string())?,
    };
    let newest = newest_source(&root);
    if refuses_on_a_stale_binary(cmd)
        && let Some((when, path)) = newest
        && when > built
    {
            return Err(format!(
                "the binary was built before {path} changed, so every answer it gives is about a \
                 tree nobody is looking at; build it (cargo build -p xtask) and run it again"
            ));
        }
    // The digest is the fingerprint: two runs that print the same one ran the
    // same binary, whatever the path or the clock says.
    let digest = std::fs::read(&exe)
        .map(|b| rutrix_hash::md5::md5(&b).iter().map(|x| format!("{x:02x}")).collect::<String>())
        .unwrap_or_else(|_| "no-digest".to_string());
    // A binary from another target directory is the failure this check exists for: on
    // 14 December a gate measured `laws` with an `xtask` built in a different tree and
    // reported numbers about a tree nobody was looking at.
    //
    // This is NOT redundant with the mtime check above, and the reason is the whole
    // point: a binary built in another tree is NEWER than the sources of the tree it is
    // run in, so it passes mtime and answers. Do not delete this block as a duplicate of
    // that one - the mtime check catches a stale binary in this tree, and this catches a
    // fresh binary from a different one.
    if let Some(inherited) = std::env::var_os("CARGO_TARGET_DIR") {
        let inherited = std::path::PathBuf::from(inherited);
        let under = exe.starts_with(&inherited);
        if !under {
            return Err(format!(
                "CARGO_TARGET_DIR is {} and this binary is {}, so it was built in a different \
                 target directory and every number it prints would be about another tree; unset \
                 the variable or build with the directory you run from",
                inherited.display(),
                exe.display()
            ));
        }
    }
    let head = std::process::Command::new("git")
        .args(["-C"])
        .arg(&root)
        .args(["rev-parse", "--short", "HEAD"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_else(|| "no-head".to_string());
    Ok(format!("{} md5 {digest} tree {head}", exe.display()))
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let stamp_root = args
        .iter()
        .position(|a| a == "--root")
        .and_then(|at| args.get(at + 1))
        .map(std::path::PathBuf::from);
    match build_stamp(args.first().map(|s| s.as_str()), stamp_root) {
        Ok(exe) => println!("xtask: {}", exe),
        Err(why) => {
            eprintln!("xtask: {why}");
            std::process::exit(3);
        }
    }
    match args.first().map(|s| s.as_str()) {
        Some("build") => std::process::exit(build::run(&args[1..])),
        Some("gate") | Some("gates") => {
            eprintln!(
                "xtask: there is no gate any more. Nothing has to pass before a push; CI's \
                 required checks are the only automatic barrier, and they run after the push \
                 rather than before it."
            );
            eprintln!("xtask: every check it ran is still here, one command each, and this");
            eprintln!("xtask: list is `push::GATES` rather than a second copy of it:");
            for gate in push::GATES {
                eprintln!("  cargo xtask {gate}");
            }
            eprintln!("  cargo xtask git-identity --trailers     the trailers on the commits ahead of main");
            eprintln!("  cargo test --workspace --no-run         every test target compiles");
            eprintln!("xtask: `cargo xtask push` runs the list above, writes the `Gates:` line");
            eprintln!("xtask: from the same constant, and pushes only when every one passes.");
            eprintln!("xtask: a plain `git push` runs none of them and writes no trailer.");
            std::process::exit(2);
        }
        Some("harness-checks") => std::process::exit(gates::harness_checks()),
        Some("warnings") => std::process::exit(gates::warnings()),
        Some("fuzz") => std::process::exit(gates::fuzz()),
        Some("sweeps") => {
            eprintln!(
                "xtask: `sweeps` was retired on 12 December 2026 with the root crate's test \
                 targets: `decoder_sweep` was the last one, and it left with the tests no cell \
                 names (6bf224d). `cargo test --workspace` runs every test the tree still has."
            );
            std::process::exit(2);
        }
        Some("casts") => std::process::exit(casts::run(&args[1..])),
        Some("decisions") => std::process::exit(decisions::run(&args[1..])),
        Some("tables") => std::process::exit(tables::run(&args[1..])),
        Some("search-gaps") => std::process::exit(search_gaps::run(&args[1..])),
        Some("corpus") => std::process::exit(corpus::run(&args[1..])),
        Some("loop") => std::process::exit(rounds::run(&args[1..])),
        Some("clippy") => std::process::exit(clippy::run(&args[1..])),
        Some("probes") => std::process::exit(probes::run(&args[1..])),
        Some("provenance") => std::process::exit(provenance::run(
            &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
            &args[1..],
        )),
        Some("citations") => std::process::exit(citations::run(&args[1..])),
        Some("lanes") => std::process::exit(lanes::run(&args[1..])),
        Some("library-page") => std::process::exit(library_page::run(&args[1..])),
        Some("generated") => std::process::exit(generated::run(&args[1..])),
        Some("clippy-sites") => std::process::exit(clippy_sites::run(&args[1..])),
        Some("clippy-pin-scan") => std::process::exit(clippy_sites::pin_scan_command()),
        Some("laws") => std::process::exit(laws::run(&args[1..])),
        Some("fixtures") => std::process::exit(fixtures::run(&args[1..])),
        Some("checks-wired") => std::process::exit(wiring::run(&args[1..])),
        Some("workflows") => std::process::exit(workflows::run(&args[1..])),
        Some("prove") => std::process::exit(prove::run(&args[1..])),
        Some("ra-diagnostics") => std::process::exit(ra_diagnostics::run(&args[1..])),
        Some("ra-baseline") => std::process::exit(ra_baseline::run(&args[1..])),
        Some("ra-real") => std::process::exit(ra_real::run(&args[1..])),
        Some("regen-shaders") => std::process::exit(shaders::run(&args[1..])),
        Some("shot") => std::process::exit(shot::run(&args[1..])),
        Some("thread-sweep") => std::process::exit(thread_sweep::run(&args[1..])),
        Some("queue") => std::process::exit(queue::run(&args[1..])),
        Some("hooks") => std::process::exit(hooks::run(&args[1..])),
        Some("prepush") => std::process::exit(prepush::run(&args[1..])),
        Some("push") => std::process::exit(push::run(&args[1..])),
        Some("git-identity") => std::process::exit(git_identity::run(&args[1..])),
        Some("mutate") => std::process::exit(mutate::run(&args[1..])),
        Some("test-count") => std::process::exit(test_count::run(&args[1..])),
        Some("ignored") => std::process::exit(ignored::run(&args[1..])),
        Some("trust-rules") => std::process::exit(trust_rules::run(&args[1..])),
        Some("unclosed") => std::process::exit(unclosed::run(&args[1..])),
        Some("tautology") => std::process::exit(tautology::run(&args[1..])),
        Some("owned-numbers") => std::process::exit(owned_numbers::run(&args[1..])),
        Some("writers") => std::process::exit(writers::run(&args[1..])),
        Some("trust") => std::process::exit(trust::run(&args[1..])),
        Some("test-errors") => std::process::exit(test_errors::run(&args[1..])),
        Some("predictions") => std::process::exit(predictions::run()),
        Some("perf") => std::process::exit(perf::run(&args[1..])),
        Some("growth") => std::process::exit(growth::run(&args[1..])),
        Some("memory-graph") => std::process::exit(memory::run(&args[1..])),
        Some("map") | Some("find") => std::process::exit(map::run(&args)),
        Some("graph") => std::process::exit(graph::graph_run(&args[1..])),
        Some("callers") => std::process::exit(graph::callers(&args[1..])),
        Some("verify") => std::process::exit(verify::run(&args[1..])),
        Some(
            gone @ ("suite" | "fast" | "test-warnings" | "external-sites"
            | "compare-results" | "measure" | "make-indirect-cf"),
        ) => {
            eprintln!("xtask: `{gone}` was removed on 2026-12-08 with the tests, examples, fixtures and documents it ran or measured, so there is nothing here for it to do");
            std::process::exit(2);
        }
        _ => {
            eprintln!("usage: cargo xtask build [--release] [--cpu v2|v3] [-- CARGO ARGS]");
            eprintln!("       cargo xtask ra-diagnostics <workspace root> <captured file>");
            eprintln!("       cargo xtask ra-baseline");
            eprintln!("       cargo xtask ra-real [--fail|--fail-on-errors]");
            eprintln!("       cargo xtask regen-shaders [--translator PATH]");
            eprintln!("       cargo xtask shot OUT.png [--demo NAME] [-- args...]");
            eprintln!("       cargo xtask thread-sweep [MODEL.gguf MMPROJ.gguf] [--threads 1,2,4] [--tokens N]");
            eprintln!("       cargo xtask queue --order FILE [--batch N] [--dry-run] [--remote NAME] [--base SHA]");
            eprintln!("       cargo xtask prepush [--check] [--range A..B] [--remote NAME]");
            eprintln!("       cargo xtask git-identity [--check | --trailers [--range A..B]]");
            eprintln!("       cargo xtask mutate [--list] [--sample N] [--only FILE] [--check [FILE]]");
            eprintln!("       cargo xtask harness-checks");
            eprintln!("       cargo xtask warnings");
            eprintln!("       cargo xtask fuzz");
        eprintln!("       cargo xtask predictions");
            eprintln!("       cargo xtask perf --self-test | --write-baseline | --check [--tolerance 0.35]");
        eprintln!("       cargo xtask memory-graph [--file PATH] [--check]");
            eprintln!("       cargo xtask map [--no-symbols] [--root DIR]");
            eprintln!("       cargo xtask graph [--dependents NAME] [--via-rust-analyzer]");
            eprintln!("       cargo xtask find NAME [--root DIR] [--defs-only]");
    eprintln!("       cargo xtask callers NAME [--depth N] [--root DIR]");
        eprintln!("       cargo xtask verify -p PACKAGE [-p PACKAGE ...] [--list] [--dry-run]");
            eprintln!("       cargo xtask tables --check");
            eprintln!("       cargo xtask workflows --check");
            eprintln!("       cargo xtask clippy --check");
            eprintln!("       cargo xtask clippy-sites [--by-file] [--exclude PATH]... [--log FILE]");
            eprintln!("       cargo xtask clippy-pin-scan");
            eprintln!("       cargo xtask laws [--check] [--list castwrite|catchall] [--root DIR]");
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod build_stamp_tests {
    use super::newest_source;
    use std::time::{Duration, SystemTime};

    fn touch(path: &std::path::Path, when: SystemTime) {
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, "// x\n").unwrap();
        std::fs::File::options().write(true).open(path).unwrap().set_modified(when).unwrap();
    }

    #[test]
    fn a_change_under_burhan_src_is_the_newest_source() {
        let root = std::env::temp_dir().join(format!("xtask-stamp-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let base = SystemTime::now() - Duration::from_secs(1000);
        touch(&root.join("crates/xtask/src/main.rs"), base);
        touch(&root.join("crates/burhan/src/lib.rs"), base - Duration::from_secs(10));
        let before = newest_source(&root).unwrap();
        assert!(std::path::Path::new(&before.1).ends_with("crates/xtask/src/main.rs"), "{}", before.1);
        touch(&root.join("crates/burhan/src/kernel.rs"), base + Duration::from_secs(500));
        let after = newest_source(&root).unwrap();
        assert!(std::path::Path::new(&after.1).ends_with("crates/burhan/src/kernel.rs"), "{}", after.1);
        assert!(after.0 > before.0);
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn build_output_is_not_a_source() {
        let root = std::env::temp_dir().join(format!("xtask-stamp-t-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let now = SystemTime::now();
        touch(&root.join("crates/xtask/src/main.rs"), now - Duration::from_secs(100));
        touch(&root.join("target/debug/build/x.rs"), now);
        assert!(std::path::Path::new(&newest_source(&root).unwrap().1).ends_with("main.rs"));
        let _ = std::fs::remove_dir_all(&root);
    }
}
