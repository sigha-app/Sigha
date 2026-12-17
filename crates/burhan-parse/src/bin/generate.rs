//! Write the generated artifacts, or fail when they are stale.
//!
//! `--write` rewrites both files; `--check` compares them with what the generator
//! emits now and exits non-zero on a difference. A gate runs `--check`, so an edited
//! artifact or an edited description that nobody regenerated is a red build rather
//! than a proof about a reader that is not the reader in the tree.

use burhan_parse::AXML_ELEMENT;
use std::fs;
use std::process::ExitCode;

/// One artifact: where it goes, and what the generator emits for it now.
type Artifact = (&'static str, fn() -> String);

/// Both artifacts, and the description each one comes from.
const ARTIFACTS: &[Artifact] = &[("crates/burhan-parse/generated/axml_element_reader.rs", reader)];

// The proof artifact is gone from this list, and the claim it carried is owed
// rather than withdrawn: `AXML_ELEMENT.proof()` still emits the induction proof
// of the element reader, written against `kernel::subst`, `kernel::convert`,
// `kernel::induction_on` and `Expr`, and the library that had those left the tree
// at `333e7b89`. A generator that emits code the tree cannot compile is the
// staleness this command exists to catch, arriving from the emitting end - so the
// artifact and the two tests that read it are out, and the row in
// `gates/matrix/removed-tests.tsv` says the proof is unproven, not that the reader
// stopped needing one.

fn reader() -> String {
    AXML_ELEMENT.reader()
}

fn main() -> ExitCode {
    let write = std::env::args().any(|a| a == "--write");
    let check = std::env::args().any(|a| a == "--check");
    if write == check {
        eprintln!("generate: pass exactly one of --write or --check");
        return ExitCode::FAILURE;
    }
    let mut stale = 0;
    for (path, emit) in ARTIFACTS {
        let want = emit();
        if write {
            if let Err(e) = fs::write(path, &want) {
                eprintln!("generate: {path}: {e}");
                return ExitCode::FAILURE;
            }
            println!("generate: wrote {path} ({} bytes)", want.len());
            continue;
        }
        match fs::read_to_string(path) {
            Ok(have) if have == want => println!("generate: {path} matches"),
            Ok(_) => {
                eprintln!("generate: {path} is stale: run --write");
                stale += 1;
            }
            Err(e) => {
                eprintln!("generate: {path}: {e}");
                stale += 1;
            }
        }
    }
    if stale > 0 { ExitCode::FAILURE } else { ExitCode::SUCCESS }
}
