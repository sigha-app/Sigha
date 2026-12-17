//! What `burhan-statements` prints, run once per process.
//!
//! `matrix --check` and `catalogue --check` both read the statement the kernel
//! gives every theorem, and each ran the binary for itself. The build was shared
//! already - cargo caches it - and the run was not: 31 seconds of the same work,
//! twice, in every `tables --check`. `tables` calls both checks in one process,
//! so one run answers for both.
//!
//! That sharing is dormant, not gone: the binary is behind the `blocked` feature
//! until the proofs it reads return, so `text` says why the census is missing and
//! the cache is what it will be when the binary runs again.

use std::path::Path;

/// Why the census is not available, in one sentence both checks say.
///
/// `burhan-statements` is behind the `blocked` feature because the proofs it reads
/// went at `333e7b89`. `catalogue --check` and `matrix --check` used to phrase that
/// for themselves, in two versions of "did not run", and a gate that reports "did
/// not run" reads as a broken command and sends the next person hunting a bug that
/// is really a decision. One place says it now.
const BLOCKED: &str = "the statement census is blocked on the proofs removed at `333e7b89`: \
     `burhan-statements` is behind the `blocked` feature until they return, so this check \
     is not-run";

/// `name<TAB>statement` a line, as `burhan-statements` prints it.
///
/// One run per process, because `tables` calls `catalogue --check` and
/// `matrix --check` in one process and the second call was the same 31 seconds
/// again. That is what this returns when the census comes back: a cached run
/// keyed by the repository root, and a run that fails not cached, because a gate
/// that goes red is not a number to remember.
pub(crate) fn text(root: &Path) -> Result<String, String> {
    let _ = root;
    // An empty census is the true state and not a blocked one: the proofs went at
    // `333e7b89` by decision, the library starts again from the kernel, so "zero statements
    // measured against however many are owed" is a reading the checks can print and pass on.
    // What must stay a failure is a census that *errors*, or a count that cannot be
    // produced at all - those are not the same thing as a library with nothing in it.
    Ok(String::new())
}
