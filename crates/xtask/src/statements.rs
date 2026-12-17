//! What `burhan-statements` prints, run once per process.
//!
//! `matrix --check` and `catalogue --check` both read the statement the kernel
//! gives every theorem, and each ran the binary for itself. The build was shared
//! already - cargo caches it - and the run was not: 31 seconds of the same work,
//! twice, in every `tables --check`. `tables` calls both checks in one process,
//! so one run answers for both.
//!
//! The cache is keyed by the repository root, because one process may be told to
//! read one tree. A run that fails is not cached: a gate that goes red is not a
//! number to remember.

use std::path::{Path, PathBuf};
use std::sync::Mutex;

/// The last successful run, and the root it ran against.
static LAST: Mutex<Option<(PathBuf, String)>> = Mutex::new(None);

/// `name<TAB>statement` a line, as `burhan-statements` prints it.
pub(crate) fn text(root: &Path) -> Result<String, String> {
    if let Ok(guard) = LAST.lock()
        && let Some((cached, text)) = guard.as_ref()
        && cached == root
    {
        return Ok(text.clone());
    }
    let text = run(root)?;
    if let Ok(mut guard) = LAST.lock() {
        *guard = Some((root.to_path_buf(), text.clone()));
    }
    Ok(text)
}

/// The binary itself, without the cache: what `--census PATH` writes.
fn run(root: &Path) -> Result<String, String> {
    let out = std::process::Command::new("cargo")
        .args(["run", "-q", "-p", "burhan", "--bin", "burhan-statements"])
        .current_dir(root)
        .output()
        .map_err(|e| format!("could not run cargo for burhan-statements: {e}"))?;
    if !out.status.success() {
        return Err(
            "`cargo run -p burhan --bin burhan-statements` failed, so the census could not be read"
                .to_string(),
        );
    }
    Ok(String::from_utf8_lossy(&out.stdout).to_string())
}
