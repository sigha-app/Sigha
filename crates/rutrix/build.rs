//! Records the commit the binary was built from, so a log says which trainer wrote it.
//!
//! This exists because a run was once resumed by a binary built from a different tree and
//! nothing in the log said so: the numbers looked continuous and were not. The sha is read
//! at build time (RUTRIX_COMMIT wins if it is set) and baked in with `env!`, so it describes
//! the binary that is running, not the directory it happens to be sitting in.

///
/// Build the training binary with its own target directory:
/// `CARGO_TARGET_DIR=/tmp/rutrix-target-train cargo build --release -p rutrix`.
/// A build for the tree goes somewhere else; sharing one target directory is how a training
/// binary was once replaced in the middle of a run without the log saying anything.
fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=RUTRIX_COMMIT");
    let sha = std::env::var("RUTRIX_COMMIT")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .or_else(|| {
            std::process::Command::new("git")
                .args(["rev-parse", "HEAD"])
                .output()
                .ok()
                .filter(|o| o.status.success())
                .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        })
        .unwrap_or_else(|| "unknown".to_string());
    println!("cargo:rustc-env=RUTRIX_COMMIT={sha}");
}
