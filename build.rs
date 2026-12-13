use std::process::Command;

fn git(args: &[&str]) -> Option<String> {
    let out = Command::new("git").args(args).output().ok()?;
    if !out.status.success() {
        return None;
    }
    Some(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

fn main() {
    
    let head = git(&["rev-parse", "--git-path", "HEAD"]).unwrap_or_else(|| ".git/HEAD".to_string());
    println!("cargo:rerun-if-changed={head}");
    if let Some(reference) = git(&["symbolic-ref", "-q", "HEAD"])
        && let Some(ref_path) = git(&["rev-parse", "--git-path", reference.as_str()]) {
            println!("cargo:rerun-if-changed={ref_path}");
        }

    // Exactly eight characters, cut from the full sha. `--short` is the
    // shortest prefix unique in *this* clone, and a shallow macOS checkout
    // answered seven where the linux job answered eight: the binary then named
    // a commit no artifact was named after and the macOS job refused the build.
    // `--short=8` only asks for at least eight, and git lengthens it silently on
    // a prefix collision. tools/commit-short.sh is the same rule for the shell
    // side, and the version check in the workflows compares the two.
    let sha = match git(&["rev-parse", "HEAD"]) {
        Some(full) if full.len() >= 8 => full[..8].to_string(),
        _ => "unknown".to_string(),
    };
    
    let dirty = match git(&["status", "--porcelain"]) {
        Some(s) if s.is_empty() => "clean",
        Some(_) => "dirty",
        None => "unknown",
    };

    println!("cargo:rustc-env=SIGHA_GIT_SHA={sha}");
    println!("cargo:rustc-env=SIGHA_GIT_DIRTY={dirty}");
}
