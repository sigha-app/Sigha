//! `cargo xtask hooks install` - the pre-push hook, where the push happens.
//!
//! The remote's required checks were skipped by an exception, and on 11 December
//! five verify runs on main were cancelled in a row while thirty-one lines went
//! in behind a red gate. The gates that can answer in seconds run in the hook git
//! calls before it sends anything.
//!
//! The hook is a file in the tree, `.githooks/pre-push`, and git is pointed at it
//! with `core.hooksPath`. It used to be copied into `.git/hooks`, which is not
//! tracked and not shared: a fresh clone had no hook, and nothing said so. Now
//! `install` writes one config value, and `--check` prints the value git will
//! actually use together with where it came from, because the environment the
//! agents run in sets `core.hooksPath` on the command line and that wins over
//! anything written into the repository.
//!
//! Neither command fails on that override. The hook is worth having on a machine
//! that runs it, and it is not the protection: the protection is
//! `cargo xtask push`, which runs the gates in the command. A clone that will not
//! run hooks should say so out loud rather than push past them quietly, and a
//! check that failed on the sandbox's own setting would only teach people to skip
//! it.

use std::path::Path;
use std::process::Command;

/// The hook, tracked in the tree.
const HOOK: &str = ".githooks/pre-push";
/// What `core.hooksPath` has to name for git to call the tracked hook.
const HOOKS_PATH: &str = ".githooks";

fn git(root: &Path, args: &[&str]) -> Option<String> {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    Some(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

fn executable(path: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::metadata(path)
            .map(|m| m.permissions().mode() & 0o111 != 0)
            .unwrap_or(false)
    }
    #[cfg(not(unix))]
    {
        path.is_file()
    }
}

/// What git will use, and where that value came from. The origin is the point:
/// `command line` means something outside the repository is overriding it, and
/// that is exactly the case a reader needs to see.
fn state(root: &Path) -> (Option<String>, String) {
    let value = git(root, &["config", "--get", "core.hooksPath"]).filter(|s| !s.is_empty());
    let origin = git(root, &["config", "--show-origin", "--get", "core.hooksPath"])
        .and_then(|line| line.split('\t').next().map(str::to_string))
        .unwrap_or_else(|| "origin unknown".to_string());
    (value, origin)
}

fn report(root: &Path) {
    match state(root) {
        (Some(value), origin) if value == HOOKS_PATH => println!(
            "hooks: core.hooksPath is {value} ({origin}), so git calls {HOOK} before a push"
        ),
        (Some(value), origin) => eprintln!(
            "hooks: core.hooksPath is `{value}` ({origin}), so git does NOT call {HOOK}: the gates that run before a push are skipped in this clone. Not a failure - the environment the agents run in sets this on purpose, and the protection there is `cargo xtask push` - but every push from here runs no gate."
        ),
        (None, origin) => eprintln!(
            "hooks: core.hooksPath is unset ({origin}), so git looks in .git/hooks and {HOOK} does not run; `cargo xtask hooks install` points git at {HOOKS_PATH}"
        ),
    }
}

pub fn run(args: &[String]) -> i32 {
    let Some(root) = crate::repo_root() else {
        eprintln!("hooks: not inside the repository");
        return 2;
    };
    let source = root.join(HOOK);

    match args.first().map(String::as_str) {
        Some("install") => {
            if !source.is_file() {
                eprintln!("hooks: {HOOK} is missing from the tree");
                return 1;
            }
            if !executable(&source) {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    if let Err(e) =
                        std::fs::set_permissions(&source, std::fs::Permissions::from_mode(0o755))
                    {
                        eprintln!("hooks: {}: {e}", source.display());
                        return 1;
                    }
                }
            }
            if git(&root, &["config", "--local", "core.hooksPath", HOOKS_PATH]).is_none() {
                eprintln!("hooks: git would not set core.hooksPath to {HOOKS_PATH}");
                return 1;
            }
            println!("hooks: installed {HOOK} as core.hooksPath={HOOKS_PATH}");
            report(&root);
            0
        }
        Some("--check") => {
            if !source.is_file() {
                eprintln!("hooks: {HOOK} is missing from the tree");
                return 1;
            }
            if !executable(&source) {
                eprintln!(
                    "hooks: {} is not executable, so git would refuse to run it",
                    source.display()
                );
                return 1;
            }
            report(&root);
            0
        }
        _ => {
            eprintln!("xtask hooks install   point core.hooksPath at {HOOKS_PATH}, where {HOOK} lives");
            eprintln!("xtask hooks --check   is the hook in the tree, and what will git actually run");
            2
        }
    }
}
