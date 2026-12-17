//! `cargo xtask push` - the gates, then the push.
//!
//! The pre-push hook (`.githooks/pre-push`) does this where git calls it, but
//! this sandbox sets `core.hookspath=/dev/null` in `GIT_CONFIG_PARAMETERS`, so
//! the hook never runs here and a hook is not protection for an agent. This
//! command is: it runs the same five gates, refuses on any failure, and pushes
//! only when they pass - printing the line a `Gates:` trailer cites.
//!
//! It is not a wall. `git push` still exists and nobody has to use this. What it
//! does is make the right path the shorter one: the same six commands, one
//! command, and the line for the trailer printed for you.
//!
//! Before any of that it runs `prepush::check`, which compiles nothing and reads
//! two things the gates cannot see: the `Base:` a commit was built on against the
//! main the remote has now, and a `Lane:`/`Checked-by:` with no `Gates:`. Those
//! two refusals are the cheap ones - the gates and the CI run are both spent on a
//! tree that stops being the tree that lands the moment main moves.

use std::process::Command;

pub(crate) const GATES: [&str; 9] = [
    "laws --check",
    "matrix --check",
    // `docs/code-map.md` is generated from the tree and went red in CI three times
    // on 13 December, on pull requests whose pushes had run the six gates that
    // were here and not this one. A generated file that a gate reads has to be
    // read before the push, not after it.
    "graph --check",
    // The same class: `tables --check` is the one that reads the generated tables,
    // and a tree that names `tables` in its `Gates:` trailer had never run it.
    "tables --check",
    // The library page: `docs/burhan-library.md` is rendered from the tree, so a theorem
    // that moves and a page that still says the old number is a red gate and not a
    // footnote. `--write` is never in CI: a step that regenerated the page would hide the
    // change instead of failing on it.
    "library --check",
    "checks-wired --check",
    "warnings",
    // 1 second when the crates are fresh and 36 when the flags changed: the
    // clippy run replays the cached diagnostics, so this one is not the cost of
    // the warnings run above it.
    "casts",
    // A line count over the input surface: a few hundred files, and the number
    // it prints is the one `CLAIM_PIN` holds.
    "claims --check",
];

/// The `Gates:` line, built from `GATES` and from nothing else.
///
/// It used to be typed by hand in two places, and both drifted: the one printed
/// after a push named `fixtures`, which had left the list, and left out `claims`,
/// which had joined it. A line that names the gates has to be the list.
pub(crate) fn gates_line() -> String {
    let named: Vec<&str> = GATES
        .iter()
        .map(|g| g.split(' ').next().unwrap_or(g))
        .collect();
    format!("Gates: {}", named.join(","))
}

pub fn run(args: &[String]) -> i32 {
    if args.iter().any(|a| a == "--help" || a == "-h") {
        eprintln!("xtask push [git push arguments]   the two refusals, the six gates, then the push");
        eprintln!("xtask push --gates-only          the gates and the trailer line, no push");
        eprintln!("                                 when the window is shorter than the gates: run this, put the line in the message, then push");
        eprintln!("xtask push --checks-only         the two refusals only: nothing is compiled");
        return 2;
    }
    let gates_only = args.iter().any(|a| a == "--gates-only");
    let checks_only = args.iter().any(|a| a == "--checks-only");
    let push_args: Vec<String> = args
        .iter()
        .filter(|a| *a != "--gates-only" && *a != "--checks-only")
        .cloned()
        .collect();
    let Some(root) = crate::repo_root() else {
        eprintln!("push: not inside the repository");
        return 2;
    };
    // Before the gates, because the gates are what the CI is paid for: a commit
    // whose base has moved is refused here, and the run it would have spent is
    // the one the queue would have discovered it on. `--checks-only` is the same
    // refusal with nothing compiled behind it, which is how it is exercised.
    // `--gates-only` is exempt from both refusals: its whole job is to print the
    // `Gates:` line a commit without one is missing, and refusing it on that line
    // makes the tool that exists to produce the line refuse to run until the line
    // is there. The refusal it still owes is `--checks-only`'s, which is the same
    // check with nothing compiled behind it.
    if !gates_only {
        let refused = crate::prepush::check(&root, &remote_of(&push_args), None);
        if refused != 0 {
            return refused;
        }
    }
    if checks_only {
        println!("push: the two checks passed and nothing was compiled (--checks-only)");
        return 0;
    }
    // The line cites the tree, not the commit. A commit sha printed here is the
    // sha before the trailer is added, and adding a trailer means amending - which
    // makes that commit unreachable, so a fresh clone answers `git has no object`
    // and the trailer cannot be checked. The tree object is part of the commit,
    // exists in every clone, and is the thing `git-identity` compares anyway.
    let head = Command::new("git")
        .args(["rev-parse", "HEAD^{tree}"])
        .current_dir(&root)
        .output()
        .ok()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();

    // The two refusals live in `prepush` and nowhere else: a `Base:` that is not the
    // tip of main, and a `Lane:`/`Checked-by:` with no `Gates:`. They run before the
    // gates, because refusing a commit after four minutes of compiling is refusing
    // it late. `--gates-only` is exempt: its whole job is to print the line a commit
    // without `Gates:` is missing.
    if !gates_only && crate::prepush::check(&root, "origin", None) != 0 {
        return 1;
    }

    // Whose name is on the commits this push would send. The owner asked for his
    // own name on every commit; the author line is written when the commit is made,
    // so a commit that carries somebody else's is refused here, where it is still
    // free to amend, and not at the queue where the only fix is a rewrite.
    let branch = current_branch(&root);
    let remote = remote_of(&push_args);
    let range = format!("{remote}/{branch}..HEAD");
    let named = crate::git_identity::wrong_identity(&root, &range);
    if !named.is_empty() {
        for line in named.iter().take(5) {
            eprintln!("push:   {line}");
        }
        eprintln!(
            "push: refused - {} commit(s) in {range} are not authored as {} <{}>. Amend them (`git commit --amend --reset-author --no-edit`) before the push",
            named.len(),
            crate::git_identity::NAME,
            crate::git_identity::EMAIL
        );
        return 1;
    }

    // The tests, before the gates. Every gate in the list above reads source files
    // or tables, and not one of them runs a burhan test: on 15 December a test that
    // failed on every tree sat on main through eight green gates, because nothing
    // here ran it. The whole library suite is about 42 seconds, which is cheap next
    // to a red main.
    let suite = Command::new("cargo")
        .args(["test", "-p", "burhan", "--lib"])
        .current_dir(&root)
        .output();
    match suite {
        Ok(o) if o.status.success() => {}
        Ok(o) => {
            eprintln!("push: the burhan library suite failed");
            let text = String::from_utf8_lossy(&o.stderr);
            for line in text
                .lines()
                .filter(|l| l.starts_with("test ") || l.contains("FAILED"))
                .take(5)
            {
                eprintln!("push:   {line}");
            }
            return 1;
        }
        Err(e) => {
            eprintln!("push: cannot run cargo test -p burhan --lib: {e}");
            return 1;
        }
    }

    // `matrix` and `catalogue` both read what `burhan-statements` prints, and as
    // two child processes neither can share the other's run: the same 31 seconds,
    // twice, in every push. One run writes a census both read.
    let census_path = root.join("target").join("push-census.tsv");
    let census = crate::statements::text(&root)
        .ok()
        .filter(|text| std::fs::write(&census_path, text).is_ok())
        .map(|_| census_path);

    let mut failed = Vec::new();
    for gate in GATES {
        let parts: Vec<&str> = gate.split(' ').collect();
        let mut gate_args: Vec<String> = parts.iter().map(|p| p.to_string()).collect();
        if let Some(path) = &census
            && matches!(parts[0], "matrix" | "catalogue")
        {
            gate_args.push("--census".to_string());
            gate_args.push(path.display().to_string());
        }
        let out = Command::new("cargo")
            .arg("xtask")
            .args(&gate_args)
            .current_dir(&root)
            .output();
        match out {
            Ok(o) if o.status.success() => {}
            Ok(o) => {
                let name = parts[0];
                eprintln!("push: {name} failed");
                let text = String::from_utf8_lossy(&o.stderr);
                for line in text.lines().filter(|l| !l.trim().is_empty()).take(3) {
                    eprintln!("push:   {line}");
                }
                failed.push(name);
            }
            Err(e) => {
                eprintln!("push: cannot run cargo xtask {}: {e}", parts.join(" "));
                return 1;
            }
        }
    }
    if !failed.is_empty() {
        eprintln!(
            "push: refused - {} did not pass on {}",
            failed.join(", "),
            &head[..head.len().min(7)]
        );
        return 1;
    }

    if gates_only {
        // The line is built from `GATES` rather than typed: a literal six of the
        // seven gates was the line `git-identity` refused, because a trailer that
        // names six of seven says one gate was optional.
        println!("{}", gates_line());
        // `--gates-only` ran the gates and stopped, and exit 0 on its own reads as
        // "the push happened": a run that printed `PUSH rc=0` was taken for a
        // branch that reached origin, and the branch was not there. Say the one
        // thing the exit code cannot.
        eprintln!("push: gates only - nothing was pushed, and no branch was written on origin");
        return 0;
    }

    // The push needs a credential, and it takes one from the environment so that
    // no `git config` on the machine has to be set up first: a command that stops
    // to ask for a username is not protection, it is an obstacle, and the first
    // person stuck in it goes back to `git push`. `GITHUB_TOKEN` is read here and
    // handed to git as an inline helper for this one command, which is the same
    // way every other command in this repository gets its credential.
    let mut cmd = git_carrying_the_token();
    cmd.arg("push").args(&push_args).current_dir(&root);
    let status = match cmd.status() {
        Ok(status) => status,
        Err(e) => {
            eprintln!("push: cannot run git push: {e}");
            return 1;
        }
    };
    if !status.success() {
        return 1;
    }
    println!("{}", gates_line());
    0
}

/// A `git` command that carries the credential from the environment for this one
/// command.
///
/// The push takes its credential from `GITHUB_TOKEN` so that no `git config` on
/// the machine has to be set up first, and the base check reads main with the
/// same credential for the same reason: a command that stops to ask for a
/// username is not protection, it is an obstacle, and the first person stuck in
/// it goes back to `git push`.
pub(crate) fn git_carrying_the_token() -> Command {
    let mut cmd = Command::new("git");
    if let Some(token) = std::env::var("GITHUB_TOKEN")
        .ok()
        .filter(|t| !t.trim().is_empty())
    {
        cmd.arg("-c").arg("credential.helper=");
        cmd.arg("-c").arg(format!(
            "credential.helper=!f() {{ echo username=x-access-token; echo password={token}; }}; f"
        ));
    }
    cmd
}

/// The remote a push argument list names, which is the first argument that is not
/// a flag and does not carry a refspec's colon. `git push HEAD:refs/heads/x` names
/// no remote at all, and git falls back to the branch's own - `origin` is what
/// this repository has, and a remote named something else is passed explicitly.
fn remote_of(push_args: &[String]) -> String {
    push_args
        .iter()
        .find(|arg| !arg.starts_with('-') && !arg.contains(':'))
        .cloned()
        .unwrap_or_else(|| "origin".to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The line a reader trusts, derived from `GATES` and from nothing else.
    ///
    /// It was pinned here as a literal, and the literal was the 8-gate list: when
    /// `library` joined `GATES` the command printed nine names and this test kept
    /// asserting eight, so main went red on a test that measured its own copy of
    /// the list instead of the list. A gate added to `GATES` now moves the line
    /// and the test together, and the test fails only when the two disagree.
    #[test]
    fn the_gates_line_is_the_list() {
        let line = gates_line();
        let named: Vec<&str> = line
            .strip_prefix("Gates: ")
            .expect("the line names the trailer")
            .split(',')
            .collect();
        let listed: Vec<&str> = GATES.iter().map(|g| g.split(' ').next().unwrap_or(g)).collect();
        assert_eq!(named, listed, "the line is the list, in the list's order");
        assert_eq!(named.len(), GATES.len(), "and the list is the length the line shows");
        }
}

/// The branch this clone is on, or `main` when git cannot say.
fn current_branch(root: &std::path::Path) -> String {
    Command::new("git")
        .args(["rev-parse", "--abbrev-ref", "HEAD"])
        .current_dir(root)
        .output()
        .ok()
        .map(|out| String::from_utf8_lossy(&out.stdout).trim().to_string())
        .filter(|name| !name.is_empty() && name != "HEAD")
        .unwrap_or_else(|| "main".to_string())
}
