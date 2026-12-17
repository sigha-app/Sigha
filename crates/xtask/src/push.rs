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
//! command, and the `Gates:` line written into the message for you.
//!
//! ## The trailer is written here, not typed
//!
//! The line a `Gates:` trailer cites is the line this command prints, and it is
//! written into the commit message after the gates pass and before the push. On
//! 17 December a push printed nine gates and pushed a commit whose trailer named
//! eight - `tables` had joined `GATES` and the message had not - and nothing
//! between the gates and the push compared the two. The commit was accepted, the
//! line it carried was false, and the only reader that would have said so was a
//! CI job after the run was paid for.
//!
//! So the line is not the author's to type any more. A commit that has no
//! `Gates:` line gets one, from the gates that ran, on the tree they ran on (an
//! amend that edits the message keeps the tree). A commit that already has one
//! is refused unless it names exactly those gates: the command will not silently
//! correct a claim somebody else made, and it will not push one either.
//!
//! Before any of that it runs `prepush::check`, which compiles nothing and reads
//! two things the gates cannot see: the `Base:` a commit was built on against the
//! main the remote has now, and a `Lane:`/`Checked-by:` with no `Gates:`. Those
//! two refusals are the cheap ones - the gates and the CI run are both spent on a
//! tree that stops being the tree that lands the moment main moves.

use std::process::Command;

// Two rules for anything added to this list.
//
// **A not-run gate is a failure.** A gate whose command stopped working must not read as
// a pass: three numbers in this tree were descriptions of the past for exactly that
// reason - a pin whose check had quietly become not-run and still looked current.
//
// **Never read a gate's status through a pipe.** Run the command, keep `$?`, then read
// the output from a file. `tail`, `head`, `grep`, `wc` and `|` all hand back their own
// status, and six numbers in one day were wrong that way: a `tail`'s exit code reported
// as a check's, a line count reported as a row count, a grep that counted the summary
// line it was summarising.
pub(crate) const GATES: [&str; 11] = [
    "laws --check",
    "matrix --check",
    // The measured probes: thirty rows that name a step count or a canonical form, and
    // a gate that re-derives each one. It costs about two seconds on a warm target,
    // measured, which is the price of a number in a file that nothing else runs.
    "probes --check",
    // The test target's error count, held as a ratchet. `cargo check` does not compile
    // `#[cfg(test)]` code, so a test module can name a constant the tree never declared
    // and no check gate sees it - which is how `POW_TWO` named a thing that existed at no
    // commit. Five seconds on a warm tree, and it is the only gate that reads the tests.
    "test-errors",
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
        let refused = crate::prepush::check(
            &root,
            &remote_of(&push_args),
            None,
            crate::prepush::Trailer::WrittenByPush,
        );
        if refused != 0 {
            return refused;
        }
    }
    if checks_only {
        // The trailer is a string compared to the list of gates that would run, and comparing
        // two strings is not compiling. Leaving it out made the cheap path teach nothing about
        // the line a person writes by hand, which is the part most likely to be wrong. The
        // promise stays literal in the other direction: still no build, still no suite.
        let message = match head_message(&root) {
            Ok(m) => m,
            Err(e) => {
                eprintln!("push: {e}");
                return 1;
            }
        };
        if let Some(why) = hand_written_gates_mismatch(&message) {
            eprintln!("push: refused - {why}");
            eprintln!(
                "push: `cargo xtask push` writes that line from the gates it runs. Delete the \
                 `Gates:` line and run again; the tree is not touched by this and the gates \
                 have not been spent"
            );
            return 1;
        }
        println!(
            "push: the two checks and the trailer passed, and nothing was compiled \
             (--checks-only)"
        );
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
    if !gates_only
        && crate::prepush::check(&root, "origin", None, crate::prepush::Trailer::WrittenByPush) != 0
    {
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

    // The trailer, before the gates are spent on it. The line this command prints
    // is the line it writes, so a `Gates:` line already in the message has to name
    // those gates and nothing else - it is a claim about a run, and a claim this
    // command cannot make is refused here rather than at the CI that would catch
    // it after the run was paid for.
    let head_body = match head_message(&root) {
        Ok(body) => body,
        Err(why) => {
            eprintln!("push: {why}");
            return 1;
        }
    };
    if let Some(refusal) = hand_written_gates_mismatch(&head_body) {
        eprintln!("push: refused - {refusal}");
        eprintln!(
            "push: `cargo xtask push` writes that line from the gates it runs. Delete the `Gates:` \
             line and run again; the tree is not touched by this and the gates have not been spent"
        );
        return 1;
    }

    // The tests, before the gates. Every gate in the list above reads source files
    // or tables, and not one of them runs a burhan test: on 15 December a test that
    // failed on every tree sat on main through eight green gates, because nothing
    // here ran it. The suite is not cheap: at the last head whose tests compile
    // (a7f50fbb) it does not finish in 112 seconds, and on 349f271a it does not
    // compile at all - 621 errors - so this command exits non-zero on every tree
    // until the test blocks are swept. Pass --offline: without it a machine with
    // no network waits on the registry at zero CPU instead of failing. This comment
    // said "about 42 seconds, which is cheap next to a red main" until 17 December,
    // and the 42 was a budget nobody had measured.
    let suite = Command::new("cargo")
        .args(["test", "-p", "burhan", "--lib", "--offline"])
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

    // The line goes into the message here: the gates passed on this tree, and an
    // amend that edits the message keeps the tree, so the line names a run on the
    // commit that is about to be pushed.
    let wrote = match write_gates_trailer(&root, &gates_line()) {
        Ok(wrote) => wrote,
        Err(why) => {
            eprintln!("push: {why}");
            return 1;
        }
    };
    if let Some(sha) = &wrote {
        println!(
            "push: HEAD carried no `Gates:` line, so the message now names the gates that ran: {}",
            gates_line()
        );
        println!(
            "push: the tree is unchanged and the commit is now {} - the line was written after the gates, \
             on the tree they measured",
            &sha[..sha.len().min(7)]
        );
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

    /// The refusal the defect needed: a line that is already in the message and
    /// names a different set of gates than the ones that ran.
    ///
    /// The eight-name line is the one that was accepted on 17 December - `tables`
    /// had joined `GATES` and the message had not - and it is written here as the
    /// literal it was, because the point is that a literal typed by hand drifts
    /// and the comparison is what catches it.
    #[test]
    fn a_line_that_names_other_gates_is_refused_and_the_matching_one_is_not() {
        let hand_written = format!(
            "xtask: something\n\nLane: xtask\nChecked-by: nothing ran\n\
             Gates: laws,matrix,graph,library,checks-wired,warnings,casts,claims\n\nBase: {}\n",
            "859d00e307d57bd932a589881eeb6046d43b884b"
        );
        let refusal = hand_written_gates_mismatch(&hand_written)
            .expect("eight of nine gates is a claim this command cannot make");
        assert!(refusal.contains("tables"), "the refusal names the gate that is missing: {refusal}");

        let matching = format!(
            "xtask: something\n\nLane: xtask\n{}\n\nBase: {}\n",
            gates_line(),
            "859d00e307d57bd932a589881eeb6046d43b884b"
        );
        assert!(
            hand_written_gates_mismatch(&matching).is_none(),
            "the line the command prints is the line it accepts"
        );
        assert!(
            hand_written_gates_mismatch("xtask: something\n\nLane: xtask\n")
                .is_none(),
            "a message with no line is one the command is about to write, not a refusal"
        );

        let invented = format!(
            "xtask: something\n\nGates: {},fixtures\n",
            gates_line().trim_start_matches("Gates: ")
        );
        let refusal = hand_written_gates_mismatch(&invented)
            .expect("a gate nobody runs is a claim and not a check");
        assert!(refusal.contains("fixtures"), "the refusal names the invented gate: {refusal}");
    }

    /// The line goes above `Base:`, and nothing else in the message moves.
    #[test]
    fn the_written_line_sits_above_the_base_and_the_rest_is_untouched() {
        let body = format!(
            "xtask: something\n\nA paragraph.\n\nLane: xtask\nChecked-by: the gates\n\nBase: {}\n",
            "859d00e307d57bd932a589881eeb6046d43b884b"
        );
        let written = with_gates_line(&body, &gates_line());
        let lines: Vec<&str> = written.lines().collect();
        let gates_at = lines
            .iter()
            .position(|l| l.starts_with("Gates:"))
            .expect("the line is written");
        assert!(
            lines[gates_at + 1].trim().is_empty() && lines[gates_at + 2].starts_with("Base:"),
            "the line joins the trailer block and `Base:` keeps its place: {written}"
        );
        assert_eq!(
            lines[gates_at - 1],
            "Checked-by: the gates",
            "it is written after the trailers that were there, not in the middle of them"
        );
        assert_eq!(
            written.replace(&format!("{}\n", gates_line()), ""),
            body,
            "every other line is the line that was there"
        );
    }

    /// A message with no trailer block at all gets one appended, not inserted
    /// into the prose.
    #[test]
    fn a_message_with_no_trailers_gets_the_line_at_the_end() {
        let written = with_gates_line("xtask: something\n\nA paragraph.\n", &gates_line());
        assert_eq!(
            written,
            format!("xtask: something\n\nA paragraph.\n{}\n", gates_line())
        );
    }
}

/// A `Gates:` line already in the message that does not name the gates this
/// command runs.
///
/// `None` when the message has no line (the command writes one) and `None` when
/// the line names exactly `GATES`. `Some(why)` is the refusal, in the words the
/// author needs to fix it.
pub(crate) fn hand_written_gates_mismatch(body: &str) -> Option<String> {
    let line = body.lines().find(|l| l.starts_with("Gates:"))?;
    let named = line.trim_start_matches("Gates:").trim().to_string();
    let (missing, invented) = crate::git_identity::gate_names(&named);
    if missing.is_empty() && invented.is_empty() {
        return None;
    }
    let says = |v: &[String]| {
        if v.is_empty() {
            "nothing".to_string()
        } else {
            v.join(", ")
        }
    };
    Some(format!(
        "the `Gates:` line says `{named}`, and the gates this command runs are `{}`: {} left out, \
         {} named that it does not run",
        gates_line().trim_start_matches("Gates: "),
        says(&missing),
        says(&invented)
    ))
}

/// The message with `line` added as a trailer, above `Base:` when there is one.
///
/// The rest of the message is returned as it was: this is a message edit, not a
/// rewrite, and the `Base:` line has to stay where a reader of the message looks
/// for it.
pub(crate) fn with_gates_line(body: &str, line: &str) -> String {
    let mut lines: Vec<&str> = body.lines().collect();
    while lines.last().map(|l| l.trim().is_empty()).unwrap_or(false) {
        lines.pop();
    }
    let mut at = lines
        .iter()
        .position(|l| l.starts_with("Base:"))
        .unwrap_or(lines.len());
    while at > 0 && lines[at - 1].trim().is_empty() {
        at -= 1;
    }
    let mut out: Vec<String> = lines.iter().take(at).map(|l| l.to_string()).collect();
    out.push(line.to_string());
    out.extend(lines.iter().skip(at).map(|l| l.to_string()));
    let mut text = out.join("\n");
    text.push('\n');
    text
}

/// HEAD's message, as git has it.
fn head_message(root: &std::path::Path) -> Result<String, String> {
    let out = Command::new("git")
        .args(["log", "-1", "--format=%B", "HEAD"])
        .current_dir(root)
        .output()
        .map_err(|e| format!("cannot run git log -1 HEAD: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "git log -1 HEAD exited {}, so the message of the commit about to be pushed cannot be \
             read: {}",
            out.status
                .code()
                .map(|c| c.to_string())
                .unwrap_or_else(|| "signal".into()),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).to_string())
}

/// Write the `Gates:` line into HEAD's message, from the gates that just ran.
///
/// `Some(sha)` is the commit that now carries the line; `None` is a message that
/// already had one, which was compared with the same line before the gates ran.
fn write_gates_trailer(root: &std::path::Path, line: &str) -> Result<Option<String>, String> {
    let body = head_message(root)?;
    if body.lines().any(|l| l.starts_with("Gates:")) {
        return Ok(None);
    }
    let message = with_gates_line(&body, line);
    let path = std::env::temp_dir().join(format!("xtask-push-message-{}.txt", std::process::id()));
    std::fs::write(&path, message.as_bytes())
        .map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    let out = Command::new("git")
        .args([
            "commit",
            "--amend",
            "--no-verify",
            "--quiet",
            "--cleanup=verbatim",
            "-F",
        ])
        .arg(&path)
        .current_dir(root)
        .output();
    let _ = std::fs::remove_file(&path);
    let out = out.map_err(|e| format!("cannot run git commit --amend: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "git commit --amend exited {}: {}",
            out.status
                .code()
                .map(|c| c.to_string())
                .unwrap_or_else(|| "signal".into()),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let sha = Command::new("git")
        .args(["rev-parse", "HEAD"])
        .current_dir(root)
        .output()
        .map_err(|e| format!("cannot run git rev-parse HEAD: {e}"))?;
    let sha = String::from_utf8_lossy(&sha.stdout).trim().to_string();
    if sha.len() != 40 {
        return Err(format!(
            "after the amend, `git rev-parse HEAD` named `{sha}`, and that is not the sha of a commit"
        ));
    }
    Ok(Some(sha))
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
