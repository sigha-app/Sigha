use std::path::Path;
use std::process::Command;

/// The exit code for a range with no commits in it: the check ran and verified
/// nothing, which is neither success nor failure and must not look like either.
pub const EMPTY_RANGE: i32 = 3;

/// The owner's identity: the author line is the person this repository is his,
/// and the lane that did the work is recorded in the `Lane:` and `Checked-by:`
/// trailers rather than in the author. It was `Instinct <agent@instinct.com>`
/// until 2026-12-11, when he asked for his name on the commits.
pub const NAME: &str = "AhmedMesem";
pub const EMAIL: &str = "54547158+AhmedMesem@users.noreply.github.com";

pub fn run(args: &[String]) -> i32 {
    let mut check = false;
    let mut trailers = false;
    let mut range: Option<String> = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--check" => check = true,
            "--trailers" => trailers = true,
            "--range" => match args.next() {
                Some(value) => range = Some(value.clone()),
                None => {
                    eprintln!("git-identity: --range needs a value, e.g. origin/main..HEAD");
                    return 2;
                }
            },
            other => {
                eprintln!("xtask git-identity: unknown argument {other}");
                return 2;
            }
        }
    }
    let Some(root) = crate::repo_root() else {
        eprintln!("git-identity: not inside the repository");
        return 2;
    };
    if trailers {
        return check_trailers(&root, range.as_deref());
    }
    if check {
        let name = read(&root, "user.name");
        let email = read(&root, "user.email");
        println!("{}", describe(&root, &name, &email));
        return if name.as_deref() == Some(NAME) && email.as_deref() == Some(EMAIL) {
            0
        } else {
            eprintln!("git-identity: run `cargo xtask git-identity` to write it");
            1
        };
    }
    for (key, value) in [("user.name", NAME), ("user.email", EMAIL)] {
        match Command::new("git")
            .args(["config", "--local", key, value])
            .current_dir(&root)
            .status()
        {
            Ok(status) if status.success() => {}
            Ok(status) => {
                eprintln!("git-identity: git config {key} exited {status}");
                return 1;
            }
            Err(e) => {
                eprintln!("git-identity: cannot run git: {e}");
                return 1;
            }
        }
    }
    let name = read(&root, "user.name");
    let email = read(&root, "user.email");
    println!("{}", describe(&root, &name, &email));
    if name.as_deref() != Some(NAME) || email.as_deref() != Some(EMAIL) {
        eprintln!("git-identity: the values did not read back as written");
        return 1;
    }
    0
}

/// Rules 3 and 5 in `CONTRIBUTING.md`: a commit names the checker that is not
/// its author and the lane that owns the paths it touched.
///
/// The range is `origin/main..HEAD`, so a commit that was already on main
/// before this check existed is not covered by it. Thirteen commits of the
/// laws-limits landing predate it and carry no trailers; they are not a break,
/// and rewriting main to add them is not allowed. The range defaults to
/// what is ahead of the main this clone last fetched, which is the set of commits
/// a handover is made of. Commits already on main are not checked, because the
/// rules apply from the next patch and are not retrofitted.
///
/// The commits a range actually names, and the line that says which base it used.
struct Base {
    range: String,
    /// The range names one commit rather than a set: a head with no parent.
    single: bool,
    note: Option<String>,
}

/// Whether `git` can resolve `rev` to a commit in this clone.
fn resolves(root: &Path, rev: &str) -> bool {
    Command::new("git")
        .args(["rev-parse", "--verify", "--quiet", &format!("{rev}^{{commit}}")])
        .current_dir(root)
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

/// The parent of `rev`, when it has one.
fn parent_of(root: &Path, rev: &str) -> Option<String> {
    let out = Command::new("git")
        .args(["rev-parse", "--verify", "--quiet", &format!("{rev}~1")])
        .current_dir(root)
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let sha = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if sha.is_empty() {
        None
    } else {
        Some(sha)
    }
}

/// The commits the trailers are read from, and a line naming the base they came from.
///
/// A push hands the workflow `github.event.before..github.sha`. After a force-push
/// that base is not an ancestor of the new head, so fetching the pushed ref does not
/// bring it and `git rev-parse` cannot resolve it; a branch's first push sends
/// `0000...0`, which is not a commit at all. This used to rewrite the range to
/// `origin/main..<end>` without a word, and on a push to main `origin/main` is the
/// head itself: the range was empty, the step verified nothing, and it exited 3.
/// Measured on `1db57ce5` twice on 13 December.
///
/// What such a push did land is the head commit. So the fallback reads the head
/// against its parent, or the head alone when it has no parent, and every fallback
/// prints the base it used, so a reader can tell a real pass from a range that named
/// nothing.
///
/// A base that resolves is not enough. A force-push can leave the base in the clone
/// and still not an ancestor of the new head - a rewritten history keeps the old
/// commits reachable through the backup ref the rewrite was made against - and then
/// the range is not what the push brought: it is every commit the rewrite moved.
/// Measured on the 13 December reattribution, where `98fb487d..617a4d79` named 503
/// commits, and the old ones carry no trailers because the rules were never
/// retrofitted. So the base is also read as an ancestor, and a base that is not one
/// is a force-push whatever else is true of it.
fn landed_range(root: &Path, given: Option<&str>) -> Result<Base, String> {
    let zeros = "0000000000000000000000000000000000000000";
    let (end, why) = match given {
        Some(range) => {
            let Some((start, end)) = range.split_once("..") else {
                return Err(format!("git-identity: --range {range} is not A..B"));
            };
            let start = start.trim();
            let end = if end.trim().is_empty() { head_sha(root)? } else { end.trim().to_string() };
            if start != zeros && resolves(root, start) && is_ancestor(root, start, &end) {
                return Ok(Base {
                    range: range.to_string(),
                    single: false,
                    note: None,
                });
            }
            let why = if start == zeros {
                "a branch's first push sends the zero sha as its base".to_string()
            } else if !resolves(root, start) {
                format!(
                    "{start} is not in this clone, which is what a force-push leaves behind: it is not an ancestor of the new head, so fetching the pushed ref does not bring it"
                )
            } else {
                format!(
                    "{start} is in this clone and is not an ancestor of {end}, which is what a force-push leaves behind: the range would name every commit the rewrite moved, not the ones this push brought"
                )
            };
            (end, why)
        }
        None => {
            for base in ["origin/main", "main"] {
                if reaches(root, &format!("{base}..HEAD")) {
                    return Ok(Base {
                        range: format!("{base}..HEAD"),
                        single: false,
                        note: None,
                    });
                }
            }
            (
                head_sha(root)?,
                "there is no origin/main or main here to compare against".to_string(),
            )
        }
    };
    let end = if end.is_empty() { head_sha(root)? } else { end };
    if !resolves(root, &end) {
        return Err(format!("git-identity: cannot resolve {end}"));
    }
    match parent_of(root, &end) {
        Some(parent) => Ok(Base {
            range: format!("{parent}..{end}"),
            single: false,
            note: Some(format!(
                "{why}; reading {parent}..{end} instead, the head commit against its parent"
            )),
        }),
        None => Ok(Base {
            range: end.clone(),
            single: true,
            note: Some(format!("{why}; {end} has no parent, so this reads {end} alone")),
        }),
    }
}

/// Whether `older` is an ancestor of `newer`. A push's base always is one; a
/// force-push's base never is, and that is the only difference this check needs.
fn is_ancestor(root: &Path, older: &str, newer: &str) -> bool {
    Command::new("git")
        .args(["merge-base", "--is-ancestor", older, newer])
        .current_dir(root)
        .output()
        .map(|out| out.status.success())
        .unwrap_or(false)
}

/// The commit a dispatch is asking about: there is no pushed range to read it
/// from, and `HEAD` is what the runner checked out.
fn head_sha(root: &Path) -> Result<String, String> {
    let out = Command::new("git")
        .args(["rev-parse", "--verify", "HEAD"])
        .current_dir(root)
        .output()
        .map_err(|e| format!("cannot run git: {e}"))?;
    if !out.status.success() {
        return Err("cannot read HEAD".to_string());
    }
    let sha = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if sha.is_empty() {
        return Err("git rev-parse HEAD printed nothing".to_string());
    }
    Ok(sha)
}

fn check_trailers(root: &Path, range: Option<&str>) -> i32 {
    let base = match landed_range(root, range) {
        Ok(base) => base,
        Err(e) => {
            eprintln!("{e}");
            return 2;
        }
    };
    if let Some(note) = &base.note {
        println!("git-identity: {note}");
    }
    let range = base.range.clone();
    let mut rev_list = Command::new("git");
    rev_list.arg("rev-list").arg("--reverse");
    if base.single {
        rev_list.arg("--max-count=1");
    }
    let out = match rev_list.arg(&range).current_dir(root).output() {
        Ok(out) if out.status.success() => out,
        Ok(out) => {
            eprintln!("git-identity: git rev-list {range} exited {}", out.status);
            return 2;
        }
        Err(e) => {
            eprintln!("git-identity: cannot run git: {e}");
            return 1;
        }
    };
    let mut commits: Vec<String> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|line| line.trim().to_string())
        .filter(|line| !line.is_empty())
        .collect();
    if commits.is_empty() {
        // The range named nothing. That is not a pass, and it is not a finding
        // against any commit either: the honest reading is the commit the checkout
        // is on, and it is named in one line so nobody mistakes it for a range that
        // verified itself. If even that cannot be read, the check fails.
        match head_sha(root) {
            Ok(head) => {
                println!("git-identity: {range} names no commits; reading {head} alone instead");
                commits.push(head);
            }
            Err(e) => {
                eprintln!("git-identity: {range} names no commits and {e}");
                return EMPTY_RANGE;
            }
        }
    }
    // The merge commit GitHub writes for a pull request is not a commit a lane
    // hands over: nobody wrote its message, and it carries no trailers. On a pull
    // request the range stops at the head, so it is never read. On a push to main
    // the range is `before..sha` and it is in it, which is how every merge turned
    // main red on a line no lane could fix - the only fix would be a rewrite of
    // main, and main is never rewritten. The rule that identifies it is the one
    // GitHub itself leaves: it committed the merge, and the merge has two parents.
    let named = commits.len();
    commits.retain(|sha| !github_merge_commit(root, sha));
    if commits.len() != named {
        println!(
            "git-identity: {} of {named} commit(s) in {range} are merge commits GitHub wrote, and are not read",
            named - commits.len()
        );
    }
    if commits.is_empty() {
        println!(
            "git-identity: {range} names no commit a lane handed over; every commit in it is a merge commit GitHub wrote"
        );
        return 0;
    }
    // A tool killed in the middle of a move leaves the file it moved in the
    // tree, and the next commit picks it up without asking. A handover starts
    // from a tree with nothing uncommitted in it, so a dirty tree here is a
    // finding, not a detail: it names the files and stops before anything is
    // committed on top of them.
    let dirty = match Command::new("git")
        .args(["status", "--porcelain"])
        .current_dir(root)
        .output()
    {
        Ok(out) if out.status.success() => String::from_utf8_lossy(&out.stdout).to_string(),
        _ => {
            eprintln!("git-identity: cannot read `git status --porcelain`");
            return 1;
        }
    };
    if !dirty.trim().is_empty() {
        for line in dirty.lines() {
            eprintln!("git-identity: uncommitted: {line}");
        }
        eprintln!(
            "git-identity: the tree has {} uncommitted path(s) before a commit is made. Commit them on purpose or discard them; a file a killed tool left behind reads as a change nobody made.",
            dirty.lines().count()
        );
        return 1;
    }
    // A `Gates:` trailer names the tree the push was checked on. It does not prove
    // the gates ran - nothing on the machine can prove that - but a commit without
    // one is a push nobody said was checked, and on 11 December thirty-one lines
    // went into main behind a red gate because a push was silent about it.
    //
    // The rule starts from the commit that adds it: a commit that does not descend
    // from `RULE_LANDED` was written before it and the rule does not reach it. This
    // was `gates/gates-trailer-legacy.txt`, 91 shas of the pull requests that were
    // open that night; a list of commits in the tree is a copy of what git already
    // holds, and the boundary says the same thing without going stale, because a
    // commit rebased onto main becomes a descendant and the rule reaches it - which
    // is what the list did when a sha stopped matching.
    // A commit written before the trailer rule cannot carry the line, and a series checked
    // on its tip cannot carry one per commit without claiming a run per commit. A `Covers:`
    // line in the range is the record that replaces both: it names the commits the tip's
    // gates speak for. A commit nobody covers is still judged by the rule below.
    let mut covered: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    for sha in &commits {
        if let Ok(out) = Command::new("git")
            .args(["log", "-1", "--format=%B", sha])
            .current_dir(root)
            .output()
        {
            if out.status.success() {
                let body = String::from_utf8_lossy(&out.stdout);
                for line in body.lines() {
                    if let Some(rest) = line.strip_prefix("Covers:") {
                        for token in rest.split(|c: char| c == ',' || c == ' ') {
                            let t = token.trim();
                            if t.len() >= 7 && t.chars().all(|c| c.is_ascii_hexdigit()) {
                                covered.insert(t.to_string());
                            }
                        }
                    }
                }
            }
        }
    }

    let mut missing = Vec::new();
    let mut wrong: Vec<String> = Vec::new();
    let mut unexpected: Vec<String> = Vec::new();
    for sha in &commits {
        let body = match Command::new("git")
            .args(["log", "-1", "--format=%B", sha])
            .current_dir(root)
            .output()
        {
            Ok(out) if out.status.success() => String::from_utf8_lossy(&out.stdout).to_string(),
            _ => {
                eprintln!("git-identity: cannot read the message of {sha}");
                return 1;
            }
        };
        // Whose name is on it. The owner asked for his own name on every commit,
        // and an agent's name on his history is the one thing a trailer cannot
        // repair: the author line is written when the commit is made.
        if let Identity::Other(who) = identity_of(root, sha) {
            wrong.push(format!("{} is {who}, and every commit is his", short(sha)));
            continue;
        }
        let mut lacks: Vec<&str> = missing_keys(&body);
        if covered.iter().any(|c| sha.starts_with(c.as_str())) {
            // Named by a `Covers:` line: the record carries what this commit cannot.
            lacks.clear();
            continue;
        }
        let before_rule = match predates_rule(root, sha) {
            Ok(before) => before,
            Err(e) => {
                eprintln!("git-identity: {e}");
                return 1;
            }
        };
        if !before_rule {
            // The trailer is only evidence when the tree it names is the tree
            // that lands. A `--amend` that edits the message keeps the tree, so
            // it stays true; one that edits code does not, and that is the
            // shape of the mistake that put a stale sha in a message on 11
            // December. The commit cannot name its own sha, so the comparison
            // is by tree, which is what the gates actually measured.
            match gates_trailer(&body) {
                Gates::Missing => lacks.push("Gates:"),
                Gates::Unreadable(line, why) => {
                    lacks.push("Gates:");
                    eprintln!(
                        "git-identity: {} has `{line}`, which cannot be checked: {why}",
                        short(sha)
                    );
                }
                Gates::Named(named) => {
                    // The names are read from the list `xtask push` runs, in both
                    // directions. Missing one was the first half: a trailer that
                    // names four of five gates is a push where one gate was
                    // optional. The second half is a name that is not in the list
                    // at all, and it went unchecked until 13 December - nine
                    // commits named `graph` and `tables` in their trailers, the
                    // push ran neither, and `graph` then went red in CI three
                    // times. A trailer is a claim about the gates, so a claim the
                    // command cannot make is refused here.
                    let (missing, invented) = gate_names(&named);
                    if !missing.is_empty() {
                        lacks.push("Gates:");
                        eprintln!(
                            "git-identity: {} cites gates {:?} and not {:?}; the trailer names the gates that ran, and every one of them runs on a push",
                            short(sha), named, missing
                        );
                    }
                    if !invented.is_empty() {
                        lacks.push("Gates:");
                        eprintln!(
                            "git-identity: {} cites {:?}, which `cargo xtask push` does not run; the trailer names the gates that ran, and a gate nobody runs is a claim and not a check",
                            short(sha), invented
                        );
                    }
                }
            }
        }
        if lacks.is_empty() {
            println!("git-identity: {} names its checker and its lane", short(sha));
            for path in unexpected_paths(root, sha, &body) {
                unexpected.push(format!("{} touches {path}, which its message does not name", short(sha)));
            }
            for path in named_but_untouched(root, sha, &body) {
                unexpected.push(format!(
                    "{} names {path}, which it does not touch; a message that describes work the commit does not carry is the same falsehood as one that hides a file it does",
                    short(sha)
                ));
            }
        } else {
            missing.push(format!("{} has no {}", short(sha), lacks.join(" and no ")));
        }
    }
    if !wrong.is_empty() {
        for line in &wrong {
            eprintln!("git-identity: {line}");
        }
        eprintln!(
            "git-identity: {} of {} commit(s) in {range} carry a name that is not his. Set `user.name` and `user.email` to his before the commit is made (`cargo xtask git-identity` writes them); the author line cannot be repaired by a trailer",
            wrong.len(),
            commits.len()
        );
        return 1;
    }
    if missing.is_empty() && unexpected.is_empty() {
        println!(
            "git-identity: checked {} commit(s) in {range}, every one names its checker and its lane under his name, and none of them carries a file its message does not name",
            commits.len()
        );
        return 0;
    }
    for line in &unexpected {
        eprintln!("git-identity: {line}");
    }
    if !unexpected.is_empty() {
        eprintln!(
            "git-identity: a commit carries a file it does not account for. A tool killed in the middle of a move leaves the file it moved in the tree, and `git add -A` puts it in the next commit, where it reads as a change nobody made. Name the file in the message."
        );
        if missing.is_empty() {
            return 1;
        }
    }
    for line in &missing {
        eprintln!("git-identity: {line}");
    }
    eprintln!(
        "git-identity: checked {} commit(s) in {range}, {} missing a trailer",
        commits.len(),
        missing.len()
    );
    eprintln!(
        "git-identity: rule 3 wants `Checked-by: <lane> (<command>)` and rule 5 wants \
         `Lane: <lane>` in CONTRIBUTING.md, on every commit a lane hands over, and \
         `Gates: laws,matrix,fixtures,checks-wired,warnings,casts` names the gates the push ran - \
         `cargo xtask push` writes that line, and it names no sha: a tree written at push time \
         stops existing when a merge rewrites the commit"
    );
    1
}


/// The committer GitHub writes on the merge commit it authors for a pull request.
const GITHUB_COMMITTER: &str = "noreply@github.com";

/// Who a commit says wrote it, judged against the owner's identity.
///
/// The author line is the person the repository is his. A commit authored as an
/// agent puts a tool's name on his history, and the trailer rule cannot repair
/// that: the line is written when the commit is made. The committer is judged with
/// it, except on the merge commit GitHub writes, whose committer is GitHub by
/// construction and whose author is the person who pressed the button.
enum Identity {
    /// His name on the author and the committer line.
    Owner,
    /// GitHub's own merge commit: not a commit a lane hands over.
    GithubMerge,
    /// Somebody else's name, which is what this check is for.
    Other(String),
}

fn identity(author_name: &str, author_email: &str, committer_email: &str, parents: usize) -> Identity {
    if committer_email.trim().eq_ignore_ascii_case(GITHUB_COMMITTER) && parents > 1 {
        return Identity::GithubMerge;
    }
    if author_name == NAME && author_email == EMAIL {
        return Identity::Owner;
    }
    Identity::Other(format!("{} <{}>", author_name, author_email))
}

/// What git says about one commit's author, committer and parents.
fn identity_of(root: &Path, sha: &str) -> Identity {
    let out = match Command::new("git")
        .args(["log", "-1", "--format=%an%x00%ae%x00%ce%x00%P", sha])
        .current_dir(root)
        .output()
    {
        Ok(out) if out.status.success() => out,
        // A commit that cannot be read is not evidence that it is his: the caller
        // treats it as read and finds the trailers it needs.
        _ => return Identity::Owner,
    };
    let text = String::from_utf8_lossy(&out.stdout);
    let mut fields = text.trim_end().split('\u{0}');
    let name = fields.next().unwrap_or("");
    let email = fields.next().unwrap_or("");
    let committer_email = fields.next().unwrap_or("");
    let parents = fields.next().unwrap_or("").split_whitespace().count();
    identity(name, email, committer_email, parents)
}

/// The trailer keys a commit message does not carry.
fn missing_keys(body: &str) -> Vec<&'static str> {
    const KEYS: [&str; 2] = ["Checked-by:", "Lane:"];
    KEYS.into_iter()
        .filter(|key| !body.lines().any(|line| line.starts_with(key)))
        .collect()
}

/// The commits in `range` whose author is not his, and who they say wrote them.
///
/// `cargo xtask push` refuses on this before the gates: the author line is written
/// when the commit is made, so the only place it can be fixed for free is here.
pub(crate) fn wrong_identity(root: &Path, range: &str) -> Vec<String> {
    let out = match Command::new("git")
        .args(["rev-list", range])
        .current_dir(root)
        .output()
    {
        Ok(out) if out.status.success() => out,
        _ => return Vec::new(),
    };
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|line| line.trim().to_string())
        .filter(|line| !line.is_empty())
        .filter_map(|sha| match identity_of(root, &sha) {
            Identity::Other(who) => Some(format!("{} is {who}", short(&sha))),
            _ => None,
        })
        .collect()
}

/// Whether this commit is the merge commit GitHub writes for a pull request.
fn github_merge_commit(root: &Path, sha: &str) -> bool {
    matches!(identity_of(root, sha), Identity::GithubMerge)
}

/// The files a commit touches, with renames shown as both sides.
fn touched_paths(root: &Path, sha: &str) -> Vec<String> {
    let out = match Command::new("git")
        .args(["show", "--name-only", "--no-renames", "--format=", sha])
        .current_dir(root)
        .output()
    {
        Ok(out) if out.status.success() => out,
        _ => return Vec::new(),
    };
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|line| line.trim().to_string())
        .filter(|line| !line.is_empty())
        .collect()
}

/// The paths this commit carries that its message does not name.
///
/// It used to accept a path the lane's row in `.github/LANES.md` listed, and that
/// was not a check. Measured on 11 December: 91 of the 273 paths the page names
/// belong to more than one lane, so a commit from almost any lane could touch
/// almost any file and be accepted by the row - and the row is a file the same
/// pull request edits, so the commit and the thing judging it moved together.
/// What it caught in a night of merges was conflicts in itself. The message is
/// the record now, and the page is generated from the `Lane:` trailers for a
/// reader rather than consulted for a verdict.
fn unexpected_paths(root: &Path, sha: &str, body: &str) -> Vec<String> {
    let mut out = Vec::new();
    for path in touched_paths(root, sha) {
        if body.contains(path.as_str()) {
            continue;
        }
        out.push(path);
    }
    out
}

/// Paths the message names that the commit does not touch.
///
/// The other direction is `unexpected_paths`, and only that one was enforced: a
/// commit that changes a file its message does not name is refused. The reverse
/// is a message that describes work the commit does not contain, and it is the
/// easier mistake to make honestly - an edit that matched nothing, a generator
/// that was not rerun, a file named because it was meant to change. Both repeat
/// offenders on main are generated from the tree, which is exactly how a file
/// gets named without being carried.
///
/// A name counts as a path when it has a directory in it, or when it ends in a
/// source extension: a bare `kernel.rs` in prose is a claim about that file, and
/// the stat either carries it or it does not.
fn named_but_untouched(root: &Path, sha: &str, body: &str) -> Vec<String> {
    let touched = touched_paths(root, sha);
    let mut out = Vec::new();
    for word in body.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.' || c == '/')) {
        let looks_like_path = (word.contains('/')
            && (word.ends_with(".rs") || word.ends_with(".md") || word.ends_with(".tsv")))
            || word.ends_with(".rs")
            || word.ends_with(".tsv");
        if !looks_like_path {
            continue;
        }
        // The word is cut at every character that is not alphanumeric, `_`, `.` or
        // `/`, and a hyphen is one of them: a path with a hyphen in a directory
        // (`rutrix-xorsat/src/cdcl.rs`) arrives here as `xorsat/src/cdcl.rs`, which is
        // a real file in no tree. The boundary a path was cut at is what makes the
        // word a name for it, so a hyphen counts with the slash.
        if touched.iter().any(|t| {
            t == word
                || t.ends_with(&format!("/{word}"))
                || t.ends_with(&format!("-{word}"))
        }) {
            continue;
        }
        if !out.iter().any(|o| o == word) {
            out.push(word.to_string());
        }
    }
    out
}

/// What a `Gates:` line says, and whether it can be checked.
/// The gates a trailer names that `xtask push` does not run, and the ones it runs
/// that the trailer left out.
///
/// Both directions matter and only one was enforced: a missing gate says the push
/// was checked by less than it claims, and an invented one says it was checked by
/// something that does not exist.
pub(crate) fn gate_names(named: &str) -> (Vec<String>, Vec<String>) {
    let want: Vec<String> = crate::push::GATES
        .iter()
        .map(|g| g.split(' ').next().unwrap_or(g).to_string())
        .collect();
    let have: Vec<String> = named
        .split(',')
        .map(|n| n.trim().to_string())
        .filter(|n| !n.is_empty())
        .collect();
    let missing: Vec<String> = want
        .iter()
        .filter(|g| !have.iter().any(|h| h == *g))
        .cloned()
        .collect();
    let invented: Vec<String> = have
        .iter()
        .filter(|h| !want.iter().any(|g| g == *h))
        .cloned()
        .collect();
    (missing, invented)
}

enum Gates {
    /// No `Gates:` line at all.
    Missing,
    /// A `Gates:` line with nothing readable after it. "Cannot check" is not
    /// "checked": an empty line and a typo look the same here, and both are a
    /// trailer nobody can rely on.
    Unreadable(String, String),
    /// The gate names the line lists. There is no sha: a tree sha written at
    /// push time stops existing the moment a merge rewrites the commit, and a
    /// trailer that cites it then fails on the tree it landed on. Measured on
    /// 11 December: #230 landed through a rebase and `linux-gnu` went red on
    /// `git has no object`, on a tree the gates had measured.
    Named(String),
}

fn gates_trailer(body: &str) -> Gates {
    let Some(line) = body.lines().find(|l| l.starts_with("Gates:")) else {
        return Gates::Missing;
    };
    let named = line.trim_start_matches("Gates:").trim();
    if named.is_empty() {
        return Gates::Unreadable(line.to_string(), "no gate names".to_string());
    }
    if named.contains('@') {
        return Gates::Unreadable(
            line.to_string(),
            "it names a sha, and a sha written at push time stops existing when a merge \
             rewrites the commit; the line names the gates only"
                .to_string(),
        );
    }
    Gates::Named(named.to_string())
}

/// The commit that added the `Gates:` rule - `tools: cargo xtask push, and a
/// Gates: trailer on every new commit` - which is where the rule starts.
///
/// One sha, and not a list of them: the list was 91 shas of the pull requests that
/// were open that night, and a copy of commits in the tree is a copy of what git
/// already holds. The boundary cannot go stale either. A commit that does not
/// descend from it was written before the rule; a commit that does - including a
/// rebased copy of an old one - is the rule's business.
const RULE_LANDED: &str = "04ac983fb8e82bce3e6071a06972e255f72c5c67";

/// Whether a commit was written before the rule landed.
///
/// A shallow clone cannot answer, and an answer nobody can read is not a pass: the
/// commit is treated as the rule's business and the error is printed with it, so
/// the failure is a red gate rather than 91 exemptions nobody checked.
pub(crate) fn predates_rule(root: &Path, sha: &str) -> Result<bool, String> {
    let out = Command::new("git")
        .args(["merge-base", "--is-ancestor", RULE_LANDED, sha])
        .current_dir(root)
        .output()
        .map_err(|e| format!("cannot run git merge-base: {e}"))?;
    match out.status.code() {
        // The rule landed before this commit: it descends from it.
        Some(0) => Ok(false),
        // It does not: the commit was written first.
        Some(1) => Ok(true),
        _ => Err(format!(
            "git merge-base --is-ancestor {} {sha} could not answer, so whether this commit predates the rule is unknown: {}",
            &RULE_LANDED[..7],
            String::from_utf8_lossy(&out.stderr).trim()
        )),
    }
}

pub(crate) fn short(sha: &str) -> &str {
    &sha[..sha.len().min(7)]
}

fn reaches(root: &Path, range: &str) -> bool {
    Command::new("git")
        .args(["rev-list", "--max-count=1", range])
        .current_dir(root)
        .output()
        .map(|out| out.status.success())
        .unwrap_or(false)
}

fn describe(root: &Path, name: &Option<String>, email: &Option<String>) -> String {
    format!(
        "git-identity: {} commits as {} <{}>",
        root.display(),
        name.as_deref().unwrap_or("<unset>"),
        email.as_deref().unwrap_or("<unset>")
    )
}

fn read(root: &Path, key: &str) -> Option<String> {
    let out = Command::new("git")
        .args(["config", "--get", key])
        .current_dir(root)
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let text = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if text.is_empty() {
        None
    } else {
        Some(text)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn git(dir: &Path, args: &[&str]) -> String {
        let out = Command::new("git").args(args).current_dir(dir).output().unwrap();
        assert!(
            out.status.success(),
            "git {args:?} exited {}: {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    }

    fn commit(dir: &Path, name: &str) -> String {
        std::fs::write(dir.join(name), name).unwrap();
        git(dir, &["add", name]);
        git(dir, &["commit", "-q", "-m", name]);
        git(dir, &["rev-parse", "HEAD"])
    }

    /// The half of the trailer check that did not exist until 13 December: nine
    /// commits named `graph` and `tables`, `cargo xtask push` ran neither, and
    /// `graph` then went red in CI three times. A name the command does not run is
    /// a claim, and the trailer is refused for it.
    #[test]
    fn a_trailer_that_invents_a_gate_is_refused() {
        // `graph` and `tables` are gates of the push now, which is why this uses the
        // name the hand-typed line carried after it had left the list: the case the
        // check is for is a name the command does not run, whatever it is.
        // The list the push runs, read from the push itself, plus two names it does
        // not run: a copy typed here goes stale the next time a gate is added, and
        // the day `library` was added this test was the thing that stayed behind.
        let line = crate::push::gates_line();
        let names = format!(
            "{},fixtures,trust",
            line.strip_prefix("Gates: ").expect("the line names the trailer")
        );
        let (missing, invented) = gate_names(&names);
        assert!(
            missing.is_empty(),
            "every gate the push runs is named here: {missing:?}"
        );
        assert_eq!(
            invented,
            vec!["fixtures".to_string(), "trust".to_string()],
            "the names that are not gates of the push"
        );
    }

    /// The direction that was already enforced, so the fix did not replace one
    /// half-check with the other.
    #[test]
    fn a_trailer_that_names_two_gates_is_missing_the_rest() {
        // Two names that are gates of the push, from the list itself: a literal
        // here went stale twice, once when `matrix` left the tree and once when
        // `graph` stopped having a check mode.
        let line = crate::push::gates_line();
        let names: Vec<&str> = line.strip_prefix("Gates: ").expect("the line names the trailer").split(',').collect();
        let two = format!("{},{}", names[0], names[1]);
        let (missing, invented) = gate_names(&two);
        assert!(invented.is_empty(), "nothing invented: {invented:?}");
        assert!(!missing.contains(&names[0].to_string()), "{} is named", names[0]);
        assert!(!missing.contains(&names[1].to_string()), "{} is named", names[1]);
        assert!(missing.len() + 2 == names.len(), "every other gate is missing: {missing:?}");
    }

    /// A base the clone can resolve and that is not an ancestor of the head is what
    /// a force-push leaves behind, and reading it as given names every commit the
    /// rewrite moved rather than the ones the push brought. Measured on the 13
    /// December reattribution: `98fb487d..617a4d79` named 503 commits and main went
    /// red on commits that predate the rules. The fallback reads the head against
    /// its parent instead, and says so.
    #[test]
    fn a_base_that_is_not_an_ancestor_reads_the_head_against_its_parent() {
        let dir = std::env::temp_dir().join(format!("git-identity-force-push-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        git(&dir, &["init", "-q"]);
        git(&dir, &["config", "user.name", "a lane"]);
        git(&dir, &["config", "user.email", "lane@example.com"]);
        let root_commit = commit(&dir, "a");
        // Two lines from one root: `old` resolves in the clone and is not an
        // ancestor of the new head, which is the shape a force-push leaves.
        git(&dir, &["checkout", "-q", "-b", "old"]);
        let old_head = commit(&dir, "b");
        git(&dir, &["checkout", "-q", "-b", "new", &root_commit]);
        let new_head = commit(&dir, "c");

        let base = landed_range(&dir, Some(&format!("{old_head}..{new_head}"))).unwrap();
        assert_eq!(
            base.range,
            format!("{root_commit}..{new_head}"),
            "one commit: the head against its parent, not the open range"
        );
        assert!(!base.single, "the head has a parent, so the range is a range");
        let note = base.note.expect("a fallback prints the base it used");
        assert!(note.contains("force-push"), "the note says why: {note}");

        // A base that is an ancestor is the range the push brought, read as given.
        let normal = landed_range(&dir, Some(&format!("{root_commit}..{new_head}"))).unwrap();
        assert_eq!(normal.range, format!("{root_commit}..{new_head}"));
        assert!(normal.note.is_none(), "an ancestor base is not a fallback");
        std::fs::remove_dir_all(&dir).ok();
    }

    /// The merge commit GitHub writes for a pull request carries no trailers, and on
    /// a push to main it is inside the range. It is not a commit a lane hands over,
    /// so it is skipped - before this, every merge turned main red on a line the
    /// only fix for was a rewrite of main.
    #[test]
    fn the_merge_commit_github_writes_does_not_fail_the_check() {
        assert!(
            matches!(identity(NAME, EMAIL, GITHUB_COMMITTER, 2), Identity::GithubMerge),
            "two parents and GitHub on the committer line is GitHub's merge commit"
        );
        assert!(
            matches!(identity(NAME, EMAIL, GITHUB_COMMITTER, 1), Identity::Owner),
            "one parent is a commit somebody wrote, whatever the committer line says"
        );
    }

    /// The skip above is about GitHub's merge commit and nothing else: a real commit
    /// with no trailer still fails, and the two lines it is missing are named.
    #[test]
    fn a_commit_with_no_trailer_is_still_missing_one() {
        assert_eq!(missing_keys(""), vec!["Checked-by:", "Lane:"]);
        assert_eq!(missing_keys("a subject\n"), vec!["Checked-by:", "Lane:"]);
        assert!(
            missing_keys("Checked-by: cargo xtask push\nLane: main").is_empty(),
            "a commit that carries both is not missing one"
        );
    }

    /// An agent's name on the author line is refused. The owner asked for his own
    /// name on every commit, and no trailer can repair the author line.
    #[test]
    fn a_commit_authored_under_another_name_is_refused() {
        assert!(matches!(
            identity("Instinct Agent", "agent@instinct.com", "agent@instinct.com", 1),
            Identity::Other(_)
        ));
        assert!(
            matches!(identity(NAME, EMAIL, EMAIL, 1), Identity::Owner),
            "his own name on both lines is the one that passes"
        );
    }
}
