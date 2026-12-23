use std::borrow::Cow;
use std::collections::VecDeque;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

const USAGE: &str = "usage: cargo xtask queue --order FILE [--batch N] [--dry-run] [--remote NAME] [--base SHA] [--run DIR]";

struct Options<'a> {
    /// Every one of these but `run` is a slice of the arguments, which outlive
    /// the parse; nothing here needs to own its own copy of a name.
    order: &'a str,
    batch: usize,
    dry_run: bool,
    remote: &'a str,
    base: Option<&'a str>,
    run: Option<PathBuf>,
}

struct Outcome {
    name: String,
    ok: bool,
    log: PathBuf,
}

impl Outcome {
    fn line(&self) -> String {
        format!(
            "{}: {} log {}",
            self.name,
            if self.ok { "ok" } else { "FAILED" },
            self.log.display()
        )
    }
}

struct BatchReport<'a> {
    index: usize,
    tested_against: String,
    head: String,
    /// The batch as it was handed in: names borrowed from the order file.
    branches: Vec<&'a str>,
    applied: Vec<&'a str>,
    held: Vec<(&'a str, String)>,
    outcomes: Vec<Outcome>,
    landed: bool,
    bisected: Option<&'a str>,
    
    reused_worktree: bool,
}

fn cmd(dir: &Path, program: &str, args: &[&str]) -> Result<String, String> {
    let out = Command::new(program)
        .args(args)
        .current_dir(dir)
        .output()
        .map_err(|e| format!("could not run {program}: {e}"))?;
    if !out.status.success() {
        let err = String::from_utf8_lossy(&out.stderr);
        let what = String::from_utf8_lossy(&out.stdout);
        let code: Cow<str> = match out.status.code() {
            Some(c) => Cow::Owned(format!("{c}")),
            None => Cow::Borrowed("signal"),
        };
        return Err(format!(
            "{program} {} failed ({code}): {}{}{}",
            args.join(" "),
            what.trim(),
            if what.trim().is_empty() || err.trim().is_empty() { "" } else { " / " },
            err.trim()
        ));
    }
    Ok(crate::map::trimmed(String::from_utf8_lossy(&out.stdout).into_owned()))
}

fn git(dir: &Path, args: &[&str]) -> Result<String, String> { cmd(dir, "git", args) }

fn is_ancestor(dir: &Path, ancestor: &str, descendant: &str) -> bool {
    Command::new("git")
        .args(["merge-base", "--is-ancestor", ancestor, descendant])
        .current_dir(dir)
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

fn rev(dir: &Path, spec: &str) -> Result<String, String> {
    git(dir, &["rev-parse", spec]).map(crate::map::trimmed)
}

fn parse_order(text: &str) -> Vec<&str> {
    text.lines()
        .map(|l| l.trim())
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .collect()
}

fn chunk(order: Vec<&str>, size: usize) -> VecDeque<Vec<&str>> {
    let size = size.max(1);
    let mut out = VecDeque::new();
    let mut rest = order;
    while !rest.is_empty() {
        let n = size.min(rest.len());
        let tail = rest.split_off(n);
        out.push_back(rest);
        rest = tail;
    }
    out
}

fn run_check(dir: &Path, run_dir: &Path, label: String, program: &str, args: &[&str], resume: bool) -> Outcome {
    let log = run_dir.join(format!("{label}.log"));
    let head_file = run_dir.join(format!("{label}.head"));
    let head = rev(dir, "HEAD").unwrap_or_default();
    let done_file = run_dir.join(format!("{label}.done"));
    
    let done = fs::read_to_string(&done_file).map(crate::map::trimmed).ok();
    let reuse = resume
        && done.is_some()
        && log.exists()
        && fs::read_to_string(&head_file).map(|h| h.trim() == head).unwrap_or(false);
    if let (true, Some(verdict)) = (reuse, done) {
        let ok = verdict == "ok";
        println!("queue: {label}: reused the log from head {head} ({verdict})");
        return Outcome { name: label, ok, log };
    }
    let _ = fs::remove_file(&done_file);
    let _ = fs::write(&head_file, format!("{head}\n"));
    let started = Instant::now();
    println!("queue: {label}: {program} {}", args.join(" "));
    let file = fs::File::create(&log).ok();
    let ok = match file {
        Some(f) => match f.try_clone() {
            Ok(f2) => Command::new(program)
                .args(args)
                .current_dir(dir)
                .stdout(Stdio::from(f))
                .stderr(Stdio::from(f2))
                .status()
                .map(|s| s.success())
                .unwrap_or(false),
            Err(_) => false,
        },
        None => false,
    };
    let _ = fs::write(&done_file, if ok { "ok\n" } else { "failed\n" });
    let out = Outcome { name: label, ok, log };
    println!(
        "queue: {}: {} in {:.1}s",
        out.name,
        if ok { "ok" } else { "FAILED" },
        started.elapsed().as_secs_f64()
    );
    out
}

fn two_checks(dir: &Path, run_dir: &Path, label: &str, resume: bool) -> Vec<Outcome> {
    vec![
        run_check(dir, run_dir, format!("{label}-build"), "cargo", &["check", "--offline", "--workspace", "--all-targets", "--features", "harness/checks"], resume),
        run_check(dir, run_dir, format!("{label}-ra-real"), "cargo", &["xtask", "ra-real", "--fail-on-errors"], resume),
    ]
}

fn all_green(outcomes: &[Outcome]) -> bool { outcomes.iter().all(|o| o.ok) }

fn worktree_add(repo: &Path, at: &Path, sha: &str) -> Result<bool, String> {
    let at_s = format!("{}", at.display());
    let marker = at.with_extension("head");
    let registered = git(repo, &["worktree", "list", "--porcelain"])
        .map(|l| l.lines().any(|line| line.trim() == format!("worktree {at_s}")))
        .unwrap_or(false);
    
    let same_head = fs::read_to_string(&marker).map(|m| m.trim() == sha).unwrap_or(false);
    if registered && same_head {
        
        let _ = git(at, &["cherry-pick", "--abort"]);
        git(at, &["reset", "--hard", sha])?;
        git(at, &["clean", "-fdq", "-e", "/target"])?;
        return Ok(true);
    }
    if registered {
        worktree_remove(repo, at);
    }
    if at.exists() {
        let _ = fs::remove_dir_all(at);
    }
    git(repo, &["worktree", "add", "--detach", &at_s, sha])?;
    let _ = fs::write(&marker, format!("{sha}\n"));
    Ok(false)
}

fn worktree_remove(repo: &Path, at: &Path) {
    let _ = Command::new("git")
        .args(["worktree", "remove", "--force"])
        .arg(at)
        .current_dir(repo)
        .status();
}

fn queue_ref(branch: &str) -> String { format!("refs/queue/{branch}") }

fn fetch_branch(repo: &Path, remote: &str, branch: &str) -> Result<(), String> {
    git(
        repo,
        &[
            "fetch",
            "--no-tags",
            remote,
            &format!("+refs/heads/{branch}:{}", queue_ref(branch)),
        ],
    )
    .map(|_| ())
}

fn apply_branch(dir: &Path, base: &str, branch: &str) -> Result<(), String> {
    let branch = &queue_ref(branch);
    let branch = branch.as_str();
    if is_ancestor(dir, base, branch) {
        git(dir, &["merge", "--no-ff", "--no-edit", branch]).map(|_| ())
    } else {
        let listed = git(dir, &["cherry", base, branch])?;
        let mut picks: Vec<String> = Vec::new();
        for line in listed.lines() {
            if let Some(sha) = line.strip_prefix("+ ") {
                // copy at the boundary: the picks outlive the listing they came from
                picks.push(String::from(sha.split_whitespace().next().unwrap_or("")));
            }
        }
        if picks.is_empty() {
            return Err(format!("{branch}: no patch git cherry calls unique, and its base is not an ancestor"));
        }
        for sha in picks {
            git(dir, &["cherry-pick", &sha])?;
        }
        Ok(())
    }
}

fn land(repo: &Path, remote: &str, head: &str, dry_run: bool) -> Result<(), String> {
    
    let _ = git(repo, &["fetch", remote, "main"]);
    let current = git(repo, &["rev-parse", "FETCH_HEAD"]).unwrap_or_default();
    if !current.is_empty() && !is_ancestor(repo, &current, head) {
        return Err(format!(
            "refusing to push: {head} is not a descendant of the fetched main {current}"
        ));
    }
    if dry_run {
        println!("queue: dry run, would push {head} to {remote} main");
        return Ok(());
    }
    git(repo, &["push", remote, &format!("{head}:refs/heads/main")]).map(|_| ())
}

fn json_escape(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => out.push(' '),
            c => out.push(c),
        }
    }
    out
}

fn write_summary(run_dir: &Path, base: &str, base_outcomes: &[Outcome], batches: &[BatchReport<'_>], dry_run: bool) -> PathBuf {
    let path = run_dir.join("summary.json");
    let mut s = String::new();
    s.push_str("{\n");
    s.push_str(&format!("  \"dry_run\": {},\n", dry_run));
    s.push_str(&format!("  \"base\": \"{}\",\n", json_escape(base)));
    s.push_str("  \"base_checks\": [\n");
    for (i, o) in base_outcomes.iter().enumerate() {
        s.push_str(&format!(
            "    {{\"name\": \"{}\", \"ok\": {}, \"log\": \"{}\"}}{}\n",
            json_escape(&o.name),
            o.ok,
            json_escape(&format!("{}", o.log.display())),
            if i + 1 == base_outcomes.len() { "" } else { "," }
        ));
    }
    s.push_str("  ],\n  \"batches\": [\n");
    for (i, b) in batches.iter().enumerate() {
        s.push_str(&format!(
            "    {{\"index\": {}, \"tested_against\": \"{}\", \"head\": \"{}\", \"worktree_reused\": {}, \"branches\": [{}], \"applied\": [{}], \"landed\": {}, \"bisected\": {}, \"held\": [{}], \"checks\": [\n",
            b.index,
            json_escape(&b.tested_against),
            json_escape(&b.head),
            b.reused_worktree,
            b.branches.iter().map(|x| format!("\"{}\"", json_escape(x))).collect::<Vec<_>>().join(", "),
            b.applied.iter().map(|x| format!("\"{}\"", json_escape(x))).collect::<Vec<_>>().join(", "),
            b.landed,
            b.bisected.map(|x| format!("\"{}\"", json_escape(x))).unwrap_or_else(|| "null".into()),
            b.held
                .iter()
                .map(|(n, why)| format!("{{\"branch\": \"{}\", \"why\": \"{}\"}}", json_escape(n), json_escape(why)))
                .collect::<Vec<_>>()
                .join(", ")
        ));
        for (j, o) in b.outcomes.iter().enumerate() {
            s.push_str(&format!(
                "      {{\"name\": \"{}\", \"ok\": {}, \"log\": \"{}\"}}{}\n",
                json_escape(&o.name),
                o.ok,
                json_escape(&format!("{}", o.log.display())),
                if j + 1 == b.outcomes.len() { "" } else { "," }
            ));
        }
        s.push_str(&format!("    ]}}{}\n", if i + 1 == batches.len() { "" } else { "," }));
    }
    s.push_str("  ]\n}\n");
    let _ = fs::write(&path, s);
    path
}

fn print_batch(b: &BatchReport<'_>) {
    println!(
        "queue: batch {} tested against {}: head {}",
        b.index, b.tested_against, b.head
    );
    for o in &b.outcomes {
        println!("  {}", o.line());
    }
    println!(
        "  worktree: {}",
        if b.reused_worktree {
            "reused, same head as its last run"
        } else {
            "made fresh at this head"
        }
    );
    for (name, why) in &b.held {
        println!("  held {name}: {why}");
    }
    println!(
        "  {}",
        if b.landed {
            "landed"
        } else if b.outcomes.is_empty() {
            "nothing applied"
        } else {
            "not landed"
        }
    );
}

pub fn run(args: &[String]) -> i32 {
    let mut opts = Options {
        order: "",
        batch: 5,
        dry_run: false,
        remote: "origin",
        base: None,
        run: None,
    };
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--order" => {
                i += 1;
                match args.get(i) {
                    Some(p) => opts.order = p.as_str(),
                    None => {
                        eprintln!("{USAGE}");
                        return 2;
                    }
                }
            }
            "--batch" => {
                i += 1;
                opts.batch = args.get(i).and_then(|v| v.parse().ok()).unwrap_or(5);
            }
            "--dry-run" => opts.dry_run = true,
            "--remote" => {
                i += 1;
                if let Some(r) = args.get(i) {
                    opts.remote = r.as_str();
                }
            }
            "--base" => {
                i += 1;
                opts.base = args.get(i).map(|s| s.as_str());
            }
            "--run" => {
                i += 1;
                opts.run = args.get(i).map(PathBuf::from);
            }
            other => {
                eprintln!("cargo xtask queue: unknown argument {other}");
                eprintln!("{USAGE}");
                return 2;
            }
        }
        i += 1;
    }
    if opts.order.is_empty() {
        eprintln!(
            "cargo xtask queue: --order FILE is required. This tool reads no default list;"
        );
        eprintln!("the branches to land are written where the caller wants them and passed at call time.");
        eprintln!("{USAGE}");
        return 2;
    }
    let text = match fs::read_to_string(opts.order) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("cargo xtask queue: cannot read {}: {e}", opts.order);
            return 2;
        }
    };
    let order = parse_order(&text);
    if order.is_empty() {
        eprintln!("cargo xtask queue: {} names no branch", opts.order);
        return 2;
    }

    let repo = match crate::repo_root() {
        Some(r) => r,
        None => {
            eprintln!("cargo xtask queue: not in a git repository");
            return 2;
        }
    };

    let started = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let resume = opts.run.is_some();
    let run_dir = match opts.run.take() {
        Some(d) => d,
        None => repo.join("target").join("queue").join(format!("{started}")),
    };
    if let Err(e) = fs::create_dir_all(&run_dir) {
        eprintln!("cargo xtask queue: cannot make {}: {e}", run_dir.display());
        return 2;
    }
    println!("queue: {} branches, {} per batch, run directory {}", order.len(), opts.batch, run_dir.display());

    let base: Cow<str> = match opts.base {
        Some(b) => Cow::Borrowed(b),
        None => {
            if let Err(e) = git(&repo, &["fetch", opts.remote, "main"]) {
                eprintln!("cargo xtask queue: fetch failed: {e}");
                return 1;
            }
            match rev(&repo, "FETCH_HEAD") {
                Ok(s) => Cow::Owned(s),
                Err(e) => {
                    eprintln!("cargo xtask queue: cannot resolve FETCH_HEAD: {e}");
                    return 1;
                }
            }
        }
    };
    println!("queue: base main {base}");

    let mut missing: Vec<(&str, String)> = Vec::new();
    for branch in &order {
        if let Err(e) = fetch_branch(&repo, opts.remote, branch) {
            println!("queue: {branch} is not on {remote_label}: {e}", remote_label = opts.remote);
            missing.push((branch, e));
        }
    }

    let scratch = repo.join("target").join("queue-worktree");
    if let Err(e) = worktree_add(&repo, &scratch, &base).map(|_| ()) {
        eprintln!("cargo xtask queue: cannot make a worktree at {base}: {e}");
        return 1;
    }
    let base_outcomes = two_checks(&scratch, &run_dir, "base", resume);
    for o in &base_outcomes {
        println!("  {}", o.line());
    }
    if !all_green(&base_outcomes) {
        let summary = write_summary(&run_dir, &base, &base_outcomes, &[], opts.dry_run);
        println!(
            "queue: blocked - main {base} is red before any branch is applied; nothing was applied. summary {}",
            summary.display()
        );
        return 1;
    }

    let order: Vec<&str> = order
        .into_iter()
        .filter(|b| !missing.iter().any(|(m, _)| m == b))
        .collect();
    if order.is_empty() {
        let summary = write_summary(&run_dir, &base, &base_outcomes, &[], opts.dry_run);
        println!("queue: none of the named branches could be fetched; summary {}", summary.display());
        return 1;
    }
    let mut batches = chunk(order, opts.batch);
    let mut reports: Vec<BatchReport<'_>> = Vec::new();
    let mut index = 0usize;

    while let Some(batch) = batches.pop_front() {
        index += 1;
        // The head to test against is the one the last batch left behind: its
        // head when it landed, the head it was tested against when it did not.
        let tested_against: &str = match reports.last() {
            Some(r) if r.landed => &r.head,
            Some(r) => &r.tested_against,
            None => base.as_ref(),
        };
        let reused_worktree = match worktree_add(&repo, &scratch, tested_against) {
            Ok(reused) => reused,
            Err(e) => {
                eprintln!("queue: cannot make a worktree at {tested_against}: {e}");
                return 1;
            }
        };
        let mut applied: Vec<&str> = Vec::new();
        let mut held: Vec<(&str, String)> = Vec::new();
        let mut remaining: Vec<&str> = Vec::new();
        let mut conflicted = false;
        for (n, branch) in batch.iter().enumerate() {
            if conflicted {
                remaining.push(*branch);
                continue;
            }
            match apply_branch(&scratch, tested_against, branch) {
                Ok(()) => applied.push(*branch),
                Err(why) => {
                    println!("queue: {branch} does not apply at {tested_against}: {why}");
                    let log = run_dir.join(format!("batch{index}-{n}-apply.log"));
                    let _ = fs::write(&log, format!("{branch} at {tested_against}\n{why}\n"));
                    held.push((branch, format!("{why} (log {})", log.display())));
                    conflicted = true;
                }
            }
        }
        let head = rev(&scratch, "HEAD").unwrap_or_default();
        let label = format!("batch{index}");
        let outcomes = if applied.is_empty() {
            Vec::new()
        } else {
            two_checks(&scratch, &run_dir, &label, resume)
        };
        let mut report = BatchReport {
            index,
            // copy at the boundary: the report outlives the batch that made it
            tested_against: String::from(tested_against),
            head,
            branches: batch,
            applied,
            held,
            outcomes,
            landed: false,
            bisected: None,
            reused_worktree,
        };

        if report.applied.is_empty() {
            print_batch(&report);
            reports.push(report);
            if !remaining.is_empty() {
                batches.push_front(remaining);
            }
            continue;
        }

        if all_green(&report.outcomes) {
            match land(&repo, opts.remote, &report.head, opts.dry_run) {
                Ok(()) => {
                    report.landed = true;
                    let _ = git(&repo, &["fetch", opts.remote, "main"]);
                }
                Err(e) => {
                    println!("queue: batch {index} was green but did not land: {e}");
                    report.held.push(("(push)", e));
                }
            }
            print_batch(&report);
            reports.push(report);
            if !remaining.is_empty() {
                batches.push_front(remaining);
            }
            continue;
        }

        println!("queue: batch {index} is red; bisecting {} branch(es)", report.applied.len());
        let mut prefix_green: Option<String> = None;
        let mut culprit: Option<(usize, Vec<Outcome>)> = None;
        for (n, branch) in report.applied.iter().enumerate() {
            if let Err(e) = worktree_add(&repo, &scratch, &report.tested_against).map(|_| ()) {
                eprintln!("queue: cannot make a worktree at {}: {e}", report.tested_against);
                return 1;
            }
            let mut step_failed = None;
            for prev in &report.applied[..=n] {
                if let Err(why) = apply_branch(&scratch, &report.tested_against, prev) {
                    step_failed = Some(why);
                    break;
                }
            }
            if let Some(why) = step_failed {
                report.held.push((branch, format!("{why} while bisecting")));
                break;
            }
            let step_head = rev(&scratch, "HEAD").unwrap_or_default();
            let step_label = format!("batch{index}-step{}", n + 1);
            let step = two_checks(&scratch, &run_dir, &step_label, resume);
            let ok = all_green(&step);
            println!(
                "queue:   step {} ({branch}) at {}: {}",
                n + 1,
                step_head,
                if ok { "green" } else { "red" }
            );
            if ok {
                prefix_green = Some(step_head);
            } else {
                culprit = Some((n, step));
                break;
            }
        }

        if let Some((n, step)) = culprit {
            let branch = report.applied[n];
            let failing: Vec<&str> = step.iter().filter(|o| !o.ok).map(|o| o.name.as_str()).collect();
            report.bisected = Some(branch);
            let named: Cow<str> = if failing.is_empty() {
                Cow::Borrowed("none named")
            } else {
                Cow::Owned(failing.join(", "))
            };
            report.held.push((
                branch,
                format!(
                    "first red at this batch's step {}; failing: {named}; logs under {}",
                    n + 1,
                    run_dir.display()
                ),
            ));
            report.outcomes.extend(step);
            
            if let Some(prefix) = prefix_green {
                match land(&repo, opts.remote, &prefix, opts.dry_run) {
                    Ok(()) => {
                        report.landed = true;
                    }
                    Err(e) => report.held.push(("(push)", e)),
                }
            }
            let rest: Vec<&str> = report.applied.iter().copied().skip(n + 1).collect();
            if !rest.is_empty() {
                let mut next = rest;
                next.extend(remaining);
                batches.push_front(next);
            } else if !remaining.is_empty() {
                batches.push_front(remaining);
            }
        } else {
            if !remaining.is_empty() {
                batches.push_front(remaining);
            }
        }

        print_batch(&report);
        reports.push(report);
    }

    worktree_remove(&repo, &scratch);
    let summary = write_summary(&run_dir, &base, &base_outcomes, &reports, opts.dry_run);
    let landed: usize = reports.iter().filter(|r| r.landed).count();
    let held: usize = reports.iter().map(|r| r.held.len()).sum();
    println!(
        "queue: {} batch(es), {} landed, {} held; head {}; summary {}",
        reports.len(),
        landed,
        held,
        reports.last().map(|r| r.head.as_str()).unwrap_or(base.as_ref()),
        summary.display()
    );
    if opts.dry_run || (held == 0 && reports.iter().all(|r| r.landed)) {
        0
    } else {
        1
    }
}
