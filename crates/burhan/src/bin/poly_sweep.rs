//! `poly_sweep`: which steps of a proof are load-bearing, measured instead of argued.
//!
//! The surface of a proof is the blocks it spells out. A block that can come out and
//! leave the entry closing at the same theorem, with no more steps than it spends now,
//! was surface: the kernel re-derived it from what is left. This tool finds those blocks
//! (`--sweep`) and takes them out (`--apply`), and it re-runs the entry after each removal
//! rather than trusting the list, because a block that was removable on its own can stop
//! being removable once its neighbour is gone.
//!
//! The condition a block has to meet, and the only one: the entry still closes, its
//! `concl` and `hyps` are unchanged, and `t.steps() <= original.steps()`. A block whose
//! removal costs steps is a block that was doing work, and it stays where it is.
//!
//! What counts as a block, since a number is only as good as what it counts - this is the
//! critic's definition and not a wider one:
//!
//! * a run of rearrangement steps at one indentation - `subst`, `trans`, `symmetry`,
//!   `rewrite_in`, and a `cite` of a `cancel_common_` law;
//! * a `have` whose body is entirely rearrangement, or `identity`/`assumption`.
//!
//! So a block is a piece of surface the kernel can re-derive, not a line: a `have` that
//! proves something the poly does not already know is not a block, and this tool never
//! looks at it. On the library of `f59a04a` that definition finds 1088 blocks; the sweep
//! tries each one and the apply takes out the ones that leave the entry closing at no
//! more steps.

fn main() {
    if std::env::args().nth(1).as_deref() == Some("--apply") {
        // `--apply <path> [from to]`: remove the blocks that close at no more steps than
        // the entry already spends, one at a time, and rewrite the library in place with
        // each entry's `state:` line saying what it now costs. A range edits those entries
        // and copies the rest through, so a pass that does not fit in one run can be run
        // in pieces over the same file.
        let path = std::env::args().nth(2).expect("a library path");
        let from: usize = std::env::args().nth(3).and_then(|v| v.parse().ok()).unwrap_or(0);
        let to: usize = std::env::args().nth(4).and_then(|v| v.parse().ok()).unwrap_or(usize::MAX);
        apply(&path, from, to);
        return;
    }
    if std::env::args().nth(1).as_deref() == Some("--sweep") {
        // `--sweep <from> <to>`: the entries at those indices, so a long sweep can be run
        // in pieces without changing what it measures.
        let from: usize = std::env::args().nth(2).and_then(|v| v.parse().ok()).unwrap_or(0);
        let to: usize = std::env::args().nth(3).and_then(|v| v.parse().ok()).unwrap_or(usize::MAX);
        sweep(from, to, std::env::args().nth(4));
        return;
    }
    // `poly_sweep <file>` runs one script and prints what it says, which is how a
    // refusal is read after a line is taken out of an entry.
    if let Some(path) = std::env::args().nth(1) {
        let text = std::fs::read_to_string(&path).expect("the script");
        let base = burhan::kernel::Env::nat();
        let layered = burhan::kernel::Env::nat_with_layer();
        match burhan::kernel::run_script(&base, &text).or_else(|_| burhan::kernel::run_script(&layered, &text)) {
            Ok(t) => println!("poly_sweep: closed, {} steps", t.steps()),
            Err(e) => println!("poly_sweep: REFUSED {e}"),
        }
        return;
    }
    const LIBRARY: &str = include_str!("../../library.proofs");
    // The quotient layer is on for the entries that need it, which is how `probes` and
    // `library-page` run the library: every other entry runs in `Env::nat()`.
    let base = burhan::kernel::Env::nat();
    let layered = burhan::kernel::Env::nat_with_layer();
    let mut ok = 0usize;
    let mut failed: Vec<(String, String)> = Vec::new();
    for block in LIBRARY.split("=== ").skip(1) {
        let name = block.lines().next().unwrap_or("").trim().to_string();
        let Some(at) = block.find("script 1") else { continue };
        // The script runs to the first line that is not part of it: a `source:` note or
        // the next entry's header is not a tactic.
        let mut text = String::new();
        for line in block[at..].lines() {
            let keep = line.starts_with("script")
                || line.starts_with("goal:")
                || line.starts_with("steps:")
                || line.starts_with("  ")
                || line.trim().is_empty();
            if !keep {
                break;
            }
            text.push_str(line);
            text.push('\n');
        }
        let text = text.as_str();
        let first = burhan::kernel::run_script(&base, text);
        let result = match first {
            Ok(t) => Ok(t),
            Err(_) => burhan::kernel::run_script(&layered, text),
        };
        match result {
            Ok(_) => ok += 1,
            Err(e) => failed.push((name, e)),
        }
    }
    println!("poly_sweep: {ok} closed, {} failed", failed.len());
    for (name, e) in failed.iter().take(40) {
        println!("poly_sweep: FAILED {name}: {e}");
    }
}

/// The rearrangement blocks of one script: the lines a proof writes to change a shape.
///
/// A block is a run of adjacent lines at one indentation whose first word is one of
/// `subst`, `trans`, `symmetry`, `rewrite_in`, or a `have` whose whole body is those or
/// `identity`/`assumption`. The definition is the critic's, narrowed: a `have` whose body
/// proves something is a partial proof and not a rearrangement.
fn blocks(lines: &[String]) -> Vec<(usize, usize)> {
    let rearranging = |l: &String| {
        let t = l.trim();
        let first = t.split_whitespace().next().unwrap_or("");
        matches!(first, "subst" | "trans" | "symmetry" | "rewrite_in")
            || (first == "cite" && t.contains("cancel_common_"))
    };
    let indent = |l: &String| l.len() - l.trim_start().len();
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut i = 0usize;
    while i < lines.len() {
        let line = &lines[i];
        if rearranging(line) {
            let at = indent(line);
            let start = i;
            let mut end = i + 1;
            while end < lines.len() && rearranging(&lines[end]) && indent(&lines[end]) == at {
                end += 1;
            }
            out.push((start, end));
            i = end;
            continue;
        }
        // A `have` whose body is entirely rearrangement.
        if line.trim_start().starts_with("have ") {
            let at = indent(line);
            let mut end = i + 1;
            let mut body_ok = true;
            let mut any = false;
            while end < lines.len() && !lines[end].trim().is_empty() && indent(&lines[end]) > at {
                any = true;
                let t = lines[end].trim();
                let first = t.split_whitespace().next().unwrap_or("");
                if !(rearranging(&lines[end])
                    || matches!(first, "identity" | "assumption")
                    || (first == "cite" && t.contains("cancel_common_")))
                {
                    body_ok = false;
                }
                end += 1;
            }
            if any && body_ok {
                out.push((i, end));
                i = end;
                continue;
            }
        }
        i += 1;
    }
    out
}

/// Every block, removed once, run once: what closes without it and what does not.
fn sweep(from: usize, to: usize, path: Option<String>) {
    const LIBRARY: &str = include_str!("../../library.proofs");
    // The library in the tree, unless a path is given: a sweep of the file as it was
    // before a pass is how the blocks a pass left alone get named afterwards.
    let library = match &path {
        Some(p) => std::fs::read_to_string(p).expect("the library"),
        None => LIBRARY.to_string(),
    };
    let lib_text: &str = &library;
    let base = burhan::kernel::Env::nat();
    let layered = burhan::kernel::Env::nat_with_layer();
    let run = |text: &str| -> Result<burhan::kernel::Thm, String> {
        match burhan::kernel::run_script(&base, text) {
            Ok(t) => Ok(t),
            Err(_) => burhan::kernel::run_script(&layered, text),
        }
    };
    let (mut total_blocks, mut lines_removable, mut blocks_removable, mut broke, mut slower) =
        (0usize, 0usize, 0usize, 0usize, 0usize);
    let (mut heavy_entries, mut heavy_blocks) = (0usize, 0usize);
    let mut failures: Vec<String> = Vec::new();
    let mut costlier: Vec<String> = Vec::new();
    for (index, block) in lib_text.split("=== ").skip(1).enumerate() {
        if index < from || index >= to {
            continue;
        }
        let name = block.lines().next().unwrap_or("").trim().to_string();
        let Some(at) = block.find("script 1") else { continue };
        let mut text = String::new();
        for line in block[at..].lines() {
            let keep = line.starts_with("script")
                || line.starts_with("goal:")
                || line.starts_with("steps:")
                || line.starts_with("  ")
                || line.trim().is_empty();
            if !keep {
                break;
            }
            text.push_str(line);
            text.push('\n');
        }
        let Ok(original) = run(&text) else { continue };
        // An entry whose script costs more than this many kernel steps is counted and not
        // swept: re-running it once per block is what makes a sweep unbounded, and a
        // block count that says how many were left is more honest than a timeout.
        let heavy_at: usize = std::env::var("POLY_SWEEP_HEAVY").ok().and_then(|v| v.parse().ok()).unwrap_or(300);
        if original.steps() > heavy_at {
            if std::env::var("POLY_SWEEP_LIST").is_ok() {
                println!("heavy: {index} {name} steps {} blocks {}", original.steps(), blocks(&text.lines().map(|l| l.to_string()).collect::<Vec<_>>()).len());
            }
            heavy_blocks += blocks(&text.lines().map(|l| l.to_string()).collect::<Vec<_>>()).len();
            heavy_entries += 1;
            continue;
        }
        if std::env::var("POLY_SWEEP_PROGRESS").is_ok() {
            eprintln!("sweep: at {name} ({total_blocks} blocks so far)");
        }
        let lines: Vec<String> = text.lines().map(|l| l.to_string()).collect();
        for (start, end) in blocks(&lines) {
            total_blocks += 1;
            let mut cut: Vec<String> = Vec::new();
            for (i, l) in lines.iter().enumerate() {
                if i < start || i >= end {
                    cut.push(l.clone());
                }
            }
            let cut_text = cut.join("\n") + "\n";
            match run(&cut_text) {
                Ok(t) => {
                    // The same theorem, not a weaker one: the goal is the script's, so what
                    // is left to check is that nothing was assumed to get it.
                    if t.hyps() != original.hyps() || t.concl() != original.concl() {
                        broke += 1;
                        failures.push(format!("{name} [{start}..{end}]: closed with different hyps"));
                        continue;
                    }
                    blocks_removable += 1;
                    lines_removable += end - start;
                    if t.steps() > original.steps() {
                        slower += 1;
                        costlier.push(format!(
                            "{name} [{start}..{end}]: {} -> {} steps (+{})",
                            original.steps(),
                            t.steps(),
                            t.steps() - original.steps()
                        ));
                    }
                }
                Err(e) => {
                    broke += 1;
                    if failures.len() < 60 {
                        let short: String = e.chars().take(160).collect();
                        failures.push(format!("{name} [{start}..{end}]: {short}"));
                    }
                }
            }
        }
    }
    println!("sweep: entries {from}..{to}: {total_blocks} block(s) tried");
    println!("sweep: {blocks_removable} removable ({lines_removable} lines), {slower} of them cost more steps, {broke} broke");
    println!("sweep: not swept: {heavy_blocks} block(s) in {heavy_entries} entr(ies) over the step cap");
    println!("sweep: --- costlier ---");
    for c in costlier.iter().take(400) {
        println!("sweep:   {c}");
    }
    println!("sweep: --- broke ---");
    for f in failures.iter().take(25) {
        println!("sweep:   {f}");
    }
}

/// The blocks that can come out today, removed one at a time and re-checked each time.
fn apply(out: &str, from: usize, to: usize) {
    let library = std::fs::read_to_string(out).expect("the library");
    let base = burhan::kernel::Env::nat();
    let layered = burhan::kernel::Env::nat_with_layer();
    let run = |text: &str| -> Result<burhan::kernel::Thm, String> {
        match burhan::kernel::run_script(&base, text) {
            Ok(t) => Ok(t),
            Err(_) => burhan::kernel::run_script(&layered, text),
        }
    };
    let mut removed_blocks = 0usize;
    let mut removed_lines = 0usize;
    let mut skipped = 0usize;
    let head: Vec<&str> = library.lines().take_while(|l| l.starts_with('#')).collect();
    let mut written = head.join("\n") + "\n";
    for (index, block) in library.split("=== ").skip(1).enumerate() {
        if index < from || index >= to {
            written.push_str("=== ");
            written.push_str(block);
            continue;
        }
        let name = block.lines().next().unwrap_or("").trim().to_string();
        let Some(at) = block.find("script 1") else {
            written.push_str("=== ");
            written.push_str(block);
            continue;
        };
        let mut text = String::new();
        for line in block[at..].lines() {
            let keep = line.starts_with("script")
                || line.starts_with("goal:")
                || line.starts_with("steps:")
                || line.starts_with("  ")
                || line.trim().is_empty();
            if !keep {
                break;
            }
            text.push_str(line);
            text.push('\n');
        }
        let Ok(mut current) = run(&text) else {
            // An entry this tool cannot run is an entry whose `state:` line it must not
            // touch - and one it must not pass over in silence either: `circle_ring_one`
            // sat with a stale header for a day because the pass that would have fixed it
            // skipped the entry quietly. The line names it, and `library-page --check` is
            // the tool that measures the ones this one cannot.
            eprintln!(
                "apply: {name}: the script does not close in either environment, so its state line is left alone"
            );
            skipped += 1;
            written.push_str("=== ");
            written.push_str(block);
            continue;
        };
        // One block at a time, and a block comes out only when the entry still closes at
        // no more steps than it spends now: the surface's cost is part of the statement.
        loop {
            let lines: Vec<String> = text.lines().map(|l| l.to_string()).collect();
            let mut took = None;
            for (start, end) in blocks(&lines) {
                let mut cut: Vec<String> = Vec::new();
                for (i, l) in lines.iter().enumerate() {
                    if i < start || i >= end {
                        cut.push(l.clone());
                    }
                }
                let cut_text = cut.join("\n") + "\n";
                if let Ok(t) = run(&cut_text) {
                    if t.concl() == current.concl() && t.hyps() == current.hyps() && t.steps() <= current.steps() {
                        took = Some((start, end, cut_text, t));
                        break;
                    }
                }
            }
            match took {
                Some((start, end, cut_text, t)) => {
                    removed_blocks += 1;
                    removed_lines += end - start;
                    text = cut_text;
                    current = t;
                }
                None => break,
            }
        }
        if std::env::var("POLY_APPLY_PROGRESS").is_ok() {
            eprintln!("apply: at {name}: {removed_blocks} block(s) so far");
        }
        // The `state:` line says what the entry costs now.
        let mut entry = block.to_string();
        if let Some(at_state) = entry.find("state: ") {
            let end = entry[at_state..].find('\n').map(|i| at_state + i).unwrap_or(entry.len());
            // The word before `steps=` is the entry's own: `closed`, `open`, and
            // `closed-layer` for the ones that close only with the quotient layer on.
            // This tool measured the steps, not the layer, so it keeps that word.
            let old_line = &entry[at_state..end];
            let word = old_line
                .strip_prefix("state: ")
                .and_then(|rest| rest.split_whitespace().next())
                .unwrap_or(if current.hyps().is_empty() { "closed" } else { "open" })
                .to_string();
            let state = format!("state: {word} steps={} aux_vars={}", current.steps(), current.aux_vars());
            entry.replace_range(at_state..end, &state);
        }
        // The script's own text, with the blocks that came out.
        let at2 = entry.find("script 1").unwrap();
        let mut rebuilt = entry[..at2].to_string();
        rebuilt.push_str(&text);
        written.push_str("=== ");
        written.push_str(&rebuilt);
    }
    std::fs::write(out, written).expect("the output");
    println!("apply: {removed_blocks} block(s), {removed_lines} line(s) removed, {skipped} entr(ies) left alone");
}
