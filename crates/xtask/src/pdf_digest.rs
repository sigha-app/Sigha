//! `pdf-digest`: what a folder of PDFs prints through the text reader, one row
//! per file, so two trees can be compared with `diff` instead of an opinion.
//!
//! The rows are the reader's answer, not a claim about it: the relative path,
//! the pages it produced, the characters it read, a sha256 of the text it read,
//! and whether the file opened at all. A file that does not open is a row with
//! the error in it and never a skipped line - a harness that drops what it
//! cannot read reports a clean run over the files it happened to like.
//!
//! Two layers, one command, because they answer different questions:
//!
//! - **A report.** `--dir DIR --out FILE.tsv` writes the rows for a folder on
//!   this machine. The real measurement is a person's own files, and their
//!   folder is not in git and not in CI; the file is compared by hand.
//! - **A check.** `--check FILE.tsv --dir DIR` recomputes and refuses any row
//!   that moved. The tree's own fixture is the only input CI can have, and a
//!   digest that changes there is a reader that changed its answer.
//!
//! The row count is compared with the file count and a disagreement is a
//! failure: the harness cannot be short of a file and report a clean run.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

const USAGE: &str = "usage: cargo xtask pdf-digest --dir DIR [--out FILE.tsv]
       cargo xtask pdf-digest --check FILE.tsv --dir DIR";

/// One file's answer from the text reader.
struct Row {
    path: String,
    pages: usize,
    chars: usize,
    digest: String,
    result: String,
}

pub fn run(args: &[String]) -> i32 {
    let mut dir: Option<String> = None;
    let mut out: Option<String> = None;
    let mut check: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--dir" => {
                i += 1;
                match args.get(i) {
                    Some(v) => dir = Some(v.clone()),
                    None => {
                        eprintln!("{USAGE}");
                        return 2;
                    }
                }
            }
            "--out" => {
                i += 1;
                match args.get(i) {
                    Some(v) => out = Some(v.clone()),
                    None => {
                        eprintln!("{USAGE}");
                        return 2;
                    }
                }
            }
            "--check" => {
                i += 1;
                match args.get(i) {
                    Some(v) => check = Some(v.clone()),
                    None => {
                        eprintln!("{USAGE}");
                        return 2;
                    }
                }
            }
            other => {
                eprintln!("pdf-digest: unknown argument `{other}`");
                eprintln!("{USAGE}");
                return 2;
            }
        }
        i += 1;
    }
    let Some(dir) = dir else {
        eprintln!("{USAGE}");
        return 2;
    };
    let root = Path::new(&dir);
    let files = match pdfs(root) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("pdf-digest: {e}");
            return 2;
        }
    };
    let mut rows = Vec::with_capacity(files.len());
    for file in &files {
        rows.push(measure(root, file));
    }
    if rows.len() != files.len() {
        eprintln!(
            "pdf-digest: {} rows for {} files - the harness is short of a file, which is a bug in the harness and not in the folder",
            rows.len(),
            files.len()
        );
        return 1;
    }
    let text = render(&rows);
    match check {
        Some(expected) => {
            let want = match std::fs::read_to_string(&expected) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("pdf-digest: cannot read {expected}: {e}");
                    return 2;
                }
            };
            compare(&want, &text, &expected)
        }
        None => {
            match out {
                Some(path) => {
                    if let Err(e) = std::fs::write(&path, &text) {
                        eprintln!("pdf-digest: cannot write {path}: {e}");
                        return 2;
                    }
                    eprintln!("pdf-digest: {} rows for {} files, written to {path}", rows.len(), files.len());
                }
                None => {
                    print!("{text}");
                    eprintln!("pdf-digest: {} rows for {} files", rows.len(), files.len());
                }
            }
            0
        }
    }
}

/// Every PDF under `dir`, deepest path last, so two runs of the same folder
/// produce the same order.
fn pdfs(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut out = Vec::new();
    walk(dir, &mut out).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    out.sort();
    Ok(out)
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in std::fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        if path.is_dir() {
            walk(&path, out)?;
            continue;
        }
        let is_pdf = path
            .extension()
            .is_some_and(|x| x.eq_ignore_ascii_case("pdf"));
        if is_pdf {
            out.push(path);
        }
    }
    Ok(())
}

/// What the reader says about one file. A file that does not open keeps its row:
/// the result column carries the error, and the page and character counts are
/// zero because there was nothing to count.
fn measure(root: &Path, path: &Path) -> Row {
    let rel = path
        .strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .into_owned();
    let bytes = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) => {
            return Row { path: rel, pages: 0, chars: 0, digest: empty_digest(), result: format!("error: {e}") };
        }
    };
    match rutrix_formats::pdf_text::extract_pages(&bytes) {
        Ok((pages, _stats)) => {
            let mut text = String::new();
            for page in &pages {
                if let rutrix_formats::pdf_text::PageBody::Text(t) = &page.outcome {
                    if !text.is_empty() {
                        text.push('\n');
                    }
                    text.push_str(t);
                }
            }
            Row {
                path: rel,
                pages: pages.len(),
                chars: text.chars().count(),
                digest: hex(&rutrix_hash::sha2::sha256(text.as_bytes())),
                result: "ok".to_string(),
            }
        }
        Err(e) => Row { path: rel, pages: 0, chars: 0, digest: empty_digest(), result: format!("error: {e}") },
    }
}

fn empty_digest() -> String {
    hex(&rutrix_hash::sha2::sha256(b""))
}

fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn render(rows: &[Row]) -> String {
    let mut out = String::new();
    for row in rows {
        let _ = writeln!(
            out,
            "{}\t{}\t{}\t{}\t{}",
            row.path, row.pages, row.chars, row.digest, row.result
        );
    }
    out
}

/// The check: every row has to be the row the reader produces now, and a row the
/// run does not produce is a file that left the folder or a harness that lost it.
fn compare(expected: &str, measured: &str, name: &str) -> i32 {
    let mut bad = 0usize;
    let want: Vec<&str> = expected.lines().filter(|l| !l.trim().is_empty()).collect();
    let have: Vec<&str> = measured.lines().filter(|l| !l.trim().is_empty()).collect();
    for (i, line) in want.iter().enumerate() {
        match have.get(i) {
            Some(got) if got == line => {}
            Some(got) => {
                bad += 1;
                println!("pdf-digest: row {} moved\n  was: {line}\n  now: {got}", i + 1);
            }
            None => {
                bad += 1;
                println!("pdf-digest: row {} is gone: {line}", i + 1);
            }
        }
    }
    for line in have.iter().skip(want.len()) {
        bad += 1;
        println!("pdf-digest: a row the record does not have: {line}");
    }
    if bad == 0 {
        println!("pdf-digest: {} rows, all as recorded in {name}", want.len());
        0
    } else {
        eprintln!("pdf-digest: {bad} of {} rows disagree with {name}", want.len());
        1
    }
}
