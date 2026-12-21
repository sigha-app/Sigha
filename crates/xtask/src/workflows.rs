//! A workflow expression inside a `run:` is substituted before the shell parses the
//! line, so a quote or a backtick in the value is code by the time bash reads it. The
//! rule - a value that is not ours reaches a script through `env:` and is quoted there -
//! is written at the top of the workflows; this is the check that it holds.
//!
//! It reads the workflow files and looks inside every `run:` scalar, block or inline.
//! One `${{` there is a failure, whatever it names: the point is that the rule is
//! mechanical rather than remembered.

use std::path::{Path, PathBuf};

const WORKFLOWS: &str = ".github/workflows";

struct Hit {
    file: String,
    line: usize,
    text: String,
}

pub fn run(args: &[String]) -> i32 {
    let mut check = false;
    let mut root = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--check" => check = true,
            "--root" => {
                i += 1;
                match args.get(i) {
                    Some(d) => root = PathBuf::from(d),
                    None => {
                        eprintln!("workflows: --root needs a directory");
                        return 2;
                    }
                }
            }
            other => {
                eprintln!("workflows: unknown argument `{other}`");
                return 2;
            }
        }
        i += 1;
    }
    if !check {
        eprintln!("workflows: only --check is implemented");
        return 2;
    }

    let (scripts, hits) = scan(&root);
    for h in &hits {
        eprintln!(
            "workflows: {}:{} has an expression inside a run: script",
            h.file, h.line
        );
        eprintln!("  {}", h.text);
    }
    if hits.is_empty() {
        println!(
            "workflows: {scripts} run: scripts across the workflow files, none of them carries an expression"
        );
        0
    } else {
        eprintln!(
            "workflows: {} of {scripts} run: scripts carry an expression. A value that is not ours goes through env: and is quoted; it is never written into the script text",
            hits.len()
        );
        1
    }
}

/// Count the `run:` scalars, and name every one of them that carries an expression.
fn scan(root: &Path) -> (usize, Vec<Hit>) {
    let dir = root.join(WORKFLOWS);
    let mut files: Vec<PathBuf> = match std::fs::read_dir(&dir) {
        Ok(entries) => entries
            .filter_map(|e| e.ok())
            .map(|e| e.path())
            .filter(|p| {
                matches!(
                    p.extension().and_then(|e| e.to_str()),
                    Some("yml") | Some("yaml")
                )
            })
            .collect(),
        Err(_) => return (0, Vec::new()),
    };
    files.sort();

    let mut scripts = 0;
    let mut hits = Vec::new();
    for path in files {
        let name = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .display()
            .to_string();
        let Ok(text) = std::fs::read_to_string(&path) else {
            continue;
        };
        let lines: Vec<&str> = text.lines().collect();
        let mut i = 0;
        while i < lines.len() {
            let line = lines[i];
            let Some((indent, rest)) = run_key(line) else {
                i += 1;
                continue;
            };
            scripts += 1;
            let trimmed = rest.trim();
            if !trimmed.starts_with('|') && !trimmed.starts_with('>') {
                // inline scalar: `run: cargo xtask ...`
                if rest.contains("${{") {
                    hits.push(Hit {
                        file: name.clone(),
                        line: i + 1,
                        text: line.trim().to_string(),
                    });
                }
                i += 1;
                continue;
            }
            // block scalar: every following line indented deeper than the key
            let mut j = i + 1;
            while j < lines.len() {
                let body = lines[j];
                if body.trim().is_empty() {
                    j += 1;
                    continue;
                }
                let deeper = body.len() - body.trim_start().len();
                if deeper <= indent {
                    break;
                }
                if body.contains("${{") {
                    hits.push(Hit {
                        file: name.clone(),
                        line: j + 1,
                        text: body.trim().to_string(),
                    });
                }
                j += 1;
            }
            i = j;
        }
    }
    (scripts, hits)
}

/// The indentation and the text after `run:` when this line is a `run:` key.
fn run_key(line: &str) -> Option<(usize, &str)> {
    let indent = line.len() - line.trim_start().len();
    let body = line.trim_start();
    let body = body.strip_prefix("- ").unwrap_or(body);
    let rest = body.strip_prefix("run:")?;
    // `runs-on:` and friends are not this key.
    if rest.starts_with(|c: char| c.is_alphanumeric() || c == '_') {
        return None;
    }
    Some((indent, rest))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_run_key_is_found_and_a_similar_key_is_not() {
        assert_eq!(run_key("        run: cargo test"), Some((8, " cargo test")));
        assert_eq!(run_key("      - run: |"), Some((6, " |")));
        assert_eq!(run_key("      runs-on: ubuntu-latest"), None);
        assert_eq!(run_key("      name: run: not this"), None);
    }

    #[test]
    fn an_expression_in_a_block_is_reported_and_env_is_not() {
        let dir = std::env::temp_dir().join("xtask-workflows-test");
        let wf = dir.join(WORKFLOWS);
        std::fs::create_dir_all(&wf).expect("temp dir");
        std::fs::write(
            wf.join("a.yml"),
            "name: a\njobs:\n  j:\n    steps:\n      - env:\n          V: ${{ inputs.v }}\n        run: |\n          echo \"$V\"\n      - run: echo ok\n      - run: echo ${{ inputs.v }}\n",
        )
        .expect("write");
        let (scripts, hits) = scan(&dir);
        assert_eq!(scripts, 3);
        assert_eq!(hits.len(), 1);
        assert_eq!(hits[0].line, 10);
        std::fs::remove_dir_all(&dir).ok();
    }
}
