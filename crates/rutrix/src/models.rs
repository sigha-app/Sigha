//! The model files this crate fetches, pinned by byte count and sha256.
//!
//! `models.sha256` is the spec: one row per file - id, bytes, sha256, and the one URL it
//! comes from. A row is a pin, not a note. A model file that changed upstream, or a URL that
//! now serves another quantisation, produces different numbers, and a number measured on a
//! file nobody pinned cannot be rebuilt from the tree.
//!
//! `cargo run -p rutrix --bin models [id...]` fetches through this table and refuses a file
//! that does not match it, deleting what it downloaded. `Model`'s demo download goes through
//! [`fetch`] for the same reason: the file a number was measured on is the file the tree pins.

use std::path::{Path, PathBuf};

use rutrix_hash::sha2::Sha256;

/// One row of `models.sha256`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Spec {
    pub id: String,
    pub bytes: u64,
    pub sha256: String,
    pub url: String,
}

/// Where the table lives: beside the crate, not beside the working directory, so the tool and
/// the library find the same file from any directory they are run in.
pub fn manifest_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("models.sha256")
}

/// Where a pinned file is downloaded to.
pub fn models_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("models")
}

/// Parse the table. Blank lines and `#` comments are skipped; a row that does not have four
/// tab-separated fields is an error rather than a silently ignored line.
pub fn parse_manifest(text: &str) -> Result<Vec<Spec>, String> {
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let line = line.trim_end_matches('\r');
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() != 4 {
            return Err(format!(
                "models.sha256:{}: a row is `id<TAB>bytes<TAB>sha256<TAB>url`, and this line has {} field(s)",
                n + 1,
                fields.len()
            ));
        }
        let bytes: u64 = fields[1].parse().map_err(|e| {
            format!("models.sha256:{}: `{}` is not a byte count: {e}", n + 1, fields[1])
        })?;
        if fields[2].len() != 64 || !fields[2].bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!(
                "models.sha256:{}: `{}` is not a sha256",
                n + 1,
                fields[2]
            ));
        }
        out.push(Spec {
            id: fields[0].to_string(),
            bytes,
            sha256: fields[2].to_ascii_lowercase(),
            url: fields[3].to_string(),
        });
    }
    if out.is_empty() {
        return Err("models.sha256: no rows".to_string());
    }
    Ok(out)
}

/// The table as the tree carries it.
pub fn specs() -> Result<Vec<Spec>, String> {
    let path = manifest_path();
    let text = std::fs::read_to_string(&path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    parse_manifest(&text)
}

fn hex(digest: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for b in digest {
        s.push(char::from_digit((b >> 4) as u32, 16).unwrap_or('0'));
        s.push(char::from_digit((b & 0xf) as u32, 16).unwrap_or('0'));
    }
    s
}

/// Check a file's bytes against its row: the byte count first (cheap, and it catches a
/// truncated download before hashing anything), then the sha256.
pub fn check(spec: &Spec, data: &[u8]) -> Result<(), String> {
    if data.len() as u64 != spec.bytes {
        return Err(format!(
            "{}: expected {} bytes, got {}",
            spec.id,
            spec.bytes,
            data.len()
        ));
    }
    let mut h = Sha256::new();
    h.update(data);
    let got = hex(&h.finish());
    if got != spec.sha256 {
        return Err(format!(
            "{}: expected sha256 {}, got {}",
            spec.id, spec.sha256, got
        ));
    }
    Ok(())
}

/// The same check, on a file, without holding it: 1 MiB at a time into the streaming hasher.
///
/// `check` takes a `&[u8]`, which is fine for the tests and not fine for a model: reading a
/// 1.07 GB file whole needs more memory than the review box has (1.9 GB), and the process is
/// killed - measured, not supposed. The memory this needs is one 1 MiB buffer, whatever the
/// file's size.
pub fn check_file(spec: &Spec, path: &Path) -> Result<(u64, String), String> {
    use std::io::Read;

    let mut f = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let meta = f.metadata().map_err(|e| format!("{}: {e}", path.display()))?;
    if meta.len() != spec.bytes {
        return Err(format!(
            "{}: expected {} bytes, got {}",
            spec.id,
            spec.bytes,
            meta.len()
        ));
    }
    let mut h = Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let n = f.read(&mut buf).map_err(|e| format!("{}: {e}", path.display()))?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    let got = hex(&h.finish());
    if got != spec.sha256 {
        return Err(format!(
            "{}: expected sha256 {}, got {}",
            spec.id, spec.sha256, got
        ));
    }
    // The numbers that were checked, not a second read of the file: a caller that prints
    // them is printing the measurement that passed, and cannot print a different one.
    Ok((meta.len(), got))
}

/// The row for `id`, or an error naming what the table does have.
pub fn spec_for(id: &str) -> Result<Spec, String> {
    let all = specs()?;
    match all.iter().find(|s| s.id == id) {
        Some(s) => Ok(s.clone()),
        None => Err(format!(
            "models.sha256 has no row for `{id}`; it pins: {}",
            all.iter().map(|s| s.id.as_str()).collect::<Vec<_>>().join(", ")
        )),
    }
}

/// Fetch one pinned file and return its path, verified size and digest, or an error.
///
/// An existing file is hashed, not trusted: a partial download or a file that changed
/// upstream has to be caught here or every number measured afterwards is a number on
/// something else. A file that does not match is deleted, so the next run fetches again
/// instead of measuring the wrong file twice.
///
/// The file is hashed in 1 MiB pieces (`check_file`), so the memory this needs does not grow
/// with it: the first version read the whole file into a `Vec`, which passed on a 428 MB model
/// and was killed on a 1.07 GB one.
pub fn fetch_verified(id: &str) -> Result<(PathBuf, u64, String), String> {
    let spec = spec_for(id)?;
    let dir = models_dir();
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let path = dir.join(&spec.id);
    if path.exists() {
        match check_file(&spec, &path) {
            Ok(v) => return Ok((path, v.0, v.1)),
            Err(e) => {
                eprintln!("models: {e} - deleting it and fetching again");
                let _ = std::fs::remove_file(&path);
            }
        }
    }
    println!("models: fetching {} ({} bytes)", spec.id, spec.bytes);
    let status = std::process::Command::new("curl")
        .args(["-sSfL", "--max-time", "900", "-o"])
        .arg(&path)
        .arg(&spec.url)
        .status()
        .map_err(|e| format!("curl: {e}"))?;
    if !status.success() {
        let _ = std::fs::remove_file(&path);
        return Err(format!("{}: curl exited {status}", spec.id));
    }
    match check_file(&spec, &path) {
        Ok(v) => Ok((path, v.0, v.1)),
        Err(e) => {
            let _ = std::fs::remove_file(&path);
            Err(format!("{e}; the download was deleted"))
        }
    }
}

pub fn fetch(id: &str) -> Result<PathBuf, String> {
    fetch_verified(id).map(|(p, _, _)| p)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row() -> Spec {
        Spec {
            id: "example.gguf".to_string(),
            bytes: 3,
            sha256: "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad".to_string(),
            url: "https://example.invalid/example.gguf".to_string(),
        }
    }

    /// Both directions: the bytes the row pins are accepted, and a file that differs by one
    /// byte is refused. A check that cannot fail is the thing this test exists not to be.
    #[test]
    fn a_pinned_file_is_accepted_and_a_changed_one_is_refused() {
        let spec = row();
        assert_eq!(check(&spec, b"abc"), Ok(()), "the pinned bytes must be accepted");

        let mut changed = *b"abc";
        changed[2] = b'd';
        let err = check(&spec, &changed).expect_err("a changed byte must be refused");
        assert!(err.contains("sha256"), "the refusal names the digest: {err}");

        let short = check(&spec, b"ab").expect_err("a short file must be refused");
        assert!(short.contains("expected 3 bytes"), "the refusal names the size: {short}");
    }

    /// The table the tree carries parses, every row is a real pin, and the two files the
    /// crate fetches are in it.
    #[test]
    fn the_table_the_tree_carries_parses_and_pins_the_files_the_crate_fetches() {
        let specs = specs().expect("models.sha256 must parse");
        let ids: Vec<&str> = specs.iter().map(|s| s.id.as_str()).collect();
        assert!(ids.contains(&"qwen2.5-0.5b-instruct-q4_0.gguf"), "the demo's file: {ids:?}");
        assert!(ids.contains(&"qwen2.5-0.5b-instruct-q4_k_m.gguf"), "the Q6_K file: {ids:?}");
        assert!(ids.contains(&"qwen2.5-1.5b-instruct-q4_0.gguf"), "the speculative target: {ids:?}");
        for s in &specs {
            assert!(s.bytes > 0, "{}: a row with no byte count", s.id);
            assert!(s.url.starts_with("https://"), "{}: {}", s.id, s.url);
        }
    }

    #[test]
    fn a_malformed_row_is_an_error_not_a_skipped_line() {
        let err = parse_manifest("only-one-field\n").expect_err("a short row must be refused");
        assert!(err.contains("field"), "the refusal names the shape: {err}");
        assert!(err.contains(":1:"), "the refusal names the line: {err}");
        let err = parse_manifest("a\tnot-a-number\t").expect_err("a bad byte count must be refused");
        assert!(err.contains("byte count") || err.contains("field"), "{err}");
    }
}
