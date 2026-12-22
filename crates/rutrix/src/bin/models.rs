//! `models`: fetch the model files `models.sha256` pins, and refuse anything that does not
//! match.
//!
//!     cargo run -p rutrix --bin models              every row
//!     cargo run -p rutrix --bin models <id>...      the rows named
//!
//! The pin is the point. A model file that changed upstream, or a URL that now serves a
//! different quantisation, produces different numbers; a number measured on an unpinned file
//! cannot be rebuilt, and one measured on a file that quietly changed cannot be trusted.
//! A file that does not match its row is deleted, so the next run fetches it again instead
//! of measuring the wrong file twice.

use rutrix::models;

fn main() {
    let want: Vec<String> = std::env::args().skip(1).collect();
    let specs = match models::specs() {
        Ok(s) => s,
        Err(e) => {
            eprintln!("models: {e}");
            std::process::exit(1);
        }
    };
    // A name the table does not pin is a failure, not a line that matches nothing: the first
    // version printed nothing and exited 0 for an unknown id, which reads as "that file is
    // fine" when it means "that file was never checked".
    let mut failed = 0;
    for id in &want {
        if !specs.iter().any(|s| &s.id == id) {
            eprintln!(
                "models: models.sha256 has no row for `{id}`; it pins: {}",
                specs.iter().map(|s| s.id.as_str()).collect::<Vec<_>>().join(", ")
            );
            failed += 1;
        }
    }
    for spec in &specs {
        if !want.is_empty() && !want.iter().any(|w| w == &spec.id) {
            continue;
        }
        match models::fetch_verified(&spec.id) {
            Ok((path, bytes, sha)) => println!(
                "models: {} ok at {} ({} bytes, sha256 {})",
                spec.id,
                path.display(),
                bytes,
                sha
            ),
            Err(e) => {
                eprintln!("models: {e}");
                failed += 1;
            }
        }
    }
    if failed > 0 {
        std::process::exit(1);
    }
}
