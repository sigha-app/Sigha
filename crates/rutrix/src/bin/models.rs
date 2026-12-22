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
    let mut failed = 0;
    for spec in &specs {
        if !want.is_empty() && !want.iter().any(|w| w == &spec.id) {
            continue;
        }
        match models::fetch(&spec.id) {
            Ok(path) => println!("models: {} ok at {}", spec.id, path.display()),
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
