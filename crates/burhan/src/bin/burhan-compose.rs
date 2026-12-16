//! `burhan-compose`: the composition graph over the library, and the script a path builds.
//!
//! The command itself is `burhan::compose_cli::cli`, shared with `cargo xtask compose`;
//! this file is the front end that lets it be run without the workspace.

use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    ExitCode::from(burhan::compose_cli::cli(&args, &[]) as u8)
}
