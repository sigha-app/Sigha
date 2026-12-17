//! `cargo xtask compose`: the composition graph over the library, under the tree's name.
//!
//! The command is `burhan::compose_cli::cli`, the same function `burhan-compose` runs, so
//! the two front ends cannot drift: what one prints is what the other prints.
//!
//! **This dispatch has not been built or run.** The front end that was measured is
//! `burhan-compose`: `xtask` links the whole workspace, and the machine this was written
//! on has one gigabyte of memory, where the root crate does not finish building. The
//! logic below is one call into code that was compiled and run; the line that reaches it
//! has not been. Build it before trusting it, and do not read its presence here as
//! evidence that it was checked.

pub fn run(args: &[String]) -> i32 {
    burhan::compose_cli::cli(args, &["compose"])
}
