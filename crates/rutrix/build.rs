//! The model's width, fixed at build time from the environment.
//!
//! `D` is a compile-time constant because every table in the model is sized from it, and the
//! window, the blocks and the head are all multiples of it. Making it a runtime field would
//! touch every line of the model; a build script keeps it one line and one environment variable.
//!
//! `RUTRIX_D` sets the width and `RUTRIX_SLOTS` the lookup table's rows. A build that sets
//! neither is 256 and 512, so no existing build changes.

use std::env;
use std::fs;
use std::path::PathBuf;

fn main() {
    println!("cargo:rerun-if-env-changed=RUTRIX_D");
    let width: usize = env::var("RUTRIX_D")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(256);
    // the binary projections pack a row into u64 words, so the width has to be a whole number of
    // them; anything else would silently drop the tail of every row
    assert!(
        width >= 64 && width.is_multiple_of(64),
        "RUTRIX_D is {width}; it has to be at least 64 and a multiple of it"
    );
    // the lookup table's rows: how many triples share a slot. A bigger table collides less and
    // costs V floats a row, so the curve over this number is a curve over memory.
    println!("cargo:rerun-if-env-changed=RUTRIX_SLOTS");
    let slots: usize = env::var("RUTRIX_SLOTS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(512);
    assert!(slots >= 8, "RUTRIX_SLOTS is {slots}; it has to be at least 8");
    let out = PathBuf::from(env::var("OUT_DIR").expect("cargo sets OUT_DIR"));
    fs::write(
        out.join("dim.rs"),
        format!("pub const D: usize = {width};\npub const LOOKUP_SLOTS: usize = {slots};\n"),
    )
    .expect("the generated width");
}
