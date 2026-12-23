//! `poly_sweep --apply` writes into the library, so what it writes is checked here.
//!
//! The first pass it ever ran rewrote every `state:` line as `closed` or `open`, which
//! turned `real_lift_identity` from `closed-layer` into `closed` and made `proved` read
//! 628 instead of 627. The tool measured the steps; the layer is the entry's own word and
//! is not the tool's to change.

use std::process::Command;

const FIXTURE: &str = "\
# a fixture: one entry that closes on a rule of the layer
=== fixture_layer_entry
layer: on
source: this entry closes on a rule of `LAYER`, which is why its state is `closed-layer` and not `closed`.
state: closed-layer steps=2 aux_vars=1
script 1
goal: forall a. lift(\\x. x, quot(a)) = a
steps:
  intros
  quot_lift_compute
";

#[test]
fn a_layer_entry_keeps_its_word_through_a_pass() {
    let dir = std::env::temp_dir().join(format!("poly-sweep-state-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory for the fixture");
    let lib = dir.join("library.proofs");
    std::fs::write(&lib, FIXTURE).expect("the fixture");

    let out = Command::new(env!("CARGO_BIN_EXE_poly_sweep"))
        .arg("--apply")
        .arg(&lib)
        .arg("0")
        .arg("1")
        .output()
        .expect("run poly_sweep");
    assert!(
        out.status.success(),
        "poly_sweep failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    let after = std::fs::read_to_string(&lib).expect("the library after the pass");
    assert!(
        after.contains("state: closed-layer steps="),
        "the pass rewrote the entry's state word; the file now says:\n{after}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}
