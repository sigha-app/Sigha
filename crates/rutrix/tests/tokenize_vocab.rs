//! `train tokenize` numbers a name the way the corpus builder numbers it.
//!
//! The two used to disagree: the trainer counted a name whose bytes a merge already
//! spells, so it reported a vocabulary of 2756 for a table and a names file whose run
//! says 2726, and every id after the first collision was shifted by one. An id shifted
//! by one is a different token to the model that was trained on it, which is why these
//! two assertions are about ids and not about a count.

use std::path::PathBuf;

/// The ids `train tokenize` writes for a text, using the tree's own table and names.
fn ids_of(text: &str) -> Vec<u32> {
    // One directory per text, because the tests run in parallel in one process and a
    // shared scratch path makes one test read the other's ids.
    let dir = std::env::temp_dir().join(format!(
        "rutrix-tokenize-{}-{}",
        std::process::id(),
        text.len()
    ));
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    let input = dir.join("in.txt");
    let out = dir.join("out.ids");
    std::fs::write(&input, text).expect("the input");
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let run = std::process::Command::new(env!("CARGO_BIN_EXE_rutrix"))
        .arg("train")
        .arg("tokenize")
        .arg(root.join("data/new/mixture.hex"))
        .arg(root.join("data/new/names.txt"))
        .arg(&input)
        .arg(&out)
        .output()
        .expect("the binary runs");
    assert!(
        run.status.success(),
        "tokenize failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    let bytes = std::fs::read(&out).expect("the ids");
    bytes
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect()
}

/// A name whose bytes a merge already spells takes the merge's id.
///
/// `In` is one of the 30 names `mixture.hex` already spells, so it is one id and the
/// vocabulary does not grow. Counting it anyway is what made the trainer say 2756.
#[test]
fn a_name_a_merge_already_spells_takes_the_merges_id() {
    assert_eq!(ids_of("In\n"), vec![686, 10], "`In` is a merge's id, and `\\n` is a byte");
}

/// The last name lands on the last id, so nothing was counted twice on the way.
#[test]
fn the_last_name_lands_on_the_last_id() {
    assert_eq!(ids_of("zero_times\n"), vec![2725, 10], "2726 ids, 0..=2725");
}
