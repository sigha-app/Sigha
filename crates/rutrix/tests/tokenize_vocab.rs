//! `train tokenize` numbers a name the way the corpus builder numbers it.
//!
//! The two used to disagree: the trainer counted a name whose bytes a merge already
//! spells, so its vocabulary was larger than the table and the names file give, and
//! every id after the first collision was shifted by one. An id shifted by one is a
//! different token to the model that was trained on it, which is why these two
//! assertions are about ids and not about a count, and why the id they compare is the
//! one `build.json` states rather than one typed here.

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
///
/// The id is the vocabulary's last, and the vocabulary is `build.json`'s: a number typed
/// here is a number that goes stale the next time an entry with a new name lands, which
/// is what happened to the 2725 this test carried.
#[test]
fn the_last_name_lands_on_the_last_id() {
    let build = std::fs::read_to_string("data/new/build.json").expect("the corpus's build.json");
    let max_id: u32 = build
        .lines()
        .find(|l| l.trim_start().starts_with("\"max_id\""))
        .and_then(|l| l.rsplit(':').next())
        .and_then(|n| n.trim().trim_end_matches(',').parse().ok())
        .expect("build.json states max_id");
    // The name to ask about is the last one `names.txt` carries, not a name typed here:
    // `zero_times` was the last until an entry named `zhegalkin_two_variables` landed, and
    // then this test asked about a name that was no longer last and called the vocabulary
    // wrong. The file is the list; the number comes from it.
    let names = std::fs::read_to_string("data/new/names.txt").expect("the corpus's names");
    let last = names.lines().filter(|l| !l.trim().is_empty()).last().expect("a name").trim();
    assert_eq!(
        ids_of(&format!("{last}\n")),
        vec![max_id, 10],
        "the last name did not land on the last id the vocabulary has"
    );
}
