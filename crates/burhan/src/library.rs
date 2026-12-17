//! One entry of `crates/burhan/library.proofs`, read by name.
//!
//! The library is the single source of every proof in this tree: an entry is a
//! script, and a test that runs a proof reads it here rather than carrying a second
//! copy of the text.
//!
//! What was here before this was a `rows()` index - every registered theorem
//! rebuilt through the kernel, with its module, its occurrence count and its place
//! in the call graph. It walked `catalogue::MODULES`, and the `derived()` lists
//! those modules registered left with the hand-built theorems at 333e7b89, so it
//! returned an empty vector and `examples/library.rs` wrote a file of zero rows. An
//! index that is empty looks like coverage and is not, so both went.

/// One entry's script, by name: the body the interpreter runs, without the header
/// lines (`===`, `source:`, `state:`, `why:`) it never sees.
pub fn script(name: &str) -> Option<String> {
    let library = include_str!("../library.proofs");
    let entry = library
        .split("=== ")
        .find(|e| e.starts_with(name) && e[name.len()..].starts_with('\n'))?;
    let body: Vec<&str> = entry
        .lines()
        .skip(1)
        .filter(|l| {
            !l.starts_with("source: ") && !l.starts_with("state: ") && !l.starts_with("why: ")
        })
        .collect();
    Some(body.join("\n") + "\n")
}
