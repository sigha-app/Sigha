//! The definition table, counted over the library.
//!
//! `docs/INVENTORY.md` used to be counted by hand at a named commit and went stale: it said
//! 606 entries and named 106 definitions while the tree had 628 and 32. The same function
//! prints the page (`burhan-index --inventory`) and checks it (`xtask tables`), so a
//! document of numbers cannot drift from the tree it describes.
//!
//! WHAT IS COUNTED, and why it is not a search over the source: `neg`, `divmod` and `le` are
//! also names of kernel rules, so a text search over the tree counts `kernel::neg` against
//! `defs::neg` and calls a definition popular when it is the rule that is used. The count
//! here is over the library: how many times `Name(` appears, and how many entries name it at
//! least once. Those are the proofs that break if the expansion changes.

/// The rows of the table, most-named first, with the unnamed ones on one line.
pub fn table_text(library: &str) -> String {
    let defs = crate::defs::table();
    let mut names: Vec<String> = defs.names().into_iter().map(str::to_string).collect();
    names.extend(defs.propositions().iter().map(|p| p.name.clone()));
    names.sort();
    names.dedup();

    let blocks: Vec<&str> = library.split("\n=== ").skip(1).collect();
    let mut rows: Vec<(String, usize, usize)> = names
        .into_iter()
        .map(|name| {
            let needle = format!("{name}(");
            let occurrences = library.matches(needle.as_str()).count();
            let entries = blocks.iter().filter(|b| b.contains(needle.as_str())).count();
            (name, entries, occurrences)
        })
        .collect();
    rows.sort_by(|a, b| b.1.cmp(&a.1).then(b.2.cmp(&a.2)).then(a.0.cmp(&b.0)));

    let unnamed: Vec<&(String, usize, usize)> = rows.iter().filter(|r| r.1 == 0).collect();
    let mut out = String::from("| definition | entries | occurrences |\n| --- | --- | --- |\n");
    for (name, entries, occurrences) in rows.iter().filter(|r| r.1 > 0) {
        out.push_str(&format!("| `{name}` | {entries} | {occurrences} |\n"));
    }
    if !unnamed.is_empty() {
        let names = unnamed
            .iter()
            .map(|(n, _, _)| format!("`{n}`"))
            .collect::<Vec<_>>()
            .join(" ");
        out.push_str(&format!("| {names} | 0 | 0 |\n"));
    }
    out.push_str(&format!(
        "\n{} definitions. **{} of them are named by no entry at all.**\n",
        rows.len(),
        unnamed.len()
    ));
    out
}
