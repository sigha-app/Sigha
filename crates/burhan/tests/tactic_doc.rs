//! The tactic list is read out of the enum, and every variant has a doc line.
//!
//! `burhan-calc --tactics` exists because a reader guessed `elim` where the
//! surface says `obtain`, and the word was there and documented. A list that is
//! written by hand answers that question once and drifts: this one is parsed from
//! `enum Tactic`, so the only way a word can be missing from it is a variant with
//! no doc comment - and that is what the first test refuses.

#[test]
fn every_tactic_carries_a_doc_line() {
    let table = burhan::tactic_doc::table();
    assert!(
        table.len() > 20,
        "the parser found {} variants, which is not the surface: an empty or short list is a \
         parser that measured nothing",
        table.len()
    );
    let mut seen: std::collections::BTreeSet<&str> = std::collections::BTreeSet::new();
    for (name, doc) in &table {
        assert!(
            !doc.is_empty(),
            "`{name}` is a tactic with no doc line; a word a reader cannot find is a word they \
             guess at"
        );
        assert!(seen.insert(name.as_str()), "`{name}` is listed twice");
    }
}

#[test]
fn the_list_carries_the_words_the_surface_uses() {
    let names: std::collections::BTreeSet<String> =
        burhan::tactic_doc::table().into_iter().map(|(n, _)| n).collect();
    for want in ["Obtain", "ObtainFirst", "Induction", "Identity", "Rewrite", "Subst"] {
        assert!(names.contains(want), "`{want}` is a tactic the surface uses and the list lacks");
    }
}
