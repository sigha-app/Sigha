//! The font notes a page carries belong to the caller, not to stderr.
//!
//! A rendered page used to announce, on stderr, which program each font was
//! drawn from: one line per font per render, on a path any caller reaches. That
//! is a library writing on someone else's console. The notes now travel in the
//! page's own report, and this test holds them there: it writes a PDF with this
//! tree's own writer, renders it back, and reads the note the page carries.
//!
//! It is a test on the decision rather than on the pixels: what a caller is
//! told about a font is the thing that changed, and the drawing is untouched.

use fileconv::{Args, convert};

#[test]
fn the_fonts_a_page_was_drawn_with_are_in_its_report() {
    let dir = std::env::temp_dir().join(format!("sigha-font-notes-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let src = dir.join("in.txt");
    std::fs::write(&src, "\u{645}\u{631}\u{62d}\u{628}\u{627} hello\n").unwrap();

    let a = Args {
        input: src.to_str().unwrap().to_string(),
        target: dir.join("out.pdf").to_str().unwrap().to_string(),
        out_dir: dir.to_str().unwrap().to_string(),
        ..Args::default()
    };
    convert(&a).expect("the tree writes a PDF from a text file");

    let pages = fileconv::pdf_read::render_pages(
        a.target.as_str(),
        dir.to_str().unwrap(),
        "page",
        "png",
        72,
    )
    .expect("the page it just wrote renders");
    let note = pages
        .first()
        .and_then(|p| p.note.clone())
        .unwrap_or_default();

    assert!(
        note.contains("drawn from its embedded program by CID"),
        "the page reports which program its fonts were drawn from, got {note:?}"
    );
    assert!(
        !note.contains("not drawn by CID"),
        "every font this tree writes is one it can draw, got {note:?}"
    );
}
