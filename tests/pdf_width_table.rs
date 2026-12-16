//! The width table states each glyph's own advance, not the advance of the run
//! it first appeared in.
//!
//! The shaper folds kerning into `x_advance` in place: `shaper.rs` sets it from
//! the font's `hmtx` table and then GPOS, and the `kern` fallback, modify it. The
//! PDF writer pinned a glyph's `/W` width from the first shaped occurrence
//! (`pdf_write.rs`, the `or_insert` in `used`), so a glyph whose first appearance
//! was a kerned pair stated the kerned width and every later occurrence of it was
//! drawn at the unkerned one. A reader sees that gap as a word break.
//!
//! `F.Foo` is the smallest input that shows it: the first `F` is kerned against
//! the `.`, so `F` is pinned narrow, and the second `F` - the one before `o` -
//! is drawn at the unkerned advance. poppler read the page back as `F.F oo`.
//!
//! The test converts through the public path and reads the page back with this
//! tree's own reader, so it fails on the width table and not on a rendering
//! detail: what it compares is text, and the text is what a person reads.

fn convert_text_to_pdf(name: &str, text: &str) -> (std::path::PathBuf, String) {
    let dir = std::env::temp_dir().join(format!("sigha-pdf-width-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    let source = dir.join(format!("{name}.txt"));
    std::fs::write(&source, text).expect("the input writes");
    let out = dir.join(format!("{name}.pdf"));
    let args = fileconv::Args {
        input: source.to_string_lossy().into_owned(),
        target: out.to_string_lossy().into_owned(),
        ..Default::default()
    };
    fileconv::convert(&args).expect("the page converts");
    let read = fileconv::pdf_text::extract(out.to_str().expect("a path")).expect("the page reads back");
    (out, read)
}

/// The `/W` array of the page a text makes: glyph id to the width the page
/// states for it, in thousandths of an em.
///
/// The array is written as `[ 17 [278] 41 [611] ]`: a starting glyph id and then
/// the widths of it and its successors, one run per gap in the ids.
fn stated_widths(text: &str) -> std::collections::BTreeMap<u16, i32> {
    let (path, _) = convert_text_to_pdf(&format!("w{}", text.len()), text);
    let bytes = std::fs::read(&path).expect("the page is a file");
    let pdf = String::from_utf8_lossy(&bytes).into_owned();
    let at = pdf.find("/W [").expect("every font states its widths") + "/W [".len();
    let mut out = std::collections::BTreeMap::new();
    let mut gid: Option<u16> = None;
    let mut depth = 0usize;
    let body = pdf[at..].replace('[', " [ ").replace(']', " ] ");
    for token in body.split_whitespace() {
        match token {
            "" => {}
            "[" => depth += 1,
            "]" => {
                if depth == 0 {
                    break;
                }
                depth -= 1;
                gid = None;
            }
            number => {
                if depth > 0 {
                    if let (Some(g), Ok(w)) = (gid, number.parse::<i32>()) {
                        out.insert(g, w);
                        gid = None;
                    }
                } else if let Ok(g) = number.parse::<u16>() {
                    gid = Some(g);
                }
            }
        }
    }
    out
}

/// The defect itself, read off the page the writer produced.
///
/// `F.Foo` is five characters, and the first `F` is kerned against the `.`. The
/// page has to state the same width for `F` as a page where the first `F` is not
/// kerned: the width is the font's advance for the glyph, and kerning is where the
/// pen goes, not how wide the glyph is. Before the fix this read 500 for the
/// kerned page and 611 for the other one, which is what made poppler read the
/// page back as `F.F oo`.
#[test]
fn a_glyph_states_one_width_whichever_run_it_first_appeared_in() {
    let kerned = stated_widths("F.Foo\n");
    let plain = stated_widths("Foo F. Format\n");
    let mut compared = 0usize;
    for (gid, width) in &kerned {
        let Some(other) = plain.get(gid) else { continue };
        assert_eq!(
            width, other,
            "glyph {gid} is stated as {width} in the kerned page and {other} in the plain one"
        );
        compared += 1;
    }
    assert!(compared >= 2, "the two pages share `F` and `o`: compared {compared} glyph(s)");
}

/// The reproducer as a person sees it: five characters in, five out.
#[test]
fn the_five_character_input_reads_back_as_written() {
    let (_, read) = convert_text_to_pdf("f-foo", "F.Foo\n");
    assert_eq!(read.trim(), "F.Foo", "the page reads back as written: {read:?}");
}

/// The control, which was right before the fix and has to stay right: here the
/// first `F` is not kerned, so the pinned width was the font's own by accident.
#[test]
fn a_control_where_the_first_appearance_is_not_kerned_still_reads_clean() {
    let (_, read) = convert_text_to_pdf("foo-format", "Foo F. Format\n");
    assert_eq!(read.trim(), "Foo F. Format", "the control reads back as written: {read:?}");
}

/// A word whose letters are kerned somewhere else on the page: `PROFILE` has an
/// `F` kerned against the `I`, and every other `F` is drawn at the stated width.
#[test]
fn a_word_split_by_a_kerned_glyph_reads_back_whole() {
    let (_, read) = convert_text_to_pdf(
        "profile",
        "PROFILE\nTIFF\nFLAC\nSigha reads TIFF, FLAC and PDF.\n",
    );
    let words: Vec<&str> = read.split_whitespace().collect();
    for fragment in ["PROF", "ILE", "TIF", "LAC"] {
        assert!(
            !words.iter().any(|w| *w == fragment),
            "`{fragment}` is half of a word, and a half is what the kerned width table made: {read:?}"
        );
    }
    assert_eq!(
        read.trim(),
        "PROFILE TIFF FLAC Sigha reads TIFF, FLAC and PDF.",
        "every word reads back whole: {read:?}"
    );
}
