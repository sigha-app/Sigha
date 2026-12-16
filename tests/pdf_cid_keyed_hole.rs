//! A font whose embedded program draws one cid and not another.
//!
//! The page renderer used to remember, per font, that the embedded program had
//! failed once, and take the substitute path for every later string in that
//! font - including strings the program could draw. The corpus cannot show it:
//! a TrueType subset answers yes for every cid, and the one document whose font
//! is unusable fails for all of them, so no corpus page has a drawable cid after
//! an undrawable one.
//!
//! This test writes such a font, byte by byte, and the page that uses it: a
//! CID-keyed CFF whose charset is `[0, 30]`, so cid 20 has no glyph and cid 30
//! does. The content draws cid 20 first and cid 30 second. If the renderer
//! remembers the first failure, the second string never reaches the program and
//! the page carries no font note; if it asks the program each time, the note is
//! there. Nothing binary is committed: the font is built in this file.

/// A CFF DICT integer, in the shortest form the format has.
fn dict_int(v: i32) -> Vec<u8> {
    match v {
        0 => vec![139],
        -107..=107 => vec![u8::try_from(v + 139).expect("a two-byte-range dict number")],
        _ => {
            let mut out = vec![28];
            out.extend_from_slice(&i16::try_from(v).expect("a dict number that fits sixteen bits").to_be_bytes());
            out
        }
    }
}

/// A CFF DICT operand for an offset: always the five-byte form, so the size of
/// a DICT does not depend on the value of the offsets inside it.
fn dict_off(v: usize) -> Vec<u8> {
    let mut out = vec![29];
    out.extend_from_slice(&u32::try_from(v).expect("an offset below four gigabytes").to_be_bytes());
    out
}

/// A CFF INDEX of the given items.
fn index(items: &[Vec<u8>]) -> Vec<u8> {
    if items.is_empty() {
        return vec![0, 0];
    }
    let mut out = Vec::new();
    out.extend_from_slice(&u16::try_from(items.len()).expect("fewer than 65536 items").to_be_bytes());
    let total: usize = items.iter().map(|i| i.len()).sum();
    let off_size = if total + 1 > 0xffff { 4 } else if total + 1 > 0xff { 2 } else { 1 };
    out.push(u8::try_from(off_size).expect("an offset size of one, two or four"));
    let mut at = 1usize;
    let put = |out: &mut Vec<u8>, v: usize| match off_size {
        1 => out.push(u8::try_from(v).expect("a one-byte offset")),
        2 => out.extend_from_slice(&u16::try_from(v).expect("a two-byte offset").to_be_bytes()),
        _ => out.extend_from_slice(&u32::try_from(v).expect("a four-byte offset").to_be_bytes()),
    };
    put(&mut out, at);
    for item in items {
        at += item.len();
        put(&mut out, at);
    }
    for item in items {
        out.extend_from_slice(item);
    }
    out
}

/// A two-glyph CID-keyed CFF: gid 0 is cid 0, gid 1 is cid 30, and cid 20 is
/// nothing at all. Each glyph is a 200-unit box, so a drawn glyph has ink.
fn cid_keyed_cff() -> Vec<u8> {
    let box_glyph = {
        let mut c = vec![139 + 100, 139 + 100, 21]; // 100 100 rmoveto
        c.extend_from_slice(&[28, 0x00, 0xC8, 139, 5]); // 200 0 rlineto
        c.extend_from_slice(&[139, 28, 0x00, 0xC8, 5]); // 0 200 rlineto
        c.extend_from_slice(&[28, 0xFF, 0x38, 139, 5]); // -200 0 rlineto
        c.push(14); // endchar
        c
    };
    let charstrings = index(&[box_glyph.clone(), box_glyph]);
    let private = Vec::new();
    let charset = {
        let mut c = vec![0u8]; // format 0
        c.extend_from_slice(&30u16.to_be_bytes()); // cid of gid 1
        c
    };
    let fdselect = vec![0u8, 0, 0]; // format 0, one face for both glyphs

    // The top dict is a fixed size: five bytes of operands for the ROS and five
    // for each of the four offsets, plus one byte an operator.
    let top_len = 3 + 2 + 6 + 6 + 7 + 7; // ROS (three one-byte operands and a two-byte operator), then CharStrings, charset (one-byte operators), FDArray, FDSelect (two-byte)
    let header = vec![1u8, 0, 4, 4];
    let name = index(&[]);
    let strings = index(&[]);
    let gsubrs = index(&[]);
    let top_index_size = 2 + 1 + 2 + top_len;

    let charstrings_at = header.len() + name.len() + top_index_size + strings.len() + gsubrs.len();
    let charset_at = charstrings_at + charstrings.len();
    let fdselect_at = charset_at + charset.len();
    let fdarray_at = fdselect_at + fdselect.len();
    let private_at = fdarray_at;
    // One face in the FDArray, pointing at the (empty) private dict.
    let mut face = dict_int(0);
    face.extend_from_slice(&dict_off(private_at));
    face.push(18); // Private
    let fdarray = index(&[face]);

    let mut top = Vec::new();
    top.extend_from_slice(&dict_int(0));
    top.extend_from_slice(&dict_int(0));
    top.extend_from_slice(&dict_int(0));
    top.extend_from_slice(&[0x0c, 0x1e]); // ROS
    top.extend_from_slice(&dict_off(charstrings_at));
    top.push(17); // CharStrings
    top.extend_from_slice(&dict_off(charset_at));
    top.push(15); // charset
    top.extend_from_slice(&dict_off(fdarray_at));
    top.extend_from_slice(&[0x0c, 0x24]); // FDArray
    top.extend_from_slice(&dict_off(fdselect_at));
    top.extend_from_slice(&[0x0c, 0x25]); // FDSelect
    assert_eq!(top.len(), top_len, "the top dict is the size the offsets were computed for");

    let mut out = Vec::new();
    out.extend_from_slice(&header);
    out.extend_from_slice(&name);
    out.extend_from_slice(&index(&[top]));
    out.extend_from_slice(&strings);
    out.extend_from_slice(&gsubrs);
    out.extend_from_slice(&charstrings);
    out.extend_from_slice(&charset);
    out.extend_from_slice(&fdselect);
    out.extend_from_slice(&fdarray);
    out.extend_from_slice(&private);
    out
}

/// A one-page PDF that draws cid 20 and then cid 30 in that font.
fn pdf_with(cff: &[u8]) -> Vec<u8> {
    let content = "BT /F1 12 Tf 20 100 Td <0014> Tj ET\nBT /F1 12 Tf 20 60 Td <001E> Tj ET\n";
    let mut objs: Vec<Vec<u8>> = Vec::new();
    objs.push(b"<< /Type /Catalog /Pages 2 0 R >>".to_vec());
    objs.push(b"<< /Type /Pages /Kids [3 0 R] /Count 1 >>".to_vec());
    objs.push(
        b"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 200 200] /Resources << /Font << /F1 5 0 R >> >> /Contents 4 0 R >>"
            .to_vec(),
    );
    let mut c = format!("<< /Length {} >>\nstream\n", content.len()).into_bytes();
    c.extend_from_slice(content.as_bytes());
    c.extend_from_slice(b"endstream");
    objs.push(c);
    objs.push(
        b"<< /Type /Font /Subtype /Type0 /BaseFont /HoleFont /Encoding /Identity-H /DescendantFonts [6 0 R] >>"
            .to_vec(),
    );
    objs.push(
        b"<< /Type /Font /Subtype /CIDFontType0 /BaseFont /HoleFont /CIDSystemInfo << /Registry (Adobe) /Ordering (Identity) /Supplement 0 >> /FontDescriptor 7 0 R /DW 1000 >>"
            .to_vec(),
    );
    objs.push(
        b"<< /Type /FontDescriptor /FontName /HoleFont /Flags 4 /FontBBox [0 0 1000 1000] /ItalicAngle 0 /Ascent 800 /Descent -200 /CapHeight 700 /StemV 80 /FontFile3 8 0 R >>"
            .to_vec(),
    );
    let mut ff = format!("<< /Length {} /Subtype /CIDFontType0C >>\nstream\n", cff.len()).into_bytes();
    ff.extend_from_slice(cff);
    ff.extend_from_slice(b"\nendstream");
    objs.push(ff);

    let mut out = b"%PDF-1.7\n".to_vec();
    let mut offsets = Vec::new();
    for (i, body) in objs.iter().enumerate() {
        offsets.push(out.len());
        out.extend_from_slice(format!("{} 0 obj\n", i + 1).as_bytes());
        out.extend_from_slice(body);
        out.extend_from_slice(b"\nendobj\n");
    }
    let xref = out.len();
    out.extend_from_slice(format!("xref\n0 {}\n", objs.len() + 1).as_bytes());
    out.extend_from_slice(b"0000000000 65535 f \n");
    for off in &offsets {
        out.extend_from_slice(format!("{off:010} 00000 n \n").as_bytes());
    }
    out.extend_from_slice(
        format!(
            "trailer\n<< /Size {} /Root 1 0 R >>\nstartxref\n{xref}\n%%EOF\n",
            objs.len() + 1
        )
        .as_bytes(),
    );
    out
}

#[test]
fn a_font_that_failed_once_still_draws_a_later_string() {
    let dir = std::env::temp_dir().join(format!("sigha-cid-hole-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let path = dir.join("hole.pdf");
    std::fs::write(&path, pdf_with(&cid_keyed_cff())).expect("the page writes");

    let pages = fileconv::pdf_read::render_pages(
        path.to_str().unwrap(),
        dir.to_str().unwrap(),
        "page",
        "png",
        72,
    )
    .expect("the page renders");
    let note = pages.first().and_then(|p| p.note.clone()).unwrap_or_default();
    assert!(
        note.contains("drawn from its embedded program by CID"),
        "the second string's cid is in the program, so it is drawn from it; got {note:?}"
    );
}
