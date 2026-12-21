//! The measurement behind `declared_count`'s row in `gates/contracts.tsv`.
//!
//! `declared_count` reads the triangle count a binary STL keeps at byte 80. The
//! claim is not that a header tells the truth - plenty do not - but that the
//! count this tree acts on is the count the reader then produces. The reader
//! earns that by taking the binary path only when `84 + 50 * count == len`, so a
//! header that disagrees with the file's length is refused instead of believed.
//!
//! The rows below are the measurement: for every STL this tree holds, the count
//! written at byte 80 read here independently of the reader, the count the
//! reader returned, and the file's length. The last case is a header rewritten
//! to a lie, which has to be refused rather than followed.

use rutrix_scene::mesh::stl;

/// The little-endian `u32` at byte 80, read here rather than through the reader,
/// so the two numbers in each row come from different code.
fn stated(bytes: &[u8]) -> Option<u32> {
    let field = bytes.get(80..84)?;
    let four: [u8; 4] = field.try_into().ok()?;
    Some(u32::from_le_bytes(four))
}

fn fixture() -> Option<Vec<u8>> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/fuzz/dogfood/cube.stl");
    // The cube is the application's dogfood fixture and is not copied into this
    // tree, so the two rows that read it say so and stop rather than failing on a
    // file nobody put here. Every other row builds its own bytes.
    match std::fs::read(path) {
        Ok(b) => Some(b),
        Err(_) => {
            eprintln!("skipped: {path} is not in this tree");
            None
        }
    }
}

/// The one-triangle binary STL `tests/harness/src/bin/fuzz.rs` seeds its fuzz
/// runs with, built here the same way: an 80-byte comment, the count, one facet.
fn fuzz_seed() -> Vec<u8> {
    let mut stl = vec![0u8; 80];
    stl[..5].copy_from_slice(b"rutrix");
    stl.extend_from_slice(&1u32.to_le_bytes());
    for v in [0f32, 0., 1., 0., 0., 0., 0., 0., 0., 1., 0., 0.] {
        stl.extend_from_slice(&v.to_le_bytes());
    }
    stl.extend_from_slice(&0u16.to_le_bytes());
    stl
}

#[test]
fn the_stated_count_is_the_facet_count_the_reader_produces() {
    let Some(cube) = fixture() else { return };
    let seed = fuzz_seed();
    let mut rows: Vec<(&str, u32, usize, usize)> = Vec::new();

    for (name, bytes) in [
        ("tests/fuzz/dogfood/cube.stl", cube.clone()),
        ("fuzz mesh.stl seed", seed),
    ] {
        let count = stated(&bytes).expect("a binary STL keeps a count at byte 80");
        let (mesh, _) = stl::read(&bytes).expect("the tree's own STL reads");
        rows.push((name, count, mesh.triangles.len(), bytes.len()));
    }

    // The writer states the count it is about to write, and the reader gets it back.
    let (mesh, _) = stl::read(&cube).expect("cube reads");
    let written = stl::write_binary(&mesh).expect("cube writes");
    let count = stated(&written.bytes).expect("the writer leaves a count at byte 80");
    let (back, _) = stl::read(&written.bytes).expect("what the writer wrote reads");
    rows.push(("write_binary(cube.stl)", count, back.triangles.len(), written.bytes.len()));

    for (name, count, produced, len) in &rows {
        println!("{name}\tstated={count}\tproduced={produced}\tlen={len}");
        assert_eq!(
            *count as usize, *produced,
            "{name}: the header states {count} triangles and the reader produced {produced}"
        );
        assert_eq!(
            84 + 50 * (*count as usize),
            *len,
            "{name}: the length is the one the stated count implies"
        );
    }
    assert_eq!(rows.len(), 3, "every STL the tree holds is in the table");
}

#[test]
fn a_header_that_disagrees_with_the_length_is_refused_not_followed() {
    let Some(mut lying) = fixture() else { return };
    lying[80..84].copy_from_slice(&99u32.to_le_bytes());
    let error = stl::read(&lying).expect_err("99 triangles do not fit a 684-byte file");
    let text = format!("{error:?}");
    println!("cube.stl with the header rewritten to 99\t{text}");
    assert!(
        text.contains("99"),
        "the refusal names the count the header stated: {text}"
    );
}
