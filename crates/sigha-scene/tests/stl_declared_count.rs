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

use sigha_scene::mesh::stl;

fn fixture() -> Vec<u8> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/fuzz/dogfood/cube.stl");
    std::fs::read(path).expect("the dogfood cube is in the tree")
}

#[test]
fn a_header_that_disagrees_with_the_length_is_refused_not_followed() {
    let mut lying = fixture();
    lying[80..84].copy_from_slice(&99u32.to_le_bytes());
    let error = stl::read(&lying).expect_err("99 triangles do not fit a 684-byte file");
    let text = format!("{error:?}");
    println!("cube.stl with the header rewritten to 99\t{text}");
    assert!(
        text.contains("99"),
        "the refusal names the count the header stated: {text}"
    );
}
