//! The alignment a caller may ask for is the number the writer refuses past.

use rutrix_formats::zip_write::ZipWriter;

/// `zip_write::ZipWriter::add_aligned`, `alignment == 0 || !alignment.is_power_of_two() || alignment > 65_536`
#[test]
fn the_largest_alignment_is_taken_and_one_step_past_it_is_refused() {
    let mut zip = ZipWriter::new();
    zip.add_aligned("a.bin", b"one", 65_536)
        .expect("65536 is the largest alignment the writer takes");
    for bad in [0usize, 3, 131_072] {
        match zip.add_aligned("b.bin", b"two", bad) {
            Err(e) => {
                let said = format!("{e:?}");
                assert!(said.contains("BadAlignment"), "the refusal names the alignment, and it said: {said}");
            }
            Ok(()) => panic!("alignment {bad} must be refused"),
        }
    }
    println!("alignment = 65536 taken, 0/3/131072 refused");
}
