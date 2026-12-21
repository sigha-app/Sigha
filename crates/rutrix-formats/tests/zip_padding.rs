//! The alignment padding record, measured on the archive the writer writes.
//!
//! The record's length field is `(pad - 4) as u16` and the guard above it is
//! `pad > 65_535`, so the cast is exact only if the padding the writer computed
//! is what the record says. This test reads the archive back instead of trusting
//! the writer: for every alignment the public API accepts - 65_536 included,
//! which is the largest padding the guard admits - the member's bytes have to
//! start on the boundary, and the record's length field has to be the padding
//! minus the four bytes of record header.

use rutrix_formats::zip_write::ZipWriter;

/// The local header of the member named `name`: where the header starts, where
/// its extra field starts, and how long the extra field is.
fn local_header(archive: &[u8], name: &str) -> Option<(usize, usize, usize)> {
    let signature = [0x50u8, 0x4b, 0x03, 0x04];
    let mut at = 0;
    while at + 30 <= archive.len() {
        if archive[at..at + 4] == signature {
            let name_len = u16::from_le_bytes([archive[at + 26], archive[at + 27]]) as usize;
            let extra_len = u16::from_le_bytes([archive[at + 28], archive[at + 29]]) as usize;
            let name_at = at + 30;
            if name_at + name_len + extra_len <= archive.len()
                && &archive[name_at..name_at + name_len] == name.as_bytes()
            {
                return Some((at, name_at + name_len, extra_len));
            }
        }
        at += 1;
    }
    None
}

#[test]
fn the_padding_record_carries_the_padding_the_writer_computed() {
    for alignment in [1usize, 2, 4, 8, 64, 4096, 65_536] {
        for first in [0usize, 1, 7, 33, 1000, 60_000] {
            let mut writer = ZipWriter::new();
            writer
                .add("a", &vec![7u8; first])
                .expect("the first member is written");
            writer
                .add_aligned("b", b"payload", alignment)
                .expect("the aligned member is written");
            let archive = writer.finish().expect("the archive is written");
            let (_at, extra_at, extra_len) =
                local_header(&archive, "b").expect("the member's local header is in the archive");
            let data_at = extra_at + extra_len;
            assert_eq!(
                data_at % alignment,
                0,
                "alignment {alignment}, first {first}: the bytes start at {data_at}, which is not on the boundary"
            );
            if extra_len == 0 {
                continue;
            }
            assert!(
                extra_len <= 65_535,
                "alignment {alignment}, first {first}: the padding is {extra_len}, past the guard's bound"
            );
            assert_eq!(
                u16::from_le_bytes([archive[extra_at], archive[extra_at + 1]]),
                0xd935,
                "alignment {alignment}, first {first}: the record is not the alignment record"
            );
            let recorded = u16::from_le_bytes([archive[extra_at + 2], archive[extra_at + 3]]) as usize;
            assert_eq!(
                recorded,
                extra_len - 4,
                "alignment {alignment}, first {first}: the record says {recorded} and the padding is {extra_len}"
            );
        }
    }
}

#[test]
fn the_largest_alignment_the_writer_takes_writes_a_record_it_can_read_back() {
    let mut writer = ZipWriter::new();
    writer
        .add("a", &vec![7u8; 60_000])
        .expect("the first member is written");
    writer
        .add_aligned("b", b"payload", 65_536)
        .expect("the member on a 64 KiB boundary is written");
    let archive = writer.finish().expect("the archive is written");
    let (_at, extra_at, extra_len) =
        local_header(&archive, "b").expect("the member's local header is in the archive");
    assert!(
        extra_len > 60_000,
        "the padding is {extra_len}: this case is meant to be the large one"
    );
    assert_eq!((extra_at + extra_len) % 65_536, 0, "the bytes are on the boundary");
    assert_eq!(
        u16::from_le_bytes([archive[extra_at + 2], archive[extra_at + 3]]) as usize,
        extra_len - 4,
        "the record carries the whole padding"
    );
}

#[test]
fn an_alignment_a_record_cannot_hold_is_refused_by_name() {
    // The padding a 64 KiB boundary asks for is the distance to the next
    // multiple of 65 536, so a first member whose header and name end three
    // bytes short of one is the case that needs 3 bytes of padding - and three
    // bytes is not a record, so the padding grows to 65 539 and a record's
    // length field cannot hold it.
    let mut writer = ZipWriter::new();
    writer
        .add(&"x".repeat(65_468), b"hi")
        .expect("the first member is written");
    let error = writer
        .add_aligned("b", b"p", 65_536)
        .expect_err("the padding does not fit in a record");
    assert_eq!(
        error,
        rutrix_formats::zip_write::Error::AlignmentPadding {
            alignment: 65_536,
            padding: 65_539
        },
        "the refusal names the alignment it could not meet and the padding it would need"
    );
    assert!(
        format!("{error}").contains("extra field record carries at most 65535"),
        "the message says what the limit is, not that the member is too large: {error}"
    );
}
