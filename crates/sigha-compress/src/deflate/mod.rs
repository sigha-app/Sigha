// A DEFLATE/zlib port, where the window and the Huffman tables are sized by the
// format and the readers check the stream before they index it. Every other
// module in this crate keeps the deny, and inside this one the exception is
// granted per submodule below - only to the ones that need it, so a file added
// beside them is not exempt until somebody writes the grant for it.

/// The shortest run DEFLATE can encode as a match, and the longest.
///
/// Both are the format's, not either encoder's: a length below three is a
/// literal, and the length code with the largest base tops out at two hundred
/// and fifty-eight. The two encoders in this module each wrote the pair, and an
/// encoder that drifted would emit a length no decoder can read back.
///
/// The hash table's width and the chain depth are *not* here: those are what an
/// encoder trades speed for ratio with, and the two encoders are free to choose
/// differently.
pub const MIN_MATCH: usize = 3;
pub const MAX_MATCH: usize = 258;

pub mod crc;
#[allow(clippy::indexing_slicing, clippy::expect_used)]
pub mod enc;
#[allow(clippy::indexing_slicing, clippy::expect_used)]
pub mod inflate;
#[allow(clippy::indexing_slicing, clippy::expect_used)]
pub mod zlib;

pub use enc as deflate;

pub use enc::Scratch;

#[cfg(test)]
mod tests {
    use super::*;

    /// Both encoders read the two match limits from here, so a run longer than
    /// either of them would allow still round trips: the compressor and the
    /// inflater agree on where a match ends.
    #[test]
    fn both_encoders_round_trip_a_long_run() {
        assert_eq!(MIN_MATCH, 3);
        assert_eq!(MAX_MATCH, 258);
        let mut data: Vec<u8> = Vec::new();
        for _ in 0..64 {
            data.extend_from_slice(b"the same sentence, over and over. ");
        }
        data.extend_from_slice(&[0u8; 300]);
        for (name, packed) in [("enc", enc::deflate(&data)), ("zlib", zlib::deflate_raw(&data))] {
            let back = inflate::inflate(&packed, data.len() + 1);
            assert_eq!(back.ok().as_deref(), Some(data.as_slice()), "{name}: the inflater refused a stream this crate wrote");
        }
    }
}
