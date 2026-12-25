//! The element ids a Matroska file is made of.
//!
//! The reader in `media/container/mkv.rs` and the writer in `enc/mkv_write.rs`
//! have to agree on every one of these: the writer emits an id and the reader
//! looks for that same id, so a value that drifts on one side turns a file the
//! writer produced into one the reader skips, with no error anywhere. They were
//! two lists - thirty-four names in the writer, twenty-four in the reader,
//! twenty of them in both - and nothing compared them.
//!
//! The values are EBML's, not ours; what is stated here is the one list both
//! sides read.

/// The EBML header.
pub const ID_EBML_HEADER: u64 = 0x1A45DFA3;
pub const ID_EBML_VERSION: u64 = 0x4286;
pub const ID_EBML_READ_VERSION: u64 = 0x42F7;
pub const ID_EBML_MAX_ID_LENGTH: u64 = 0x42F2;
pub const ID_EBML_MAX_SIZE_LENGTH: u64 = 0x42F3;
pub const ID_DOC_TYPE: u64 = 0x4282;
pub const ID_DOC_TYPE_VERSION: u64 = 0x4287;
pub const ID_DOC_TYPE_READ_VERSION: u64 = 0x4285;


/// The segment and its information.
pub const ID_SEGMENT: u64 = 0x18538067;
pub const ID_INFO: u64 = 0x1549A966;
pub const ID_TIMECODE_SCALE: u64 = 0x2AD7B1;
pub const ID_DURATION: u64 = 0x4489;
pub const ID_MUXING_APP: u64 = 0x4D80;
pub const ID_WRITING_APP: u64 = 0x5741;


/// The tracks.
pub const ID_TRACKS: u64 = 0x1654AE6B;
pub const ID_TRACK_ENTRY: u64 = 0xAE;
pub const ID_TRACK_NUMBER: u64 = 0xD7;
pub const ID_TRACK_UID: u64 = 0x73C5;
pub const ID_TRACK_TYPE: u64 = 0x83;
pub const ID_FLAG_LACING: u64 = 0x9C;
pub const ID_CODEC_ID: u64 = 0x86;
pub const ID_CODEC_PRIVATE: u64 = 0x63A2;
pub const ID_DEFAULT_DURATION: u64 = 0x23E383;
pub const ID_CODEC_DELAY: u64 = 0x56AA;


/// Video and audio.
pub const ID_VIDEO: u64 = 0xE0;
pub const ID_PIXEL_WIDTH: u64 = 0xB0;
pub const ID_PIXEL_HEIGHT: u64 = 0xBA;
pub const ID_AUDIO: u64 = 0xE1;
pub const ID_SAMPLING_FREQ: u64 = 0xB5;
pub const ID_CHANNELS: u64 = 0x9F;
pub const ID_BIT_DEPTH: u64 = 0x6264;


/// The clusters and their blocks.
pub const ID_CLUSTER: u64 = 0x1F43B675;
pub const ID_CLUSTER_TIMECODE: u64 = 0xE7;
pub const ID_SIMPLE_BLOCK: u64 = 0xA3;
pub const ID_BLOCK_GROUP: u64 = 0xA0;
pub const ID_BLOCK: u64 = 0xA1;
pub const ID_DISCARD_PADDING: u64 = 0x75A2;

#[cfg(test)]
mod tests {
    use super::*;

    /// No two element ids are the same number: a copied line that kept its
    /// value would make the writer emit one element where the reader expects
    /// another, and both would compile.
    #[test]
    fn every_element_id_is_its_own_number() {
        let ids = [
            ID_EBML_HEADER,
            ID_EBML_VERSION,
            ID_EBML_READ_VERSION,
            ID_EBML_MAX_ID_LENGTH,
            ID_EBML_MAX_SIZE_LENGTH,
            ID_DOC_TYPE,
            ID_DOC_TYPE_VERSION,
            ID_DOC_TYPE_READ_VERSION,
            ID_SEGMENT,
            ID_INFO,
            ID_TIMECODE_SCALE,
            ID_DURATION,
            ID_MUXING_APP,
            ID_WRITING_APP,
            ID_TRACKS,
            ID_TRACK_ENTRY,
            ID_TRACK_NUMBER,
            ID_TRACK_UID,
            ID_TRACK_TYPE,
            ID_FLAG_LACING,
            ID_CODEC_ID,
            ID_CODEC_PRIVATE,
            ID_DEFAULT_DURATION,
            ID_CODEC_DELAY,
            ID_VIDEO,
            ID_PIXEL_WIDTH,
            ID_PIXEL_HEIGHT,
            ID_AUDIO,
            ID_SAMPLING_FREQ,
            ID_CHANNELS,
            ID_BIT_DEPTH,
            ID_CLUSTER,
            ID_CLUSTER_TIMECODE,
            ID_SIMPLE_BLOCK,
            ID_BLOCK_GROUP,
            ID_BLOCK,
            ID_DISCARD_PADDING,
        ];
        let mut seen = std::collections::BTreeMap::new();
        for id in ids {
            if let Some(other) = seen.insert(id, stringify!(id)) {
                panic!("{id:#x} is {other} and also an id next to it");
            }
        }
        assert_eq!(ids.len(), 37);
    }
}
