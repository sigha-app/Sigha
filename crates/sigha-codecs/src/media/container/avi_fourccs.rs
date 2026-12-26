//! The four-byte names an AVI file is built from.
//!
//! The writer in `media/container/avi_mux.rs` emits a chunk and the reader in
//! `media/container/avi.rs` looks for that same chunk by name. Twelve of these
//! names were written as byte literals in both files and nothing tied them
//! together: a name that differs by one letter on one side turns a chunk the
//! writer wrote into one the reader walks past, and the file still opens, with
//! less in it and no error anywhere.
//!
//! The codec names a stream carries (`avc1`, `H264`, `MJPG`) are values inside
//! the file rather than the shape of it, and they stay where they are read.

pub const RIFF: &[u8; 4] = b"RIFF";
pub const LIST: &[u8; 4] = b"LIST";
pub const AVI_: &[u8; 4] = b"AVI ";
pub const HDRL: &[u8; 4] = b"hdrl";
pub const AVIH: &[u8; 4] = b"avih";
pub const STRL: &[u8; 4] = b"strl";
pub const STRH: &[u8; 4] = b"strh";
pub const STRF: &[u8; 4] = b"strf";
pub const MOVI: &[u8; 4] = b"movi";
pub const IDX1: &[u8; 4] = b"idx1";
pub const VIDS: &[u8; 4] = b"vids";
pub const AUDS: &[u8; 4] = b"auds";

#[cfg(test)]
mod tests {
    use super::*;

    /// No two names are the same four bytes: a copied line that kept its
    /// literal would make the writer emit one chunk where the reader expects
    /// another, and both would compile.
    #[test]
    fn every_chunk_name_is_its_own_four_bytes() {
        let names = [
            RIFF,
            LIST,
            AVI_,
            HDRL,
            AVIH,
            STRL,
            STRH,
            STRF,
            MOVI,
            IDX1,
            VIDS,
            AUDS,
        ];
        let mut seen = std::collections::BTreeMap::new();
        for name in names {
            if let Some(other) = seen.insert(name, stringify!(name)) {
                panic!("{other} and its neighbour are both {name:?}");
            }
        }
        assert_eq!(names.len(), 12);
    }
}
