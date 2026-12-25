//! The four-byte names an ISO base media file is built from.
//!
//! The writer in `enc/mp4_write.rs` emits a box and the reader in
//! `media/container/mp4.rs` looks for that same box by name. Twenty-four of
//! these names were written as byte literals in both files, in fifty-five
//! places, and nothing tied them together: a name that differs by one letter
//! on one side turns a box the writer wrote into one the reader walks past,
//! with no error anywhere.
//!
//! Each is `&[u8; 4]` because that is what a byte literal is, so a call site
//! reads the same as it did with the literal in place.

pub const OPUS: &[u8; 4] = b"Opus";
pub const ALAC: &[u8; 4] = b"alac";
pub const AVC1: &[u8; 4] = b"avc1";
pub const AVCC: &[u8; 4] = b"avcC";
pub const CO64: &[u8; 4] = b"co64";
pub const CTTS: &[u8; 4] = b"ctts";
pub const DINF: &[u8; 4] = b"dinf";
pub const DREF: &[u8; 4] = b"dref";
pub const EDTS: &[u8; 4] = b"edts";
pub const ELST: &[u8; 4] = b"elst";
pub const ESDS: &[u8; 4] = b"esds";
pub const FLAC: &[u8; 4] = b"fLaC";
pub const FTYP: &[u8; 4] = b"ftyp";
pub const HDLR: &[u8; 4] = b"hdlr";
pub const ISO2: &[u8; 4] = b"iso2";
pub const ISOM: &[u8; 4] = b"isom";
pub const MDAT: &[u8; 4] = b"mdat";
pub const MDHD: &[u8; 4] = b"mdhd";
pub const MDIA: &[u8; 4] = b"mdia";
pub const MINF: &[u8; 4] = b"minf";
pub const MOOF: &[u8; 4] = b"moof";
pub const MOOV: &[u8; 4] = b"moov";
pub const MP41: &[u8; 4] = b"mp41";
pub const MP4A: &[u8; 4] = b"mp4a";
pub const MVHD: &[u8; 4] = b"mvhd";
pub const SMHD: &[u8; 4] = b"smhd";
pub const SOUN: &[u8; 4] = b"soun";
pub const STBL: &[u8; 4] = b"stbl";
pub const STCO: &[u8; 4] = b"stco";
pub const STSC: &[u8; 4] = b"stsc";
pub const STSD: &[u8; 4] = b"stsd";
pub const STSS: &[u8; 4] = b"stss";
pub const STSZ: &[u8; 4] = b"stsz";
pub const STTS: &[u8; 4] = b"stts";
pub const TFHD: &[u8; 4] = b"tfhd";
pub const TKHD: &[u8; 4] = b"tkhd";
pub const TRAF: &[u8; 4] = b"traf";
pub const TRAK: &[u8; 4] = b"trak";
pub const TRUN: &[u8; 4] = b"trun";
pub const URL_: &[u8; 4] = b"url ";
pub const VIDE: &[u8; 4] = b"vide";
pub const VMHD: &[u8; 4] = b"vmhd";

#[cfg(test)]
mod tests {
    use super::*;

    /// No two names are the same four bytes: a copied line that kept its
    /// literal would make the writer emit one box where the reader expects
    /// another, and both would compile.
    #[test]
    fn every_box_name_is_its_own_four_bytes() {
        let names = [
            OPUS,
            ALAC,
            AVC1,
            AVCC,
            CO64,
            CTTS,
            DINF,
            DREF,
            EDTS,
            ELST,
            ESDS,
            FLAC,
            FTYP,
            HDLR,
            ISO2,
            ISOM,
            MDAT,
            MDHD,
            MDIA,
            MINF,
            MOOF,
            MOOV,
            MP41,
            MP4A,
            MVHD,
            SMHD,
            SOUN,
            STBL,
            STCO,
            STSC,
            STSD,
            STSS,
            STSZ,
            STTS,
            TFHD,
            TKHD,
            TRAF,
            TRAK,
            TRUN,
            URL_,
            VIDE,
            VMHD,
        ];
        let mut seen = std::collections::BTreeMap::new();
        for name in names {
            if let Some(other) = seen.insert(name, stringify!(name)) {
                panic!("{other} and its neighbour are both {name:?}");
            }
        }
        assert_eq!(names.len(), 42);
    }
}
