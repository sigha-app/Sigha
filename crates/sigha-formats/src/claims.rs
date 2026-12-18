//! The claims this crate makes about the numbers it writes, one row each.
//!
//! A claim here is a sentence about a narrowing cast: what the number is, the
//! guard that makes it safe, and the field it goes into. `sigha_claims::claim!`
//! expands it into a test that runs with this crate and a `Claim` the gate reads,
//! so the row and the arithmetic are one source.
//!
//! Each row says which of three kinds it is, in the line above it, and there is
//! no fourth: `proven:` names the theorem in `crates/burhan` that carries it,
//! `described:` names a measured row, and `unknown:` says what would have to be
//! known first. `cargo xtask claims` refuses a claim with none of the three.

use sigha_claims::{claim, claims_list};

// The most bytes one part of a package may be, as `Limits::DOCUMENT` states it:
// the ceiling a table's row index is under, because a row costs a byte of it.
const MAX_PART: u64 = 64 << 20;

// A member's length is measured into the `u32` the central directory holds.
//
// unknown: the theorem that carried this left with the hand-built proofs at 333e7b89, and the claim did not; the guard is `MAX_BYTES` and the `claim!` test measures the ceiling it refuses past
claim!(
    zip_member_bytes_fit_u32,
    site: "crates/sigha-formats/src/zip_write.rs::add_entry | self.central.extend_from_slice(&(bytes.len() as u32).to_le_bytes());",
    claim: "a member's length is measured into the u32 the central directory holds",
    limit: "MAX_BYTES (u32::MAX): add_entry refuses a member past it before it writes the header",
    ceiling: crate::zip_write::MAX_BYTES as u128,
    fits: u32,
);

// A member's offset is measured into the `u32` the central directory holds.
//
// unknown: the theorem that carried this left with the hand-built proofs at 333e7b89, and the claim did not; the guard is `MAX_BYTES` and the `claim!` test measures the ceiling it refuses past
claim!(
    zip_member_offset_fit_u32,
    site: "crates/sigha-formats/src/zip_write.rs::add_entry | self.central.extend_from_slice(&(offset as u32).to_le_bytes());",
    claim: "a member's offset is measured into the u32 the central directory holds",
    limit: "MAX_BYTES (u32::MAX): add_entry refuses an offset past it before it writes the header",
    ceiling: crate::zip_write::MAX_BYTES as u128,
    fits: u32,
);

// The central directory's length is measured into the `u32` its record holds.
//
// unknown: the theorem that carried this left with the hand-built proofs at 333e7b89, and the claim did not; the guard is `MAX_BYTES` and the `claim!` test measures the ceiling it refuses past
claim!(
    zip_directory_fit_u32,
    site: "crates/sigha-formats/src/zip_write.rs::finish_with | self.out.extend_from_slice(&(dir_len as u32).to_le_bytes());",
    claim: "the directory's length is measured into the u32 its record holds",
    limit: "MAX_BYTES (u32::MAX): finish_with refuses a directory past it before it writes the record",
    ceiling: crate::zip_write::MAX_BYTES as u128,
    fits: u32,
);

// A codepage index is narrowed to the byte the table is indexed with.
//
// unknown: the theorem that carried this left with the hand-built proofs at 333e7b89, and the claim did not; the guard is `MAX_BYTES` and the `claim!` test measures the ceiling it refuses past
claim!(
    rtf_codepage_index_fit_u8,
    site: "crates/sigha-formats/src/rtf.rs::decode | t[i] = i as u8 as char;",
    claim: "a codepage index below the table's 256 entries is carried by a byte whole",
    cannot: "the loop fills the table up to `MAX_CODEPAGE_INDEX`, 255, and a byte holds every index the table has",
    ceiling: crate::rtf::MAX_CODEPAGE_INDEX as u128,
    fits: u8,
);

// The encryption revision is narrowed to the byte the key derivation takes.
//
// unknown: the theorem that carried this left with the hand-built proofs at 333e7b89, and the claim did not; the guard is the ceiling and the `claim!` test measures it
claim!(
    pdf_revision_fit_u8,
    site: "crates/sigha-formats/src/pdf.rs::revision_byte | revision as u8",
    claim: "an encryption revision the reader accepts is carried by the byte the key derivation takes",
    limit: "MAX_REVISION (255): revision_byte refuses a revision past it before the key is derived",
    ceiling: crate::pdf::MAX_REVISION as u128,
    fits: u8,
);

// A table's row index is measured into the `u32` a merge record holds.
//
// unknown: the argument is that a row costs at least one byte of the part and a
// part is capped at 64 MiB, so the index is far below 2^32; that arithmetic is
// not written as a theorem in burhan yet, and no measurement of it exists.
claim!(
    docx_row_index_fit_u32,
    site: "crates/sigha-formats/src/docx_model.rs::table | first_row: row as u32,",
    claim: "a table's row index is measured into the u32 a merge record holds",
    cannot: "a row costs at least one byte of the part, and `Limits::DOCUMENT` caps a part at 64 MiB",
    ceiling: super::MAX_PART as u128,
    fits: u32,
);

claims_list!(
    pdf_revision_fit_u8,
    zip_member_bytes_fit_u32,
    zip_member_offset_fit_u32,
    zip_directory_fit_u32,
    rtf_codepage_index_fit_u8,
    docx_row_index_fit_u32,
);
