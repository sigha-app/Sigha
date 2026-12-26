//! The one hash a caller wants for a fingerprint rather than for a digest.
//!
//! A fingerprint answers "are these the same bytes" where being wrong costs a
//! comparison, not a document: which face a font cache keeps, which corpus a
//! printed number was measured on, whether the demo seed on disk was written by
//! this build. It has to be the same number on every machine and in every build,
//! so it is written here once and read from here.

/// The value FNV-1a starts at, before a byte is seen.
pub const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;

/// The value FNV-1a multiplies by after every byte.
pub const FNV_PRIME: u64 = 0x100_0000_01b3;

/// FNV-1a in 64 bits over `bytes`.
///
/// The whole hash is the two constants above and the order they are used in: xor
/// the byte in, then multiply. Writing it out at a call site is how a tree ends
/// up with several copies that are nearly the same hash, and "nearly" is not a
/// property a fingerprint can have.
pub fn fnv1a64(bytes: &[u8]) -> u64 {
    fnv1a64_update(FNV_OFFSET_BASIS, bytes)
}

/// The same hash, continued: the state `fnv1a64` returned, and the next bytes.
/// For a caller whose input arrives in pieces - one sample at a time, one field
/// at a time - so that it does not have to build the whole buffer first.
///
/// It walks the bytes rather than indexing them, because this crate does not
/// index a slice; that also keeps it a `const fn`'s worth of code short of the
/// one thing a constant function cannot do yet, which is why it is not one.
pub fn fnv1a64_update(state: u64, bytes: &[u8]) -> u64 {
    let mut hash = state;
    for byte in bytes {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(FNV_PRIME);
    }
    hash
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The three values the algorithm's own description gives: the empty string
    /// is the offset basis, "a" is one xor and one multiply later, and "foobar"
    /// is the one everybody quotes.
    #[test]
    fn the_fingerprint_is_fnv_1a_in_64_bits() {
        assert_eq!(fnv1a64(b""), FNV_OFFSET_BASIS);
        assert_eq!(fnv1a64(b"a"), 0xaf63_dc4c_8601_ec8c);
        assert_eq!(fnv1a64(b"foobar"), 0x8594_4171_f739_67e8);
    }

    /// Continued in pieces is the same as taken at once, which is the whole
    /// reason the second form exists.
    #[test]
    fn the_same_bytes_in_pieces_hash_the_same() {
        let mut state = FNV_OFFSET_BASIS;
        for piece in [&b"foo"[..], &b"bar"[..]] {
            state = fnv1a64_update(state, piece);
        }
        assert_eq!(state, fnv1a64(b"foobar"));
    }
}
