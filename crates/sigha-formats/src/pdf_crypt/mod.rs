// The indexes here are the cipher's own: a block is sixteen bytes, a state is four rows of
// four, and a key schedule is the key size the standard names. Every one of them is a constant
// of the algorithm and none comes from the document, so a `get` would replace a proof with a
// branch that never runs.
#![allow(clippy::indexing_slicing)]

pub mod aes;
pub use sigha_hash::md5;
pub mod rc4;
pub mod security;
pub use sigha_hash::sha2;

pub use security::{Decryptor, EncryptionParams, Method};
