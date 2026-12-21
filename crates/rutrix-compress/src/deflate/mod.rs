// A DEFLATE/zlib port, where the window and the Huffman tables are sized by the
// format and the readers check the stream before they index it. Every other
// module in this crate keeps the deny, and inside this one the exception is
// granted per submodule below - only to the ones that need it, so a file added
// beside them is not exempt until somebody writes the grant for it.

pub mod crc;
#[allow(clippy::indexing_slicing, clippy::expect_used)]
pub mod enc;
#[allow(clippy::indexing_slicing, clippy::expect_used)]
pub mod inflate;
#[allow(clippy::indexing_slicing, clippy::expect_used)]
pub mod zlib;

pub use enc as deflate;

pub use enc::Scratch;
