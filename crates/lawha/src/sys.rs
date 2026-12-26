//! The unix calls lawha makes, declared once.
//!
//! The wake pipe, the clipboard pipe and the shared-memory buffer each declared
//! the calls they use where they use them, and three of those declarations were
//! written twice or three times over: `pipe`, `poll`, `close`, and the `pollfd`
//! the last two fill. A `#[repr(C)]` struct is the ABI, so a copy that gained a
//! field is not a compile error - `poll` fills the kernel's layout into a
//! different one. POLLIN was written two ways, `1` in one file and `0x001` in
//! the other: the same number, so nothing was wrong yet, but two spellings of
//! one flag is how a later edit to one of them becomes a divergence.

/// One entry in `poll`'s array, in the kernel's layout.
#[repr(C)]
pub(crate) struct PollFd {
    pub(crate) fd: i32,
    pub(crate) events: i16,
    pub(crate) revents: i16,
}

/// There is data to read.
pub(crate) const POLLIN: i16 = 0x001;

unsafe extern "C" {
    pub(crate) fn pipe(fds: *mut i32) -> i32;
    pub(crate) fn poll(fds: *mut PollFd, nfds: u64, timeout: i32) -> i32;
    pub(crate) fn close(fd: i32) -> i32;
}
