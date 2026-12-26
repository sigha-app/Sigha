//! The four symbols of `libdl`, and the flag the libraries are opened with.
//!
//! XCB, xkbcommon and Wayland each load their library at run time, and each of
//! the three wrote out the same `unsafe extern "C"` block: `dlopen`, `dlsym`,
//! `dlerror`, `dlclose`. Those signatures are the ABI, so a declaration that
//! drifted from another is not a compile error - it is a call made through the
//! wrong shape. The flag had drifted already: two files named `RTLD_NOW` and the
//! third passed a bare `2` to the same call.
//!
//! They are written once here, and the three read them from here.

use std::ffi::{c_char, c_int, c_void, CStr};

/// Resolve every symbol when the library loads, so one that is missing fails
/// there and can be reported, rather than at a call site inside a paint.
pub(crate) const RTLD_NOW: c_int = 2;

unsafe extern "C" {
    pub(crate) fn dlopen(filename: *const c_char, flag: c_int) -> *mut c_void;
    pub(crate) fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    pub(crate) fn dlerror() -> *const c_char;
    pub(crate) fn dlclose(handle: *mut c_void) -> c_int;
}

/// The message `dlerror` holds, as the sentence a failed load reports.
///
/// XCB, xkbcommon and Wayland each wrote this same read beside their own
/// loader. It is one question about one function - the text `libdl` set when the
/// load failed - so it is answered here, and the three report it from here.
pub(crate) fn last_error() -> String {
    unsafe {
        let e = dlerror();
        if e.is_null() {
            "unknown error".to_string()
        } else {
            CStr::from_ptr(e).to_string_lossy().into_owned()
        }
    }
}
