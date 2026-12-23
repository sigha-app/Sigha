//! The law declaration: `law!`.
//!
//! A law is a decision about one place in the code, written where the code is.
//! The macro has one arm per law, so a name that is not one of them does not
//! compile on the line that wrote it. What it leaves behind is empty: a
//! declaration says where it is, not what it holds.
//!
//! It is a statement, not an item, so it goes inside the arm or the block the
//! law is about, and it changes nothing about what that code does.

/// One site's decision, at the site.
///
/// ```ignore
/// _ => { law!(catchall); Ok(None) }
/// ```
#[macro_export]
macro_rules! law {
    (catchall) => {
        const _: () = ();
    };
    (lzw) => {
        const _: () = ();
    };
    (halfmb, $why:literal) => {
        const _: () = ();
    };
    (kinds, $what:literal) => {
        const _: () = ();
    };
    (limits, not-a-limit) => {
        const _: () = ();
    };
    (limits, witness-untested) => {
        const _: () = ();
    };
    (limits, witness-untested, $why:literal) => {
        const _: () = ();
    };
    (limits, not-a-limit, $why:literal) => {
        const _: () = ();
    };
    (limits, $class:ident) => {
        const _: () = ();
    };
    (limits, $class:ident, $why:literal) => {
        const _: () = ();
    };
}
