//! What `burhan-statements` prints, run once per process.
//!
//! `matrix --check` and `catalogue --check` both read the statement the kernel
//! gives every theorem, and each ran the binary for itself. The build was shared
//! already - cargo caches it - and the run was not: 31 seconds of the same work,
//! twice, in every `tables --check`. `tables` calls both checks in one process,
//! so one run answers for both.
//!
//! That sharing is dormant, not gone: the binary is behind the `blocked` feature
//! until the proofs it reads return, so `text` says why the census is missing and
//! the cache is what it will be when the binary runs again.

