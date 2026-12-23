# Pending

Debts that are known and not paid yet. One row each, with what would close it.

| Where | What | What closes it |
|---|---|---|
| `src/activation.rs:56` | `#[allow(clippy::expect_used)]`: an `expect` is a panic on a production path | the function returns `Option` like `model.rs` does now, and the caller decides |
| `src/norm.rs:53` | the same allow, the same panic | the same |
| `src/matmul.rs:194` | the same allow, the same panic | the same |
| `src/bin/forward-bench.rs:31` | `#[allow(clippy::needless_range_loop)]` in a bench | the loop written over an iterator, or the allow kept because a bench indexes two arrays at one index |
