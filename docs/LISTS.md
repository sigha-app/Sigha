# What this repository carries, and what it left in Sigha

This is a copy. `crates/burhan`, `crates/burhan-parse`, `crates/sigha-base`,
`crates/xtask` and `gates/` came from `sigha-app/Sigha`, with the crates they need to
build. Nothing was removed from Sigha.

## The one law that is not here

`crates/xtask/src/laws.rs` carried a `kinds` law: it walked the file-kind registry of the
application's root crate and checked that every row's probe recognises it, that an
extension leads back to the row that claims it, and that no extension names two rows.
That registry belongs to the application and is not copied here, so the law is not either.
It stays in Sigha, where the registry is.

Three call sites went with it: the two `fileconv::kinds` lookups in the body and the
`declared_list("kinds", ...)` row that printed it.

## What that costs, in numbers

`cargo xtask laws --check` in this repository counts fewer sites than the same command in
Sigha, and the two numbers are not comparable: the lists in `gates/laws/` were written
against a tree that carried the application, so rows naming files this repository does
not have read as dead. That is a list that has to be pruned here, and pruning it is a
separate change from the copy.
