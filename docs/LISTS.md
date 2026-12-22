# What this repository carries, and what it left in Rutrix

This is a copy. `crates/burhan`, `crates/burhan-parse`, `crates/rutrix-base`,
`crates/xtask` and `gates/` came from `rutrix-app/Rutrix`, with the crates they need to
build. Nothing was removed from Rutrix.

## The one law that is not here

`crates/xtask/src/laws.rs` carried a `kinds` law: it walked the file-kind registry of the
application's root crate and checked that every row's probe recognises it, that an
extension leads back to the row that claims it, and that no extension names two rows.
That registry belongs to the application and is not copied here, so the law is not either.
It stays in Rutrix, where the registry is.

Three call sites went with it: the two `fileconv::kinds` lookups in the body and the
`declared_list("kinds", ...)` row that printed it.

## What that costs, in numbers

`cargo xtask laws --check` in this repository counts fewer sites than the same command in
Rutrix, and the two numbers are not comparable: the lists in `gates/laws/` were written
against a tree that carried the application, so rows naming files this repository does
not have read as dead. That is a list that has to be pruned here, and pruning it is a
separate change from the copy.

## The lists are scoped to this tree

`gates/laws/` holds lists keyed by the sites a walk of *this* repository finds. They came
from Rutrix, where the walk also passed the application's own crates, so a row here can
name a file that is not here. The application's laws stay in Rutrix with the application.

`cargo xtask laws --check` in this tree, before any pruning:

| list | rows | sites the walk found | dead rows | floor |
| --- | --- | --- | --- | --- |
| `limits` | 661 | 226 | 431 | 581 |
| `readers` | 61 | 10 | 51 (5 sites not in the list) | 60 |
| `limits-shared` | 83 | 0 groups | 129 | 70 |
| `catchall` | declared at the site | 87 | 0 | 116 |
| `lzw` | declared at the site | 1 | 0 | 3 |

729 rows read as dead. 725 of them name a file this repository does not have at all; 4
name a file that is here but whose site text has moved (an example from a crate that has since been deleted: `crates/rutrix-formats/src/elf.rs`
twice, `crates/rutrix-text/src/font.rs` twice; both crates are gone now, and the sentence is kept as the shape of the failure rather than as a live example).

`laws --rewrite-keys --write` does not prune these: it rewrites keys only for
`castwrite`, `catchall` and `lzw`, and none of those is a list file here (`castwrite` is
retired; the other two are declared at the site). For `limits`, `readers` and
`limits-shared` the tool refuses by design, because their second column is written by
hand and a blind redirect would delete it.

Removing the rows whose file is absent, measured in a copy of this tree:

| list | rows before | rows after | dead before | dead after |
| --- | --- | --- | --- | --- |
| `limits` | 661 | 232 | 431 | 2 |
| `readers` | 61 | 10 | 51 | 0 |
| `limits-shared` | 83 | 13 | 129 | 0 |

Pruning alone does not make the gate pass. Every floor in `crates/xtask/src/laws.rs` was
set from Rutrix's tree, and after the prune each one still fails:

- `limits`: 226 sites, floor 581
- `readers`: 10 sites, floor 60
- `limits-shared`: 0 groups, floor 70
- `catchall`: 87 sites, floor 116
- `lzw`: 1 site, floor 3

A floor is a claim that the collector still finds what it used to find. Re-basing the
floors on this tree, or deciding that `laws` is a Rutrix gate and not a gate here, is a
decision, not a copy step. It is not made in this file.

## The floors are this tree's

`LAW_FLOOR` in `crates/xtask/src/laws.rs` now holds what `laws --check` found here after
the prune, not what Rutrix's walk found: `limits` 226, `readers` 10, `limits-shared` 6,
`catchall` 87, `lzw` 1. Rutrix's floors (581, 60, 70, 116, 3) stayed in Rutrix with the
application whose crates they counted. A floor here only goes down.

The numbers are the ones the walk finds for the crates in this workspace. The engine in
`rutrix/` is a member of it, not a separate workspace: the root `Cargo.toml` lists it, and
`tree_files` walks every `.rs` under the root but `target`, `.git`, `tests` and
`crates/xtask`, so its 45 sites (38 limits, 6 readers, 1 catchall arm) are rows in these
numbers.

## A rule in the kernel with no caller

`witness_intro` is one of the thirty-three kernel rules: `crates/burhan/src/kernel.rs:78`
lists it in `LOGIC`, `crates/burhan/src/shapes.rs:211` gives it a shape (no premises, an
`Exists` conclusion, the goal as its extra), `crates/burhan/src/kernel.rs:2824` implements
it, and `crates/burhan/src/cells.rs:99` and `:319` give it a cell. It is counted in
`kernel_rules: 33` in `gates/trust.tsv`.

Nothing calls it. Measured on 21 December:

- `grep -c witness_intro crates/burhan/library.proofs` = **0**. The library writes
  `exists` 693 times and `identity` 1046 times, and never this rule.
- `exists` is a tactic, not this rule: `crates/burhan/src/attempt.rs:62` binds it to
  `crate::tactics::ExistsWitness`, and that closes with
  `crate::recorder::exists_intro(...)` (`crates/burhan/src/tactics.rs:560`, `:571`), not
  with `kernel::witness_intro`.
- Outside the three files that define it, `witness_intro` appears nowhere in
  `crates/burhan/src`, and no script step dispatches to it by name.

So the rule is reachable in principle and reached by nothing. It stays for now: removing
it moves `kernel_rules` from 33 to 32 and touches `trust.tsv`, `cells.rs`, `shapes.rs` and
`kernel.rs` in one change, which is a decision about the language and not a cleanup.
