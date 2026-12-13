# The library: how a theorem is named, and where it goes

A theorem in this tree is a function that builds a `Thm` through the kernel, and a
name in one module's `derived()` list. The list is the index: `cargo xtask
catalogue` prints every name in it with the statement the kernel prints, the step
count, the hypotheses, the file and line of the proof, and the theorems that
proof leans on. `cargo xtask catalogue --check` holds the tree to
`gates/catalogue.tsv`, one row per module.

So there are two things to get right when adding a theorem: the name, and the
list. Nothing else is required, and nothing else is read.

## The name

**The name is the statement read aloud, shortest first.** `a * b = b * a` is
`mul_comm`. `a <= b` when some `k` makes `a + k = b` is what `le_intro` builds,
so the law is `le_of_eq`, `le_trans`, `le_antisym`. A name that needs a comment
to be understood is the wrong name.

**The operation first, the property second**: `add_assoc`, `mul_distinct`,
`le_antisym`, `divmod_total`, `pow_unique`. When the statement is about a
*carrier* rather than an operation, the carrier is the first word: `z_trans` is
transitivity of the integer pair's equality, `z_le_add` is the order on pairs
under addition. One prefix, and the reader knows which module to open.

**`_all` closes the scheme.** A theorem whose statement leaves a variable free is
a scheme: `add_comm` is `forall n. n + m = m + n` with `m` free, which is what
lets the `*_at` wrappers bind it at a term. The same statement closed by a
`forall` is `zero_sum_all`, `pow_add_all`, `zero_or_succ_all`. The index prints
the free variables in a column, so this is not a convention anybody has to
remember to check.

**`_at` is the instance.** `add_comm_at` is `add_comm` at a term. It is a helper
and it is not registered, unless the instance is a claim in its own right:
`le_antisym_at` at `1 <= 1` is registered, and `gates/matrix/unclaimed.tsv`
classes it as an `instance` rather than a law.

**A theorem about a program fact names the fact, not the code.**
`picture_fits_budget`, `mask_is_the_fields_top`, `aligned16_stride`,
`two_positions_are_two_bits`. No file name, no function name, no `MAX_` constant
in a theorem name: renaming a function must not rename a theorem, and the binding
to the site is `contracts.rs` and `gates/contracts.tsv`, which is where a site
belongs.

**One statement, one name.** Two names for one theorem makes a search return one
and hide the other. The index shows it: two rows, one statement, one step count.

## Where it goes

The module that owns the operation the statement is written with:

| module | owns |
| --- | --- |
| `peano` | `+`, `*`, and the numerals |
| `order` | `<=` on the naturals |
| `divmod` | division, its remainder, and the ceilings built on it |
| `pow` | `a ^ b = c` |
| `z` | the integer pair, its equality and its addition |
| `zorder` | `<=` on the integer pair |
| `total` | totality: every case is zero or a successor, and `<=` is total |

A theorem about a guard in a reader goes where its operation lives, and
`contracts.rs` binds it to the site. A theorem about a *new* carrier gets a new
module with its own `derived()` list, and `catalogue::MODULES` in
`crates/burhan/src/catalogue.rs` names it; `cargo xtask catalogue --check` scans
for a `derived()` the table does not name, so a module cannot be left out of the
index by forgetting that line.

Inside the list, the order is the order a reader should meet the theorems: the
clause a law rests on comes before the law.

## What the index cannot do

It lists the theorems that are registered. On 13 December 2026 the tree held 156
functions that build a theorem and are named by no list: helpers, the tactics in
`prove.rs`, and the lemma libraries in `eisenstein`, `kraft`, `pi` and `fraction`
that were never indexed. The index prints that number at the top of every run,
because a gap that is a number is a gap somebody can close, and a gap that is
silence is one nobody knows about.
