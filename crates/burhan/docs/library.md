# The library: how a theorem is named, and where it goes

Its facts are carried in the one library page, `docs/burhan-library.md`, section *How a theorem is named, and where it goes*. The long form stays here.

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

**The index follows the library.** A theorem the tree proves and calls is
registered, even when another entry already registers the same statement. A name
leaves the list because the library stopped proving it, never because a count
reads better without it. `le_of_eq` and `mul_distrib_right` were demoted on
13 December 2026 and put back the same day for that reason: the tree calls both,
so the index carries both and shows the duplicate instead of hiding it. Fixing
the duplicate is a change to the library, and the index is where the evidence
for it sits.

**A row somebody generated counts, and only where it can be evidence.** The pin
counts the functions that build a theorem and that no `derived()` list names, in
two numbers rather than one: `# unregistered_theorems:` is a theorem the index is
missing, and `# builders:` is a scheme the index was never going to reach. The
first is the defect and must reach 0. The second is expected and named, because a
builder that arrives is one somebody added. A row in
`gates/matrix/helpers.tsv` accounts for a builder: the index can only reach one
through a list that names it. A theorem is not accounted for by a helper row, and
the file counts because `cargo xtask matrix --print-digests --all` prints it from
the tree; a row typed without running that command would be a claim, and the
matrix gate is what keeps it from being one.

The line between the two piles is the caller, not the signature. The signature
cannot draw it: a theorem here takes no arguments (`add_comm()` builds its
statement from nothing) and so does a scheme (`add_comm_all()` builds the same
statement with the binders closed, for a caller to instantiate). Reading "takes no
arguments" as "is a theorem" put the six `peano` `*_all` schemes in the defect pile
and left the builder pile empty - the two numbers, inverted. So a function that
takes arguments is a builder, and a function that takes none is a builder when
another function applies `all_elim` to it and a theorem when nothing does.

Instantiation alone is not enough either, and the tree showed why. `peano.rs`
`no_zero_factor_all` proves `forall k. forall j. j * S(k) = 0 -> j = 0` by
induction, and its only caller, `cancel_given_sum`, instantiates it - so the
caller rule counted a theorem the index was missing as a builder. So a
zero-argument function is a builder only when it states nothing new: its body
applies nothing but `all_intro`, `all_elim` and `sym` over a theorem the index
already carries. That is the five re-closures left in the builder pile; anything
else that states something is a theorem the index is missing, whoever
instantiates it. `no_zero_factor_all` was that case and is registered as
`no_zero_factor`. The test errs toward the visible pile: a re-closure that also
used `trans` would be counted a theorem, where somebody sees it.

That distinction was tested, not assumed. On the tree as it stood before
`eisenstein` was registered, the wide rule - any helper row accounts - reported
112 functions and hid all seventeen `eisenstein` theorems, which had helper rows
and no list. The rule in force reports 147 on that same tree and names all twenty
`eisenstein` functions that build a theorem: the seventeen theorems, and the
three builders that take coordinates.

## Where it goes

The module that owns the operation the statement is written with:

| module | owns |
| --- | --- |
| `peano` | `+`, `*`, and the numerals |
| `order` | `<=` on the naturals |
| `divmod` | division, its remainder, and the ceilings built on it |
| `eisenstein` | the norm on the Eisenstein integers |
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

A name that leaves the index without leaving the tree brings back the demoted
list and the check that read it. Both were deleted on 13 December 2026, when the
list's last four rows were registered again: a list with no rows is a check that
verified nothing. The rule they enforced is still the rule - a demoted name that
comes back is a duplicate registration, and a demotion that rots into a missing
function is a record that stopped being true - and it is worth a file the first
time a name needs it.

## What the index cannot do

It lists the theorems that are registered. On 13 December 2026, with `eisenstein`
in the index and the four rewriting lemmas registered, the tree still held 128
functions that build a theorem, that no list names, and that no helper row
accounts for: the tactics in `prove.rs`, the builders the modules keep, and the lemma
libraries in `kraft`, `pi` and `fraction` that are not indexed yet. The index
prints that number at the top of every run, because a gap that is a number is a
gap somebody can close, and a gap that is silence is one nobody knows about.
