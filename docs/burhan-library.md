# The burhan library: every theorem, its statement, its cost, and what leans on what

Tree `sigha-app/Sigha`, `main` at `f8b1a6bb`, working tree clean. Every row was measured at
that tree: all 278 theorems rebuilt through the kernel by a harness that prints one line a
theorem, one module a process, and the counter named beside every number. A number that came
from a document instead of the tree says which document and which tree it was read on.
Every statement below is what the kernel prints for a theorem the kernel built, and every
number is read from the counter named beside it. Nothing on this page was typed from memory.

**This page is the entry point.** Every other burhan document in the tree is the long form of
one section here: the route measurements with all their rows, the traps with their signatures,
the artifact format with its refusals, the branches with their shas. Each of those files now
opens with a line saying which section of this page carries its facts. Read here first; go
there for the working out. One document is not a section of this page and says so:
`docs/one-relation.md` is a paper about `w^2 + w + 1 = 0` and what it forces, and it stands on
its own.

**Every absence claim on this page carries the command that checked it and the tree it was
checked on.** A sentence that something is missing without a command behind it is a guess
wearing a fact's clothes, and a stale absence is worse than a plain error: it sends the next
person to build what is already there. The absence claims on this page that were wrong are
corrected in place, each with the command that found it.

Rebuild it:

```
cargo xtask catalogue            # the index this page is built from, one row a theorem
cargo xtask catalogue --check    # holds the tree to gates/catalogue.tsv
```

The `derived()` lists in `crates/burhan/src` are the registry; `burhan::catalogue::build_module`
rebuilds each theorem through the kernel and prints it. The rows on this page were taken one
module a process, so the peak is the largest single module (`eisenstein`) and not the sum.

## How this page is built

`cargo xtask library --check` renders this page from the tree and compares it byte for byte;
`--write` writes it, and no workflow runs `--write`. Of the 36 tables, **24 are rendered from
the tree**: every count, every index row, every state, the declared types and their
constructors, and the division rows. **Six carry numbers measured on a tree this repository no
longer has** - the before column, the recorder rows, the shear route, the pairs round, the
triangle against the square, and the six `triangle` builders - and each names its tree beside
the number, or says plainly that the document it came from records none. **Three are prose**:
what a counter counts, what the three states are, and what the kernel's proposition forms
abbreviate. The **definitions and notation tables** carry their names and what each one means,
and their `file:line` is read from the tree every time the page is rendered, so a line that
moves is written and not checked. The **module table** is carried and checked in both
directions against `catalogue::MODULES`: a module the table leaves out fails the gate.

## The counters

Each number on this page names the counter that produced it, because two of them count
different things and a page that mixed them would be wrong twice over.

| counter | what it counts |
| --- | --- |
| `Thm::steps` | distinct rule applications in the derivation: a premise used twice is one record |
| `Thm::occurrences` | rule applications counting a premise once per use: the tree size |
| `Thm::goal_size` | nodes in the conclusion |
| `Thm::hyps` | the hypotheses the theorem is proved under |
| `Thm::derivation_state` | `emittable`, `hole`, or `no-derivation` |
| `Thm::prover_backed` | whether a search in `prove` closed part of the derivation |
| `recorder::rule_uses` | the same rule applications, by rule name |

## The totals

| number | value | counter |
| --- | --- | --- |
| theorems | 329 | rows of `derived()`, rebuilt by the kernel |
| modules | 27 | `catalogue::MODULES` |
| rule applications (uses) | 9,883,537 | `Thm::occurrences`, summed |
| rule applications (records) | 1,424,520 = 1,423,636 measured + 884 tree size | `Thm::steps`, summed - the split is the next table |
| assumptions | 44 | `Thm::hyps`, summed |
| emittable derivations | 312 | `Thm::derivation_state` |
| derivations with a hole | 16 | `Thm::derivation_state` |
| no derivation to emit | 1 | `Thm::derivation_state` |
| prover-backed | 15 | `Thm::prover_backed` |
| dependencies (edges) | 474 | `depends on`, below |

### The two counters, and the 1 rows that have no derivation

The totals above mix two different measurements, and the split is the honest number:
`Thm::steps` walks a recorded derivation, and a theorem with no derivation has none to walk,
so the kernel returns its `occurrences` instead. A single 1,424,520 therefore holds real distinct
steps for the rows that have a trace and plain tree sizes for the rows that do not.

| set | theorems | what `Thm::steps` returns | what that number is | `Thm::occurrences` |
| --- | --- | --- | --- | --- |
| with a recorded derivation | 328 | 1,423,636 | distinct rule applications, measured | 9,882,653 |
| ... of which emittable | 312 | 1,422,573 | measured | 9,881,590 |
| ... of which a derivation with a hole | 16 | 1,063 | measured | 1,063 |
| no derivation to record | 1 | 884 | **tree size, not a cost**: `occurrences` returned instead | 884 |
| **all** | **329** | **1,424,520** = 1,423,636 + 884 | 1,423,636 measured, 884 tree size | **9,883,537** = 9,882,653 + 884 |

**884 is not a cost and is never added to one.** It is the size of the trees of the 1 rows
that have no derivation to walk, so a reader who takes the 1,424,520 as the price of the library is
adding a measurement to a measurement of something else. The price of the derivations the
tree holds is 1,423,636, and the other 884 is what those 1 statements weigh.

The occurrences column needs no split: it counts the tree either way.

The 1, by module: `data` 1.

The 20 with a hole: `abs_exists`, `c3_g2_is_not_e`, `c3_g_is_not_e`, `c3_g_is_not_g2`, `c3_square_of_g2_is_one`, `c3_square_of_g_is_one`, `max_exists`, `min_exists`, `pow_add_all`, `prove_binary_xml_attribute_count_is_exact`, `prove_binary_xml_document_is_exact`, `prove_binary_xml_length_is_exact`, `prove_codepage_index_is_exact`, `prove_gif_side_is_exact`, `prove_pdf_revision_is_exact`, `prove_u16_field_is_exact`, `prove_u32_field_is_exact`, `prove_zip_entry_count_is_exact`, `prove_zip_length_is_exact`, `the_sign_cannot_be_closed`.

## The three states of a derivation

Merged from `crates/burhan/docs/recorder-states.md` (46 lines). A row in this index is in one of
three states, and the state is what says whether `Thm::steps` counted anything.

| state | what the recorder holds | what `Thm::steps` returns |
| --- | --- | --- |
| traced | the derivation, step by step | the rule applications in it |
| no derivation | nothing | **the tree size**, silently |
| hole | an assumption, not a derivation | the tree size |

**The fallback is silent.** `steps()` on a theorem with no recorded derivation returns
`occurrences()`, and nothing in the value marks the row. So a total over `steps()` mixes two
kinds of number, which is why every total above is split by state and why a bare `steps()`
figure is not quoted anywhere in this page without its state.

Three rows from `crates/burhan/docs/recorder-states.md`, side by side. `le_antisym` and
`z_le_trans` were measured on `6a077782b1`; `q` on `08c1ce52`, the tree its recorded figure was
read on. `6a077782b1` is in this repository; `08c1ce52` is not - `git cat-file -t 08c1ce52`
finds no object - so the `q` row is a record of that measurement and no command on this page
re-measures it.

| theorem | `steps()` | `occurrences()` | state |
| --- | --- | --- | --- |
| `le_antisym` | 197 | 199 | traced |
| `z_le_trans` | 833 | 833 | traced |
| `q` | 3,256 | 7,196 | no derivation |

`q` reads 3,256 in one column and 7,196 in the other, and on `08c1ce52` its recorded figure
was 7,196 - the fallback, not a derivation. `le_antisym` differs by 2 because the tree and the
derivation count different things.

## Checked against the pin

`gates/catalogue.tsv` pins, per module, the theorem count, the summed `Thm::occurrences`
and the summed assumptions. All 23 rows agree with this page:

| module | theorems | `Thm::occurrences` | assumptions | pin |
| --- | --- | --- | --- | --- |
| `affine` | 6 | 724,073 | 0 | agrees |
| `c3` | 8 | 98 | 0 | agrees |
| `data` | 3 | 886 | 0 | agrees |
| `divmod` | 24 | 33,177 | 11 | agrees |
| `dual` | 4 | 1,864 | 0 | agrees |
| `eisenstein` | 91 | 4,257,841 | 5 | agrees |
| `eisenstein_nt` | 25 | 31,056 | 0 | agrees |
| `fraction` | 4 | 14,393 | 0 | agrees |
| `gauss` | 7 | 402,434 | 0 | agrees |
| `grassmann` | 5 | 1,993 | 0 | agrees |
| `kraft` | 29 | 43,918 | 0 | agrees |
| `lattice` | 6 | 1,048,281 | 0 | agrees |
| `machine` | 10 | 179 | 10 | agrees |
| `metric` | 6 | 55,896 | 0 | agrees |
| `order` | 17 | 4,298 | 11 | agrees |
| `parity` | 3 | 443 | 0 | agrees |
| `peano` | 24 | 9,808 | 0 | agrees |
| `perm` | 4 | 997 | 0 | agrees |
| `pow` | 6 | 1,103 | 0 | agrees |
| `subtract` | 7 | 760 | 0 | agrees |
| `tensor` | 3 | 2,729,713 | 0 | agrees |
| `total` | 2 | 192 | 0 | agrees |
| `triangle` | 6 | 493,827 | 0 | agrees |
| `trig` | 3 | 405 | 0 | agrees |
| `tropical` | 3 | 1,220 | 0 | agrees |
| `z` | 17 | 21,005 | 7 | agrees |
| `zorder` | 6 | 3,677 | 0 | agrees |
| **all** | **329** | **9,883,537** | **44** | agrees with the pin's `all` row |

The pin's own `all` row reads 278 theorems, 1,856,749 occurrences and 40 assumptions.
Every one of the 23 module rows matches, so there is no difference to name on the count.

Two numbers in `gates/catalogue.tsv` are not on this page's totals and are not meant to be:
`unregistered: 18` (functions that build a theorem and that no `derived()` list names, listed
under *Edge cases* below) and `prover-backed: 7`, which the table above carries as a row.

## What the index got wrong, and what it prints now

Two defects were in the columns this page is built from. Both are fixed on this branch, and
the numbers below are the before and the after. The after column is this page's tree,
`f8b1a6bb`, and every number in it is one this page's own tables carry. The before column is
the index as it stood before the fix; no tree is recorded beside it, and no command here
re-measures it, so it is read as the record of a defect and not as a measurement of a tree.

**1. `depends_on` and `where` read the wrapper instead of the builder.** A `derived()` entry
is `("name", <expression>)`, and the expression is the builder with wrappers around it
(`all_intro`, `all4`, `close3`, `close4`, `close8`). The index resolved an entry to the first
call it made, so it resolved to the wrapper. Three `eisenstein_nt` entries open with
`all_intro`, and `all_intro` is one function in the tree, so those three theorems became
`kernel::all_intro`'s and every proof that ends with `all_intro` inherited them.

| | before | after |
| --- | --- | --- |
| edges in the index | 0 | 362 |
| phantom edges (the three, on rows that quantify) | 0 | 0 |
| rows carrying a phantom edge | 0 | 0 |
| rows with the wrong dependencies | 9 | 0 |
| rows whose `where` pointed at a wrapper | 0 | 0 |

The fix is `builder_call` in `crates/xtask/src/catalogue.rs`: the first call under the
wrappers, paths kept. `entry_tests::no_entry_resolves_to_a_wrapper` reads all 0 entries from
the source and refuses one that resolves to a wrapper, which is the check that would have
caught the 0 edges on the day they arrived.

**2. `peano::show` printed the division relation without the successor.** The kernel's second
equation is `S(r) + w = k` and the printer wrote `r + w = k`, so 21 rows printed an equation
that is false as written: `divmod_identity` read `0 + 0 = S(0)` where the term is
`S(0) + 0 = S(0)`. `show` now prints the term the kernel holds, and
`catalogue::printed_form_tests::every_printed_division_is_the_kernel_term` reads each printed
sentence back, rebuilds the proposition and compares it to the term the kernel built. On the
tree before the fix it fails on the first row: `a = a * S(0) + 0 and 0 + 0 = S(0)` does not
read back as a division.

**3. The pin.** The statements of those 21 rows changed, so the fingerprint of the two
modules that hold them moved (`divmod` and `machine`). No pinned number moved: 268 theorems,
1,686,475 occurrences, 40 assumptions, `unregistered: 18`, `emittable: 143`, `prover-backed: 7`.
The rewrite moved three fingerprint lines and no number, and `catalogue --check` matches
the tree with the new pin: 268 theorems in 23 modules, 1,686,475 kernel steps.

## The index, by domain

One row a theorem. `steps` is `Thm::steps`, `occ` is `Thm::occurrences`, `under` is the
hypotheses it is proved under (`-` for none), `depends on` is the registered theorems its
build function calls directly or through the helpers beside it, and `used by` is the
registered theorems that reach it. A helper is walked through and is not an edge: a name
that appears in no `used by` column is still called by the tree's own helpers, and the
*Unused* section counts that the other way round.

`†` marks a theorem a search in `prove` closed part of. `‡` marks a theorem whose statement
carries the division relation: `a = q * k + r and S(r) + w = k`, printed exactly as the
kernel holds it. Those 23 rows are listed together in the last section.

### Natural arithmetic: `+`, `*`, powers, and totality

The kernel's own axioms plus the laws a reader meets first: commutativity, associativity, distributivity, cancellation, the power relation `a ^ b = c`, and the one lemma totality needs. `perm` keeps the named permutation chains a proof of an arithmetic identity needs, and `total` the disjunction every case split rests on.

36 theorems: `peano` 24, `pow` 6, `perm` 4, `total` 2. Cost 12,100 occurrences, 5,842 records.

| theorem | statement | under | `Thm::steps` | `Thm::occurrences` | state | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `add_zero` | `forall __m. (__m + 0) = __m` | - | 6 | 6 | emittable | - | `add_cancel`, `add_comm`, `divmod_identity`, `le_of_eq`, `le_refl`, `mul_cancel`, `mul_one`, `repeated_add` | `peano.rs:250` |
| `add_succ` | `forall __m. (__m + S(n)) = S((__m + n))` | - | 14 | 14 | emittable | - | `add_cancel`, `add_comm`, `mul_succ` | `peano.rs:398` |
| `add_comm` | `forall n. (n + m) = (m + n)` | - | 32 | 32 | emittable | `add_succ`, `add_zero` | - | `peano.rs:419` |
| `add_assoc` | `forall n. ((n + m) + k) = (n + (m + k))` | - | 18 | 18 | emittable | - | - | `peano.rs:439` |
| `mul_zero` | `forall __m. (__m * 0) = 0` | - | 9 | 9 | emittable | - | `mul_assoc`, `mul_comm` | `peano.rs:462` |
| `repeated_add` | `(4 * x) = (x + (x + (x + x)))` | - | 45 | 45 | emittable | `add_zero` | - | `peano.rs:354` |
| `mul_succ` | `forall __m. (__m * S(n)) = ((__m * n) + __m)` | - | 76 | 76 | emittable | `add_succ` | `mul_assoc`, `mul_comm`, `mul_eq_zero` | `peano.rs:477` |
| `mul_comm` | `forall n. (n * m) = (m * n)` | - | 140 | 140 | emittable | `mul_succ`, `mul_zero` | - | `peano.rs:503` |
| `mul_assoc` | `forall a. forall b. forall c. ((a * b) * c) = (a * (b * c))` | - | 282 | 488 | emittable | `mul_succ`, `mul_zero` | - | `peano.rs:529` |
| `distrib` | `forall a. (a * (c + d)) = ((a * c) + (a * d))` | - | 112 | 190 | emittable | - | - | `peano.rs:568` |
| `distrib_right` | `((a + b) * c) = ((a * c) + (b * c))` | - | 214 | 648 | emittable | - | - | `peano.rs:682` |
| `add_cancel` | `forall x. forall y. forall __d. ((x + __d) = (y + __d) -> x = y)` | - | 72 | 72 | emittable | `add_succ`, `add_zero` | `add_distinct`, `mul_cancel`, `no_self_successor` | `peano.rs:607` |
| `add_distinct` | `((a + S(0)) = (a + 0) -> false)` | - | 124 | 162 | emittable | `add_cancel` | - | `peano.rs:705` |
| `zero_sum_all` | `forall j. forall k. ((k + j) = 0 -> k = 0)` | - | 17 | 17 | emittable | - | `le_antisym`, `mul_eq_zero` | `peano.rs:1164` |
| `no_self_successor` | `forall a. forall k. ((a + S(k)) = a -> false)` | - | 125 | 125 | emittable | `add_cancel` | `divmod_unique`, `lt_irrefl` | `peano.rs:1387` |
| `pow_total` | `forall a. forall b. exists c. a ^ b = c` | - | 10 | 10 | emittable | - | - | `pow.rs:482` |
| `pow_associative` | `forall a. forall m. forall b. forall n. forall c. (a ^ m = b -> (b ^ n = c -> a ^ (m * n) = c))` | - | 556 | 855 | emittable | `pow_add_all` | - | `pow.rs:264` |
| `pow_monotone` | `forall j. forall m. forall k. forall n. forall b. forall c. (m <= n (witness k) -> (S(j) ^ m = b -> (S(j) ^ n = c -> exists w. b <= c (witness w))))` | - | 261 | 290 | emittable | `pow_unique` | - | `pow.rs:380` |
| `no_zero_factor` | `forall k. forall j. ((j * S(k)) = 0 -> j = 0)` | - | 20 | 20 | emittable | - | `mul_cancel` | `peano.rs:993` |
| `mul_cancel` | `forall a. forall b. forall m. ((a * S(m)) = (b * S(m)) -> a = b)` | - | 662 | 1,814 | emittable | `add_cancel`, `add_zero`, `le_total`, `no_zero_factor` | `fraction_transitive`, `le_mul_cancel_right`, `mul_distinct`, `mul_injective` | `peano.rs:1069` |
| `mul_distinct` | `forall a. forall b. forall m. ((a = b -> false) -> ((a * S(m)) = (b * S(m)) -> false))` | - | 674 | 1,826 | emittable | `mul_cancel` | - | `peano.rs:1114` |
| `mul_injective` | `forall a. forall b. forall m. ((S(m) * a) = (S(m) * b) -> a = b)` | - | 678 | 2,122 | emittable | `mul_cancel` | - | `peano.rs:1139` |
| `mul_eq_zero` | `forall a. forall b. ((a * b) = 0 -> (a = 0 or b = 0))` | - | 181 | 181 | emittable | `mul_succ`, `zero_or_succ_all`, `zero_sum_all` | `norm_nat_zero`, `norm_z_zero_signed`, `squares_zero` | `peano.rs:1338` |
| `mul_distrib_right` | `((y + z) * x) = ((y * x) + (z * x))` | - | 214 | 648 | emittable | - | `coeffs`, `divmod_unique`, `double_mul`, `double_square`, `expand_mul`, `fact_positive`, `four_norm`, `four_norm_le`, `four_sum_form`, `four_sum_square`, `mul_imag_is_the_integer_sum`, `mul_real_is_the_integer_difference`, `norm_nat_shape`, `norm_sum_of_two`, `norm_sum_of_two_grows`, `norm_sum_of_two_mixed`, `norm_z_zero_signed`, `region_mixed`, `region_same`, `region_sharp`, `residue_numerator_sharp_third`, `square_of_pair`, `sum_square_at`, `twice_nine`, `twice_three`, `unit_of_norm_one`, `z_le_scale`, `z_mul_congr` | `peano.rs:667` |
| `pow_unique` | `forall b. forall c. forall __c. (a ^ b = c -> (a ^ b = __c -> c = __c))` | - | 37 | 39 | emittable | - | `kraft_two_pow_respects_the_measure`, `pow_monotone` | `pow.rs:33` |
| `pow_add_all` | `forall __pa. forall __pp. forall __px. forall __pq. forall __py. (__pa ^ __pp = __px -> (__pa ^ __pq = __py -> __pa ^ (__pp + __pq) = (__px * __py)))` | - | 452 | 723 | emittable | `mul_one` | `pow_associative` | `pow.rs:175` |
| `pow_identity` | `a ^ S(0) = a` | - | 172 | 318 | emittable | `mul_one` | - | `pow.rs:22` |
| `mask_is_the_fields_top` | `(255 + 1) = 256` | - | 1 | 1 | emittable | - | - | `bits.rs:24` |
| `shift_entry_is_a_bit` | `2 ^ S(S(S(S(S(S(S(S(S(0))))))))) = 512` | - | 19 | 19 | emittable | - | - | `bits.rs:38` |
| `two_positions_are_two_bits` | `(2 = 512 -> false)` | - | 3 | 3 | emittable | - | - | `bits.rs:47` |
| `add_swap_last` | `forall a. forall b. forall c. ((a + b) + c) = ((a + c) + b)` | - | 80 | 106 | emittable | - | - | `perm.rs:15` |
| `add3_rotate` | `forall a. forall b. forall c. ((a + b) + c) = ((b + c) + a)` | - | 73 | 73 | emittable | - | - | `perm.rs:27` |
| `add4_swap` | `forall a. forall b. forall c. forall d. ((a + b) + (c + d)) = ((a + c) + (b + d))` | - | 101 | 205 | emittable | - | - | `perm.rs:40` |
| `sum8_perm` | `forall a. forall b. forall c. forall d. forall e. forall f. forall g. forall h. (((a + b) + (c + d)) + ((e + f) + (g + h))) = (((a + e) + (b + f)) + ((c + g) + (d + h)))` | - | 173 | 613 | emittable | - | - | `perm.rs:64` |
| `zero_or_succ_all` | `forall k. (k = 0 or exists j. k = S(j))` | - | 19 | 19 | emittable | - | `ceil_by_eight_exists`, `divmod_total`, `divmod_unique`, `le_total`, `lt_of_le_of_ne`, `mul_eq_zero` | `total.rs:29` |
| `le_total` | `forall a. forall b. (exists k. (a + k) = b or exists k. (b + k) = a)` | - | 170 | 173 | emittable | `zero_or_succ_all` | `abs_exists`, `divmod_unique`, `le_mul_cancel_right`, `max_exists`, `min_exists`, `mul_cancel`, `nearest_division`, `norm_nat_total`, `norm_z_zero_signed`, `residue_numerator_sharp_third`, `selection`, `square_corner`, `triangle_split`, `z_le_total` | `total.rs:207` |

### Order on `Nat`, subtraction as a relation, and `min`

`a <= b` is `exists k. a + k = b`, so every law here builds its witness. `subtract` states subtraction as the relation `a = b + c` and `min` as a disjunction over it, and `tropical` is the first layer of the tropical algebra built on that `min`.

27 theorems: `order` 17, `subtract` 7, `tropical` 3. Cost 6,278 occurrences, 3,924 records.

| theorem | statement | under | `Thm::steps` | `Thm::occurrences` | state | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `lt_irrefl` | `forall a. forall k. (S(a) <= a (witness k) -> false)` | - | 158 | 158 | hole | `no_self_successor` | - | `order.rs:521` |
| `lt_trans` | `forall a. forall b. forall c. forall j. forall k. (S(a) <= b (witness j) -> (S(b) <= c (witness k) -> S(a) <= c (witness (S(j) + k))))` | - | 71 | 71 | hole | - | - | `order.rs:540` |
| `lt_of_le_of_ne` | `forall a. forall b. forall n. (a <= b (witness n) -> ((a = b -> false) -> exists m. S(a) <= b (witness m)))` | - | 83 | 83 | hole | `zero_or_succ_all` | - | `order.rs:566` |
| `le_refl` | `x <= x (witness 0)` | - | 8 | 8 | emittable | `add_zero` | `four_norm_le`, `four_norm_lt_square`, `three_lt_four`, `two_k_le` | `order.rs:21` |
| `zero_le` | `0 <= y (witness y)` | - | 2 | 2 | emittable | - | `four_norm_le`, `norm_z_zero_signed`, `two_k_le` | `order.rs:27` |
| `lit_le` | `7 <= 9 (witness 2)` | - | 2 | 2 | emittable | - | `prove_zip_entry_count_is_exact` | `order.rs:32` |
| `le_of_eq` | `a <= b (witness 0)` | `a = b` | 12 | 12 | emittable | `add_zero` | `divmod_unique`, `le_mul_cancel_right`, `norm_z_zero_signed` | `order.rs:42` |
| `le_congr_left` | `b <= y (witness ky)` | `b = a; a <= y (witness ky)` | 7 | 7 | emittable | - | `case_beta`, `case_omega`, `distance_le_of_region`, `divmod_bounds`, `divmod_unique`, `four_norm_le`, `four_norm_lt_square`, `fraction_le_respects_the_left_equivalence`, `fraction_le_respects_the_right_equivalence`, `le_mul_cancel_right`, `mul_le_right`, `norm_z_zero_signed`, `picture_fits_budget`, `region_mixed`, `region_same`, `region_sharp`, `selection`, `sharp_step`, `three_lt_four`, `two_k_le` | `order.rs:124` |
| `le_congr_right` | `a <= c (witness ky)` | `a <= b (witness ky); b = c` | 5 | 5 | emittable | - | `case_beta`, `case_omega`, `distance_le_of_region`, `divmod_bounds`, `divmod_unique`, `fact_positive`, `four_norm_le`, `four_norm_lt_square`, `fraction_le_respects_the_left_equivalence`, `fraction_le_respects_the_right_equivalence`, `kraft_leaves_le_two_to_the_cap`, `le_mul_cancel_right`, `mul_le_right`, `norm_z_zero_signed`, `picture_fits_budget`, `quotient_le_dividend`, `region_mixed`, `region_same`, `region_sharp`, `selection`, `sharp_step`, `three_lt_four` | `order.rs:107` |
| `add_le_right` | `(x + 1) <= (y + 1) (witness k1)` | `x <= y (witness k1)` | 83 | 109 | emittable | - | `case_beta`, `case_omega`, `divmod_unique`, `region_mixed`, `region_same`, `region_sharp`, `selection` | `order.rs:56` |
| `mul_le_left` | `(2 * x) <= (2 * y) (witness (2 * k1))` | `x <= y (witness k1)` | 130 | 208 | emittable | - | `divmod_bounds`, `divmod_unique`, `four_norm_le`, `four_norm_lt_square`, `fraction_le_respects_the_left_equivalence`, `fraction_le_respects_the_right_equivalence`, `le_mul_cancel_right`, `luma_fits_budget`, `mul_le_right`, `norm_z_zero_signed`, `picture_fits_budget`, `region_mixed`, `region_same`, `region_sharp`, `sharp_step` | `order.rs:91` |
| `le_trans` | `x <= z (witness (k1 + k2))` | `x <= y (witness k1); y <= z (witness k2)` | 39 | 39 | emittable | - | `case_beta`, `case_omega`, `divmod_bounds`, `divmod_unique`, `fact_positive`, `four_norm_le`, `four_norm_lt_square`, `kraft_leaves_le_two_to_the_cap`, `luma_fits_budget`, `norm_z_zero_signed`, `picture_fits_budget`, `prove_zip_entry_count_is_exact`, `region_mixed`, `region_same`, `region_sharp`, `selection`, `two_k_le` | `order.rs:139` |
| `le_cancel_right` | `((x + z) <= (y + z) (witness k1) -> x <= y (witness k1))` | - | 159 | 185 | emittable | - | `case_beta`, `case_omega`, `distance_le_of_region`, `norm_z_zero_signed`, `region_mixed`, `region_same`, `region_sharp`, `selection` | `order.rs:204` |
| `le_mul_cancel_right` | `((x * S(z)) <= (y * S(z)) (witness k2) -> exists k. (x + k) = y)` | - | 1,017 | 2,766 | emittable | `le_antisym_of`, `le_congr_left`, `le_congr_right`, `le_of_eq`, `le_total`, `mul_cancel`, `mul_le_left` | `fraction_le_respects_the_left_equivalence`, `fraction_le_respects_the_right_equivalence`, `region_mixed`, `region_same`, `region_sharp`, `sharp_step` | `order.rs:233` |
| `le_antisym` | `forall __a. forall __b. forall __k. forall __j. (__a <= __b (witness __k) -> (__b <= __a (witness __j) -> __a = __b))` | - | 197 | 199 | emittable | `zero_sum_all` | `le_antisym_at` | `order.rs:477` |
| `le_antisym_at` | `(1 <= 1 (witness 0) -> (1 <= 1 (witness 0) -> 1 = 1))` | - | 201 | 203 | emittable | `le_antisym` | `z_le_antisym` | `order.rs:633` |
| `le_antisym_of` | `x = y` | `x <= y (witness k1); y <= x (witness k1)` | 201 | 241 | emittable | - | `divmod_unique`, `le_mul_cancel_right`, `norm_z_zero_signed` | `order.rs:162` |
| `sub_exists` | `forall a. forall b. forall k. ((b + k) = a -> exists c. a = (b + c))` | - | 7 | 7 | emittable | - | - | `subtract.rs:30` |
| `sub_unique` | `forall a. forall b. forall c. forall c2. (a = (b + c) -> (a = (b + c2) -> c = c2))` | - | 131 | 169 | emittable | - | - | `subtract.rs:48` |
| `sub_zero` | `forall a. a = (0 + a)` | - | 3 | 3 | emittable | - | - | `subtract.rs:75` |
| `sub_self` | `forall a. a = (a + 0)` | - | 9 | 9 | emittable | - | - | `subtract.rs:82` |
| `min_exists` | `forall a. forall b. exists c. ((c = a and exists k. (a + k) = b) or (c = b and exists k. (b + k) = a))` | - | 190 | 190 | hole | `le_total` | - | `subtract.rs:115` |
| `max_exists` | `forall a. forall b. exists c. ((c = b and exists k. (a + k) = b) or (c = a and exists k. (b + k) = a))` | - | 190 | 190 | hole | `le_total` | - | `subtract.rs:173` |
| `abs_exists` | `forall a. forall b. exists c. (a = (b + c) or b = (a + c))` | - | 192 | 192 | hole | `le_total` | - | `subtract.rs:228` |
| `min_is_the_least` | `forall a. forall b. forall m. (((m = a and exists k. (a + k) = b) or (m = b and exists k. (b + k) = a)) -> (exists k. (m + k) = a and exists k. (m + k) = b))` | - | 46 | 52 | emittable | - | - | `tropical.rs:200` |
| `add_distributes_over_min` | `forall a. forall b. forall c. forall m. (((m = b and exists k. (b + k) = c) or (m = c and exists k. (c + k) = b)) -> (((a + m) = (a + b) and exists k. ((a + b) + k) = (a + c)) or ((a + m) = (a + c) and exists k. ((a + c) + k) = (a + b))))` | - | 67 | 95 | emittable | - | - | `tropical.rs:251` |
| `min_assoc` | `forall a. forall b. forall c. forall n. forall p. forall q. (((n = b and exists k. (b + k) = c) or (n = c and exists k. (c + k) = b)) -> (((p = a and exists k. (a + k) = n) or (p = n and exists k. (n + k) = a)) -> (((q = a and exists k. (a + k) = b) or (q = b and exists k. (b + k) = a)) -> ((p = q and exists k. (q + k) = c) or (p = c and exists k. (c + k) = q)))))` | - | 714 | 1,073 | emittable | - | - | `tropical.rs:324` |

### Division with remainder

Nothing here computes a division: every theorem takes the division as a hypothesis and says what follows. `DivMod(a, k, q, r, w)` is the pair of equations `a = q * k + r` and `S(r) + w = k`, and the module prints it as a division (see the note on `peano::show` below).

24 theorems: `divmod` 24. Cost 33,177 occurrences, 7,787 records.

| theorem | statement | under | `Thm::steps` | `Thm::occurrences` | state | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `divmod_identity` ‡ | `forall a. a = a * S(0) + 0 and S(0) + 0 = S(0)` | - | 191 | 191 | emittable | `add_zero`, `mul_one` | - | `divmod.rs:784` |
| `divmod_congr_left` ‡ | `a2 = a * S(0) + 0 and S(0) + 0 = S(0)` | `a2 = a` | 197 | 389 | emittable | - | - | `divmod.rs:323` |
| `divmod_congr_divisor` ‡ | `a = a * k2 + 0 and S(0) + 0 = k2` | `S(0) = k2` | 202 | 395 | emittable | - | `ceil_costs_one`, `remainder_le_one`, `remainder_under_two` | `divmod.rs:342` |
| `divmod_total` ‡ | `forall m. forall a. exists w. exists r. exists q. a = q * S(m) + r and S(r) + w = S(m)` | - | 217 | 220 | emittable | `zero_or_succ_all` | `ceil_costs_one`, `divmod_bounds`, `euclidean_division`, `nearest_division`, `quotient_le_dividend`, `remainder_le_divisor`, `remainder_le_one`, `remainder_under_two`, `residue_numerator_sharp_third` | `divmod.rs:1014` |
| `nearest_division` | `forall m. forall a. exists q. exists d. exists v. (((a + d) = (S(q) * S(m)) or ((q * S(m)) + d) = a) and ((2 * d) + v) = S(m))` | - | 739 | 1,469 | emittable | `divmod_total`, `le_total`, `mul_one` | - | `divmod.rs:856` |
| `divmod_unique` ‡ | `forall a. forall k. forall q1. forall r1. forall w1. forall q2. forall r2. forall w2. (a = q1 * k + r1 and S(r1) + w1 = k -> (a = q2 * k + r2 and S(r2) + w2 = k -> (q1 = q2 and r1 = r2)))` | - | 1,598 | 8,744 | emittable | `add_le_right`, `le_add_right`, `le_antisym_of`, `le_congr_left`, `le_congr_right`, `le_of_eq`, `le_total`, `le_trans`, `mul_distrib_right`, `mul_le_left`, `mul_one`, `no_self_successor`, `zero_or_succ_all` | `euclidean_division` | `divmod.rs:636` |
| `euclidean_division` ‡ | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (S(r) <= S(m) (witness w) and forall q2. forall r2. forall w2. (a = q2 * S(m) + r2 and S(r2) + w2 = S(m) -> (q2 = q and r2 = r))))` | - | 1,814 | 17,759 | emittable | `divmod_total`, `divmod_unique` | - | `divmod.rs:666` |
| `le_add_right` | `x <= (x + c) (witness c)` | - | 2 | 2 | emittable | - | `divmod_bounds`, `divmod_unique`, `luma_fits_budget`, `quotient_le_dividend` | `divmod.rs:109` |
| `aligned16_stride` | `w <= (A * 16) (witness u)` | `(w <= (A * 16) (witness u) and (A * 16) <= (w + 15) (witness d))` | 2 | 2 | emittable | - | - | `divmod.rs:1202` |
| `aligned16_least` | `(A * 16) <= (w + 15) (witness d)` | `(w <= (A * 16) (witness u) and (A * 16) <= (w + 15) (witness d))` | 2 | 2 | emittable | - | - | `divmod.rs:1203` |
| `ceil_two_costs_one` | `(c * 2) <= (a + 1) (witness d2)` | `(a <= (c * 2) (witness u2) and (c * 2) <= (a + 1) (witness d2))` | 2 | 2 | emittable | - | - | `divmod.rs:1204` |
| `ceil_two_covers` | `a <= (c * 2) (witness u2)` | `(a <= (c * 2) (witness u2) and (c * 2) <= (a + 1) (witness d2))` | 2 | 2 | emittable | - | - | `divmod.rs:1205` |
| `mul_one` | `(x * 1) = x` | - | 167 | 167 | emittable | `add_zero` | `divmod_bounds`, `divmod_identity`, `divmod_unique`, `double_mul`, `double_square`, `four_norm_lt_square`, `four_sum_form`, `four_sum_square`, `four_v_is_k_plus_x`, `kraft_denominator_is_two_to_the_cap`, `kraft_denominator_power`, `kraft_excess_raise`, `kraft_sharp_leaf_bound`, `kraft_sum_scale`, `kraft_two_pow_adds`, `kraft_two_pow_grows`, `kraft_two_pow_is_a_successor`, `nearest_division`, `picture_fits_budget`, `pow_add_all`, `pow_identity`, `power_rule_three`, `power_rule_two`, `sum_square_at`, `three_at`, `two_at`, `z_mul_neg`, `z_mul_one` | `divmod.rs:739` |
| `mul_le_right` | `(x * c) <= (y * c) (witness (c * k))` | `x <= y (witness k)` | 224 | 512 | emittable | `le_congr_left`, `le_congr_right`, `mul_le_left` | `four_norm_le`, `four_norm_lt_square` | `divmod.rs:751` |
| `picture_fits_budget` | `(384 * (A * B)) <= budget (witness (((384 * (A * B)) * kp) + kp2))` | `1 <= pictures (witness kp); (pictures * (384 * (A * B))) <= budget (witness kp2)` | 256 | 570 | emittable | `le_congr_left`, `le_congr_right`, `le_trans`, `mul_le_left`, `mul_one` | - | `divmod.rs:764` |
| `luma_fits_budget` | `(pictures * (w * h)) <= budget (witness ((pictures * (2 * ((qw + rw) * (qh + rh)))) + rest))` | `(pictures * ((w * h) + (2 * ((qw + rw) * (qh + rh))))) <= budget (witness rest)` | 143 | 247 | emittable | `le_add_right`, `le_trans`, `mul_le_left` | - | `divmod.rs:729` |
| `add_le_left` | `(c + x) <= (c + y) (witness k)` | `x <= y (witness k)` | 35 | 35 | emittable | - | `case_beta`, `case_omega`, `ceil_costs_one`, `region_mixed`, `region_same`, `region_sharp` | `divmod.rs:115` |
| `remainder_le_divisor` ‡ | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and S(r) <= S(m) (witness w))` | - | 233 | 237 | emittable | `divmod_total` | - | `divmod.rs:289` |
| `divmod_bounds` ‡ | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (q <= a (witness ((q * (r + w)) + r)) and S(r) <= S(m) (witness w)))` | - | 467 | 679 | emittable | `divmod_total`, `le_add_right`, `le_congr_left`, `le_congr_right`, `le_trans`, `mul_le_left`, `mul_one` | - | `bounds.rs:204` |
| `quotient_le_dividend` ‡ | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (q * S(m)) <= a (witness r))` | - | 238 | 242 | emittable | `divmod_total`, `le_add_right`, `le_congr_right` | - | `divmod.rs:304` |
| `remainder_under_two` ‡ | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and S(r) <= 2 (witness w))` | - | 251 | 257 | emittable | `divmod_congr_divisor`, `divmod_total` | - | `divmod.rs:366` |
| `remainder_le_one` ‡ | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and r <= 1 (witness w))` | - | 258 | 264 | emittable | `divmod_congr_divisor`, `divmod_total` | - | `divmod.rs:379` |
| `ceil_costs_one` ‡ | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and (a + r) <= (a + 1) (witness w))` | - | 292 | 298 | emittable | `add_le_left`, `divmod_congr_divisor`, `divmod_total` | - | `divmod.rs:400` |
| `ceil_by_eight_exists` ‡ | `forall n. forall q. forall r. forall w. (n = q * S(7) + r and S(r) + w = S(7) -> exists c. exists u. exists d. (n <= (c * S(7)) (witness u) and (c * S(7)) <= (n + 7) (witness d)))` | - | 255 | 492 | emittable | `zero_or_succ_all` | - | `tiff.rs:185` |

### Parity

`even n` is `exists k. n = 2 * k` and `odd n` is `exists k. n = 2 * k + 1`, both over the kernel's own `Exists` and equations.

3 theorems: `parity` 3. Cost 443 occurrences, 259 records.

| theorem | statement | under | `Thm::steps` | `Thm::occurrences` | state | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `even_zero` | `exists k. 0 = (S(S(0)) * k)` | - | 31 | 31 | emittable | - | `even_or_odd` | `parity.rs:54` |
| `even_two_k` | `forall k. exists k. (S(S(0)) * k) = (S(S(0)) * k)` | - | 3 | 3 | emittable | - | - | `parity.rs:83` |
| `even_or_odd` | `forall n. (exists k. n = (S(S(0)) * k) or exists k. n = ((S(S(0)) * k) + S(0)))` | - | 225 | 409 | emittable | `even_zero` | - | `parity.rs:96` |

### The integers as pairs of naturals

`a - b` is the pair `(a, b)`, and two pairs are one integer when `a + d = c + b`. `z` has the equality and the arithmetic, `zorder` the order on the pair.

23 theorems: `z` 17, `zorder` 6. Cost 24,682 occurrences, 5,832 records.

| theorem | statement | under | `Thm::steps` | `Thm::occurrences` | state | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `z_refl` | `(a - b) = (a - b)` | - | 2 | 2 | emittable | - | `divides_mul_right`, `no_signed_rank_two` | `z.rs:40` |
| `z_add_zero` | `((a + 0) - (b + 0)) = (a - b)` | - | 21 | 21 | emittable | - | - | `z.rs:112` |
| `z_sym` | `(c - d) = (a - b)` | `(a - b) = (c - d)` | 4 | 4 | emittable | - | `coordinates_of_divides`, `divides_of_coordinates`, `no_signed_rank_two`, `norm_respects_the_coordinates` | `z.rs:46` |
| `z_add_congr` | `((a + e) - (b + f)) = ((c + g) - (d + h))` | `(a - b) = (c - d); (e - f) = (g - h)` | 139 | 411 | emittable | - | `four_a3_is_k_plus_three_x`, `four_b3_is_x_minus_k`, `no_signed_rank_two`, `norm_respects_the_coordinates` | `z.rs:280` |
| `z_trans` | `(a - b) = (e - f)` | `(a - b) = (c - d); (c - d) = (e - f)` | 192 | 398 | emittable | - | `coordinates_of_divides`, `divides_of_coordinates`, `no_signed_rank_two`, `norm_respects_the_coordinates` | `z.rs:665` |
| `z_distinct` | `((1 - 2) = (0 - 0) -> false)` | - | 15 | 15 | emittable | - | - | `z.rs:172` |
| `z_neg` | `((a + b) - (b + a)) = (0 - 0)` | - | 52 | 52 | emittable | - | - | `z.rs:707` |
| `z_mul_comm` | `(((a * c) + (b * d)) - ((a * d) + (b * c))) = (((c * a) + (d * b)) - ((c * b) + (d * a)))` | - | 227 | 755 | emittable | - | `no_signed_rank_two` | `z.rs:520` |
| `z_mul_assoc` | `(((((a * c) + (b * d)) * e) + (((a * d) + (b * c)) * f)) - ((((a * c) + (b * d)) * f) + (((a * d) + (b * c)) * e))) = (((a * ((c * e) + (d * f))) + (b * ((c * f) + (d * e)))) - ((a * ((c * f) + (d * e))) + (b * ((c * e) + (d * f)))))` | - | 2,119 | 8,377 | emittable | - | - | `z.rs:536` |
| `z_mul_one` | `(((a * 1) + (b * 0)) - ((a * 0) + (b * 1))) = (a - b)` | - | 227 | 373 | emittable | `mul_one` | - | `z.rs:569` |
| `z_mul_zero` | `(((a * 0) + (b * 0)) - ((a * 0) + (b * 0))) = (0 - 0)` | - | 37 | 60 | emittable | - | `no_signed_rank_two` | `z.rs:602` |
| `z_mul_neg` | `(((a * 0) + (b * 1)) - ((a * 1) + (b * 0))) = (b - a)` | - | 227 | 373 | emittable | `mul_one` | - | `z.rs:629` |
| `z_mul_congr` | `(((a * e) + (b * f)) - ((a * f) + (b * e))) = (((c * g) + (d * h)) - ((c * h) + (d * g)))` | `(a - b) = (c - d); (e - f) = (g - h)` | 851 | 6,493 | emittable | `mul_distrib_right` | `no_signed_rank_two`, `norm_respects_the_coordinates` | `z.rs:320` |
| `z_add_assoc` | `(((a + c) + e) - ((b + d) + f)) = ((a + (c + e)) - (b + (d + f)))` | - | 57 | 161 | emittable | - | - | `z.rs:78` |
| `z_cancel_right` | `(((a + c) - (b + d)) = ((e + c) - (f + d)) -> (a - b) = (e - f))` | - | 213 | 485 | emittable | - | - | `z.rs:127` |
| `z_injective` | `((a - 0) = (c - 0) -> a = c)` | - | 20 | 20 | emittable | - | - | `z.rs:155` |
| `z_mul_add` | `((((a1 + b1) * c1) + ((a2 + b2) * c2)) - (((a1 + b1) * c2) + ((a2 + b2) * c1))) = ((((a1 * c1) + (a2 * c2)) + ((b1 * c1) + (b2 * c2))) - (((a1 * c2) + (a2 * c1)) + ((b1 * c2) + (b2 * c1))))` | - | 327 | 3,005 | emittable | - | - | `z.rs:193` |
| `z_le_refl` | `forall a. forall b. (a + b) <= (a + b) (witness 0)` | - | 10 | 10 | emittable | - | - | `script.rs:390` |
| `z_le_antisym` | `forall a. forall b. forall c. forall d. forall k. forall j. ((a + d) <= (c + b) (witness k) -> ((c + b) <= (a + d) (witness j) -> (a - b) = (c - d)))` | - | 214 | 216 | emittable | `le_antisym_at` | - | `zorder.rs:55` |
| `z_le_trans` | `forall a. forall b. forall c. forall d. forall e. forall f. forall k. forall j. ((a + d) <= (c + b) (witness k) -> ((c + f) <= (e + d) (witness j) -> (a + f) <= (e + b) (witness (k + j))))` | - | 279 | 833 | emittable | - | - | `zorder.rs:111` |
| `z_le_scale` | `forall a. forall b. forall c. forall d. forall k. forall m. ((a + d) <= (c + b) (witness k) -> ((a * m) + (d * m)) <= ((c * m) + (b * m)) (witness (k * m)))` | - | 256 | 1,962 | emittable | `mul_distrib_right` | - | `zorder.rs:272` |
| `z_le_add` | `forall a. forall b. forall c. forall d. forall e. forall f. forall k. ((a + d) <= (c + b) (witness k) -> ((a + e) + (d + f)) <= ((c + e) + (b + f)) (witness k))` | - | 152 | 462 | emittable | - | - | `zorder.rs:313` |
| `z_le_total` | `forall a. forall b. forall c. forall d. (exists k. (a + d) <= (c + b) (witness k) or exists k. (c + b) <= (a + d) (witness k))` | - | 191 | 194 | emittable | `le_total` | - | `zorder.rs:211` |

### Fractions

Nonnegative fractions as representatives with positive denominators. Equality of values is a proposition, not equality of representatives: this is a library, not a quotient type.

4 theorems: `fraction` 4. Cost 14,393 occurrences, 4,369 records.

| theorem | statement | under | `Thm::steps` | `Thm::occurrences` | state | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `fraction_le_respects_the_left_equivalence` | `forall n1. forall p1. forall n2. forall p2. forall n3. forall p3. ((n1 * S(p2)) = (n2 * S(p1)) -> (exists k. (n1 * S(p3)) <= (n3 * S(p1)) (witness k) -> exists k. ((n2 * S(p3)) + k) = (n3 * S(p2))))` | - | 1,578 | 5,087 | emittable | `le_congr_left`, `le_congr_right`, `le_mul_cancel_right`, `metric_multiplication_is_multiplicative`, `metric_norm_is_the_determinant`, `mul_le_left` | - | `fraction.rs:156` |
| `fraction_le_respects_the_right_equivalence` | `forall n1. forall p1. forall n2. forall p2. forall n3. forall p3. ((n2 * S(p3)) = (n3 * S(p2)) -> (exists k. (n1 * S(p2)) <= (n2 * S(p1)) (witness k) -> exists k. ((n1 * S(p3)) + k) = (n3 * S(p1))))` | - | 1,574 | 5,083 | emittable | `le_congr_left`, `le_congr_right`, `le_mul_cancel_right`, `metric_multiplication_is_multiplicative`, `metric_norm_is_the_determinant`, `mul_le_left` | - | `fraction.rs:204` |
| `fraction_symmetric` | `forall n1. forall p1. forall n2. forall p2. ((n1 * S(p2)) = (n2 * S(p1)) -> (n2 * S(p1)) = (n1 * S(p2)))` | - | 7 | 7 | emittable | `metric_multiplication_is_multiplicative`, `metric_norm_is_the_determinant` | - | `fraction.rs:319` |
| `fraction_transitive` | `forall n1. forall p1. forall n2. forall p2. forall n3. forall p3. ((n1 * S(p2)) = (n2 * S(p1)) -> ((n2 * S(p3)) = (n3 * S(p2)) -> (n1 * S(p3)) = (n3 * S(p1))))` | - | 1,210 | 4,216 | emittable | `metric_multiplication_is_multiplicative`, `metric_norm_is_the_determinant`, `mul_cancel` | - | `fraction.rs:254` |

### The Eisenstein integers `Z[w]`: norm, number theory, metric, law of cosines

`N(a + bw) = a^2 - ab + b^2` is the form this lane is built on, and the naturals have no `-`, so the form is stated through `ZEq`. `eisenstein_nt` carries the predicates (divides, unit, associate, prime, irreducible) and their laws; `metric` the Gram matrix and the polar forms; `trig` the law of cosines in the one place this kernel can state it, distances in `Z[w]` squared.

144 theorems: `eisenstein` 91, `eisenstein_nt` 25, `gauss` 7, `lattice` 6, `metric` 6, `trig` 3, `triangle` 6. Cost 6,289,740 occurrences, 1,072,468 records.

| theorem | statement | under | `Thm::steps` | `Thm::occurrences` | state | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `mirror_identity` | `((((((a1 * (a1 + b2)) + (a2 * (a2 + b1))) + (b1 * b1)) + (b2 * b2)) - ((((a1 * (a2 + b1)) + (a2 * (a1 + b2))) + (b1 * b2)) + (b2 * b1))) = ((((a1 * a1) + (a2 * a2)) + (((b1 * b1) + (b2 * b2)) + ((a1 * b2) + (a2 * b1)))) - (((a1 * a2) + (a2 * a1)) + (((b1 * b2) + (b2 * b1)) + ((a1 * b1) + (a2 * b2))))) and (((((((a1 * b2) + (a2 * b1)) + (b1 * (a1 + b2))) + (b2 * (a2 + b1))) + (b1 * b1)) + (b2 * b2)) - ((((((a1 * b1) + (a2 * b2)) + (b1 * (a2 + b1))) + (b2 * (a1 + b2))) + (b1 * b2)) + (b2 * b1))) = (0 - 0))` | - | 1,629 | 6,985 | emittable | `align`, `expand_mul`, `right_nest` | - | `eisenstein.rs:3056` |
| `mul_real_is_associative` † | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. forall e1. forall e2. forall f1. forall f2. (((((((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * e1) + (((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2)) * e2)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * f2)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * f1)) - ((((((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * e2) + (((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2)) * e1)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * f1)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * f2))) = (((((a1 * ((((c1 * e1) + (c2 * e2)) + (d1 * f2)) + (d2 * f1))) + (a2 * ((((c1 * e2) + (c2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b1 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b2 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1)))) - ((((a1 * ((((c1 * e2) + (c2 * e1)) + (d1 * f1)) + (d2 * f2))) + (a2 * ((((c1 * e1) + (c2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b1 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b2 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2)))))` | - | 37,403 | 131,253 | emittable | - | `mul_is_associative` | `eisenstein.rs:938` |
| `mul_imag_is_associative` † | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. forall e1. forall e2. forall f1. forall f2. (((((((((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * f1) + (((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2)) * f2)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * e1)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * e2)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * f2)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * f1)) - ((((((((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * f2) + (((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2)) * f1)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * e2)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * e1)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * f1)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * f2))) = (((((((a1 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1))) + (a2 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b1 * ((((c1 * e1) + (c2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b2 * ((((c1 * e2) + (c2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b1 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b2 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1)))) - ((((((a1 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2))) + (a2 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b1 * ((((c1 * e2) + (c2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b2 * ((((c1 * e1) + (c2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b1 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b2 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2)))))` | - | 127,981 | 341,151 | emittable | - | `mul_is_associative` | `eisenstein.rs:1009` |
| `mul_is_associative` † | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. forall e1. forall e2. forall f1. forall f2. ((((((((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * e1) + (((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2)) * e2)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * f2)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * f1)) - ((((((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * e2) + (((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2)) * e1)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * f1)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * f2))) = (((((a1 * ((((c1 * e1) + (c2 * e2)) + (d1 * f2)) + (d2 * f1))) + (a2 * ((((c1 * e2) + (c2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b1 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b2 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1)))) - ((((a1 * ((((c1 * e2) + (c2 * e1)) + (d1 * f1)) + (d2 * f2))) + (a2 * ((((c1 * e1) + (c2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b1 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b2 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2))))) and (((((((((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * f1) + (((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2)) * f2)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * e1)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * e2)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * f2)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * f1)) - ((((((((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * f2) + (((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2)) * f1)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * e2)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * e1)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * f1)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * f2))) = (((((((a1 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1))) + (a2 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b1 * ((((c1 * e1) + (c2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b2 * ((((c1 * e2) + (c2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b1 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b2 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1)))) - ((((((a1 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2))) + (a2 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b1 * ((((c1 * e2) + (c2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b2 * ((((c1 * e1) + (c2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b1 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b2 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2))))))` | - | 165,219 | 472,441 | emittable | `mul_imag_is_associative`, `mul_real_is_associative` | - | `eisenstein.rs:1080` |
| `norm_is_zero_at_zero` | `forall a1. forall a2. forall b1. forall b2. ((a1 - a2) = (0 - 0) -> ((b1 - b2) = (0 - 0) -> ((((a1 * a1) + (a2 * a2)) + (((b1 * b1) + (b2 * b2)) + ((a1 * b2) + (a2 * b1)))) - (((a1 * a2) + (a2 * a1)) + (((b1 * b2) + (b2 * b1)) + ((a1 * b1) + (a2 * b2))))) = (0 - 0)))` | - | 74 | 204 | emittable | - | - | `eisenstein.rs:2739` |
| `norm_nat_shape` | `forall b. forall k. ((k * k) + ((b + k) * b)) = (((b + k) * k) + (b * b))` | - | 334 | 1,704 | emittable | `align`, `mul_distrib_right`, `right_nest` | - | `eisenstein.rs:3701` |
| `norm_sum_of_two` | `(ns = (((ka + kc) * (ka + kc)) + ((a + c) * (b + d))) -> (nb = ((kc * kc) + (c * d)) -> (nx = ((ka * ka) + (a * b)) -> ((d + kc) = c -> ((b + ka) = a -> (ns + ((a * d) + (b * c))) = ((nx + nb) + ((2 * (a * c)) + (2 * (b * d)))))))))` | - | 2,010 | 18,532 | emittable | `align`, `expand_mul`, `mul_distrib_right`, `rewrite_in`, `right_nest`, `two_at` | - | `eisenstein.rs:3983` |
| `norm_sum_of_two_grows` | `(((2 * (a * c)) + (2 * (b * d))) = (((a * d) + (b * c)) + t) -> (ns = (((ka + kc) * (ka + kc)) + ((a + c) * (b + d))) -> (nb = ((kc * kc) + (c * d)) -> (nx = ((ka * ka) + (a * b)) -> ((d + kc) = c -> ((b + ka) = a -> nx <= ns (witness (nb + t))))))))` | - | 2,111 | 18,799 | emittable | `align`, `expand_mul`, `mul_distrib_right`, `rewrite_in`, `right_nest`, `two_at` | - | `eisenstein.rs:4014` |
| `norm_sum_of_two_mixed` | `((ka = (kc + ks) or kc = (ka + ks)) -> (ns = ((ks * ks) + ((a + c) * (b + d))) -> (nb = ((kc * kc) + (c * d)) -> (nx = ((ka * ka) + (a * b)) -> ((c + kc) = d -> ((b + ka) = a -> (ns + ((a * d) + (b * c))) = ((nx + nb) + ((2 * (a * c)) + (2 * (b * d))))))))))` | - | 5,273 | 50,568 | emittable | `align`, `expand_mul`, `mul_distrib_right`, `rewrite_in`, `right_nest`, `two_at` | - | `eisenstein.rs:3943` |
| `mul_real_is_the_integer_difference` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. (((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) - ((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2))) = ((((a1 * c1) + (a2 * c2)) + ((b1 * d2) + (b2 * d1))) - (((a1 * c2) + (a2 * c1)) + ((b1 * d1) + (b2 * d2))))` | - | 235 | 443 | emittable | `align`, `mul_distrib_right`, `right_nest` | - | `eisenstein.rs:4428` |
| `mul_imag_is_the_integer_sum` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) - ((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2))) = (((((a1 * d1) + (a2 * d2)) + ((b1 * c1) + (b2 * c2))) + ((b1 * d2) + (b2 * d1))) - ((((a1 * d2) + (a2 * d1)) + ((b1 * c2) + (b2 * c1))) + ((b1 * d1) + (b2 * d2))))` | - | 347 | 763 | emittable | `align`, `mul_distrib_right`, `right_nest` | - | `eisenstein.rs:4466` |
| `norm_nat_total` | `forall a. forall b. exists k. exists n. (((b + k) = a or (a + k) = b) and n = ((k * k) + (a * b)))` | - | 193 | 196 | emittable | `le_total` | `norm_mul_at_unconditional`, `square_corner` | `eisenstein.rs:3163` |
| `norm_nat_swap` | `forall a. forall b. forall k. forall n. ((((b + k) = a or (a + k) = b) and n = ((k * k) + (a * b))) -> (((a + k) = b or (b + k) = a) and n = ((k * k) + (b * a))))` | - | 167 | 168 | emittable | - | - | `eisenstein.rs:3229` |
| `norm_nat_distance` | `forall a. forall b. forall k. forall j. (((b + k) = a or (a + k) = b) -> (((b + j) = a or (a + j) = b) -> k = j))` | - | 515 | 1,556 | emittable | - | `norm_nat_unique` | `eisenstein.rs:3300` |
| `norm_nat_unique` | `forall a. forall b. forall k. forall j. forall n. forall m. ((((b + k) = a or (a + k) = b) and n = ((k * k) + (a * b))) -> ((((b + j) = a or (a + j) = b) and m = ((j * j) + (a * b))) -> n = m))` | - | 541 | 3,150 | emittable | `norm_nat_distance` | - | `eisenstein.rs:3401` |
| `three_plus_one` | `(z + (3 * z)) = (4 * z)` | - | 8 | 8 | emittable | - | `four_norm`, `four_norm_lt_square`, `three_lt_four` | `eisenstein.rs:310` |
| `sum_square_at` | `(((v + k) + v) * ((v + k) + v)) = ((4 * ((v * v) + (v * k))) + (k * k))` | - | 459 | 4,990 | emittable | `mul_distrib_right`, `mul_one` | `four_norm`, `square_of_pair` | `eisenstein.rs:355` |
| `four_norm` | `(4 * ((k * k) + ((v + k) * v))) = ((((v + k) + v) * ((v + k) + v)) + (3 * (k * k)))` | - | 509 | 6,084 | emittable | `mul_distrib_right`, `sum_square_at`, `three_plus_one` | `region_same`, `region_sharp` | `eisenstein.rs:324` |
| `three_at` | `(3 * x) = ((x + x) + x)` | - | 197 | 369 | emittable | `mul_one` | `four_norm_le`, `four_sum_form`, `four_sum_square`, `region_mixed`, `region_same`, `region_sharp` | `eisenstein.rs:438` |
| `double_square` | `((x + x) * (x + x)) = (4 * (x * x))` | - | 292 | 1,440 | emittable | `mul_distrib_right`, `mul_one` | `four_norm_le`, `four_sum_square` | `eisenstein.rs:460` |
| `double_mul` | `((x + x) * (y + y)) = (4 * (x * y))` | - | 301 | 1,887 | emittable | `mul_distrib_right`, `mul_one` | `four_norm_le`, `four_sum_form` | `eisenstein.rs:475` |
| `two_k_le` | `(((v + k) + (v + k)) <= N (witness a) -> (k + k) <= N (witness (((v + v) + 0) + a)))` | - | 161 | 407 | emittable | `le_congr_left`, `le_refl`, `le_trans`, `zero_le` | - | `eisenstein.rs:3493` |
| `four_norm_le` | `((v + v) <= N (witness b) -> (((v + k) + (v + k)) <= N (witness a) -> (4 * ((k * k) + ((v + k) * v))) <= (3 * (N * N)) (witness (((((v + v) * b) + (N * b)) + (((k + k) * (((v + v) + 0) + a)) + (N * (((v + v) + 0) + a)))) + (((k + k) * b) + (N * (((v + v) + 0) + a)))))))` | - | 888 | 10,284 | emittable | `double_mul`, `double_square`, `le_congr_left`, `le_congr_right`, `le_refl`, `le_trans`, `mul_distrib_right`, `mul_le_left`, `mul_le_right`, `three_at`, `zero_le` | - | `eisenstein.rs:3502` |
| `succ_le_of_le` | `(y <= x (witness a) -> S(y) <= S(x) (witness a))` | - | 7 | 7 | emittable | - | - | `eisenstein.rs:3513` |
| `not_succ_le_self` | `(S(x) <= x (witness j) -> false)` | - | 150 | 150 | emittable | - | - | `eisenstein.rs:644` |
| `three_lt_four` | `(1 <= x (witness a) -> S((3 * x)) <= (4 * x) (witness (a + 0)))` | - | 133 | 211 | emittable | `le_congr_left`, `le_congr_right`, `le_refl`, `three_plus_one` | - | `eisenstein.rs:3521` |
| `succ_le_inj` | `(S(a) <= S(b) (witness k) -> a <= b (witness k))` | - | 8 | 8 | emittable | - | - | `eisenstein.rs:3529` |
| `four_norm_lt_square` | `(1 <= N (witness p) -> ((4 * n) <= (3 * (N * N)) (witness s) -> exists k. (S(n) + k) = (N * N)))` | - | 776 | 1,983 | emittable | `le_congr_left`, `le_congr_right`, `le_refl`, `le_trans`, `mul_le_left`, `mul_le_right`, `mul_one`, `three_plus_one` | - | `eisenstein.rs:3541` |
| `expand_mul` | `((x + y) * z) = ((x * z) + (y * z))` | - | 218 | 652 | emittable | `mul_distrib_right` | `brahma_left_norm`, `brahma_square`, `cross_square`, `mirror_identity`, `mul_is_three_products`, `norm_mul_at_mirror`, `norm_mul_imag`, `norm_mul_is_multiplicative`, `norm_mul_real`, `norm_respects_the_coordinates`, `norm_sum_of_two`, `norm_sum_of_two_grows`, `norm_sum_of_two_mixed`, `three_products_are_an_algorithm` | `eisenstein.rs:2233` |
| `move_to_front` | `(x + y) = (y + x)` | - | 40 | 40 | emittable | - | `align` | `eisenstein.rs:2199` |
| `cross_square` | `(((a * d) + (b * c)) * ((a * d) + (b * c))) = ((((a * d) * (a * d)) + ((b * c) * (a * d))) + (((a * d) * (b * c)) + ((b * c) * (b * c))))` | - | 239 | 1,507 | emittable | `expand_mul` | `cross_six` | `eisenstein.rs:1885` |
| `brahma_square` | `(((3 * (b * d)) + k) = (a * c) -> ((((3 * (b * d)) * (3 * (b * d))) + (k * (3 * (b * d)))) + (((3 * (b * d)) * k) + (k * k))) = ((a * c) * (a * c)))` | - | 244 | 1,513 | emittable | `expand_mul` | `brahma_k_sum` | `eisenstein.rs:1136` |
| `brahma_scaled` | `(((3 * (b * d)) + k) = (a * c) -> (((b * d) * (3 * (b * d))) + ((b * d) * k)) = ((b * d) * (a * c)))` | - | 129 | 207 | emittable | - | `brahma_k_left` | `eisenstein.rs:1154` |
| `right_nest` | `((x + y) + z) = (x + (y + z))` | - | 35 | 35 | emittable | - | `brahma`, `divides_mul_left`, `four_sum_square`, `four_v_is_k_plus_x`, `metric_split_doubling`, `metric_wedge_bilinear`, `metric_wedge_is_antisymmetric`, `mirror_identity`, `mul_imag_is_the_integer_sum`, `mul_is_commutative`, `mul_is_three_products`, `mul_real_is_the_integer_difference`, `norm_mul_at_mirror`, `norm_mul_is_multiplicative`, `norm_nat_shape`, `norm_respects_the_coordinates`, `norm_sum_of_two`, `norm_sum_of_two_grows`, `norm_sum_of_two_mixed`, `norm_z_zero_signed`, `residue_numerator_sharp_third`, `three_products_are_an_algorithm`, `two_u_is_x`, `unit_of_norm_one` | `eisenstein.rs:1193` |
| `brahma_k_sum` | `(((3 * (b * d)) + k) = (a * c) -> ((k * k) + (6 * ((a * b) * (c * d)))) = (((a * c) * (a * c)) + (9 * ((b * d) * (b * d)))))` | - | 2,246 | 10,170 | emittable | `brahma_k_left`, `brahma_square`, `three_bd_square`, `twice_nine` | `norm_mul_at` | `eisenstein.rs:1762` |
| `norm_mul_is_multiplicative` | `forall a. forall b. forall c. forall d. ((((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((a * c) + (0 * 0)) + (b * 0)) + (0 * d))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)))) + (((((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d))) + (((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0)))) + ((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)))))) - (((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((a * 0) + (0 * c)) + (b * d)) + (0 * 0))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)))) + (((((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0))) + (((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)))) + ((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0))))))) = ((((((a * a) + (0 * 0)) + (((b * b) + (0 * 0)) + ((a * 0) + (0 * b)))) * (((c * c) + (0 * 0)) + (((d * d) + (0 * 0)) + ((c * 0) + (0 * d))))) + ((((a * 0) + (0 * a)) + (((b * 0) + (0 * b)) + ((a * b) + (0 * 0)))) * (((c * 0) + (0 * c)) + (((d * 0) + (0 * d)) + ((c * d) + (0 * 0)))))) - (((((a * a) + (0 * 0)) + (((b * b) + (0 * 0)) + ((a * 0) + (0 * b)))) * (((c * 0) + (0 * c)) + (((d * 0) + (0 * d)) + ((c * d) + (0 * 0))))) + ((((a * 0) + (0 * a)) + (((b * 0) + (0 * b)) + ((a * b) + (0 * 0)))) * (((c * c) + (0 * 0)) + (((d * d) + (0 * 0)) + ((c * 0) + (0 * d)))))))` | - | 30,412 | 303,322 | emittable | `align`, `expand_mul`, `right_nest` | - | `eisenstein.rs:7709` |
| `norm_mul_at` | `(((3 * (b * d)) + k) = (a * c) -> (((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) = ((k * k) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c))))))` | - | 7,525 | 31,431 | emittable | `brahma`, `brahma_k_sum` | `norm_mul_at_unconditional` | `eisenstein.rs:1804` |
| `norm_respects_the_coordinates` | `((((a1 * a1) + (a2 * a2)) + (((b1 * b1) + (b2 * b2)) + ((a1 * b2) + (a2 * b1)))) - (((a1 * a2) + (a2 * a1)) + (((b1 * b2) + (b2 * b1)) + ((a1 * b1) + (a2 * b2))))) = (((((c1 * c1) + (c2 * c2)) + ((d1 * d1) + (d2 * d2))) + ((c1 * d2) + (c2 * d1))) - ((((c1 * c2) + (c2 * c1)) + ((d1 * d2) + (d2 * d1))) + ((c1 * d1) + (c2 * d2))))` | `(a1 - a2) = (c1 - c2); (b1 - b2) = (d1 - d2)` | 3,035 | 22,361 | emittable | `align`, `expand_mul`, `right_nest`, `z_add_congr`, `z_mul_congr`, `z_sym`, `z_trans` | - | `eisenstein.rs:3131` |
| `two_at` | `(2 * x) = (x + x)` | - | 179 | 325 | emittable | `mul_one` | `case_beta`, `case_omega`, `distance_le_of_region`, `four_sum_form`, `four_sum_square`, `norm_sum_of_two`, `norm_sum_of_two_grows`, `norm_sum_of_two_mixed`, `norm_z_zero_signed`, `region_mixed`, `region_same`, `region_sharp`, `residue_numerator_sharp_third`, `selection`, `two_u_is_x` | `eisenstein.rs:1842` |
| `two_u_is_x` | `((((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2))) - (((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2)))) = ((2 * (u1 * u2)) - (2 * (v1 * v2)))` | - | 418 | 1,808 | emittable | `align`, `right_nest`, `two_at` | `four_a3_is_k_plus_three_x`, `four_b3_is_x_minus_k`, `k_is_four_v_minus_two_u` | `eisenstein.rs:1858` |
| `four_v_is_k_plus_x` | `(((((((((((((((u1 * u2) + (u1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (v1 * u2)) + (u1 * u2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (v1 * u2)) + (v1 * u2)) + (v1 * u2)) - ((((((((((u1 * v2) + (v1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (u1 * u2)) + (u1 * u2)) + (v1 * v2)) + (v1 * v2)) + (v1 * v2))) = ((4 * ((u1 * v2) + (v1 * u2))) - (4 * (v1 * v2)))` | - | 1,348 | 6,946 | emittable | `align`, `mul_one`, `right_nest` | `four_a3_is_k_plus_three_x`, `four_b3_is_x_minus_k`, `k_is_four_v_minus_two_u` | `eisenstein.rs:1902` |
| `four_a3_is_k_plus_three_x` | `((((((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2))) + (((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2)))) + ((((((((((((((u1 * u2) + (u1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (v1 * u2)) + (u1 * u2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (v1 * u2)) + (v1 * u2)) + (v1 * u2))) - (((((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2))) + (((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2)))) + ((((((((((u1 * v2) + (v1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (u1 * u2)) + (u1 * u2)) + (v1 * v2)) + (v1 * v2)) + (v1 * v2)))) = ((((2 * (u1 * u2)) + (2 * (u1 * u2))) + (4 * ((u1 * v2) + (v1 * u2)))) - (((2 * (v1 * v2)) + (2 * (v1 * v2))) + (4 * (v1 * v2))))` | - | 1,766 | 11,380 | emittable | `four_v_is_k_plus_x`, `two_u_is_x`, `z_add_congr` | - | `eisenstein.rs:2179` |
| `four_b3_is_x_minus_k` | `((((((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2))) + (((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2)))) + ((((((((((u1 * v2) + (v1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (u1 * u2)) + (u1 * u2)) + (v1 * v2)) + (v1 * v2)) + (v1 * v2))) - (((((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2))) + (((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2)))) + ((((((((((((((u1 * u2) + (u1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (v1 * u2)) + (u1 * u2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (v1 * u2)) + (v1 * u2)) + (v1 * u2)))) = ((((2 * (u1 * u2)) + (2 * (u1 * u2))) + (4 * (v1 * v2))) - (((2 * (v1 * v2)) + (2 * (v1 * v2))) + (4 * ((u1 * v2) + (v1 * u2)))))` | - | 1,767 | 11,429 | emittable | `four_v_is_k_plus_x`, `two_u_is_x`, `z_add_congr`, `zsub` | - | `eisenstein.rs:2187` |
| `regroup4` | `((x + y) + (z + w)) = ((x + z) + (y + w))` | - | 90 | 180 | emittable | - | `zsub` | `eisenstein.rs:2065` |
| `coeffs` | `((2 * x) + (3 * x)) = (5 * x)` | - | 219 | 653 | emittable | `mul_distrib_right` | - | `eisenstein.rs:1979` |
| `pull_factor` | `(2 * (3 * (x * y))) = (6 * (x * y))` | - | 290 | 496 | emittable | - | - | `eisenstein.rs:1968` |
| `rewrite_in` | `(x + y) = (x + y)` | - | 1 | 1 | emittable | - | `norm_nat_zero`, `norm_sum_of_two`, `norm_sum_of_two_grows`, `norm_sum_of_two_mixed`, `norm_z_zero_signed`, `residue_numerator_sharp_third`, `square_corner` | `eisenstein.rs:1992` |
| `k_is_four_v_minus_two_u` | `((((((((((((((((u1 * u2) + (u1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (v1 * u2)) + (u1 * u2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (v1 * u2)) + (v1 * u2)) + (v1 * u2)) + (((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2)))) - (((((((((((u1 * v2) + (v1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (u1 * u2)) + (u1 * u2)) + (v1 * v2)) + (v1 * v2)) + (v1 * v2)) + (((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2))))) = (((4 * ((u1 * v2) + (v1 * u2))) + (2 * (v1 * v2))) - ((4 * (v1 * v2)) + (2 * (u1 * u2))))` | - | 1,694 | 9,212 | emittable | `four_v_is_k_plus_x`, `two_u_is_x`, `zsub` | - | `eisenstein.rs:2168` |
| `square_of_pair` | `((((q + k) + q) * ((q + k) + q)) - (4 * ((q + k) * q))) = ((k * k) - 0)` | `(q + k) = (q + k)` | 504 | 5,860 | emittable | `mul_distrib_right`, `sum_square_at` | - | `eisenstein.rs:2113` |
| `zsub` | `((a + f) - (b + e)) = ((c + h) - (d + g))` | `(a - b) = (c - d); (e - f) = (g - h)` | 140 | 460 | emittable | `regroup4` | `four_b3_is_x_minus_k`, `k_is_four_v_minus_two_u` | `eisenstein.rs:2079` |
| `three_bd_square` | `((((3 * (b * d)) * (3 * (b * d))) + (k * (3 * (b * d)))) + (((3 * (b * d)) * k) + (k * k))) = ((k * k) + ((9 * ((b * d) * (b * d))) + (6 * ((b * d) * k))))` | - | 1,103 | 3,867 | emittable | `k_times_three`, `pull_nine_at`, `twice_three` | `brahma_k_sum` | `eisenstein.rs:1724` |
| `brahma_k_left` | `(((3 * (b * d)) + k) = (a * c) -> ((k * k) + (6 * ((a * b) * (c * d)))) = ((k * k) + ((18 * ((b * d) * (b * d))) + (6 * ((b * d) * k)))))` | - | 1,251 | 3,985 | emittable | `bd_ac`, `brahma_scaled`, `six_times_three` | `brahma_k_sum` | `eisenstein.rs:1684` |
| `six_times_three` | `(6 * (3 * x)) = (18 * x)` | - | 290 | 496 | emittable | - | `brahma_k_left` | `eisenstein.rs:1647` |
| `k_times_three` | `(k * (3 * x)) = (3 * (k * x))` | - | 375 | 791 | emittable | - | `three_bd_square` | `eisenstein.rs:1660` |
| `twice_nine` | `((9 * x) + (9 * x)) = (18 * x)` | - | 219 | 653 | emittable | `mul_distrib_right` | `brahma_k_sum` | `eisenstein.rs:1673` |
| `bd_ac` | `((b * d) * (a * c)) = ((a * b) * (c * d))` | - | 884 | 2,424 | emittable | `regroup` | `brahma_k_left`, `six_is_k_products` | `eisenstein.rs:1639` |
| `pull_nine_at` | `((3 * x) * (3 * x)) = (9 * (x * x))` | - | 711 | 1,633 | emittable | - | `norm_mul_at_mirror`, `norm_mul_z`, `three_bd_square` | `eisenstein.rs:1624` |
| `merge` | `(x + y) = (x + y)` | - | 1 | 1 | emittable | - | - | `eisenstein.rs:1177` |
| `cross_canonical` | `((b * c) * (a * d)) = ((a * b) * (c * d))` | - | 883 | 2,277 | emittable | `regroup` | `brahma_right_norm` | `eisenstein.rs:1542` |
| `brahma` | `((((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) + (6 * ((a * b) * (c * d)))) = ((((a * c) * (a * c)) + (9 * ((b * d) * (b * d)))) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c)))))` | - | 5,384 | 21,074 | emittable | `align`, `brahma_left_norm`, `brahma_right_norm`, `regroup`, `right_nest` | `norm_mul_at`, `norm_mul_at_mirror`, `norm_mul_z` | `eisenstein.rs:1600` |
| `brahma_right_norm` | `((((a * c) * (a * c)) + (9 * ((b * d) * (b * d)))) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c))))) = ((((a * c) * (a * c)) + (9 * ((b * d) * (b * d)))) + (((3 * ((a * a) * (d * d))) + (6 * ((a * b) * (c * d)))) + (3 * ((b * b) * (c * c)))))` | - | 3,019 | 11,687 | emittable | `cross_canonical`, `cross_six`, `regroup`, `twice_three` | `brahma` | `eisenstein.rs:1560` |
| `brahma_left_norm` | `((((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) + (6 * ((a * b) * (c * d)))) = (((((a * a) * (c * c)) + (3 * ((b * b) * (c * c)))) + ((3 * ((a * a) * (d * d))) + (9 * ((b * d) * (b * d))))) + (6 * ((a * b) * (c * d))))` | - | 1,777 | 6,709 | emittable | `expand_mul`, `pull_nine`, `pull_three` | `brahma` | `eisenstein.rs:1513` |
| `pull_three` | `((a * a) * (3 * (d * d))) = (3 * ((a * a) * (d * d)))` | - | 375 | 791 | emittable | - | `brahma_left_norm`, `pull_nine` | `eisenstein.rs:1485` |
| `pull_nine` | `((3 * (b * b)) * (3 * (d * d))) = (9 * ((b * d) * (b * d)))` | - | 1,393 | 3,911 | emittable | `pull_three`, `regroup` | `brahma_left_norm` | `eisenstein.rs:1498` |
| `regroup` | `((x * y) * (z * w)) = ((x * z) * (y * w))` | - | 878 | 2,126 | emittable | - | `bd_ac`, `brahma`, `brahma_right_norm`, `cross_canonical`, `norm_mul_at_mirror`, `pull_nine` | `eisenstein.rs:1469` |
| `twice_three` | `((3 * x) + (3 * x)) = (6 * x)` | - | 219 | 653 | emittable | `mul_distrib_right` | `brahma_right_norm`, `six_is_k_products`, `three_bd_square` | `eisenstein.rs:1433` |
| `cross_six` | `(3 * (((a * d) + (b * c)) * ((a * d) + (b * c)))) = (((3 * ((a * d) * (a * d))) + (3 * ((b * c) * (a * d)))) + ((3 * ((a * d) * (b * c))) + (3 * ((b * c) * (b * c)))))` | - | 253 | 2,115 | emittable | `cross_square` | `brahma_right_norm` | `eisenstein.rs:1443` |
| `align` | `(x + (y + z)) = (z + (y + x))` | - | 91 | 193 | emittable | `move_to_front` | `brahma`, `divides_mul_left`, `four_sum_square`, `four_v_is_k_plus_x`, `metric_split_doubling`, `metric_wedge_bilinear`, `metric_wedge_is_antisymmetric`, `mirror_identity`, `mul_imag_is_the_integer_sum`, `mul_is_commutative`, `mul_is_three_products`, `mul_real_is_the_integer_difference`, `norm_mul_at_mirror`, `norm_mul_is_multiplicative`, `norm_nat_shape`, `norm_respects_the_coordinates`, `norm_sum_of_two`, `norm_sum_of_two_grows`, `norm_sum_of_two_mixed`, `norm_z_zero_signed`, `residue_numerator_sharp_third`, `three_products_are_an_algorithm`, `two_u_is_x`, `unit_of_norm_one` | `eisenstein.rs:1212` |
| `distance_le_of_region` | `((((q + kd) + q) + k) = N -> ((2 * (q + kd)) <= (q + N) (witness j1) -> kd <= (q + k) (witness j1)))` | - | 427 | 983 | emittable | `le_cancel_right`, `le_congr_left`, `le_congr_right`, `two_at` | - | `eisenstein.rs:4793` |
| `region_sharp` | `(n = ((kd * kd) + ((q + kd) * q)) -> ((((q + kd) + q) + k) = N -> ((2 * (q + kd)) <= (q + N) (witness j1) -> exists k. ((3 * n) + k) = (N * N))))` | - | 4,302 | 35,022 | emittable | `add_le_left`, `add_le_right`, `four_norm`, `four_sum_square`, `le_cancel_right`, `le_congr_left`, `le_congr_right`, `le_mul_cancel_right`, `le_trans`, `mul_distrib_right`, `mul_le_left`, `three_at`, `two_at` | - | `eisenstein.rs:4980` |
| `region_mixed` | `(n = (((p * p) + (p * q)) + (q * q)) -> ((((2 * p) + q) + k) = N -> ((p + (2 * q)) <= N (witness j2) -> exists k. ((3 * n) + k) = (N * N))))` | - | 4,422 | 35,570 | emittable | `add_le_left`, `add_le_right`, `four_sum_form`, `four_sum_square`, `le_cancel_right`, `le_congr_left`, `le_congr_right`, `le_mul_cancel_right`, `le_trans`, `mul_distrib_right`, `mul_le_left`, `three_at`, `two_at` | - | `eisenstein.rs:5273` |
| `region_same` | `(n = ((kd * kd) + (a * b)) -> (((a + b) + k) = N -> ((2 * b) <= (a + N) (witness j2) -> ((2 * a) <= (b + N) (witness j1) -> (((b + kd) = a or (a + kd) = b) -> exists k. ((3 * n) + k) = (N * N))))))` | - | 8,447 | 70,454 | emittable | `add_le_left`, `add_le_right`, `four_norm`, `four_sum_square`, `le_cancel_right`, `le_congr_left`, `le_congr_right`, `le_mul_cancel_right`, `le_trans`, `mul_distrib_right`, `mul_le_left`, `three_at`, `two_at` | - | `eisenstein.rs:5393` |
| `residue_numerator_sharp_third` | `forall x. forall y. forall x2. forall y2. forall m. exists a. exists qx_pos. exists qx_neg. exists b. exists qy_pos. exists qy_neg. exists cx. exists cy. exists u. exists v. exists w. exists z. exists n. ((x + (qx_neg * S(m))) = ((y + (qx_pos * S(m))) + a) and ((x2 + (qy_neg * S(m))) = ((y2 + (qy_pos * S(m))) + b) and (((cx = 0 or cx = 1) and (cy = 0 or cy = 1)) and (((x + (qx_neg * S(m))) - (y + ((qx_pos + cx) * S(m)))) = (u - v) and (((x2 + (qy_neg * S(m))) - (y2 + ((qy_pos + cy) * S(m)))) = (w - z) and ((n + (((2 * (u * v)) + ((u * w) + (v * z))) + (2 * (w * z)))) = ((((u * u) + (v * v)) + ((w * w) + (z * z))) + ((u * z) + (v * w))) and exists kz. ((3 * n) + kz) = (S(m) * S(m))))))))` | - | 45,803 | 360,380 | emittable | `align`, `divmod_total`, `le_total`, `mul_distrib_right`, `rewrite_in`, `right_nest`, `square_corner`, `two_at`, `zero_or_succ` | - | `eisenstein.rs:2677` |
| `sharp_step` | `forall n. forall nr. forall nn. forall mm. forall p. (nn = S(p) -> (((nn * nn) * nr) = (mm * n) -> (exists j. ((3 * n) + j) = (nn * nn) -> exists k. ((3 * nr) + k) = mm)))` | - | 2,743 | 8,568 | emittable | `le_congr_left`, `le_congr_right`, `le_mul_cancel_right`, `mul_le_left` | - | `eisenstein.rs:5896` |
| `four_sum_form` | `(4 * (((p * p) + (p * q)) + (q * q))) = ((((2 * p) + q) * ((2 * p) + q)) + (3 * (q * q)))` | - | 738 | 7,182 | emittable | `double_mul`, `mul_distrib_right`, `mul_one`, `three_at`, `two_at` | `region_mixed` | `eisenstein.rs:5011` |
| `four_sum_square` | `((3 * (m * m)) + (((m + (2 * k)) * (m + (2 * k))) + (4 * (m * k)))) = (4 * ((m + k) * (m + k)))` | - | 1,383 | 14,776 | emittable | `align`, `double_square`, `mul_distrib_right`, `mul_one`, `right_nest`, `three_at`, `two_at` | `region_mixed`, `region_same`, `region_sharp` | `eisenstein.rs:6341` |
| `sharp_bound_attained` | `(3 * ((1 * 1) + (2 * 1))) = (3 * 3)` | - | 7 | 7 | emittable | - | - | `eisenstein.rs:6463` |
| `norm_mul_real` | `(((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * ((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2))) = ((((((((a1 * c1) * (a1 * c2)) + ((a2 * c2) * (a1 * c2))) + ((b1 * d2) * (a1 * c2))) + ((b2 * d1) * (a1 * c2))) + (((((a1 * c1) * (a2 * c1)) + ((a2 * c2) * (a2 * c1))) + ((b1 * d2) * (a2 * c1))) + ((b2 * d1) * (a2 * c1)))) + (((((a1 * c1) * (b1 * d1)) + ((a2 * c2) * (b1 * d1))) + ((b1 * d2) * (b1 * d1))) + ((b2 * d1) * (b1 * d1)))) + (((((a1 * c1) * (b2 * d2)) + ((a2 * c2) * (b2 * d2))) + ((b1 * d2) * (b2 * d2))) + ((b2 * d1) * (b2 * d2))))` | - | 401 | 8,425 | emittable | `expand_mul` | - | `eisenstein.rs:2253` |
| `norm_mul_imag` | `(((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * ((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2))) = ((((((((((((a1 * d1) * (a1 * d2)) + ((a2 * d2) * (a1 * d2))) + ((b1 * c1) * (a1 * d2))) + ((b2 * c2) * (a1 * d2))) + ((b1 * d2) * (a1 * d2))) + ((b2 * d1) * (a1 * d2))) + (((((((a1 * d1) * (a2 * d1)) + ((a2 * d2) * (a2 * d1))) + ((b1 * c1) * (a2 * d1))) + ((b2 * c2) * (a2 * d1))) + ((b1 * d2) * (a2 * d1))) + ((b2 * d1) * (a2 * d1)))) + (((((((a1 * d1) * (b1 * c2)) + ((a2 * d2) * (b1 * c2))) + ((b1 * c1) * (b1 * c2))) + ((b2 * c2) * (b1 * c2))) + ((b1 * d2) * (b1 * c2))) + ((b2 * d1) * (b1 * c2)))) + (((((((a1 * d1) * (b2 * c1)) + ((a2 * d2) * (b2 * c1))) + ((b1 * c1) * (b2 * c1))) + ((b2 * c2) * (b2 * c1))) + ((b1 * d2) * (b2 * c1))) + ((b2 * d1) * (b2 * c1)))) + (((((((a1 * d1) * (b1 * d1)) + ((a2 * d2) * (b1 * d1))) + ((b1 * c1) * (b1 * d1))) + ((b2 * c2) * (b1 * d1))) + ((b1 * d2) * (b1 * d1))) + ((b2 * d1) * (b1 * d1)))) + (((((((a1 * d1) * (b2 * d2)) + ((a2 * d2) * (b2 * d2))) + ((b1 * c1) * (b2 * d2))) + ((b2 * c2) * (b2 * d2))) + ((b1 * d2) * (b2 * d2))) + ((b2 * d1) * (b2 * d2))))` | - | 683 | 20,551 | emittable | `expand_mul` | - | `eisenstein.rs:2265` |
| `norm_mul_at_mirror` | `(((a * c) + k) = (3 * (b * d)) -> (((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) = ((k * k) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c))))))` | - | 10,257 | 37,909 | emittable | `align`, `brahma`, `expand_mul`, `pull_nine_at`, `regroup`, `right_nest` | `norm_mul_at_unconditional` | `eisenstein.rs:7902` |
| `norm_mul_at_unconditional` | `exists k. (((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) = ((k * k) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c)))))` | - | 17,789 | 69,552 | emittable | `norm_mul_at`, `norm_mul_at_mirror`, `norm_nat_total` | - | `eisenstein.rs:7943` |
| `six_is_k_products` | `(6 * ((a * b) * (c * d))) = (((a * c) * (3 * (b * d))) + ((3 * (b * d)) * (a * c)))` | - | 1,927 | 6,643 | emittable | `bd_ac`, `twice_three` | `norm_mul_z` | `eisenstein.rs:6641` |
| `squares_zero` | `((x * x) = 0 -> x = 0)` | - | 189 | 191 | emittable | `mul_eq_zero` | `norm_nat_zero` | `eisenstein.rs:3716` |
| `quadratic_form_zero` | `forall y. forall x. (((x * x) + (y * y)) = (x * y) -> (x = 0 and y = 0))` | - | 938 | 5,450 | emittable | `zero_or_succ` | - | `eisenstein.rs:4144` |
| `norm_nat_zero` | `((((b + k) = a or (a + k) = b) and n = ((k * k) + (a * b))) -> (n = 0 -> (a = 0 and b = 0)))` | - | 406 | 1,205 | emittable | `mul_eq_zero`, `rewrite_in`, `squares_zero` | - | `eisenstein.rs:4068` |
| `norm_mul_z` | `((((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) - 0) = (((((a * c) * (a * c)) + ((3 * (b * d)) * (3 * (b * d)))) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c))))) - (((a * c) * (3 * (b * d))) + ((3 * (b * d)) * (a * c))))` | - | 7,638 | 29,370 | emittable | `brahma`, `pull_nine_at`, `six_is_k_products` | - | `eisenstein.rs:6688` |
| `mul_is_three_products` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. ((((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) - ((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2))) = (((((((((a1 * c1) + (a2 * c2)) * 1) + (((a1 * c2) + (a2 * c1)) * 0)) + (0 * 1)) + (0 * 0)) + ((((((b1 * d1) + (b2 * d2)) * 0) + (((b1 * d2) + (b2 * d1)) * 1)) + (0 * 2)) + (0 * 0))) + (((((((a1 + b1) * (c1 + d1)) + ((a2 + b2) * (c2 + d2))) * 0) + ((((a1 + b1) * (c2 + d2)) + ((a2 + b2) * (c1 + d1))) * 0)) + (0 * 0)) + (0 * 1))) - ((((((((a1 * c1) + (a2 * c2)) * 0) + (((a1 * c2) + (a2 * c1)) * 1)) + (0 * 0)) + (0 * 1)) + ((((((b1 * d1) + (b2 * d2)) * 1) + (((b1 * d2) + (b2 * d1)) * 0)) + (0 * 0)) + (0 * 2))) + (((((((a1 + b1) * (c1 + d1)) + ((a2 + b2) * (c2 + d2))) * 0) + ((((a1 + b1) * (c2 + d2)) + ((a2 + b2) * (c1 + d1))) * 0)) + (0 * 1)) + (0 * 0)))) and (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) - ((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2))) = (((((((((((a1 * c1) + (a2 * c2)) * 0) + (((a1 * c2) + (a2 * c1)) * 1)) + (0 * 1)) + (0 * 0)) + (0 * 1)) + (0 * 0)) + ((((((((b1 * d1) + (b2 * d2)) * 0) + (((b1 * d2) + (b2 * d1)) * 2)) + (0 * 0)) + (0 * 1)) + (0 * 2)) + (0 * 0))) + (((((((((a1 + b1) * (c1 + d1)) + ((a2 + b2) * (c2 + d2))) * 1) + ((((a1 + b1) * (c2 + d2)) + ((a2 + b2) * (c1 + d1))) * 0)) + (0 * 0)) + (0 * 0)) + (0 * 0)) + (0 * 1))) - ((((((((((a1 * c1) + (a2 * c2)) * 1) + (((a1 * c2) + (a2 * c1)) * 0)) + (0 * 0)) + (0 * 1)) + (0 * 0)) + (0 * 1)) + ((((((((b1 * d1) + (b2 * d2)) * 2) + (((b1 * d2) + (b2 * d1)) * 0)) + (0 * 1)) + (0 * 0)) + (0 * 0)) + (0 * 2))) + (((((((((a1 + b1) * (c1 + d1)) + ((a2 + b2) * (c2 + d2))) * 0) + ((((a1 + b1) * (c2 + d2)) + ((a2 + b2) * (c1 + d1))) * 1)) + (0 * 0)) + (0 * 0)) + (0 * 1)) + (0 * 0)))))` | - | 7,644 | 90,050 | emittable | `align`, `expand_mul`, `right_nest` | - | `eisenstein.rs:4699` |
| `selection` | `forall a. forall b. forall N. ((exists k00a. ((2 * a) + k00a) = (b + N) and (exists k00b. ((2 * b) + k00b) = (a + N) and exists k00c. ((a + b) + k00c) = N)) or ((exists k11a. (b + k11a) = (2 * a) and (exists k11b. (a + k11b) = (2 * b) and exists k11c. (N + k11c) = (a + b))) or ((exists k10a. ((N + b) + k10a) = (2 * a) and exists k10b. ((2 * b) + k10b) = a) or (exists k01a. ((N + a) + k01a) = (2 * b) and exists k01b. ((2 * a) + k01b) = b))))` | - | 2,426 | 6,100 | emittable | `add_le_right`, `le_cancel_right`, `le_congr_left`, `le_congr_right`, `le_total`, `le_trans`, `two_at` | - | `eisenstein.rs:5560` |
| `three_products_are_an_algorithm` | `exists pp1. exists pn1. exists qp1. exists qn1. exists rp1. exists rn1. exists sp1. exists sn1. exists ca1. exists cb1. exists cc1. exists cd1. exists pp2. exists pn2. exists qp2. exists qn2. exists rp2. exists rn2. exists sp2. exists sn2. exists ca2. exists cb2. exists cc2. exists cd2. exists pp3. exists pn3. exists qp3. exists qn3. exists rp3. exists rn3. exists sp3. exists sn3. exists ca3. exists cb3. exists cc3. exists cd3. forall x1. forall x2. forall x3. forall x4. forall y1. forall y2. forall y3. forall y4. ((((((x1 * y1) + (x2 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((x1 * y2) + (x2 * y1)) + (x3 * y3)) + (x4 * y4))) = ((((((((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3))))) * ca1) + ((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4))))) * cb1)) + (0 * cd1)) + (0 * cc1)) + (((((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3))))) * ca2) + ((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4))))) * cb2)) + (0 * cd2)) + (0 * cc2))) + (((((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3))))) * ca3) + ((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4))))) * cb3)) + (0 * cd3)) + (0 * cc3))) - (((((((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3))))) * cb1) + ((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4))))) * ca1)) + (0 * cc1)) + (0 * cd1)) + (((((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3))))) * cb2) + ((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4))))) * ca2)) + (0 * cc2)) + (0 * cd2))) + (((((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3))))) * cb3) + ((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4))))) * ca3)) + (0 * cc3)) + (0 * cd3)))) and (((((((x1 * y3) + (x2 * y4)) + (x3 * y1)) + (x4 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((((x1 * y4) + (x2 * y3)) + (x3 * y2)) + (x4 * y1)) + (x3 * y3)) + (x4 * y4))) = ((((((((((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3))))) * cc1) + ((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4))))) * cd1)) + (0 * ca1)) + (0 * cb1)) + (0 * cd1)) + (0 * cc1)) + (((((((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3))))) * cc2) + ((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4))))) * cd2)) + (0 * ca2)) + (0 * cb2)) + (0 * cd2)) + (0 * cc2))) + (((((((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3))))) * cc3) + ((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4))))) * cd3)) + (0 * ca3)) + (0 * cb3)) + (0 * cd3)) + (0 * cc3))) - (((((((((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3))))) * cd1) + ((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4))))) * cc1)) + (0 * cb1)) + (0 * ca1)) + (0 * cc1)) + (0 * cd1)) + (((((((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3))))) * cd2) + ((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4))))) * cc2)) + (0 * cb2)) + (0 * ca2)) + (0 * cc2)) + (0 * cd2))) + (((((((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3))))) * cd3) + ((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4))))) * cc3)) + (0 * cb3)) + (0 * ca3)) + (0 * cc3)) + (0 * cd3)))))` | - | 53,520 | 934,646 | emittable | `align`, `expand_mul`, `right_nest` | - | `eisenstein.rs:4374` |
| `norm_z_zero_signed` | `forall a1. forall b1. forall a2. forall b2. ((0 + (((2 * (a1 * b1)) + ((a1 * a2) + (b1 * b2))) + (2 * (a2 * b2)))) = ((((a1 * a1) + (b1 * b1)) + ((a2 * a2) + (b2 * b2))) + ((a1 * b2) + (b1 * a2))) -> ((a1 - b1) = (0 - 0) and (a2 - b2) = (0 - 0)))` | - | 10,547 | 953,683 | emittable | `align`, `le_antisym_of`, `le_cancel_right`, `le_congr_left`, `le_congr_right`, `le_of_eq`, `le_total`, `le_trans`, `mul_distrib_right`, `mul_eq_zero`, `mul_le_left`, `rewrite_in`, `right_nest`, `two_at`, `zero_le` | `no_signed_rank_two` | `eisenstein.rs:8812` |
| `zero_or_succ` | `forall n. (n = 0 or exists s0. n = S(s0))` | - | 9 | 9 | emittable | - | `quadratic_form_zero`, `residue_numerator_sharp_third` | `eisenstein.rs:6028` |
| `divides_refl` | `forall x1. forall x2. forall x3. forall x4. exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (x1 - x2) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (x3 - x4))` | - | 761 | 839 | emittable | - | - | `eisenstein_nt.rs:761` |
| `divides_zero` | `forall d1. forall d2. forall d3. forall d4. exists w1. exists w2. exists w3. exists w4. ((((((d1 * w1) + (d2 * w2)) + (d3 * w4)) + (d4 * w3)) - ((((d1 * w2) + (d2 * w1)) + (d3 * w3)) + (d4 * w4))) = (0 - 0) and (((((((d1 * w3) + (d2 * w4)) + (d3 * w1)) + (d4 * w2)) + (d3 * w4)) + (d4 * w3)) - ((((((d1 * w4) + (d2 * w3)) + (d3 * w2)) + (d4 * w1)) + (d3 * w3)) + (d4 * w4))) = (0 - 0))` | - | 433 | 433 | emittable | - | - | `eisenstein_nt.rs:795` |
| `zero_divides_only_zero` | `forall z1. forall z2. forall z3. forall z4. (exists w1. exists w2. exists w3. exists w4. ((((((0 * w1) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((0 * w2) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (z1 - z2) and (((((((0 * w3) + (0 * w4)) + (0 * w1)) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((((0 * w4) + (0 * w3)) + (0 * w2)) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (z3 - z4)) -> ((z1 - z2) = (0 - 0) and (z3 - z4) = (0 - 0)))` | - | 257 | 258 | emittable | - | - | `eisenstein_nt.rs:816` |
| `unit_one` | `exists v1. exists v2. exists v3. exists v4. ((((((1 * v1) + (0 * v2)) + (0 * v4)) + (0 * v3)) - ((((1 * v2) + (0 * v1)) + (0 * v3)) + (0 * v4))) = (1 - 0) and (((((((1 * v3) + (0 * v4)) + (0 * v1)) + (0 * v2)) + (0 * v4)) + (0 * v3)) - ((((((1 * v4) + (0 * v3)) + (0 * v2)) + (0 * v1)) + (0 * v3)) + (0 * v4))) = (0 - 0))` | - | 311 | 311 | emittable | - | `associated_refl` | `eisenstein_nt.rs:873` |
| `omega_cubed` | `((((((0 * 0) + (1 * 0)) + (0 * 0)) + (1 * 1)) - ((((0 * 0) + (1 * 0)) + (0 * 1)) + (1 * 0))) = (1 - 0) and (((((((0 * 1) + (1 * 0)) + (0 * 0)) + (1 * 0)) + (0 * 0)) + (1 * 1)) - ((((((0 * 0) + (1 * 1)) + (0 * 0)) + (1 * 0)) + (0 * 1)) + (1 * 0))) = (0 - 0))` | - | 383 | 383 | emittable | - | - | `eisenstein_nt.rs:1370` |
| `unit_of_norm_one` | `forall x1. forall x2. forall x3. forall x4. (((((x1 * x1) + (x2 * x2)) + (((x3 * x3) + (x4 * x4)) + ((x1 * x4) + (x2 * x3)))) - (((x1 * x2) + (x2 * x1)) + (((x3 * x4) + (x4 * x3)) + ((x1 * x3) + (x2 * x4))))) = (1 - 0) -> exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)))` | - | 1,152 | 6,390 | emittable | `align`, `mul_distrib_right`, `right_nest` | - | `eisenstein_nt.rs:947` |
| `associated_refl` | `forall x1. forall x2. forall x3. forall x4. exists u1. exists u2. exists u3. exists u4. (exists v1. exists v2. exists v3. exists v4. ((((((u1 * v1) + (u2 * v2)) + (u3 * v4)) + (u4 * v3)) - ((((u1 * v2) + (u2 * v1)) + (u3 * v3)) + (u4 * v4))) = (1 - 0) and (((((((u1 * v3) + (u2 * v4)) + (u3 * v1)) + (u4 * v2)) + (u3 * v4)) + (u4 * v3)) - ((((((u1 * v4) + (u2 * v3)) + (u3 * v2)) + (u4 * v1)) + (u3 * v3)) + (u4 * v4))) = (0 - 0)) and ((((((u1 * x1) + (u2 * x2)) + (u3 * x4)) + (u4 * x3)) - ((((u1 * x2) + (u2 * x1)) + (u3 * x3)) + (u4 * x4))) = (x1 - x2) and (((((((u1 * x3) + (u2 * x4)) + (u3 * x1)) + (u4 * x2)) + (u3 * x4)) + (u4 * x3)) - ((((((u1 * x4) + (u2 * x3)) + (u3 * x2)) + (u4 * x1)) + (u3 * x3)) + (u4 * x4))) = (x3 - x4)))` | - | 719 | 719 | emittable | `unit_one` | - | `eisenstein_nt.rs:1018` |
| `irreducible_is_not_unit` | `forall x1. forall x2. forall x3. forall x4. (((exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)) -> false) and ((((x1 - x2) = (0 - 0) and (x3 - x4) = (0 - 0)) -> false) and forall p1. forall p2. forall p3. forall p4. forall q1. forall q2. forall q3. forall q4. (((((((p1 * q1) + (p2 * q2)) + (p3 * q4)) + (p4 * q3)) - ((((p1 * q2) + (p2 * q1)) + (p3 * q3)) + (p4 * q4))) = (x1 - x2) and (((((((p1 * q3) + (p2 * q4)) + (p3 * q1)) + (p4 * q2)) + (p3 * q4)) + (p4 * q3)) - ((((((p1 * q4) + (p2 * q3)) + (p3 * q2)) + (p4 * q1)) + (p3 * q3)) + (p4 * q4))) = (x3 - x4)) -> (exists v1. exists v2. exists v3. exists v4. ((((((p1 * v1) + (p2 * v2)) + (p3 * v4)) + (p4 * v3)) - ((((p1 * v2) + (p2 * v1)) + (p3 * v3)) + (p4 * v4))) = (1 - 0) and (((((((p1 * v3) + (p2 * v4)) + (p3 * v1)) + (p4 * v2)) + (p3 * v4)) + (p4 * v3)) - ((((((p1 * v4) + (p2 * v3)) + (p3 * v2)) + (p4 * v1)) + (p3 * v3)) + (p4 * v4))) = (0 - 0)) or exists v1. exists v2. exists v3. exists v4. ((((((q1 * v1) + (q2 * v2)) + (q3 * v4)) + (q4 * v3)) - ((((q1 * v2) + (q2 * v1)) + (q3 * v3)) + (q4 * v4))) = (1 - 0) and (((((((q1 * v3) + (q2 * v4)) + (q3 * v1)) + (q4 * v2)) + (q3 * v4)) + (q4 * v3)) - ((((((q1 * v4) + (q2 * v3)) + (q3 * v2)) + (q4 * v1)) + (q3 * v3)) + (q4 * v4))) = (0 - 0)))))) -> (exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)) -> false))` | - | 7 | 7 | emittable | - | - | `eisenstein_nt.rs:423` |
| `prime_is_not_unit` | `forall x1. forall x2. forall x3. forall x4. (((exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)) -> false) and ((((x1 - x2) = (0 - 0) and (x3 - x4) = (0 - 0)) -> false) and forall p1. forall p2. forall p3. forall p4. forall q1. forall q2. forall q3. forall q4. (exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((p1 * q1) + (p2 * q2)) + (p3 * q4)) + (p4 * q3)) - ((((p1 * q2) + (p2 * q1)) + (p3 * q3)) + (p4 * q4))) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((((p1 * q3) + (p2 * q4)) + (p3 * q1)) + (p4 * q2)) + (p3 * q4)) + (p4 * q3)) - ((((((p1 * q4) + (p2 * q3)) + (p3 * q2)) + (p4 * q1)) + (p3 * q3)) + (p4 * q4)))) -> (exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (p1 - p2) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (p3 - p4)) or exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (q1 - q2) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (q3 - q4)))))) -> (exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)) -> false))` | - | 7 | 7 | emittable | - | - | `eisenstein_nt.rs:429` |
| `divides_mul_right` | `forall x1. forall x2. forall x3. forall x4. forall y1. forall y2. forall y3. forall y4. exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((x1 * y1) + (x2 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((x1 * y2) + (x2 * y1)) + (x3 * y3)) + (x4 * y4))) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((((x1 * y3) + (x2 * y4)) + (x3 * y1)) + (x4 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((((x1 * y4) + (x2 * y3)) + (x3 * y2)) + (x4 * y1)) + (x3 * y3)) + (x4 * y4))))` | - | 17 | 17 | emittable | `z_refl` | - | `eisenstein_nt.rs:1056` |
| `divides_mul_left` | `forall x1. forall x2. forall x3. forall x4. forall y1. forall y2. forall y3. forall y4. exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((y1 * x1) + (y2 * x2)) + (y3 * x4)) + (y4 * x3)) - ((((y1 * x2) + (y2 * x1)) + (y3 * x3)) + (y4 * x4))) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((((y1 * x3) + (y2 * x4)) + (y3 * x1)) + (y4 * x2)) + (y3 * x4)) + (y4 * x3)) - ((((((y1 * x4) + (y2 * x3)) + (y3 * x2)) + (y4 * x1)) + (y3 * x3)) + (y4 * x4))))` | - | 831 | 5,503 | emittable | `align`, `right_nest` | - | `eisenstein_nt.rs:1073` |
| `rational_mul_is_coordinatewise` | `forall p. forall x1. forall x2. forall x3. forall x4. ((((((p * x1) + (0 * x2)) + (0 * x4)) + (0 * x3)) - ((((p * x2) + (0 * x1)) + (0 * x3)) + (0 * x4))) = ((p * x1) - (p * x2)) and (((((((p * x3) + (0 * x4)) + (0 * x1)) + (0 * x2)) + (0 * x4)) + (0 * x3)) - ((((((p * x4) + (0 * x3)) + (0 * x2)) + (0 * x1)) + (0 * x3)) + (0 * x4))) = ((p * x3) - (p * x4)))` | - | 352 | 352 | emittable | - | `coordinates_of_divides`, `divides_of_coordinates` | `eisenstein_nt.rs:1111` |
| `divides_of_coordinates` | `forall p. forall x1. forall x2. forall x3. forall x4. ((exists a. exists b. (x1 - x2) = ((p * a) - (p * b)) and exists c. exists d. (x3 - x4) = ((p * c) - (p * d))) -> exists w1. exists w2. exists w3. exists w4. ((((((p * w1) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((p * w2) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (x1 - x2) and (((((((p * w3) + (0 * w4)) + (0 * w1)) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((((p * w4) + (0 * w3)) + (0 * w2)) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (x3 - x4)))` | - | 696 | 1,529 | emittable | `rational_mul_is_coordinatewise`, `z_sym`, `z_trans` | - | `eisenstein_nt.rs:1143` |
| `coordinates_of_divides` | `forall p. forall x1. forall x2. forall x3. forall x4. (exists w1. exists w2. exists w3. exists w4. ((((((p * w1) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((p * w2) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (x1 - x2) and (((((((p * w3) + (0 * w4)) + (0 * w1)) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((((p * w4) + (0 * w3)) + (0 * w2)) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (x3 - x4)) -> (exists a. exists b. (x1 - x2) = ((p * a) - (p * b)) and exists c. exists d. (x3 - x4) = ((p * c) - (p * d))))` | - | 699 | 1,523 | emittable | `rational_mul_is_coordinatewise`, `z_sym`, `z_trans` | - | `eisenstein_nt.rs:1194` |
| `three_is_one_plus_omega_times_one_minus_omega_squared` | `((3 - 0) = (((((1 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0))) + (0 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)))) + (1 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)))) + (0 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) - ((((1 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1))) + (0 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)))) + (1 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) + (0 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1))))) and (0 - 0) = (((((((1 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0))) + (0 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)))) + (1 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)))) + (0 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)))) + (1 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)))) + (0 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) - ((((((1 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1))) + (0 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) + (1 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)))) + (0 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)))) + (1 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) + (0 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1))))))` | - | 2,441 | 2,441 | emittable | - | - | `eisenstein_nt.rs:1284` |
| `one_minus_omega_squared_divides_three` | `exists w1. exists w2. exists w3. exists w4. ((((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w1) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w2)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w4)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w3)) - ((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w2) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w1)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w3)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w4))) = (3 - 0) and (((((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w3) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w4)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w1)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w2)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w4)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w3)) - ((((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w4) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w3)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w2)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w1)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w3)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w4))) = (0 - 0))` | - | 2,672 | 2,724 | emittable | - | - | `eisenstein_nt.rs:1292` |
| `unit_minus_one` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (1 * v2)) + (0 * v4)) + (0 * v3)) - ((((0 * v2) + (1 * v1)) + (0 * v3)) + (0 * v4))) = (1 - 0) and (((((((0 * v3) + (1 * v4)) + (0 * v1)) + (0 * v2)) + (0 * v4)) + (0 * v3)) - ((((((0 * v4) + (1 * v3)) + (0 * v2)) + (0 * v1)) + (0 * v3)) + (0 * v4))) = (0 - 0))` | - | 305 | 305 | emittable | - | - | `eisenstein_nt.rs:1313` |
| `unit_omega` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((0 * v2) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (1 - 0) and (((((((0 * v3) + (0 * v4)) + (1 * v1)) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((((0 * v4) + (0 * v3)) + (1 * v2)) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (0 - 0))` | - | 357 | 357 | emittable | - | - | `eisenstein_nt.rs:1326` |
| `unit_minus_omega` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (0 * v2)) + (0 * v4)) + (1 * v3)) - ((((0 * v2) + (0 * v1)) + (0 * v3)) + (1 * v4))) = (1 - 0) and (((((((0 * v3) + (0 * v4)) + (0 * v1)) + (1 * v2)) + (0 * v4)) + (1 * v3)) - ((((((0 * v4) + (0 * v3)) + (0 * v2)) + (1 * v1)) + (0 * v3)) + (1 * v4))) = (0 - 0))` | - | 339 | 339 | emittable | - | - | `eisenstein_nt.rs:1448` |
| `four_units_are_distinct` | `((((1 - 0) = (0 - 1) and (0 - 0) = (0 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and (((0 - 0) = (0 - 0) and (1 - 0) = (0 - 1)) -> false))))))` | - | 113 | 113 | emittable | - | - | `eisenstein_nt.rs:358` |
| `unit_omega_squared` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (1 * v2)) + (0 * v4)) + (1 * v3)) - ((((0 * v2) + (1 * v1)) + (0 * v3)) + (1 * v4))) = (1 - 0) and (((((((0 * v3) + (1 * v4)) + (0 * v1)) + (1 * v2)) + (0 * v4)) + (1 * v3)) - ((((((0 * v4) + (1 * v3)) + (0 * v2)) + (1 * v1)) + (0 * v3)) + (1 * v4))) = (0 - 0))` | - | 387 | 387 | emittable | - | - | `eisenstein_nt.rs:1350` |
| `unit_minus_omega_squared` | `exists v1. exists v2. exists v3. exists v4. ((((((1 * v1) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((1 * v2) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (1 - 0) and (((((((1 * v3) + (0 * v4)) + (1 * v1)) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((((1 * v4) + (0 * v3)) + (1 * v2)) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (0 - 0))` | - | 405 | 405 | emittable | - | - | `eisenstein_nt.rs:1376` |
| `six_units_are_distinct` | `((((1 - 0) = (0 - 1) and (0 - 0) = (0 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and ((((1 - 0) = (0 - 1) and (0 - 0) = (0 - 1)) -> false) and ((((1 - 0) = (1 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and ((((0 - 1) = (0 - 1) and (0 - 0) = (0 - 1)) -> false) and ((((0 - 1) = (1 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 0) = (0 - 0) and (1 - 0) = (0 - 1)) -> false) and ((((0 - 0) = (0 - 1) and (1 - 0) = (0 - 1)) -> false) and ((((0 - 0) = (1 - 0) and (1 - 0) = (1 - 0)) -> false) and ((((0 - 0) = (0 - 1) and (0 - 1) = (0 - 1)) -> false) and ((((0 - 0) = (1 - 0) and (0 - 1) = (1 - 0)) -> false) and (((0 - 1) = (1 - 0) and (0 - 1) = (1 - 0)) -> false)))))))))))))))` | - | 284 | 284 | emittable | - | - | `eisenstein_nt.rs:1424` |
| `mul_is_commutative` | `forall x1. forall x2. forall x3. forall x4. forall y1. forall y2. forall y3. forall y4. ((((((x1 * y1) + (x2 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((x1 * y2) + (x2 * y1)) + (x3 * y3)) + (x4 * y4))) = (((((y1 * x1) + (y2 * x2)) + (y3 * x4)) + (y4 * x3)) - ((((y1 * x2) + (y2 * x1)) + (y3 * x3)) + (y4 * x4))) and (((((((x1 * y3) + (x2 * y4)) + (x3 * y1)) + (x4 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((((x1 * y4) + (x2 * y3)) + (x3 * y2)) + (x4 * y1)) + (x3 * y3)) + (x4 * y4))) = (((((((y1 * x3) + (y2 * x4)) + (y3 * x1)) + (y4 * x2)) + (y3 * x4)) + (y4 * x3)) - ((((((y1 * x4) + (y2 * x3)) + (y3 * x2)) + (y4 * x1)) + (y3 * x3)) + (y4 * x4))))` | - | 795 | 5,259 | emittable | `align`, `right_nest` | - | `eisenstein_nt.rs:1397` |
| `element_norm_unique` | `forall x1. forall x2. forall x3. forall x4. forall n. forall np. (((((x1 * x2) + (x2 * x1)) + (((x3 * x4) + (x4 * x3)) + ((x1 * x3) + (x2 * x4)))) + n) = (((x1 * x1) + (x2 * x2)) + (((x3 * x3) + (x4 * x4)) + ((x1 * x4) + (x2 * x3)))) -> (((((x1 * x2) + (x2 * x1)) + (((x3 * x4) + (x4 * x3)) + ((x1 * x3) + (x2 * x4)))) + np) = (((x1 * x1) + (x2 * x2)) + (((x3 * x3) + (x4 * x4)) + ((x1 * x4) + (x2 * x3)))) -> n = np))` | - | 133 | 171 | emittable | - | - | `eisenstein_nt.rs:48` |
| `shear_inverse_b` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall q1. forall q2. forall x1. forall x2. forall y1. forall y2. (((((2 * (a1 * q1)) + (2 * (a2 * q2))) + b1) + ((2 * (a1 * q2)) + (2 * (a2 * q1)))) - ((((2 * (a1 * q2)) + (2 * (a2 * q1))) + b2) + ((2 * (a1 * q1)) + (2 * (a2 * q2))))) = (b1 - b2)` | - | 775 | 1,795 | emittable | - | - | `gauss.rs:243` |
| `shear_inverse_c` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall q1. forall q2. forall x1. forall x2. forall y1. forall y2. (((((((b1 * q1) + (b2 * q2)) + c1) + ((((a1 * q1) + (a2 * q2)) * q1) + (((a1 * q2) + (a2 * q1)) * q2))) + (((((2 * (a1 * q1)) + (2 * (a2 * q2))) + b1) * q2) + ((((2 * (a1 * q2)) + (2 * (a2 * q1))) + b2) * q1))) + ((((a1 * q1) + (a2 * q2)) * q1) + (((a1 * q2) + (a2 * q1)) * q2))) - ((((((b1 * q2) + (b2 * q1)) + c2) + ((((a1 * q1) + (a2 * q2)) * q2) + (((a1 * q2) + (a2 * q1)) * q1))) + (((((2 * (a1 * q1)) + (2 * (a2 * q2))) + b1) * q1) + ((((2 * (a1 * q2)) + (2 * (a2 * q1))) + b2) * q2))) + ((((a1 * q1) + (a2 * q2)) * q2) + (((a1 * q2) + (a2 * q1)) * q1)))) = (c1 - c2)` | - | 10,924 | 48,230 | emittable | - | - | `gauss.rs:256` |
| `shear_one_pulls_a_witness` | `forall y2. forall y1. forall x2. forall x1. ((((((x1 + y1) * (x1 + y1)) + ((x2 + y2) * (x2 + y2))) + (((x1 + y1) * y1) + ((x2 + y2) * y2))) + ((y1 * y1) + (y2 * y2))) - (((((x1 + y1) * y2) + ((x2 + y2) * y1)) + (2 * ((x1 + y1) * (x2 + y2)))) + (2 * (y1 * y2)))) = (((((3 * (x1 * y1)) + (3 * (x2 * y2))) + ((x1 * x1) + (x2 * x2))) + ((3 * (y1 * y1)) + (3 * (y2 * y2)))) - ((((3 * (x1 * y2)) + (3 * (x2 * y1))) + (2 * (x1 * x2))) + (6 * (y1 * y2))))` | - | 4,397 | 27,609 | emittable | - | - | `gauss.rs:275` |
| `shear_inverse_one_pulls_a_witness` | `forall y2. forall y1. forall x2. forall x1. ((((((x1 + y2) * (x1 + y2)) + ((x2 + y1) * (x2 + y1))) + ((3 * ((x1 + y2) * y1)) + (3 * ((x2 + y1) * y2)))) + ((3 * (y1 * y1)) + (3 * (y2 * y2)))) - ((((3 * ((x1 + y2) * y2)) + (3 * ((x2 + y1) * y1))) + (2 * ((x1 + y2) * (x2 + y1)))) + (6 * (y1 * y2)))) = (((((((2 * x1) + (3 * x2)) * y2) + (((3 * x1) + (2 * x2)) * y1)) + ((x1 * x1) + (x2 * x2))) + ((((3 * y1) + (4 * y2)) * y2) + (((4 * y1) + (3 * y2)) * y1))) - ((((((2 * x1) + (3 * x2)) * y1) + (((3 * x1) + (2 * x2)) * y2)) + (2 * (x1 * x2))) + ((((3 * y1) + (4 * y2)) * y1) + (((4 * y1) + (3 * y2)) * y2))))` | - | 8,723 | 51,573 | emittable | - | - | `gauss.rs:297` |
| `shear_two_pulls_a_witness` | `forall y2. forall y1. forall x2. forall x1. ((((((x1 + (2 * y1)) * (x1 + (2 * y1))) + ((x2 + (2 * y2)) * (x2 + (2 * y2)))) + (((x1 + (2 * y1)) * y1) + ((x2 + (2 * y2)) * y2))) + ((y1 * y1) + (y2 * y2))) - (((((x1 + (2 * y1)) * y2) + ((x2 + (2 * y2)) * y1)) + (2 * ((x1 + (2 * y1)) * (x2 + (2 * y2))))) + (2 * (y1 * y2)))) = (((((5 * (x1 * y1)) + (5 * (x2 * y2))) + ((x1 * x1) + (x2 * x2))) + ((7 * (y1 * y1)) + (7 * (y2 * y2)))) - ((((5 * (x1 * y2)) + (5 * (x2 * y1))) + (2 * (x1 * x2))) + (14 * (y1 * y2))))` | - | 9,205 | 42,421 | emittable | - | - | `gauss.rs:321` |
| `disc_is_preserved_by_the_shear` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall q1. forall q2. forall x1. forall x2. forall y1. forall y2. (((((((2 * (a1 * q1)) + (2 * (a2 * q2))) + b1) * (((2 * (a1 * q1)) + (2 * (a2 * q2))) + b1)) + ((((2 * (a1 * q2)) + (2 * (a2 * q1))) + b2) * (((2 * (a1 * q2)) + (2 * (a2 * q1))) + b2))) + ((4 * (((((b1 * q1) + (b2 * q2)) + c1) + ((((a1 * q1) + (a2 * q2)) * q1) + (((a1 * q2) + (a2 * q1)) * q2))) * a2)) + (4 * (((((b1 * q2) + (b2 * q1)) + c2) + ((((a1 * q1) + (a2 * q2)) * q2) + (((a1 * q2) + (a2 * q1)) * q1))) * a1)))) - ((2 * ((((2 * (a1 * q1)) + (2 * (a2 * q2))) + b1) * (((2 * (a1 * q2)) + (2 * (a2 * q1))) + b2))) + ((4 * (((((b1 * q1) + (b2 * q2)) + c1) + ((((a1 * q1) + (a2 * q2)) * q1) + (((a1 * q2) + (a2 * q1)) * q2))) * a1)) + (4 * (((((b1 * q2) + (b2 * q1)) + c2) + ((((a1 * q1) + (a2 * q2)) * q2) + (((a1 * q2) + (a2 * q1)) * q1))) * a2))))) = ((((4 * (a1 * c2)) + (4 * (a2 * c1))) + ((b1 * b1) + (b2 * b2))) - (((4 * (a1 * c1)) + (4 * (a2 * c2))) + (2 * (b1 * b2))))` | - | 59,167 | 228,675 | emittable | - | - | `gauss.rs:338` |
| `disc_is_preserved_by_the_rotation` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall q1. forall q2. forall x1. forall x2. forall y1. forall y2. ((((4 * (a1 * c2)) + (4 * (a2 * c1))) + ((b1 * b1) + (b2 * b2))) - (((4 * (a1 * c1)) + (4 * (a2 * c2))) + (2 * (b1 * b2)))) = ((((4 * (a1 * c2)) + (4 * (a2 * c1))) + ((b1 * b1) + (b2 * b2))) - (((4 * (a1 * c1)) + (4 * (a2 * c2))) + (2 * (b1 * b2))))` | - | 931 | 2,131 | emittable | - | - | `gauss.rs:348` |
| `lattice_norm_add` † | `forall are_1. forall are_2. forall aim_1. forall aim_2. forall bre_1. forall bre_2. forall bim_1. forall bim_2. (((((are_1 + bre_1) * (are_1 + bre_1)) + ((are_2 + bre_2) * (are_2 + bre_2))) + ((((are_1 + bre_1) * (aim_2 + bim_2)) + ((are_2 + bre_2) * (aim_1 + bim_1))) + (((aim_1 + bim_1) * (aim_1 + bim_1)) + ((aim_2 + bim_2) * (aim_2 + bim_2))))) - ((((are_1 + bre_1) * (are_2 + bre_2)) + ((are_2 + bre_2) * (are_1 + bre_1))) + ((((are_1 + bre_1) * (aim_1 + bim_1)) + ((are_2 + bre_2) * (aim_2 + bim_2))) + (((aim_1 + bim_1) * (aim_2 + bim_2)) + ((aim_2 + bim_2) * (aim_1 + bim_1)))))) = ((((((are_1 * are_1) + (are_2 * are_2)) + (((are_1 * aim_2) + (are_2 * aim_1)) + ((aim_1 * aim_1) + (aim_2 * aim_2)))) + (((bre_1 * bre_1) + (bre_2 * bre_2)) + (((bre_1 * bim_2) + (bre_2 * bim_1)) + ((bim_1 * bim_1) + (bim_2 * bim_2))))) + (((((are_1 * bre_1) + (are_2 * bre_2)) + ((are_1 * bre_1) + (are_2 * bre_2))) + ((are_1 * bim_2) + (are_2 * bim_1))) + ((((aim_1 * bim_1) + (aim_2 * bim_2)) + ((aim_1 * bim_1) + (aim_2 * bim_2))) + ((aim_1 * bre_2) + (aim_2 * bre_1))))) - (((((are_1 * are_2) + (are_2 * are_1)) + (((are_1 * aim_1) + (are_2 * aim_2)) + ((aim_1 * aim_2) + (aim_2 * aim_1)))) + (((bre_1 * bre_2) + (bre_2 * bre_1)) + (((bre_1 * bim_1) + (bre_2 * bim_2)) + ((bim_1 * bim_2) + (bim_2 * bim_1))))) + (((((are_1 * bre_2) + (are_2 * bre_1)) + ((are_1 * bre_2) + (are_2 * bre_1))) + ((are_1 * bim_1) + (are_2 * bim_2))) + ((((aim_1 * bim_2) + (aim_2 * bim_1)) + ((aim_1 * bim_2) + (aim_2 * bim_1))) + ((aim_1 * bre_1) + (aim_2 * bre_2))))))` | - | 70,291 | 203,015 | emittable | - | `lattice_pythagoras` | `lattice.rs:243` |
| `lattice_norm_sub` † | `forall are_1. forall are_2. forall aim_1. forall aim_2. forall bre_1. forall bre_2. forall bim_1. forall bim_2. (((((are_1 + bre_2) * (are_1 + bre_2)) + ((are_2 + bre_1) * (are_2 + bre_1))) + ((((are_1 + bre_2) * (aim_2 + bim_1)) + ((are_2 + bre_1) * (aim_1 + bim_2))) + (((aim_1 + bim_2) * (aim_1 + bim_2)) + ((aim_2 + bim_1) * (aim_2 + bim_1))))) - ((((are_1 + bre_2) * (are_2 + bre_1)) + ((are_2 + bre_1) * (are_1 + bre_2))) + ((((are_1 + bre_2) * (aim_1 + bim_2)) + ((are_2 + bre_1) * (aim_2 + bim_1))) + (((aim_1 + bim_2) * (aim_2 + bim_1)) + ((aim_2 + bim_1) * (aim_1 + bim_2)))))) = ((((((are_1 * are_1) + (are_2 * are_2)) + (((are_1 * aim_2) + (are_2 * aim_1)) + ((aim_1 * aim_1) + (aim_2 * aim_2)))) + (((bre_1 * bre_1) + (bre_2 * bre_2)) + (((bre_1 * bim_2) + (bre_2 * bim_1)) + ((bim_1 * bim_1) + (bim_2 * bim_2))))) + (((((are_1 * bre_2) + (are_2 * bre_1)) + ((are_1 * bre_2) + (are_2 * bre_1))) + ((are_1 * bim_1) + (are_2 * bim_2))) + ((((aim_1 * bim_2) + (aim_2 * bim_1)) + ((aim_1 * bim_2) + (aim_2 * bim_1))) + ((aim_1 * bre_1) + (aim_2 * bre_2))))) - (((((are_1 * are_2) + (are_2 * are_1)) + (((are_1 * aim_1) + (are_2 * aim_2)) + ((aim_1 * aim_2) + (aim_2 * aim_1)))) + (((bre_1 * bre_2) + (bre_2 * bre_1)) + (((bre_1 * bim_1) + (bre_2 * bim_2)) + ((bim_1 * bim_2) + (bim_2 * bim_1))))) + (((((are_1 * bre_1) + (are_2 * bre_2)) + ((are_1 * bre_1) + (are_2 * bre_2))) + ((are_1 * bim_2) + (are_2 * bim_1))) + ((((aim_1 * bim_1) + (aim_2 * bim_2)) + ((aim_1 * bim_1) + (aim_2 * bim_2))) + ((aim_1 * bre_2) + (aim_2 * bre_1))))))` | - | 70,293 | 203,197 | emittable | - | - | `lattice.rs:258` |
| `lattice_form_is_norm_difference` † | `forall are_1. forall are_2. forall aim_1. forall aim_2. forall bre_1. forall bre_2. forall bim_1. forall bim_2. ((((((are_1 * bre_1) + (are_2 * bre_2)) + ((are_1 * bre_1) + (are_2 * bre_2))) + ((are_1 * bim_2) + (are_2 * bim_1))) + ((((aim_1 * bim_1) + (aim_2 * bim_2)) + ((aim_1 * bim_1) + (aim_2 * bim_2))) + ((aim_1 * bre_2) + (aim_2 * bre_1)))) - (((((are_1 * bre_2) + (are_2 * bre_1)) + ((are_1 * bre_2) + (are_2 * bre_1))) + ((are_1 * bim_1) + (are_2 * bim_2))) + ((((aim_1 * bim_2) + (aim_2 * bim_1)) + ((aim_1 * bim_2) + (aim_2 * bim_1))) + ((aim_1 * bre_1) + (aim_2 * bre_2))))) = (((((((are_1 + bre_1) * (are_1 + bre_1)) + ((are_2 + bre_2) * (are_2 + bre_2))) + ((((are_1 + bre_1) * (aim_2 + bim_2)) + ((are_2 + bre_2) * (aim_1 + bim_1))) + (((aim_1 + bim_1) * (aim_1 + bim_1)) + ((aim_2 + bim_2) * (aim_2 + bim_2))))) + (((are_1 * are_2) + (are_2 * are_1)) + (((are_1 * aim_1) + (are_2 * aim_2)) + ((aim_1 * aim_2) + (aim_2 * aim_1))))) + (((bre_1 * bre_2) + (bre_2 * bre_1)) + (((bre_1 * bim_1) + (bre_2 * bim_2)) + ((bim_1 * bim_2) + (bim_2 * bim_1))))) - ((((((are_1 + bre_1) * (are_2 + bre_2)) + ((are_2 + bre_2) * (are_1 + bre_1))) + ((((are_1 + bre_1) * (aim_1 + bim_1)) + ((are_2 + bre_2) * (aim_2 + bim_2))) + (((aim_1 + bim_1) * (aim_2 + bim_2)) + ((aim_2 + bim_2) * (aim_1 + bim_1))))) + (((are_1 * are_1) + (are_2 * are_2)) + (((are_1 * aim_2) + (are_2 * aim_1)) + ((aim_1 * aim_1) + (aim_2 * aim_2))))) + (((bre_1 * bre_1) + (bre_2 * bre_2)) + (((bre_1 * bim_2) + (bre_2 * bim_1)) + ((bim_1 * bim_1) + (bim_2 * bim_2))))))` | - | 64,279 | 190,955 | emittable | - | - | `lattice.rs:272` |
| `lattice_form_diagonal` † | `forall are_1. forall are_2. forall aim_1. forall aim_2. ((((((are_1 * are_1) + (are_2 * are_2)) + ((are_1 * are_1) + (are_2 * are_2))) + ((are_1 * aim_2) + (are_2 * aim_1))) + ((((aim_1 * aim_1) + (aim_2 * aim_2)) + ((aim_1 * aim_1) + (aim_2 * aim_2))) + ((aim_1 * are_2) + (aim_2 * are_1)))) - (((((are_1 * are_2) + (are_2 * are_1)) + ((are_1 * are_2) + (are_2 * are_1))) + ((are_1 * aim_1) + (are_2 * aim_2))) + ((((aim_1 * aim_2) + (aim_2 * aim_1)) + ((aim_1 * aim_2) + (aim_2 * aim_1))) + ((aim_1 * are_1) + (aim_2 * are_2))))) = (((((are_1 * are_1) + (are_2 * are_2)) + (((are_1 * aim_2) + (are_2 * aim_1)) + ((aim_1 * aim_1) + (aim_2 * aim_2)))) + (((are_1 * are_1) + (are_2 * are_2)) + (((are_1 * aim_2) + (are_2 * aim_1)) + ((aim_1 * aim_1) + (aim_2 * aim_2))))) - ((((are_1 * are_2) + (are_2 * are_1)) + (((are_1 * aim_1) + (are_2 * aim_2)) + ((aim_1 * aim_2) + (aim_2 * aim_1)))) + (((are_1 * are_2) + (are_2 * are_1)) + (((are_1 * aim_1) + (are_2 * aim_2)) + ((aim_1 * aim_2) + (aim_2 * aim_1))))))` | - | 11,489 | 44,045 | emittable | - | - | `lattice.rs:282` |
| `lattice_form_one_omega` † | `((((((1 * 0) + (0 * 0)) + ((1 * 0) + (0 * 0))) + ((1 * 0) + (0 * 1))) + ((((0 * 1) + (0 * 0)) + ((0 * 1) + (0 * 0))) + ((0 * 0) + (0 * 0)))) - (((((1 * 0) + (0 * 0)) + ((1 * 0) + (0 * 0))) + ((1 * 1) + (0 * 0))) + ((((0 * 0) + (0 * 1)) + ((0 * 0) + (0 * 1))) + ((0 * 0) + (0 * 0))))) = (0 - 1)` | - | 491 | 491 | emittable | - | - | `lattice.rs:293` |
| `lattice_pythagoras` † | `forall are_1. forall are_2. forall aim_1. forall aim_2. forall bre_1. forall bre_2. forall bim_1. forall bim_2. (((((((are_1 * bre_1) + (are_2 * bre_2)) + ((are_1 * bre_1) + (are_2 * bre_2))) + ((are_1 * bim_2) + (are_2 * bim_1))) + ((((aim_1 * bim_1) + (aim_2 * bim_2)) + ((aim_1 * bim_1) + (aim_2 * bim_2))) + ((aim_1 * bre_2) + (aim_2 * bre_1)))) = (((((are_1 * bre_2) + (are_2 * bre_1)) + ((are_1 * bre_2) + (are_2 * bre_1))) + ((are_1 * bim_1) + (are_2 * bim_2))) + ((((aim_1 * bim_2) + (aim_2 * bim_1)) + ((aim_1 * bim_2) + (aim_2 * bim_1))) + ((aim_1 * bre_1) + (aim_2 * bre_2)))) -> (((((are_1 + bre_1) * (are_1 + bre_1)) + ((are_2 + bre_2) * (are_2 + bre_2))) + ((((are_1 + bre_1) * (aim_2 + bim_2)) + ((are_2 + bre_2) * (aim_1 + bim_1))) + (((aim_1 + bim_1) * (aim_1 + bim_1)) + ((aim_2 + bim_2) * (aim_2 + bim_2))))) - ((((are_1 + bre_1) * (are_2 + bre_2)) + ((are_2 + bre_2) * (are_1 + bre_1))) + ((((are_1 + bre_1) * (aim_1 + bim_1)) + ((are_2 + bre_2) * (aim_2 + bim_2))) + (((aim_1 + bim_1) * (aim_2 + bim_2)) + ((aim_2 + bim_2) * (aim_1 + bim_1)))))) = (((((are_1 * are_1) + (are_2 * are_2)) + (((are_1 * aim_2) + (are_2 * aim_1)) + ((aim_1 * aim_1) + (aim_2 * aim_2)))) + (((bre_1 * bre_1) + (bre_2 * bre_2)) + (((bre_1 * bim_2) + (bre_2 * bim_1)) + ((bim_1 * bim_1) + (bim_2 * bim_2))))) - ((((are_1 * are_2) + (are_2 * are_1)) + (((are_1 * aim_1) + (are_2 * aim_2)) + ((aim_1 * aim_2) + (aim_2 * aim_1)))) + (((bre_1 * bre_2) + (bre_2 * bre_1)) + (((bre_1 * bim_1) + (bre_2 * bim_2)) + ((bim_1 * bim_2) + (bim_2 * bim_1))))))) and ((((((are_1 + bre_1) * (are_1 + bre_1)) + ((are_2 + bre_2) * (are_2 + bre_2))) + ((((are_1 + bre_1) * (aim_2 + bim_2)) + ((are_2 + bre_2) * (aim_1 + bim_1))) + (((aim_1 + bim_1) * (aim_1 + bim_1)) + ((aim_2 + bim_2) * (aim_2 + bim_2))))) - ((((are_1 + bre_1) * (are_2 + bre_2)) + ((are_2 + bre_2) * (are_1 + bre_1))) + ((((are_1 + bre_1) * (aim_1 + bim_1)) + ((are_2 + bre_2) * (aim_2 + bim_2))) + (((aim_1 + bim_1) * (aim_2 + bim_2)) + ((aim_2 + bim_2) * (aim_1 + bim_1)))))) = (((((are_1 * are_1) + (are_2 * are_2)) + (((are_1 * aim_2) + (are_2 * aim_1)) + ((aim_1 * aim_1) + (aim_2 * aim_2)))) + (((bre_1 * bre_1) + (bre_2 * bre_2)) + (((bre_1 * bim_2) + (bre_2 * bim_1)) + ((bim_1 * bim_1) + (bim_2 * bim_2))))) - ((((are_1 * are_2) + (are_2 * are_1)) + (((are_1 * aim_1) + (are_2 * aim_2)) + ((aim_1 * aim_2) + (aim_2 * aim_1)))) + (((bre_1 * bre_2) + (bre_2 * bre_1)) + (((bre_1 * bim_1) + (bre_2 * bim_2)) + ((bim_1 * bim_2) + (bim_2 * bim_1)))))) -> (((((are_1 * bre_1) + (are_2 * bre_2)) + ((are_1 * bre_1) + (are_2 * bre_2))) + ((are_1 * bim_2) + (are_2 * bim_1))) + ((((aim_1 * bim_1) + (aim_2 * bim_2)) + ((aim_1 * bim_1) + (aim_2 * bim_2))) + ((aim_1 * bre_2) + (aim_2 * bre_1)))) = (((((are_1 * bre_2) + (are_2 * bre_1)) + ((are_1 * bre_2) + (are_2 * bre_1))) + ((are_1 * bim_1) + (are_2 * bim_2))) + ((((aim_1 * bim_2) + (aim_2 * bim_1)) + ((aim_1 * bim_2) + (aim_2 * bim_1))) + ((aim_1 * bre_1) + (aim_2 * bre_2))))))` | - | 70,509 | 406,578 | emittable | `lattice_norm_add` | - | `lattice.rs:307` |
| `metric_wedge_is_antisymmetric` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. ((((a1 * d1) + (a2 * d2)) + ((b1 * c2) + (b2 * c1))) - (((a1 * d2) + (a2 * d1)) + ((b1 * c1) + (b2 * c2)))) = ((((c1 * b2) + (c2 * b1)) + ((d1 * a1) + (d2 * a2))) - (((c1 * b1) + (c2 * b2)) + ((d1 * a2) + (d2 * a1))))` | - | 412 | 2,438 | emittable | `align`, `right_nest` | - | `metric.rs:120` |
| `metric_wedge_bilinear` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. forall e1. forall e2. forall f1. forall f2. (((a1 * d1) + ((a1 * f1) + ((a2 * d2) + ((a2 * f2) + ((b1 * c2) + ((b1 * e2) + ((b2 * c1) + (b2 * e1)))))))) - ((a1 * d2) + ((a1 * f2) + ((a2 * d1) + ((a2 * f1) + ((b1 * c1) + ((b1 * e1) + ((b2 * c2) + (b2 * e2))))))))) = (((a1 * d1) + ((a2 * d2) + ((b1 * c2) + ((b2 * c1) + ((a1 * f1) + ((a2 * f2) + ((b1 * e2) + (b2 * e1)))))))) - ((a1 * d2) + ((a2 * d1) + ((b1 * c1) + ((b2 * c2) + ((a1 * f2) + ((a2 * f1) + ((b1 * e1) + (b2 * e2)))))))))` | - | 431 | 1,811 | emittable | `align`, `right_nest` | - | `metric.rs:219` |
| `metric_pair_add_zero` | `forall a. forall b. ((a + 0) - (b + 0)) = (a - b)` | - | 23 | 23 | emittable | - | - | `metric.rs:142` |
| `metric_split_doubling` | `forall p. forall q. forall r. forall s. forall m. forall n. ((((p + r) + m) + ((p + r) + n)) - (((q + s) + n) + ((q + s) + m))) = (((p + p) + (r + r)) - ((q + q) + (s + s)))` | - | 354 | 1,540 | emittable | `align`, `right_nest` | - | `metric.rs:164` |
| `metric_norm_is_the_determinant` | `forall a1. forall a2. forall b1. forall b2. ((((a1 * (a1 + b2)) + (a2 * (a2 + b1))) + ((b2 * b2) + (b1 * b1))) - (((a1 * (a2 + b1)) + (a2 * (a1 + b2))) + ((b2 * b1) + (b1 * b2)))) = ((((a1 * a1) + (a2 * a2)) + (((b1 * b1) + (b2 * b2)) + ((a1 * b2) + (a2 * b1)))) - (((a1 * a2) + (a2 * a1)) + (((b1 * b2) + (b2 * b1)) + ((a1 * b1) + (a2 * b2)))))` | - | 2,311 | 9,309 | emittable | - | `fraction_le_respects_the_left_equivalence`, `fraction_le_respects_the_right_equivalence`, `fraction_symmetric`, `fraction_transitive` | `tactics.rs:82` |
| `metric_multiplication_is_multiplicative` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. (((((((a1 * c1) + (a2 * c2)) + ((b1 * d2) + (b2 * d1))) - (((a1 * c2) + (a2 * c1)) + ((b1 * d1) + (b2 * d2)))) = ((((a1 * c1) + (a2 * c2)) + ((b2 * d1) + (b1 * d2))) - (((a1 * c2) + (a2 * c1)) + ((b2 * d2) + (b1 * d1)))) and (((((a1 * d2) + (a2 * d1)) + ((b1 * c2) + (b2 * c1))) + ((b1 * d1) + (b2 * d2))) - ((((a1 * d1) + (a2 * d2)) + ((b1 * c1) + (b2 * c2))) + ((b1 * d2) + (b2 * d1)))) = ((((a1 * d2) + (a2 * d1)) + ((b2 * (c1 + d2)) + (b1 * (c2 + d1)))) - (((a1 * d1) + (a2 * d2)) + ((b2 * (c2 + d1)) + (b1 * (c1 + d2)))))) and (((((a1 * d1) + (a2 * d2)) + ((b1 * c1) + (b2 * c2))) + ((b1 * d2) + (b2 * d1))) - ((((a1 * d2) + (a2 * d1)) + ((b1 * c2) + (b2 * c1))) + ((b1 * d1) + (b2 * d2)))) = ((((b1 * c1) + (b2 * c2)) + (((a1 + b2) * d1) + ((a2 + b1) * d2))) - (((b1 * c2) + (b2 * c1)) + (((a1 + b2) * d2) + ((a2 + b1) * d1))))) and (((((a1 * c1) + (a2 * c2)) + ((b1 * d2) + (b2 * d1))) + ((((a1 * d2) + (a2 * d1)) + ((b1 * c2) + (b2 * c1))) + ((b1 * d1) + (b2 * d2)))) - ((((a1 * c2) + (a2 * c1)) + ((b1 * d1) + (b2 * d2))) + ((((a1 * d1) + (a2 * d2)) + ((b1 * c1) + (b2 * c2))) + ((b1 * d2) + (b2 * d1))))) = ((((b1 * d2) + (b2 * d1)) + (((a1 + b2) * (c1 + d2)) + ((a2 + b1) * (c2 + d1)))) - (((b1 * d1) + (b2 * d2)) + (((a1 + b2) * (c2 + d1)) + ((a2 + b1) * (c1 + d2))))))` | - | 10,045 | 40,775 | emittable | - | `fraction_le_respects_the_left_equivalence`, `fraction_le_respects_the_right_equivalence`, `fraction_symmetric`, `fraction_transitive` | `tactics.rs:82` |
| `cosines_at_120` | `forall a. forall b. ((((a * a) + (a * b)) + (b * b)) - 0) = ((((a * a) + (b * b)) + (a * b)) - 0)` | - | 82 | 108 | emittable | - | - | `trig.rs:156` |
| `cosines_at_60` | `forall a. forall b. (((((a * a) + (b * b)) + (a * b)) + (b * b)) - (((a * b) + (b * a)) + (b * b))) = (((a * a) + (b * b)) - (a * b))` | - | 177 | 293 | emittable | - | - | `trig.rs:192` |
| `three_four_five_is_a_pythagorean_triple` | `(9 + 16) = (5 * 5)` | - | 4 | 4 | emittable | - | - | `trig.rs:236` |
| `fold_triangle` | `forall a. forall b. forall x. forall y. forall N. forall kt. ((a + x) = N -> ((b + y) = N -> ((N + kt) = (a + b) -> ((x + y) + kt) = N)))` | - | 368 | 690 | emittable | - | `square_corner` | `triangle.rs:505` |
| `triangle_split` | `forall N. forall b. forall a. ((exists k00a. ((2 * a) + k00a) = (b + N) and exists k00b. ((2 * b) + k00b) = (a + N)) or (exists k10. ((b + N) + k10) = (2 * a) or exists k01. ((a + N) + k01) = (2 * b)))` | - | 383 | 389 | emittable | `le_total` | `square_corner` | `triangle.rs:452` |
| `case_zero` | `(n = ((kd * kd) + (a * b)) -> (((a + b) + k) = N -> ((2 * b) <= (a + N) (witness j2) -> ((2 * a) <= (b + N) (witness j1) -> (((b + kd) = a or (a + kd) = b) -> exists k. ((3 * n) + k) = (N * N))))))` | - | 8,447 | 70,454 | emittable | - | `square_corner` | `triangle.rs:339` |
| `case_beta` | `(n = (((d * d) + (d * b)) + (b * b)) -> ((b + N) <= (2 * a) (witness j3) -> ((d + a) = N -> (((a + b) + kt) = N -> exists k. ((3 * n) + k) = (N * N)))))` | - | 4,809 | 42,529 | emittable | `add_le_left`, `add_le_right`, `le_cancel_right`, `le_congr_left`, `le_congr_right`, `le_trans`, `two_at` | `square_corner` | `triangle.rs:373` |
| `case_omega` | `(n = (((e * e) + (e * a)) + (a * a)) -> ((a + N) <= (2 * b) (witness j3) -> ((e + b) = N -> (((a + b) + kt) = N -> exists k. ((3 * n) + k) = (N * N)))))` | - | 4,803 | 42,441 | emittable | `add_le_left`, `add_le_right`, `le_cancel_right`, `le_congr_left`, `le_congr_right`, `le_trans`, `two_at` | `square_corner` | `triangle.rs:412` |
| `square_corner` | `forall a. forall b. forall x. forall y. forall N. ((a + x) = N -> ((b + y) = N -> exists corner_x. exists corner_y. exists xr_pos. exists xr_neg. exists yi_pos. exists yi_neg. exists chosen_norm. (((corner_x = 0 or corner_x = 1) and (corner_y = 0 or corner_y = 1)) and ((a - (N * corner_x)) = (xr_pos - xr_neg) and ((b - (N * corner_y)) = (yi_pos - yi_neg) and ((chosen_norm + (((2 * (xr_pos * xr_neg)) + ((xr_pos * yi_pos) + (xr_neg * yi_neg))) + (2 * (yi_pos * yi_neg)))) = ((((xr_pos * xr_pos) + (xr_neg * xr_neg)) + ((yi_pos * yi_pos) + (yi_neg * yi_neg))) + ((xr_pos * yi_neg) + (xr_neg * yi_pos))) and exists kz. ((3 * chosen_norm) + kz) = (N * N)))))))` | - | 41,277 | 337,324 | emittable | `case_beta`, `case_omega`, `case_zero`, `fold_triangle`, `le_total`, `norm_nat_total`, `rewrite_in`, `triangle_split` | `residue_numerator_sharp_third` | `triangle.rs:824` |

### Algebra: affine maps, dual numbers, the exterior algebra

An affine map is `x |-> L*x + t` over the integer pairs; the dual numbers are `Lambda^1` on one generator that squares to zero; the exterior algebra is built explicitly, one integer coordinate per subset of the basis, with no quotient type.

18 theorems: `affine` 6, `dual` 4, `grassmann` 5, `tensor` 3. Cost 3,457,643 occurrences, 309,939 records.

| theorem | statement | under | `Thm::steps` | `Thm::occurrences` | state | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `affine_identity_is_neutral_on_the_left` | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. ((((((a00_1 - a00_2) = (a00_1 - a00_2) and (a01_1 - a01_2) = (a01_1 - a01_2)) and (a10_1 - a10_2) = (a10_1 - a10_2)) and (a11_1 - a11_2) = (a11_1 - a11_2)) and (at0_1 - at0_2) = (at0_1 - at0_2)) and (at1_1 - at1_2) = (at1_1 - at1_2))` | - | 29 | 29 | emittable | - | - | `affine.rs:485` |
| `affine_identity_is_neutral_on_the_right` | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. ((((((a00_1 - a00_2) = (a00_1 - a00_2) and (a01_1 - a01_2) = (a01_1 - a01_2)) and (a10_1 - a10_2) = (a10_1 - a10_2)) and (a11_1 - a11_2) = (a11_1 - a11_2)) and (at0_1 - at0_2) = (at0_1 - at0_2)) and (at1_1 - at1_2) = (at1_1 - at1_2))` | - | 29 | 29 | emittable | - | - | `affine.rs:491` |
| `affine_adjugate_identity` † | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. (((((((((a00_1 * a11_1) + (a00_2 * a11_2)) + ((a01_1 * a10_2) + (a01_2 * a10_1))) - (((a00_1 * a11_2) + (a00_2 * a11_1)) + ((a01_1 * a10_1) + (a01_2 * a10_2)))) = ((((a00_1 * a11_1) + (a00_2 * a11_2)) + ((a01_1 * a10_2) + (a01_2 * a10_1))) - (((a00_1 * a11_2) + (a00_2 * a11_1)) + ((a01_1 * a10_1) + (a01_2 * a10_2)))) and ((((a00_1 * a01_2) + (a00_2 * a01_1)) + ((a01_1 * a00_1) + (a01_2 * a00_2))) - (((a00_1 * a01_1) + (a00_2 * a01_2)) + ((a01_1 * a00_2) + (a01_2 * a00_1)))) = (0 - 0)) and ((((a10_1 * a11_1) + (a10_2 * a11_2)) + ((a11_1 * a10_2) + (a11_2 * a10_1))) - (((a10_1 * a11_2) + (a10_2 * a11_1)) + ((a11_1 * a10_1) + (a11_2 * a10_2)))) = (0 - 0)) and ((((a10_1 * a01_2) + (a10_2 * a01_1)) + ((a11_1 * a00_1) + (a11_2 * a00_2))) - (((a10_1 * a01_1) + (a10_2 * a01_2)) + ((a11_1 * a00_2) + (a11_2 * a00_1)))) = ((((a00_1 * a11_1) + (a00_2 * a11_2)) + ((a01_1 * a10_2) + (a01_2 * a10_1))) - (((a00_1 * a11_2) + (a00_2 * a11_1)) + ((a01_1 * a10_1) + (a01_2 * a10_2))))) and (at0_1 - at0_2) = (at0_1 - at0_2)) and (at1_1 - at1_2) = (at1_1 - at1_2))` | - | 1,368 | 7,830 | emittable | - | - | `affine.rs:514` |
| `affine_apply_compose` | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. forall b00_1. forall b00_2. forall b01_1. forall b01_2. forall b10_1. forall b10_2. forall b11_1. forall b11_2. forall bt0_1. forall bt0_2. forall bt1_1. forall bt1_2. forall qx_1. forall qx_2. forall qy_1. forall qy_2. (((((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * qx_1) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * qx_2)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * qy_1) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * qy_2))) + ((((a00_1 * bt0_1) + (a00_2 * bt0_2)) + ((a01_1 * bt1_1) + (a01_2 * bt1_2))) + at0_1)) - (((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * qx_2) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * qx_1)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * qy_2) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * qy_1))) + ((((a00_1 * bt0_2) + (a00_2 * bt0_1)) + ((a01_1 * bt1_2) + (a01_2 * bt1_1))) + at0_2))) = (((((a00_1 * ((((b00_1 * qx_1) + (b00_2 * qx_2)) + ((b01_1 * qy_1) + (b01_2 * qy_2))) + bt0_1)) + (a00_2 * ((((b00_1 * qx_2) + (b00_2 * qx_1)) + ((b01_1 * qy_2) + (b01_2 * qy_1))) + bt0_2))) + ((a01_1 * ((((b10_1 * qx_1) + (b10_2 * qx_2)) + ((b11_1 * qy_1) + (b11_2 * qy_2))) + bt1_1)) + (a01_2 * ((((b10_1 * qx_2) + (b10_2 * qx_1)) + ((b11_1 * qy_2) + (b11_2 * qy_1))) + bt1_2)))) + at0_1) - ((((a00_1 * ((((b00_1 * qx_2) + (b00_2 * qx_1)) + ((b01_1 * qy_2) + (b01_2 * qy_1))) + bt0_2)) + (a00_2 * ((((b00_1 * qx_1) + (b00_2 * qx_2)) + ((b01_1 * qy_1) + (b01_2 * qy_2))) + bt0_1))) + ((a01_1 * ((((b10_1 * qx_2) + (b10_2 * qx_1)) + ((b11_1 * qy_2) + (b11_2 * qy_1))) + bt1_2)) + (a01_2 * ((((b10_1 * qx_1) + (b10_2 * qx_2)) + ((b11_1 * qy_1) + (b11_2 * qy_2))) + bt1_1)))) + at0_2)) and ((((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * qx_1) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * qx_2)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * qy_1) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * qy_2))) + ((((a10_1 * bt0_1) + (a10_2 * bt0_2)) + ((a11_1 * bt1_1) + (a11_2 * bt1_2))) + at1_1)) - (((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * qx_2) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * qx_1)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * qy_2) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * qy_1))) + ((((a10_1 * bt0_2) + (a10_2 * bt0_1)) + ((a11_1 * bt1_2) + (a11_2 * bt1_1))) + at1_2))) = (((((a10_1 * ((((b00_1 * qx_1) + (b00_2 * qx_2)) + ((b01_1 * qy_1) + (b01_2 * qy_2))) + bt0_1)) + (a10_2 * ((((b00_1 * qx_2) + (b00_2 * qx_1)) + ((b01_1 * qy_2) + (b01_2 * qy_1))) + bt0_2))) + ((a11_1 * ((((b10_1 * qx_1) + (b10_2 * qx_2)) + ((b11_1 * qy_1) + (b11_2 * qy_2))) + bt1_1)) + (a11_2 * ((((b10_1 * qx_2) + (b10_2 * qx_1)) + ((b11_1 * qy_2) + (b11_2 * qy_1))) + bt1_2)))) + at1_1) - ((((a10_1 * ((((b00_1 * qx_2) + (b00_2 * qx_1)) + ((b01_1 * qy_2) + (b01_2 * qy_1))) + bt0_2)) + (a10_2 * ((((b00_1 * qx_1) + (b00_2 * qx_2)) + ((b01_1 * qy_1) + (b01_2 * qy_2))) + bt0_1))) + ((a11_1 * ((((b10_1 * qx_2) + (b10_2 * qx_1)) + ((b11_1 * qy_2) + (b11_2 * qy_1))) + bt1_2)) + (a11_2 * ((((b10_1 * qx_1) + (b10_2 * qx_2)) + ((b11_1 * qy_1) + (b11_2 * qy_2))) + bt1_1)))) + at1_2)))` | - | 21,495 | 112,401 | emittable | - | - | `affine.rs:524` |
| `affine_apply_difference` | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. forall px_1. forall px_2. forall py_1. forall py_2. forall qx_1. forall qx_2. forall qy_1. forall qy_2. (at0_1 = at0_2 -> (at1_1 = at1_2 -> ((((((a00_1 * (px_1 + qx_2)) + (a00_2 * (px_2 + qx_1))) + ((a01_1 * (py_1 + qy_2)) + (a01_2 * (py_2 + qy_1)))) + at0_1) - ((((a00_1 * (px_2 + qx_1)) + (a00_2 * (px_1 + qx_2))) + ((a01_1 * (py_2 + qy_1)) + (a01_2 * (py_1 + qy_2)))) + at0_2)) = ((((((a00_1 * px_1) + (a00_2 * px_2)) + ((a01_1 * py_1) + (a01_2 * py_2))) + at0_1) + ((((a00_1 * qx_2) + (a00_2 * qx_1)) + ((a01_1 * qy_2) + (a01_2 * qy_1))) + at0_2)) - (((((a00_1 * px_2) + (a00_2 * px_1)) + ((a01_1 * py_2) + (a01_2 * py_1))) + at0_2) + ((((a00_1 * qx_1) + (a00_2 * qx_2)) + ((a01_1 * qy_1) + (a01_2 * qy_2))) + at0_1))) and (((((a10_1 * (px_1 + qx_2)) + (a10_2 * (px_2 + qx_1))) + ((a11_1 * (py_1 + qy_2)) + (a11_2 * (py_2 + qy_1)))) + at1_1) - ((((a10_1 * (px_2 + qx_1)) + (a10_2 * (px_1 + qx_2))) + ((a11_1 * (py_2 + qy_1)) + (a11_2 * (py_1 + qy_2)))) + at1_2)) = ((((((a10_1 * px_1) + (a10_2 * px_2)) + ((a11_1 * py_1) + (a11_2 * py_2))) + at1_1) + ((((a10_1 * qx_2) + (a10_2 * qx_1)) + ((a11_1 * qy_2) + (a11_2 * qy_1))) + at1_2)) - (((((a10_1 * px_2) + (a10_2 * px_1)) + ((a11_1 * py_2) + (a11_2 * py_1))) + at1_2) + ((((a10_1 * qx_1) + (a10_2 * qx_2)) + ((a11_1 * qy_1) + (a11_2 * qy_2))) + at1_1))))))` | - | 2,741 | 11,005 | emittable | - | - | `affine.rs:543` |
| `affine_compose_is_associative` † | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. forall b00_1. forall b00_2. forall b01_1. forall b01_2. forall b10_1. forall b10_2. forall b11_1. forall b11_2. forall bt0_1. forall bt0_2. forall bt1_1. forall bt1_2. forall c00_1. forall c00_2. forall c01_1. forall c01_2. forall c10_1. forall c10_2. forall c11_1. forall c11_2. forall ct0_1. forall ct0_2. forall ct1_1. forall ct1_2. ((((((((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c00_1) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c00_2)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c10_1) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c10_2))) - ((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c00_2) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c00_1)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c10_2) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c10_1)))) = ((((a00_1 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2)))) + (a00_2 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1))))) + ((a01_1 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2)))) + (a01_2 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))))) - (((a00_1 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1)))) + (a00_2 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2))))) + ((a01_1 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))) + (a01_2 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2))))))) and (((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c01_1) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c01_2)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c11_1) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c11_2))) - ((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c01_2) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c01_1)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c11_2) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c11_1)))) = ((((a00_1 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2)))) + (a00_2 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1))))) + ((a01_1 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))) + (a01_2 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))))) - (((a00_1 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1)))) + (a00_2 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2))))) + ((a01_1 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))) + (a01_2 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))))))) and (((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c00_1) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c00_2)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c10_1) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c10_2))) - ((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c00_2) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c00_1)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c10_2) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c10_1)))) = ((((a10_1 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2)))) + (a10_2 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1))))) + ((a11_1 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2)))) + (a11_2 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))))) - (((a10_1 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1)))) + (a10_2 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2))))) + ((a11_1 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))) + (a11_2 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2)))))))) and (((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c01_1) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c01_2)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c11_1) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c11_2))) - ((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c01_2) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c01_1)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c11_2) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c11_1)))) = ((((a10_1 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2)))) + (a10_2 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1))))) + ((a11_1 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))) + (a11_2 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))))) - (((a10_1 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1)))) + (a10_2 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2))))) + ((a11_1 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))) + (a11_2 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))))))) and ((((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * ct0_1) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * ct0_2)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * ct1_1) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * ct1_2))) + ((((a00_1 * bt0_1) + (a00_2 * bt0_2)) + ((a01_1 * bt1_1) + (a01_2 * bt1_2))) + at0_1)) - (((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * ct0_2) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * ct0_1)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * ct1_2) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * ct1_1))) + ((((a00_1 * bt0_2) + (a00_2 * bt0_1)) + ((a01_1 * bt1_2) + (a01_2 * bt1_1))) + at0_2))) = (((((a00_1 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1)) + (a00_2 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2))) + ((a01_1 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)) + (a01_2 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)))) + at0_1) - ((((a00_1 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2)) + (a00_2 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1))) + ((a01_1 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)) + (a01_2 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)))) + at0_2))) and ((((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * ct0_1) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * ct0_2)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * ct1_1) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * ct1_2))) + ((((a10_1 * bt0_1) + (a10_2 * bt0_2)) + ((a11_1 * bt1_1) + (a11_2 * bt1_2))) + at1_1)) - (((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * ct0_2) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * ct0_1)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * ct1_2) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * ct1_1))) + ((((a10_1 * bt0_2) + (a10_2 * bt0_1)) + ((a11_1 * bt1_2) + (a11_2 * bt1_1))) + at1_2))) = (((((a10_1 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1)) + (a10_2 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2))) + ((a11_1 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)) + (a11_2 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)))) + at1_1) - ((((a10_1 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2)) + (a10_2 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1))) + ((a11_1 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)) + (a11_2 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)))) + at1_2)))` | - | 162,709 | 592,779 | emittable | - | - | `affine.rs:453` |
| `derivation_is_additive` | `(1 + 1) = (1 + 1)` | - | 1 | 1 | emittable | - | - | `dual.rs:130` |
| `derivation_is_a_product_rule` | `((1 * y) + (x * 1)) = ((1 * y) + (x * 1))` | - | 1 | 1 | emittable | - | - | `dual.rs:146` |
| `power_rule_two` | `((1 * x) + (x * 1)) = (2 * x)` | - | 383 | 607 | emittable | `mul_one` | - | `dual.rs:161` |
| `power_rule_three` | `((((1 * x) + (x * 1)) * x) + ((x * x) * 1)) = (3 * (x * x))` | - | 697 | 1,255 | emittable | `mul_one` | - | `dual.rs:161` |
| `grassmann_dimension_is_two_to_the_n` | `2 ^ S(S(0)) = 4` | - | 5 | 5 | emittable | - | - | `grassmann.rs:379` |
| `grassmann_blade_squares_to_zero` | `(((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)))` | - | 47 | 47 | emittable | - | - | `grassmann.rs:308` |
| `grassmann_top_blade_squares_to_zero` | `((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))` | - | 23 | 23 | emittable | - | - | `grassmann.rs:385` |
| `grassmann_blades_commute_with_the_koszul_sign` | `(((((((((((((((((((1 - 0) = (1 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)))` | - | 383 | 383 | emittable | - | - | `grassmann.rs:326` |
| `grassmann_basis_is_associative` | `(((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1 - 0) = (1 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)))` | - | 1,535 | 1,535 | emittable | - | - | `grassmann.rs:288` |
| `pencil_coefficients_reproduce_ring_multiplication` | `forall cp. forall cn. forall dp. forall dn. ((cp - cn) = (((((cp * 1) + (cn * 0)) + (dp * 0)) + (dn * 0)) - ((((cp * 0) + (cn * 1)) + (dp * 0)) + (dn * 0))) and ((((0 * dp) + (1 * dn)) - ((0 * dn) + (1 * dp))) = (((((cp * 0) + (cn * 0)) + (dp * 0)) + (dn * 1)) - ((((cp * 0) + (cn * 0)) + (dp * 1)) + (dn * 0))) and ((dp - dn) = (((((((cp * 0) + (cn * 0)) + (dp * 1)) + (dn * 0)) + (dp * 0)) + (dn * 0)) - ((((((cp * 0) + (cn * 0)) + (dp * 0)) + (dn * 1)) + (dp * 0)) + (dn * 0))) and ((cp + ((0 * dp) + (1 * dn))) - (cn + ((0 * dn) + (1 * dp)))) = (((((((cp * 1) + (cn * 0)) + (dp * 0)) + (dn * 0)) + (dp * 0)) + (dn * 1)) - ((((((cp * 0) + (cn * 1)) + (dp * 0)) + (dn * 0)) + (dp * 1)) + (dn * 0))))))` | - | 1,619 | 2,985 | emittable | - | - | `tensor.rs:209` |
| `no_signed_rank_two` | `(exists au0p. exists au0n. exists au1p. exists au1n. exists av0p. exists av0n. exists av1p. exists av1n. exists aw0p. exists aw0n. exists aw1p. exists aw1n. exists bu0p. exists bu0n. exists bu1p. exists bu1n. exists bv0p. exists bv0n. exists bv1p. exists bv1n. exists bw0p. exists bw0n. exists bw1p. exists bw1n. ((1 - 0) = ((((av0p * ((au0p * aw0p) + (au0n * aw0n))) + (av0n * ((au0p * aw0n) + (au0n * aw0p)))) + ((bv0p * ((bu0p * bw0p) + (bu0n * bw0n))) + (bv0n * ((bu0p * bw0n) + (bu0n * bw0p))))) - (((av0p * ((au0p * aw0n) + (au0n * aw0p))) + (av0n * ((au0p * aw0p) + (au0n * aw0n)))) + ((bv0p * ((bu0p * bw0n) + (bu0n * bw0p))) + (bv0n * ((bu0p * bw0p) + (bu0n * bw0n)))))) and ((0 - 0) = ((((av0p * ((au0p * aw1p) + (au0n * aw1n))) + (av0n * ((au0p * aw1n) + (au0n * aw1p)))) + ((bv0p * ((bu0p * bw1p) + (bu0n * bw1n))) + (bv0n * ((bu0p * bw1n) + (bu0n * bw1p))))) - (((av0p * ((au0p * aw1n) + (au0n * aw1p))) + (av0n * ((au0p * aw1p) + (au0n * aw1n)))) + ((bv0p * ((bu0p * bw1n) + (bu0n * bw1p))) + (bv0n * ((bu0p * bw1p) + (bu0n * bw1n)))))) and ((0 - 0) = ((((av1p * ((au0p * aw0p) + (au0n * aw0n))) + (av1n * ((au0p * aw0n) + (au0n * aw0p)))) + ((bv1p * ((bu0p * bw0p) + (bu0n * bw0n))) + (bv1n * ((bu0p * bw0n) + (bu0n * bw0p))))) - (((av1p * ((au0p * aw0n) + (au0n * aw0p))) + (av1n * ((au0p * aw0p) + (au0n * aw0n)))) + ((bv1p * ((bu0p * bw0n) + (bu0n * bw0p))) + (bv1n * ((bu0p * bw0p) + (bu0n * bw0n)))))) and ((1 - 0) = ((((av1p * ((au0p * aw1p) + (au0n * aw1n))) + (av1n * ((au0p * aw1n) + (au0n * aw1p)))) + ((bv1p * ((bu0p * bw1p) + (bu0n * bw1n))) + (bv1n * ((bu0p * bw1n) + (bu0n * bw1p))))) - (((av1p * ((au0p * aw1n) + (au0n * aw1p))) + (av1n * ((au0p * aw1p) + (au0n * aw1n)))) + ((bv1p * ((bu0p * bw1n) + (bu0n * bw1p))) + (bv1n * ((bu0p * bw1p) + (bu0n * bw1n)))))) and ((0 - 0) = ((((av0p * ((au1p * aw0p) + (au1n * aw0n))) + (av0n * ((au1p * aw0n) + (au1n * aw0p)))) + ((bv0p * ((bu1p * bw0p) + (bu1n * bw0n))) + (bv0n * ((bu1p * bw0n) + (bu1n * bw0p))))) - (((av0p * ((au1p * aw0n) + (au1n * aw0p))) + (av0n * ((au1p * aw0p) + (au1n * aw0n)))) + ((bv0p * ((bu1p * bw0n) + (bu1n * bw0p))) + (bv0n * ((bu1p * bw0p) + (bu1n * bw0n)))))) and ((1 - 0) = ((((av0p * ((au1p * aw1p) + (au1n * aw1n))) + (av0n * ((au1p * aw1n) + (au1n * aw1p)))) + ((bv0p * ((bu1p * bw1p) + (bu1n * bw1n))) + (bv0n * ((bu1p * bw1n) + (bu1n * bw1p))))) - (((av0p * ((au1p * aw1n) + (au1n * aw1p))) + (av0n * ((au1p * aw1p) + (au1n * aw1n)))) + ((bv0p * ((bu1p * bw1n) + (bu1n * bw1p))) + (bv0n * ((bu1p * bw1p) + (bu1n * bw1n)))))) and ((0 - 1) = ((((av1p * ((au1p * aw0p) + (au1n * aw0n))) + (av1n * ((au1p * aw0n) + (au1n * aw0p)))) + ((bv1p * ((bu1p * bw0p) + (bu1n * bw0n))) + (bv1n * ((bu1p * bw0n) + (bu1n * bw0p))))) - (((av1p * ((au1p * aw0n) + (au1n * aw0p))) + (av1n * ((au1p * aw0p) + (au1n * aw0n)))) + ((bv1p * ((bu1p * bw0n) + (bu1n * bw0p))) + (bv1n * ((bu1p * bw0p) + (bu1n * bw0n)))))) and (0 - 1) = ((((av1p * ((au1p * aw1p) + (au1n * aw1n))) + (av1n * ((au1p * aw1n) + (au1n * aw1p)))) + ((bv1p * ((bu1p * bw1p) + (bu1n * bw1n))) + (bv1n * ((bu1p * bw1n) + (bu1n * bw1p))))) - (((av1p * ((au1p * aw1n) + (au1n * aw1p))) + (av1n * ((au1p * aw1p) + (au1n * aw1n)))) + ((bv1p * ((bu1p * bw1n) + (bu1n * bw1p))) + (bv1n * ((bu1p * bw1p) + (bu1n * bw1n))))))))))))) -> false)` | - | 114,871 | 2,724,725 | emittable | `norm_z_zero_signed`, `z_add_congr`, `z_mul_comm`, `z_mul_congr`, `z_mul_zero`, `z_refl`, `z_sym`, `z_trans` | - | `tensor.rs:474` |
| `signed_rank_at_most_three` | `exists au0p. exists au0n. exists au1p. exists au1n. exists av0p. exists av0n. exists av1p. exists av1n. exists aw0p. exists aw0n. exists aw1p. exists aw1n. exists bu0p. exists bu0n. exists bu1p. exists bu1n. exists bv0p. exists bv0n. exists bv1p. exists bv1n. exists bw0p. exists bw0n. exists bw1p. exists bw1n. exists cu0p. exists cu0n. exists cu1p. exists cu1n. exists cv0p. exists cv0n. exists cv1p. exists cv1n. exists cw0p. exists cw0n. exists cw1p. exists cw1n. ((1 - 0) = (((((av0p * ((au0p * aw0p) + (au0n * aw0n))) + (av0n * ((au0p * aw0n) + (au0n * aw0p)))) + ((bv0p * ((bu0p * bw0p) + (bu0n * bw0n))) + (bv0n * ((bu0p * bw0n) + (bu0n * bw0p))))) + ((cv0p * ((cu0p * cw0p) + (cu0n * cw0n))) + (cv0n * ((cu0p * cw0n) + (cu0n * cw0p))))) - ((((av0p * ((au0p * aw0n) + (au0n * aw0p))) + (av0n * ((au0p * aw0p) + (au0n * aw0n)))) + ((bv0p * ((bu0p * bw0n) + (bu0n * bw0p))) + (bv0n * ((bu0p * bw0p) + (bu0n * bw0n))))) + ((cv0p * ((cu0p * cw0n) + (cu0n * cw0p))) + (cv0n * ((cu0p * cw0p) + (cu0n * cw0n)))))) and ((0 - 0) = (((((av0p * ((au0p * aw1p) + (au0n * aw1n))) + (av0n * ((au0p * aw1n) + (au0n * aw1p)))) + ((bv0p * ((bu0p * bw1p) + (bu0n * bw1n))) + (bv0n * ((bu0p * bw1n) + (bu0n * bw1p))))) + ((cv0p * ((cu0p * cw1p) + (cu0n * cw1n))) + (cv0n * ((cu0p * cw1n) + (cu0n * cw1p))))) - ((((av0p * ((au0p * aw1n) + (au0n * aw1p))) + (av0n * ((au0p * aw1p) + (au0n * aw1n)))) + ((bv0p * ((bu0p * bw1n) + (bu0n * bw1p))) + (bv0n * ((bu0p * bw1p) + (bu0n * bw1n))))) + ((cv0p * ((cu0p * cw1n) + (cu0n * cw1p))) + (cv0n * ((cu0p * cw1p) + (cu0n * cw1n)))))) and ((0 - 0) = (((((av1p * ((au0p * aw0p) + (au0n * aw0n))) + (av1n * ((au0p * aw0n) + (au0n * aw0p)))) + ((bv1p * ((bu0p * bw0p) + (bu0n * bw0n))) + (bv1n * ((bu0p * bw0n) + (bu0n * bw0p))))) + ((cv1p * ((cu0p * cw0p) + (cu0n * cw0n))) + (cv1n * ((cu0p * cw0n) + (cu0n * cw0p))))) - ((((av1p * ((au0p * aw0n) + (au0n * aw0p))) + (av1n * ((au0p * aw0p) + (au0n * aw0n)))) + ((bv1p * ((bu0p * bw0n) + (bu0n * bw0p))) + (bv1n * ((bu0p * bw0p) + (bu0n * bw0n))))) + ((cv1p * ((cu0p * cw0n) + (cu0n * cw0p))) + (cv1n * ((cu0p * cw0p) + (cu0n * cw0n)))))) and ((1 - 0) = (((((av1p * ((au0p * aw1p) + (au0n * aw1n))) + (av1n * ((au0p * aw1n) + (au0n * aw1p)))) + ((bv1p * ((bu0p * bw1p) + (bu0n * bw1n))) + (bv1n * ((bu0p * bw1n) + (bu0n * bw1p))))) + ((cv1p * ((cu0p * cw1p) + (cu0n * cw1n))) + (cv1n * ((cu0p * cw1n) + (cu0n * cw1p))))) - ((((av1p * ((au0p * aw1n) + (au0n * aw1p))) + (av1n * ((au0p * aw1p) + (au0n * aw1n)))) + ((bv1p * ((bu0p * bw1n) + (bu0n * bw1p))) + (bv1n * ((bu0p * bw1p) + (bu0n * bw1n))))) + ((cv1p * ((cu0p * cw1n) + (cu0n * cw1p))) + (cv1n * ((cu0p * cw1p) + (cu0n * cw1n)))))) and ((0 - 0) = (((((av0p * ((au1p * aw0p) + (au1n * aw0n))) + (av0n * ((au1p * aw0n) + (au1n * aw0p)))) + ((bv0p * ((bu1p * bw0p) + (bu1n * bw0n))) + (bv0n * ((bu1p * bw0n) + (bu1n * bw0p))))) + ((cv0p * ((cu1p * cw0p) + (cu1n * cw0n))) + (cv0n * ((cu1p * cw0n) + (cu1n * cw0p))))) - ((((av0p * ((au1p * aw0n) + (au1n * aw0p))) + (av0n * ((au1p * aw0p) + (au1n * aw0n)))) + ((bv0p * ((bu1p * bw0n) + (bu1n * bw0p))) + (bv0n * ((bu1p * bw0p) + (bu1n * bw0n))))) + ((cv0p * ((cu1p * cw0n) + (cu1n * cw0p))) + (cv0n * ((cu1p * cw0p) + (cu1n * cw0n)))))) and ((1 - 0) = (((((av0p * ((au1p * aw1p) + (au1n * aw1n))) + (av0n * ((au1p * aw1n) + (au1n * aw1p)))) + ((bv0p * ((bu1p * bw1p) + (bu1n * bw1n))) + (bv0n * ((bu1p * bw1n) + (bu1n * bw1p))))) + ((cv0p * ((cu1p * cw1p) + (cu1n * cw1n))) + (cv0n * ((cu1p * cw1n) + (cu1n * cw1p))))) - ((((av0p * ((au1p * aw1n) + (au1n * aw1p))) + (av0n * ((au1p * aw1p) + (au1n * aw1n)))) + ((bv0p * ((bu1p * bw1n) + (bu1n * bw1p))) + (bv0n * ((bu1p * bw1p) + (bu1n * bw1n))))) + ((cv0p * ((cu1p * cw1n) + (cu1n * cw1p))) + (cv0n * ((cu1p * cw1p) + (cu1n * cw1n)))))) and ((0 - 1) = (((((av1p * ((au1p * aw0p) + (au1n * aw0n))) + (av1n * ((au1p * aw0n) + (au1n * aw0p)))) + ((bv1p * ((bu1p * bw0p) + (bu1n * bw0n))) + (bv1n * ((bu1p * bw0n) + (bu1n * bw0p))))) + ((cv1p * ((cu1p * cw0p) + (cu1n * cw0n))) + (cv1n * ((cu1p * cw0n) + (cu1n * cw0p))))) - ((((av1p * ((au1p * aw0n) + (au1n * aw0p))) + (av1n * ((au1p * aw0p) + (au1n * aw0n)))) + ((bv1p * ((bu1p * bw0n) + (bu1n * bw0p))) + (bv1n * ((bu1p * bw0p) + (bu1n * bw0n))))) + ((cv1p * ((cu1p * cw0n) + (cu1n * cw0p))) + (cv1n * ((cu1p * cw0p) + (cu1n * cw0n)))))) and (0 - 1) = (((((av1p * ((au1p * aw1p) + (au1n * aw1n))) + (av1n * ((au1p * aw1n) + (au1n * aw1p)))) + ((bv1p * ((bu1p * bw1p) + (bu1n * bw1n))) + (bv1n * ((bu1p * bw1n) + (bu1n * bw1p))))) + ((cv1p * ((cu1p * cw1p) + (cu1n * cw1n))) + (cv1n * ((cu1p * cw1n) + (cu1n * cw1p))))) - ((((av1p * ((au1p * aw1n) + (au1n * aw1p))) + (av1n * ((au1p * aw1p) + (au1n * aw1n)))) + ((bv1p * ((bu1p * bw1n) + (bu1n * bw1p))) + (bv1n * ((bu1p * bw1p) + (bu1n * bw1n))))) + ((cv1p * ((cu1p * cw1n) + (cu1n * cw1p))) + (cv1n * ((cu1p * cw1p) + (cu1n * cw1n)))))))))))))` | - | 2,003 | 2,003 | emittable | - | - | `tensor.rs:509` |

### Codes, trees, and machine words

`kraft` is the Kraft inequality on finite binary prefix trees; `c3` is a declared type with three constructors and a multiplication table read by folds; `machine` binds a theorem about unbounded naturals to what a `u64` actually does, one source run at two readings.

47 theorems: `kraft` 29, `c3` 8, `machine` 10. Cost 44,195 occurrences, 13,214 records.

| theorem | statement | under | `Thm::steps` | `Thm::occurrences` | state | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `kraft_depth_append` | `forall cap. forall suffix. forall rest. depth_sum(cap, depth_append(suffix, rest)) = (depth_sum(cap, rest) + depth_sum(cap, suffix))` | - | 47 | 47 | emittable | - | `kraft_tree_bridge` | `kraft.rs:454` |
| `kraft_depth_shift` | `forall cap. forall rest. depth_sum(depth_next(cap), depth_shift(rest)) = depth_sum(cap, rest)` | - | 10 | 10 | emittable | - | `kraft_tree_bridge` | `kraft.rs:507` |
| `kraft_weight_scale` | `forall depth. forall cap. forall gap. (depth_measure(depth) <= depth_measure(cap) (witness gap) -> depth_weight(depth_next(cap), depth) = (2 * depth_weight(cap, depth)))` | - | 52 | 52 | emittable | - | - | `kraft.rs:723` |
| `kraft_excess_append` | `forall cap. forall suffix. forall rest. depth_excess_sum(cap, depth_append(suffix, rest)) = (depth_excess_sum(cap, rest) + depth_excess_sum(cap, suffix))` | - | 47 | 47 | emittable | - | `kraft_tree_bridge` | `kraft.rs:817` |
| `kraft_excess_shift` | `forall cap. forall rest. depth_excess_sum(depth_next(cap), depth_shift(rest)) = depth_excess_sum(cap, rest)` | - | 10 | 10 | emittable | - | `kraft_tree_bridge` | `kraft.rs:860` |
| `kraft_excess_raise` | `forall rest. forall mcap. forall mextra. (depth_excess_sum(mcap, rest) = 0 -> depth_excess_sum(depth_add(mextra, mcap), rest) = 0)` | - | 771 | 1,854 | emittable | `mul_one` | `kraft_tree_bridge` | `kraft.rs:913` |
| `kraft_finite_tree` † | `forall tree. kraft_numerator(tree) <= S(kraft_denominator_predecessor(tree)) (witness kraft_slack(tree))` | - | 371 | 1,729 | emittable | - | `kraft_leaves_le_two_to_the_cap` | `kraft.rs:2151` |
| `kraft_denominator_is_two_to_the_cap` | `forall tree. S(kraft_denominator_predecessor(tree)) = depth_two_pow(kraft_cap(tree))` | - | 473 | 1,181 | emittable | `mul_one` | `kraft_leaves_le_two_to_the_cap`, `kraft_tree_bridge` | `kraft.rs:1112` |
| `kraft_sum_scale` | `forall rest. forall mcap. forall mextra. (depth_excess_sum(mcap, rest) = 0 -> depth_sum(depth_add(mextra, mcap), rest) = (depth_sum(mcap, rest) * depth_two_pow(mextra)))` | - | 800 | 2,665 | emittable | `mul_one` | `kraft_tree_bridge` | `kraft.rs:1002` |
| `kraft_cap_add_zero` | `forall ck. depth_add(depth_zero(), ck) = ck` | - | 10 | 10 | emittable | - | `kraft_cap_add_commutes`, `kraft_max_depth_adds` | `kraft.rs:1266` |
| `kraft_cap_succ_right` | `forall sp. forall sk. depth_add(depth_next(sp), sk) = depth_next(depth_add(sp, sk))` | - | 11 | 11 | emittable | - | `kraft_cap_add_commutes` | `kraft.rs:1292` |
| `kraft_cap_add_commutes` | `forall cj. forall ck. depth_add(cj, ck) = depth_add(ck, cj)` | - | 37 | 37 | emittable | `kraft_cap_add_zero`, `kraft_cap_succ_right` | `kraft_tree_bridge` | `kraft.rs:1322` |
| `kraft_tree_bridge` | `forall tree. (kraft_numerator(tree) = depth_sum(kraft_cap(tree), kraft_leaf_depths(tree)) and depth_excess_sum(kraft_cap(tree), kraft_leaf_depths(tree)) = 0)` | - | 3,025 | 11,715 | emittable | `kraft_cap_add_commutes`, `kraft_denominator_is_two_to_the_cap`, `kraft_depth_append`, `kraft_depth_shift`, `kraft_excess_append`, `kraft_excess_raise`, `kraft_excess_shift`, `kraft_sum_scale` | `kraft_leaves_le_two_to_the_cap` | `kraft.rs:1354` |
| `kraft_cap_measure_adds` | `forall cj. forall ck. depth_measure(depth_add(cj, ck)) = (depth_measure(ck) + depth_measure(cj))` | - | 17 | 17 | emittable | - | `kraft_cap_measure`, `kraft_sharp_leaf_bound` | `kraft.rs:1510` |
| `kraft_cap_measure` | `forall tree. depth_measure(kraft_cap(tree)) = kraft_internal_nodes(tree)` | - | 32 | 32 | emittable | `kraft_cap_measure_adds` | - | `kraft.rs:1553` |
| `kraft_two_pow_is_a_successor` | `forall pk. depth_two_pow(pk) = S(depth_two_pow_pred(pk))` | - | 211 | 357 | emittable | `mul_one` | `kraft_two_pow_grows`, `kraft_weight_at_least_one` | `kraft.rs:1600` |
| `kraft_weight_at_least_one` | `forall wd. forall wcap. 1 <= depth_weight(wcap, wd) (witness depth_weight_witness(wcap, wd))` | - | 241 | 387 | emittable | `kraft_two_pow_is_a_successor` | `kraft_count_le_sum` | `kraft.rs:1655` |
| `kraft_count_le_sum` | `forall cxs. forall ccap. depth_count(cxs) <= depth_sum(ccap, cxs) (witness depth_weight_slack(ccap, cxs))` | - | 331 | 657 | emittable | `kraft_weight_at_least_one` | `kraft_leaves_le_two_to_the_cap` | `kraft.rs:1729` |
| `kraft_leaves_le_two_to_the_cap` † | `forall tree. depth_count(kraft_leaf_depths(tree)) <= depth_two_pow(kraft_cap(tree)) (witness (depth_weight_slack(kraft_cap(tree), kraft_leaf_depths(tree)) + kraft_slack(tree)))` | - | 3,675 | 15,333 | emittable | `kraft_count_le_sum`, `kraft_denominator_is_two_to_the_cap`, `kraft_finite_tree`, `kraft_tree_bridge`, `le_congr_right`, `le_trans` | - | `kraft.rs:1817` |
| `kraft_two_pow_adds` | `forall pk. forall pj. depth_two_pow(depth_add(pj, pk)) = (depth_two_pow(pk) * depth_two_pow(pj))` | - | 411 | 827 | emittable | `mul_one` | - | `kraft.rs:1840` |
| `kraft_two_pow_is_a_pow_of_the_measure` | `forall pk. 2 ^ depth_measure(pk) = depth_two_pow(pk)` | - | 160 | 160 | emittable | - | `kraft_two_pow_respects_the_measure` | `kraft.rs:1903` |
| `kraft_count_shift` | `forall sxs. depth_count(depth_shift(sxs)) = depth_count(sxs)` | - | 8 | 8 | emittable | - | `kraft_sharp_leaf_bound` | `kraft.rs:1953` |
| `kraft_count_append` | `forall ays. forall axs. depth_count(depth_append(ays, axs)) = (depth_count(axs) + depth_count(ays))` | - | 17 | 17 | emittable | - | `kraft_sharp_leaf_bound` | `kraft.rs:1992` |
| `kraft_denominator_power` | `forall tree. 2 ^ kraft_internal_nodes(tree) = S(kraft_denominator_predecessor(tree))` | - | 521 | 1,230 | emittable | `mul_one` | - | `kraft.rs:2091` |
| `kraft_depth_diff_of_zero` | `forall zb. depth_diff(depth_zero(), zb) = depth_zero()` | - | 5 | 5 | emittable | - | `kraft_max_depth_adds` | `kraft.rs:2355` |
| `kraft_two_pow_grows` † | `forall gd. forall gj. (depth_two_pow(gd) + depth_two_pow_grow(gj, gd)) = depth_two_pow(depth_add(gj, gd))` | - | 369 | 1,243 | emittable | `kraft_two_pow_is_a_successor`, `mul_one` | `kraft_sharp_leaf_bound` | `kraft.rs:2385` |
| `kraft_max_depth_adds` | `forall ma. forall mb. (depth_measure(mb) + depth_measure(depth_diff(ma, mb))) = depth_measure(depth_add(depth_diff(mb, ma), ma))` | - | 73 | 78 | emittable | `kraft_cap_add_zero`, `kraft_depth_diff_of_zero` | `kraft_sharp_leaf_bound` | `kraft.rs:2446` |
| `kraft_two_pow_respects_the_measure` | `forall pa. forall pb. (depth_measure(pa) = depth_measure(pb) -> depth_two_pow(pa) = depth_two_pow(pb))` | - | 209 | 371 | emittable | `kraft_two_pow_is_a_pow_of_the_measure`, `pow_unique` | `kraft_sharp_leaf_bound` | `kraft.rs:2539` |
| `kraft_sharp_leaf_bound` † | `forall tree. depth_count(kraft_leaf_depths(tree)) <= depth_two_pow(kraft_max_depth(tree)) (witness kraft_leaf_gap(tree))` | - | 993 | 3,828 | emittable | `kraft_cap_measure_adds`, `kraft_count_append`, `kraft_count_shift`, `kraft_max_depth_adds`, `kraft_two_pow_grows`, `kraft_two_pow_respects_the_measure`, `mul_one` | - | `kraft.rs:2572` |
| `c3_g_is_not_e` | `(c3_g() = c3_e() -> false)` | - | 11 | 11 | emittable | - | `c3_square_of_g2_is_one` | `c3.rs:122` |
| `c3_g2_is_not_e` | `(c3_g2() = c3_e() -> false)` | - | 11 | 11 | emittable | - | `c3_square_of_g_is_one` | `c3.rs:128` |
| `c3_g_is_not_g2` | `(c3_g() = c3_g2() -> false)` | - | 11 | 11 | emittable | - | - | `c3.rs:134` |
| `c3_g_times_g` | `c3_mul_g(c3_g()) = c3_g2()` | - | 1 | 1 | emittable | - | - | `c3.rs:140` |
| `c3_g2_times_g2` | `c3_mul_g2(c3_g2()) = c3_g()` | - | 1 | 1 | emittable | - | - | `c3.rs:147` |
| `c3_square_of_g_is_one` | `(c3_mul_g(c3_g()) = c3_e() -> c3_g() = c3_e())` | - | 18 | 18 | emittable | `c3_g2_is_not_e` | - | `c3.rs:160` |
| `c3_square_of_g2_is_one` | `(c3_mul_g2(c3_g2()) = c3_e() -> c3_g2() = c3_e())` | - | 18 | 18 | emittable | `c3_g_is_not_e` | - | `c3.rs:173` |
| `the_sign_cannot_be_closed` | `(forall sx. forall sy. (c4_of(r7_of(sx)) = c4_e() -> (c4_of(r7_of(sy)) = c4_e() -> c4_of(r7_of(sn_add(sx, sy))) = c4_e())) -> false)` | - | 27 | 27 | emittable | - | - | `c3.rs:433` |
| `prove_gif_side_is_exact` ‡ | `w = 0 * 65536 + w and S(w) + k = 65536` | `w <= 65535 (witness k)` | 14 | 14 | hole | - | - | `machine.rs:469` |
| `prove_zip_length_is_exact` ‡ | `w = 0 * 4294967296 + w and S(w) + k = 4294967296` | `w <= 4294967295 (witness k)` | 14 | 14 | hole | - | - | `machine.rs:487` |
| `prove_zip_entry_count_is_exact` ‡ | `w = 0 * 65536 + w and S(w) + (k + 45535) = 65536` | `w <= 20000 (witness k)` | 53 | 53 | hole | `le_trans`, `lit_le` | - | `machine.rs:498` |
| `prove_binary_xml_document_is_exact` ‡ | `w = 0 * 4294967296 + w and S(w) + k = 4294967296` | `w <= 4294967295 (witness k)` | 14 | 14 | hole | - | - | `machine.rs:515` |
| `prove_binary_xml_length_is_exact` ‡ | `w = 0 * 32768 + w and S(w) + k = 32768` | `w <= 32767 (witness k)` | 14 | 14 | hole | - | - | `machine.rs:527` |
| `prove_binary_xml_attribute_count_is_exact` ‡ | `w = 0 * 65536 + w and S(w) + k = 65536` | `w <= 65535 (witness k)` | 14 | 14 | hole | - | - | `machine.rs:537` |
| `prove_pdf_revision_is_exact` ‡ | `w = 0 * 256 + w and S(w) + k = 256` | `w <= 255 (witness k)` | 14 | 14 | hole | - | - | `machine.rs:549` |
| `prove_codepage_index_is_exact` ‡ | `w = 0 * 256 + w and S(w) + k = 256` | `w <= 255 (witness k)` | 14 | 14 | hole | - | - | `machine.rs:559` |
| `prove_u32_field_is_exact` ‡ | `w = 0 * 4294967296 + w and S(w) + k = 4294967296` | `w <= 4294967295 (witness k)` | 14 | 14 | hole | - | - | `machine.rs:570` |
| `prove_u16_field_is_exact` ‡ | `w = 0 * 65536 + w and S(w) + k = 65536` | `w <= 65535 (witness k)` | 14 | 14 | hole | - | - | `machine.rs:578` |

### Inductive types

The declarations, the termination check, and the reduction: a signature says which constructors a type has and what each takes, and a function over it is checked by shape.

3 theorems: `data` 3. Cost 886 occurrences, 886 records.

| theorem | statement | under | `Thm::steps` | `Thm::occurrences` | state | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `fact_zero` | `fact(0) = S(0)` | - | 1 | 1 | emittable | - | `fact_positive` | `data.rs:1039` |
| `fact_succ` | `fact(S(n)) = (S(n) * fact(n))` | - | 1 | 1 | emittable | - | `fact_positive` | `data.rs:1052` |
| `fact_positive` | `forall n. exists k. S(0) <= fact(n) (witness k)` | - | 884 | 884 | no-derivation | `fact_succ`, `fact_zero`, `le_congr_right`, `le_trans`, `mul_distrib_right` | - | `data.rs:1077` |

## The holes: the 16 that rest on an assumption

A `hole` row is a theorem the kernel holds and the recorder cannot write out: the derivation
stops at an assumption. It is a column of the index above, not a footnote, because a count of
"theorems" that hides the holes reads as 278 where 216 are written out and 20 are not.

| theorem | place | hypotheses | `Thm::occurrences` | what the assumption is |
| --- | --- | --- | --- | --- |
| `prove_gif_side_is_exact` | `machine.rs:469` | 1 | 14 | the step the derivation stops at, carried as a hypothesis |
| `prove_zip_length_is_exact` | `machine.rs:487` | 1 | 14 | the step the derivation stops at, carried as a hypothesis |
| `prove_zip_entry_count_is_exact` | `machine.rs:498` | 1 | 53 | the step the derivation stops at, carried as a hypothesis |
| `prove_binary_xml_document_is_exact` | `machine.rs:515` | 1 | 14 | the step the derivation stops at, carried as a hypothesis |
| `prove_binary_xml_length_is_exact` | `machine.rs:527` | 1 | 14 | the step the derivation stops at, carried as a hypothesis |
| `prove_binary_xml_attribute_count_is_exact` | `machine.rs:537` | 1 | 14 | the step the derivation stops at, carried as a hypothesis |
| `prove_pdf_revision_is_exact` | `machine.rs:549` | 1 | 14 | the step the derivation stops at, carried as a hypothesis |
| `prove_codepage_index_is_exact` | `machine.rs:559` | 1 | 14 | the step the derivation stops at, carried as a hypothesis |
| `prove_u32_field_is_exact` | `machine.rs:570` | 1 | 14 | the step the derivation stops at, carried as a hypothesis |
| `prove_u16_field_is_exact` | `machine.rs:578` | 1 | 14 | the step the derivation stops at, carried as a hypothesis |
| `lt_irrefl` | `order.rs:521` | 0 | 158 | none: the row carries no hypothesis and still has no derivation |
| `lt_trans` | `order.rs:540` | 0 | 71 | none: the row carries no hypothesis and still has no derivation |
| `lt_of_le_of_ne` | `order.rs:566` | 0 | 83 | none: the row carries no hypothesis and still has no derivation |
| `min_exists` | `subtract.rs:115` | 0 | 190 | none: the row carries no hypothesis and still has no derivation |
| `max_exists` | `subtract.rs:173` | 0 | 190 | none: the row carries no hypothesis and still has no derivation |
| `abs_exists` | `subtract.rs:228` | 0 | 192 | none: the row carries no hypothesis and still has no derivation |

**6 of the 16 carry no hypothesis at all** - `abs_exists`, `c3_g2_is_not_e`, `c3_g_is_not_e`, `c3_g_is_not_g2`, `c3_square_of_g2_is_one`, `c3_square_of_g_is_one`, `max_exists`, `min_exists`, `pow_add_all`, `the_sign_cannot_be_closed` - and there the derivation itself is missing:
the statement stands on the kernel's word with nothing to read behind it. The other 10, all in `machine`, each carry one hypothesis, which is the step their derivation stops at, so a reader can see what they rest on. `pow_add_all` is first in the table because it is the cleanest of them: a hole with nothing to hide behind.

**A named hole, and the largest one: the primary route has no counter.** `triangle.rs` has no
`derived()` list at all, so the primary route has no row in this index and no counter, and its
numbers are not in the index: what this page can give it is six builders and their lines, which
is documentation and not measurement. The pin does not see the route the project calls primary.
Registering it is work in hand elsewhere; when it lands the route gets a counter and this page
is recounted from the tree. Until then this paragraph is the record, and it is here rather than
in a footnote on purpose.

## The routes: more than one way to the same statement

Two routes were built to the same statement: `triangle`, which is live, and the derivation
lifter, which was built, measured and removed. **`triangle` is the only live route now.** The
choice between them is not open any more: it was closed by a number, and the number is below.
A theorem the live route needs is counted once in the index above.

**Route 1, the only live route: `triangle`.** `crates/burhan/src/triangle.rs` proves the sharp bound in
three cases against the six regions, and it has no `derived()` list at all - so it has no row
in the index above and no counter of its own, and every number below is the harness's. The
lines beside the six builders are `f8b1a6bb`'s: `four_norm_two_x_minus_y` is at
`triangle.rs:150`, `fold_stated` at 229, `case_zero_stated` at 339, `triangle_split_stated` at
452, and the other two are in the table.

| builder | place |
| --- | --- |
| `four_norm_two_x_minus_y` | `triangle.rs:150` |
| `case_zero_stated` | `triangle.rs:339` |
| `case_beta_stated` | `triangle.rs:373` |
| `case_omega_stated` | `triangle.rs:412` |
| `fold_stated` | `triangle.rs:229` |
| `triangle_split_stated` | `triangle.rs:452` |

Its helpers, which are where the cost is: `chain_of` (`triangle.rs:70`), `le_exists_at`
(`:94`), `by_total` (`:107`), `cancel_first` (`:157`), `mixed_slack` (`:171`), `far_bound`
(`:186`). The registered pieces it stands on are rows above:

| piece | place | `Thm::occurrences` | state |
| --- | --- | --- | --- |
| `region_same` | `eisenstein.rs:5393` | 70,454 | emittable |
| `region_mixed` | `eisenstein.rs:5273` | 35,570 | emittable |
| `region_sharp` | `eisenstein.rs:4980` | 35,022 | emittable |
| `selection` | `eisenstein.rs:5560` | 6,100 | emittable |
| `distance_le_of_region` | `eisenstein.rs:4793` | 983 | emittable |
| `four_sum_form` | `eisenstein.rs:5011` | 7,182 | emittable |
| `four_sum_square` | `eisenstein.rs:6341` | 14,776 | emittable |
| `sharp_bound_attained` | `eisenstein.rs:6463` | 7 | emittable |
| `squares_zero` | `eisenstein.rs:3716` | 191 | emittable |
| `zero_or_succ` | `eisenstein.rs:6028` | 9 | emittable |

**Route 2, built, measured and removed: the derivation lifter.** `prove::lift`
(`prove.rs:253`), built on `lane/derive`, measured, and removed; the branch goes off origin
with it. It paid 17x the size of the term it lifted for every step, and clipping that needs a
kernel rule that is not allowed - so it was removed rather than optimised, and `ring` went
earlier for the same kind of reason.

**Its numbers, the five caveats in the measuring agent's own words, and the source line are in
`docs/removed-routes.md`**, and that file is the source: the 24.8-level average path, the
21,000 nodes a step against a 621-node term, the 85% in two congruence rules, the 102.7 million
nodes for 1,042,352 uses, 263 ns a node, 1,499 MB and 41 s are there with what each one does
not establish. This page does not repeat them. The first line of that file is the one that matters: the numbers are for the same identity, not the same code.

**The rule both removals leave behind:** measure the per-step cost against the term size
**before** building on a route. It is written in `docs/removed-routes.md` too, and it is the
reason the two routes above are written down instead of deleted.

**The normaliser the live route calls: `expand_all` + `same_terms_flat`.** Not a third route
to the same statement - the tool the live proofs use, with 18 call sites (counted in *The pairs
round* below). On the one identity measured both ways (`abstraction-cost.md`, tree `4d434d22`):
specialised `norm_mul_z` 7,638 `Thm::steps()` / 29,370 `Thm::occurrences()`; general 24,809 of
each.

**What every route shares.** The arithmetic and order core - `peano` 22, `order` 14, `perm` 4, and the integer pair in `z` 14 and `zorder` 6 - is in the dependency closure of the live route. A route to this bound cannot avoid it: the statement is `3 * n <= N * N` over `+` and `*`, so the arithmetic and the order are the floor every route stands on. Those rows are counted once, above: 60 theorems, 38,742 occurrences, of the library's 1,856,749.

**The choice, stated.** One live route: `triangle`, and it is the one to extend. One removed
route: the lifter, kept here with the measurement that removed it, and `ring` before it. There
is no route a reader can still choose between - the choice was made by the numbers above, and
a route that comes back has to beat them first.

## The shape of the graph

474 edges over 329 theorems: the library is a wide set of lemmas on a narrow base, not a tree.
The twelve most-used theorems, by how many registered theorems reach them:

| theorem | used by | `Thm::steps` | module |
| --- | --- | --- | --- |
| `mul_distrib_right` | 28 | 214 | `peano` |
| `mul_one` | 28 | 167 | `divmod` |
| `align` | 24 | 91 | `eisenstein` |
| `right_nest` | 24 | 35 | `eisenstein` |
| `le_congr_right` | 22 | 5 | `order` |
| `le_congr_left` | 20 | 7 | `order` |
| `le_trans` | 17 | 39 | `order` |
| `mul_le_left` | 15 | 130 | `order` |
| `two_at` | 15 | 179 | `eisenstein` |
| `expand_mul` | 14 | 218 | `eisenstein` |
| `le_total` | 14 | 170 | `total` |
| `divmod_total` | 9 | 217 | `divmod` |

`mul_one` and `mul_distrib_right` are the two the rest of the tree leans on hardest;
`right_nest` and `align` are `eisenstein`'s own rewriters, and `le_congr_left`,
`le_congr_right`, `le_trans` and `le_total` are what `order` and `total` exist for.

## Unused: 130 theorems nothing in the library calls

A theorem is unused here when no function in `crates/burhan/src`, outside its own definition,
`derived()` and `peano::report()`, calls its builder. That is 130 of 329. Almost all of them are
the library's claims: a law, or a statement about a program constant, that exists to be read
and to be checked by the matrix rather than to be used by the next proof. The rest are
helpers nobody calls, and those are the orphans the library should either use or stop
registering.

### Orphans: unused, and not a claim

`11` theorems. Each is classed `instance` or `structural` in `gates/matrix/unclaimed.tsv`:
an instance of a law that has its own cell, or a lemma about the shape of a proof. Nothing
calls them, and no matrix cell claims them.

| theorem | statement | `Thm::steps` | class | module |
| --- | --- | --- | --- | --- |
| `add3_rotate` | `forall a. forall b. forall c. ((a + b) + c) = ((b + c) + a)` | 73 | `structural` | `perm` |
| `add4_swap` | `forall a. forall b. forall c. forall d. ((a + b) + (c + d)) = ((a + c) + (b + d))` | 101 | `structural` | `perm` |
| `add_swap_last` | `forall a. forall b. forall c. ((a + b) + c) = ((a + c) + b)` | 80 | `structural` | `perm` |
| `mul_is_commutative` | `forall x1. forall x2. forall x3. forall x4. forall y1. forall y2. forall y3. forall y4. ((((((x1 * y1) + (x2 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((x1 * y2) + (x2 * y1)) + (x3 * y3)) + (x4 * y4))) = (((((y1 * x1) + (y2 * x2)) + (y3 * x4)) + (y4 * x3)) - ((((y1 * x2) + (y2 * x1)) + (y3 * x3)) + (y4 * x4))) and (((((((x1 * y3) + (x2 * y4)) + (x3 * y1)) + (x4 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((((x1 * y4) + (x2 * y3)) + (x3 * y2)) + (x4 * y1)) + (x3 * y3)) + (x4 * y4))) = (((((((y1 * x3) + (y2 * x4)) + (y3 * x1)) + (y4 * x2)) + (y3 * x4)) + (y4 * x3)) - ((((((y1 * x4) + (y2 * x3)) + (y3 * x2)) + (y4 * x1)) + (y3 * x3)) + (y4 * x4))))` | 795 | `instance` | `eisenstein_nt` |
| `omega_cubed` | `((((((0 * 0) + (1 * 0)) + (0 * 0)) + (1 * 1)) - ((((0 * 0) + (1 * 0)) + (0 * 1)) + (1 * 0))) = (1 - 0) and (((((((0 * 1) + (1 * 0)) + (0 * 0)) + (1 * 0)) + (0 * 0)) + (1 * 1)) - ((((((0 * 0) + (1 * 1)) + (0 * 0)) + (1 * 0)) + (0 * 1)) + (1 * 0))) = (0 - 0))` | 383 | `structural` | `eisenstein_nt` |
| `six_units_are_distinct` | `((((1 - 0) = (0 - 1) and (0 - 0) = (0 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and ((((1 - 0) = (0 - 1) and (0 - 0) = (0 - 1)) -> false) and ((((1 - 0) = (1 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and ((((0 - 1) = (0 - 1) and (0 - 0) = (0 - 1)) -> false) and ((((0 - 1) = (1 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 0) = (0 - 0) and (1 - 0) = (0 - 1)) -> false) and ((((0 - 0) = (0 - 1) and (1 - 0) = (0 - 1)) -> false) and ((((0 - 0) = (1 - 0) and (1 - 0) = (1 - 0)) -> false) and ((((0 - 0) = (0 - 1) and (0 - 1) = (0 - 1)) -> false) and ((((0 - 0) = (1 - 0) and (0 - 1) = (1 - 0)) -> false) and (((0 - 1) = (1 - 0) and (0 - 1) = (1 - 0)) -> false)))))))))))))))` | 284 | `instance` | `eisenstein_nt` |
| `sum8_perm` | `forall a. forall b. forall c. forall d. forall e. forall f. forall g. forall h. (((a + b) + (c + d)) + ((e + f) + (g + h))) = (((a + e) + (b + f)) + ((c + g) + (d + h)))` | 173 | `structural` | `perm` |
| `unit_minus_omega_squared` | `exists v1. exists v2. exists v3. exists v4. ((((((1 * v1) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((1 * v2) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (1 - 0) and (((((((1 * v3) + (0 * v4)) + (1 * v1)) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((((1 * v4) + (0 * v3)) + (1 * v2)) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (0 - 0))` | 405 | `instance` | `eisenstein_nt` |
| `unit_omega_squared` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (1 * v2)) + (0 * v4)) + (1 * v3)) - ((((0 * v2) + (1 * v1)) + (0 * v3)) + (1 * v4))) = (1 - 0) and (((((((0 * v3) + (1 * v4)) + (0 * v1)) + (1 * v2)) + (0 * v4)) + (1 * v3)) - ((((((0 * v4) + (1 * v3)) + (0 * v2)) + (1 * v1)) + (0 * v3)) + (1 * v4))) = (0 - 0))` | 387 | `instance` | `eisenstein_nt` |
| `z_mul_add` | `((((a1 + b1) * c1) + ((a2 + b2) * c2)) - (((a1 + b1) * c2) + ((a2 + b2) * c1))) = ((((a1 * c1) + (a2 * c2)) + ((b1 * c1) + (b2 * c2))) - (((a1 * c2) + (a2 * c1)) + ((b1 * c2) + (b2 * c1))))` | 327 | `structural` | `z` |
| `z_mul_assoc` | `(((((a * c) + (b * d)) * e) + (((a * d) + (b * c)) * f)) - ((((a * c) + (b * d)) * f) + (((a * d) + (b * c)) * e))) = (((a * ((c * e) + (d * f))) + (b * ((c * f) + (d * e)))) - ((a * ((c * f) + (d * e))) + (b * ((c * e) + (d * f)))))` | 2,119 | `instance` | `z` |

**The rule and its date.** A counter whose definition changes carries its definition and the date beside it, or the next reader compares two numbers that were never the same thing. This one is 98 unused at `f8b1a6bb`, 15 December 2026, by the rule in the paragraph above. The number before it was 156, under a looser rule that counted any mention of a builder as a call; that rule is not used, and the 156 is not quoted as a comparison. **A number that is retired stays written with its date.** A counter whose definition changes again leaves the old figure in place, dated, rather than deleting it: the date is what stops a retired number coming back later with nobody able to say where it came from.

### Unused claims: 119 final results nobody builds on

These are not orphans. Each is a law the module exists to state (`pending` in
`gates/matrix/unclaimed.tsv`: it should have a matrix cell and does not), a claim that
already has a cell, or an `applied` claim about a constant the program uses. They are listed
because a reader asking *what does the library actually claim* should not have to subtract
the `used by` column by hand.

| theorem | statement | `Thm::steps` | class | module |
| --- | --- | --- | --- | --- |
| `abs_exists` | `forall a. forall b. exists c. (a = (b + c) or b = (a + c))` | 192 | `pending` | `subtract` |
| `add_distinct` | `((a + S(0)) = (a + 0) -> false)` | 124 | `has a cell` | `peano` |
| `affine_adjugate_identity` | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. (((((((((a00_1 * a11_1) + (a00_2 * a11_2)) + ((a01_1 * a10_2) + (a01_2 * a10_1))) - (((a00_1 * a11_2) + (a00_2 * a11_1)) + ((a01_1 * a10_1) + (a01_2 * a10_2)))) = ((((a00_1 * a11_1) + (a00_2 * a11_2)) + ((a01_1 * a10_2) + (a01_2 * a10_1))) - (((a00_1 * a11_2) + (a00_2 * a11_1)) + ((a01_1 * a10_1) + (a01_2 * a10_2)))) and ((((a00_1 * a01_2) + (a00_2 * a01_1)) + ((a01_1 * a00_1) + (a01_2 * a00_2))) - (((a00_1 * a01_1) + (a00_2 * a01_2)) + ((a01_1 * a00_2) + (a01_2 * a00_1)))) = (0 - 0)) and ((((a10_1 * a11_1) + (a10_2 * a11_2)) + ((a11_1 * a10_2) + (a11_2 * a10_1))) - (((a10_1 * a11_2) + (a10_2 * a11_1)) + ((a11_1 * a10_1) + (a11_2 * a10_2)))) = (0 - 0)) and ((((a10_1 * a01_2) + (a10_2 * a01_1)) + ((a11_1 * a00_1) + (a11_2 * a00_2))) - (((a10_1 * a01_1) + (a10_2 * a01_2)) + ((a11_1 * a00_2) + (a11_2 * a00_1)))) = ((((a00_1 * a11_1) + (a00_2 * a11_2)) + ((a01_1 * a10_2) + (a01_2 * a10_1))) - (((a00_1 * a11_2) + (a00_2 * a11_1)) + ((a01_1 * a10_1) + (a01_2 * a10_2))))) and (at0_1 - at0_2) = (at0_1 - at0_2)) and (at1_1 - at1_2) = (at1_1 - at1_2))` | 1,368 | `has a cell` | `affine` |
| `affine_compose_is_associative` | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. forall b00_1. forall b00_2. forall b01_1. forall b01_2. forall b10_1. forall b10_2. forall b11_1. forall b11_2. forall bt0_1. forall bt0_2. forall bt1_1. forall bt1_2. forall c00_1. forall c00_2. forall c01_1. forall c01_2. forall c10_1. forall c10_2. forall c11_1. forall c11_2. forall ct0_1. forall ct0_2. forall ct1_1. forall ct1_2. ((((((((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c00_1) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c00_2)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c10_1) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c10_2))) - ((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c00_2) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c00_1)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c10_2) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c10_1)))) = ((((a00_1 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2)))) + (a00_2 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1))))) + ((a01_1 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2)))) + (a01_2 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))))) - (((a00_1 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1)))) + (a00_2 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2))))) + ((a01_1 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))) + (a01_2 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2))))))) and (((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c01_1) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c01_2)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c11_1) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c11_2))) - ((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c01_2) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c01_1)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c11_2) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c11_1)))) = ((((a00_1 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2)))) + (a00_2 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1))))) + ((a01_1 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))) + (a01_2 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))))) - (((a00_1 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1)))) + (a00_2 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2))))) + ((a01_1 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))) + (a01_2 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))))))) and (((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c00_1) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c00_2)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c10_1) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c10_2))) - ((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c00_2) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c00_1)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c10_2) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c10_1)))) = ((((a10_1 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2)))) + (a10_2 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1))))) + ((a11_1 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2)))) + (a11_2 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))))) - (((a10_1 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1)))) + (a10_2 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2))))) + ((a11_1 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))) + (a11_2 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2)))))))) and (((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c01_1) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c01_2)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c11_1) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c11_2))) - ((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c01_2) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c01_1)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c11_2) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c11_1)))) = ((((a10_1 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2)))) + (a10_2 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1))))) + ((a11_1 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))) + (a11_2 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))))) - (((a10_1 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1)))) + (a10_2 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2))))) + ((a11_1 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))) + (a11_2 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))))))) and ((((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * ct0_1) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * ct0_2)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * ct1_1) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * ct1_2))) + ((((a00_1 * bt0_1) + (a00_2 * bt0_2)) + ((a01_1 * bt1_1) + (a01_2 * bt1_2))) + at0_1)) - (((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * ct0_2) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * ct0_1)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * ct1_2) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * ct1_1))) + ((((a00_1 * bt0_2) + (a00_2 * bt0_1)) + ((a01_1 * bt1_2) + (a01_2 * bt1_1))) + at0_2))) = (((((a00_1 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1)) + (a00_2 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2))) + ((a01_1 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)) + (a01_2 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)))) + at0_1) - ((((a00_1 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2)) + (a00_2 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1))) + ((a01_1 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)) + (a01_2 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)))) + at0_2))) and ((((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * ct0_1) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * ct0_2)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * ct1_1) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * ct1_2))) + ((((a10_1 * bt0_1) + (a10_2 * bt0_2)) + ((a11_1 * bt1_1) + (a11_2 * bt1_2))) + at1_1)) - (((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * ct0_2) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * ct0_1)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * ct1_2) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * ct1_1))) + ((((a10_1 * bt0_2) + (a10_2 * bt0_1)) + ((a11_1 * bt1_2) + (a11_2 * bt1_1))) + at1_2))) = (((((a10_1 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1)) + (a10_2 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2))) + ((a11_1 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)) + (a11_2 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)))) + at1_1) - ((((a10_1 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2)) + (a10_2 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1))) + ((a11_1 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)) + (a11_2 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)))) + at1_2)))` | 162,709 | `has a cell` | `affine` |
| `affine_identity_is_neutral_on_the_left` | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. ((((((a00_1 - a00_2) = (a00_1 - a00_2) and (a01_1 - a01_2) = (a01_1 - a01_2)) and (a10_1 - a10_2) = (a10_1 - a10_2)) and (a11_1 - a11_2) = (a11_1 - a11_2)) and (at0_1 - at0_2) = (at0_1 - at0_2)) and (at1_1 - at1_2) = (at1_1 - at1_2))` | 29 | `has a cell` | `affine` |
| `affine_identity_is_neutral_on_the_right` | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. ((((((a00_1 - a00_2) = (a00_1 - a00_2) and (a01_1 - a01_2) = (a01_1 - a01_2)) and (a10_1 - a10_2) = (a10_1 - a10_2)) and (a11_1 - a11_2) = (a11_1 - a11_2)) and (at0_1 - at0_2) = (at0_1 - at0_2)) and (at1_1 - at1_2) = (at1_1 - at1_2))` | 29 | `has a cell` | `affine` |
| `aligned16_least` | `(A * 16) <= (w + 15) (witness d)` | 2 | `has a cell` | `divmod` |
| `aligned16_stride` | `w <= (A * 16) (witness u)` | 2 | `has a cell` | `divmod` |
| `case_beta` | `(n = (((d * d) + (d * b)) + (b * b)) -> ((b + N) <= (2 * a) (witness j3) -> ((d + a) = N -> (((a + b) + kt) = N -> exists k. ((3 * n) + k) = (N * N)))))` | 4,809 | `has a cell` | `triangle` |
| `case_omega` | `(n = (((e * e) + (e * a)) + (a * a)) -> ((a + N) <= (2 * b) (witness j3) -> ((e + b) = N -> (((a + b) + kt) = N -> exists k. ((3 * n) + k) = (N * N)))))` | 4,803 | `has a cell` | `triangle` |
| `case_zero` | `(n = ((kd * kd) + (a * b)) -> (((a + b) + k) = N -> ((2 * b) <= (a + N) (witness j2) -> ((2 * a) <= (b + N) (witness j1) -> (((b + kd) = a or (a + kd) = b) -> exists k. ((3 * n) + k) = (N * N))))))` | 8,447 | `has a cell` | `triangle` |
| `ceil_by_eight_exists` | `forall n. forall q. forall r. forall w. (n = q * S(7) + r and S(r) + w = S(7) -> exists c. exists u. exists d. (n <= (c * S(7)) (witness u) and (c * S(7)) <= (n + 7) (witness d)))` | 255 | `applied` | `divmod` |
| `ceil_costs_one` | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and (a + r) <= (a + 1) (witness w))` | 292 | `applied` | `divmod` |
| `ceil_two_costs_one` | `(c * 2) <= (a + 1) (witness d2)` | 2 | `has a cell` | `divmod` |
| `ceil_two_covers` | `a <= (c * 2) (witness u2)` | 2 | `has a cell` | `divmod` |
| `coeffs` | `((2 * x) + (3 * x)) = (5 * x)` | 219 | `pending` | `eisenstein` |
| `derivation_is_a_product_rule` | `((1 * y) + (x * 1)) = ((1 * y) + (x * 1))` | 1 | `pending` | `dual` |
| `derivation_is_additive` | `(1 + 1) = (1 + 1)` | 1 | `pending` | `dual` |
| `disc_is_preserved_by_the_rotation` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall q1. forall q2. forall x1. forall x2. forall y1. forall y2. ((((4 * (a1 * c2)) + (4 * (a2 * c1))) + ((b1 * b1) + (b2 * b2))) - (((4 * (a1 * c1)) + (4 * (a2 * c2))) + (2 * (b1 * b2)))) = ((((4 * (a1 * c2)) + (4 * (a2 * c1))) + ((b1 * b1) + (b2 * b2))) - (((4 * (a1 * c1)) + (4 * (a2 * c2))) + (2 * (b1 * b2))))` | 931 | `pending` | `gauss` |
| `disc_is_preserved_by_the_shear` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall q1. forall q2. forall x1. forall x2. forall y1. forall y2. (((((((2 * (a1 * q1)) + (2 * (a2 * q2))) + b1) * (((2 * (a1 * q1)) + (2 * (a2 * q2))) + b1)) + ((((2 * (a1 * q2)) + (2 * (a2 * q1))) + b2) * (((2 * (a1 * q2)) + (2 * (a2 * q1))) + b2))) + ((4 * (((((b1 * q1) + (b2 * q2)) + c1) + ((((a1 * q1) + (a2 * q2)) * q1) + (((a1 * q2) + (a2 * q1)) * q2))) * a2)) + (4 * (((((b1 * q2) + (b2 * q1)) + c2) + ((((a1 * q1) + (a2 * q2)) * q2) + (((a1 * q2) + (a2 * q1)) * q1))) * a1)))) - ((2 * ((((2 * (a1 * q1)) + (2 * (a2 * q2))) + b1) * (((2 * (a1 * q2)) + (2 * (a2 * q1))) + b2))) + ((4 * (((((b1 * q1) + (b2 * q2)) + c1) + ((((a1 * q1) + (a2 * q2)) * q1) + (((a1 * q2) + (a2 * q1)) * q2))) * a1)) + (4 * (((((b1 * q2) + (b2 * q1)) + c2) + ((((a1 * q1) + (a2 * q2)) * q2) + (((a1 * q2) + (a2 * q1)) * q1))) * a2))))) = ((((4 * (a1 * c2)) + (4 * (a2 * c1))) + ((b1 * b1) + (b2 * b2))) - (((4 * (a1 * c1)) + (4 * (a2 * c2))) + (2 * (b1 * b2))))` | 59,167 | `pending` | `gauss` |
| `distrib_right` | `((a + b) * c) = ((a * c) + (b * c))` | 214 | `has a cell` | `peano` |
| `divmod_bounds` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (q <= a (witness ((q * (r + w)) + r)) and S(r) <= S(m) (witness w)))` | 467 | `has a cell` | `divmod` |
| `divmod_congr_left` | `a2 = a * S(0) + 0 and S(0) + 0 = S(0)` | 197 | `has a cell` | `divmod` |
| `divmod_identity` | `forall a. a = a * S(0) + 0 and S(0) + 0 = S(0)` | 191 | `has a cell` | `divmod` |
| `euclidean_division` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (S(r) <= S(m) (witness w) and forall q2. forall r2. forall w2. (a = q2 * S(m) + r2 and S(r2) + w2 = S(m) -> (q2 = q and r2 = r))))` | 1,814 | `has a cell` | `divmod` |
| `even_or_odd` | `forall n. (exists k. n = (S(S(0)) * k) or exists k. n = ((S(S(0)) * k) + S(0)))` | 225 | `pending` | `parity` |
| `fold_triangle` | `forall a. forall b. forall x. forall y. forall N. forall kt. ((a + x) = N -> ((b + y) = N -> ((N + kt) = (a + b) -> ((x + y) + kt) = N)))` | 368 | `has a cell` | `triangle` |
| `four_a3_is_k_plus_three_x` | `((((((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2))) + (((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2)))) + ((((((((((((((u1 * u2) + (u1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (v1 * u2)) + (u1 * u2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (v1 * u2)) + (v1 * u2)) + (v1 * u2))) - (((((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2))) + (((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2)))) + ((((((((((u1 * v2) + (v1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (u1 * u2)) + (u1 * u2)) + (v1 * v2)) + (v1 * v2)) + (v1 * v2)))) = ((((2 * (u1 * u2)) + (2 * (u1 * u2))) + (4 * ((u1 * v2) + (v1 * u2)))) - (((2 * (v1 * v2)) + (2 * (v1 * v2))) + (4 * (v1 * v2))))` | 1,766 | `pending` | `eisenstein` |
| `four_b3_is_x_minus_k` | `((((((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2))) + (((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2)))) + ((((((((((u1 * v2) + (v1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (u1 * u2)) + (u1 * u2)) + (v1 * v2)) + (v1 * v2)) + (v1 * v2))) - (((((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2))) + (((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2)))) + ((((((((((((((u1 * u2) + (u1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (v1 * u2)) + (u1 * u2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (v1 * u2)) + (v1 * u2)) + (v1 * u2)))) = ((((2 * (u1 * u2)) + (2 * (u1 * u2))) + (4 * (v1 * v2))) - (((2 * (v1 * v2)) + (2 * (v1 * v2))) + (4 * ((u1 * v2) + (v1 * u2)))))` | 1,767 | `pending` | `eisenstein` |
| `four_units_are_distinct` | `((((1 - 0) = (0 - 1) and (0 - 0) = (0 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and (((0 - 0) = (0 - 0) and (1 - 0) = (0 - 1)) -> false))))))` | 113 | `pending` | `eisenstein_nt` |
| `fraction_transitive` | `forall n1. forall p1. forall n2. forall p2. forall n3. forall p3. ((n1 * S(p2)) = (n2 * S(p1)) -> ((n2 * S(p3)) = (n3 * S(p2)) -> (n1 * S(p3)) = (n3 * S(p1))))` | 1,210 | `pending` | `fraction` |
| `grassmann_basis_is_associative` | `(((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1 - 0) = (1 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)))` | 1,535 | `has a cell` | `grassmann` |
| `grassmann_blade_squares_to_zero` | `(((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)))` | 47 | `has a cell` | `grassmann` |
| `grassmann_blades_commute_with_the_koszul_sign` | `(((((((((((((((((((1 - 0) = (1 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)))` | 383 | `has a cell` | `grassmann` |
| `grassmann_dimension_is_two_to_the_n` | `2 ^ S(S(0)) = 4` | 5 | `has a cell` | `grassmann` |
| `grassmann_top_blade_squares_to_zero` | `((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))` | 23 | `has a cell` | `grassmann` |
| `irreducible_is_not_unit` | `forall x1. forall x2. forall x3. forall x4. (((exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)) -> false) and ((((x1 - x2) = (0 - 0) and (x3 - x4) = (0 - 0)) -> false) and forall p1. forall p2. forall p3. forall p4. forall q1. forall q2. forall q3. forall q4. (((((((p1 * q1) + (p2 * q2)) + (p3 * q4)) + (p4 * q3)) - ((((p1 * q2) + (p2 * q1)) + (p3 * q3)) + (p4 * q4))) = (x1 - x2) and (((((((p1 * q3) + (p2 * q4)) + (p3 * q1)) + (p4 * q2)) + (p3 * q4)) + (p4 * q3)) - ((((((p1 * q4) + (p2 * q3)) + (p3 * q2)) + (p4 * q1)) + (p3 * q3)) + (p4 * q4))) = (x3 - x4)) -> (exists v1. exists v2. exists v3. exists v4. ((((((p1 * v1) + (p2 * v2)) + (p3 * v4)) + (p4 * v3)) - ((((p1 * v2) + (p2 * v1)) + (p3 * v3)) + (p4 * v4))) = (1 - 0) and (((((((p1 * v3) + (p2 * v4)) + (p3 * v1)) + (p4 * v2)) + (p3 * v4)) + (p4 * v3)) - ((((((p1 * v4) + (p2 * v3)) + (p3 * v2)) + (p4 * v1)) + (p3 * v3)) + (p4 * v4))) = (0 - 0)) or exists v1. exists v2. exists v3. exists v4. ((((((q1 * v1) + (q2 * v2)) + (q3 * v4)) + (q4 * v3)) - ((((q1 * v2) + (q2 * v1)) + (q3 * v3)) + (q4 * v4))) = (1 - 0) and (((((((q1 * v3) + (q2 * v4)) + (q3 * v1)) + (q4 * v2)) + (q3 * v4)) + (q4 * v3)) - ((((((q1 * v4) + (q2 * v3)) + (q3 * v2)) + (q4 * v1)) + (q3 * v3)) + (q4 * v4))) = (0 - 0)))))) -> (exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)) -> false))` | 7 | `pending` | `eisenstein_nt` |
| `k_is_four_v_minus_two_u` | `((((((((((((((((u1 * u2) + (u1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (v1 * u2)) + (u1 * u2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (v1 * u2)) + (v1 * u2)) + (v1 * u2)) + (((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2)))) - (((((((((((u1 * v2) + (v1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (u1 * u2)) + (u1 * u2)) + (v1 * v2)) + (v1 * v2)) + (v1 * v2)) + (((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2))))) = (((4 * ((u1 * v2) + (v1 * u2))) + (2 * (v1 * v2))) - ((4 * (v1 * v2)) + (2 * (u1 * u2))))` | 1,694 | `pending` | `eisenstein` |
| `lattice_form_diagonal` | `forall are_1. forall are_2. forall aim_1. forall aim_2. ((((((are_1 * are_1) + (are_2 * are_2)) + ((are_1 * are_1) + (are_2 * are_2))) + ((are_1 * aim_2) + (are_2 * aim_1))) + ((((aim_1 * aim_1) + (aim_2 * aim_2)) + ((aim_1 * aim_1) + (aim_2 * aim_2))) + ((aim_1 * are_2) + (aim_2 * are_1)))) - (((((are_1 * are_2) + (are_2 * are_1)) + ((are_1 * are_2) + (are_2 * are_1))) + ((are_1 * aim_1) + (are_2 * aim_2))) + ((((aim_1 * aim_2) + (aim_2 * aim_1)) + ((aim_1 * aim_2) + (aim_2 * aim_1))) + ((aim_1 * are_1) + (aim_2 * are_2))))) = (((((are_1 * are_1) + (are_2 * are_2)) + (((are_1 * aim_2) + (are_2 * aim_1)) + ((aim_1 * aim_1) + (aim_2 * aim_2)))) + (((are_1 * are_1) + (are_2 * are_2)) + (((are_1 * aim_2) + (are_2 * aim_1)) + ((aim_1 * aim_1) + (aim_2 * aim_2))))) - ((((are_1 * are_2) + (are_2 * are_1)) + (((are_1 * aim_1) + (are_2 * aim_2)) + ((aim_1 * aim_2) + (aim_2 * aim_1)))) + (((are_1 * are_2) + (are_2 * are_1)) + (((are_1 * aim_1) + (are_2 * aim_2)) + ((aim_1 * aim_2) + (aim_2 * aim_1))))))` | 11,489 | `has a cell` | `lattice` |
| `lattice_form_is_norm_difference` | `forall are_1. forall are_2. forall aim_1. forall aim_2. forall bre_1. forall bre_2. forall bim_1. forall bim_2. ((((((are_1 * bre_1) + (are_2 * bre_2)) + ((are_1 * bre_1) + (are_2 * bre_2))) + ((are_1 * bim_2) + (are_2 * bim_1))) + ((((aim_1 * bim_1) + (aim_2 * bim_2)) + ((aim_1 * bim_1) + (aim_2 * bim_2))) + ((aim_1 * bre_2) + (aim_2 * bre_1)))) - (((((are_1 * bre_2) + (are_2 * bre_1)) + ((are_1 * bre_2) + (are_2 * bre_1))) + ((are_1 * bim_1) + (are_2 * bim_2))) + ((((aim_1 * bim_2) + (aim_2 * bim_1)) + ((aim_1 * bim_2) + (aim_2 * bim_1))) + ((aim_1 * bre_1) + (aim_2 * bre_2))))) = (((((((are_1 + bre_1) * (are_1 + bre_1)) + ((are_2 + bre_2) * (are_2 + bre_2))) + ((((are_1 + bre_1) * (aim_2 + bim_2)) + ((are_2 + bre_2) * (aim_1 + bim_1))) + (((aim_1 + bim_1) * (aim_1 + bim_1)) + ((aim_2 + bim_2) * (aim_2 + bim_2))))) + (((are_1 * are_2) + (are_2 * are_1)) + (((are_1 * aim_1) + (are_2 * aim_2)) + ((aim_1 * aim_2) + (aim_2 * aim_1))))) + (((bre_1 * bre_2) + (bre_2 * bre_1)) + (((bre_1 * bim_1) + (bre_2 * bim_2)) + ((bim_1 * bim_2) + (bim_2 * bim_1))))) - ((((((are_1 + bre_1) * (are_2 + bre_2)) + ((are_2 + bre_2) * (are_1 + bre_1))) + ((((are_1 + bre_1) * (aim_1 + bim_1)) + ((are_2 + bre_2) * (aim_2 + bim_2))) + (((aim_1 + bim_1) * (aim_2 + bim_2)) + ((aim_2 + bim_2) * (aim_1 + bim_1))))) + (((are_1 * are_1) + (are_2 * are_2)) + (((are_1 * aim_2) + (are_2 * aim_1)) + ((aim_1 * aim_1) + (aim_2 * aim_2))))) + (((bre_1 * bre_1) + (bre_2 * bre_2)) + (((bre_1 * bim_2) + (bre_2 * bim_1)) + ((bim_1 * bim_1) + (bim_2 * bim_2))))))` | 64,279 | `has a cell` | `lattice` |
| `lattice_form_one_omega` | `((((((1 * 0) + (0 * 0)) + ((1 * 0) + (0 * 0))) + ((1 * 0) + (0 * 1))) + ((((0 * 1) + (0 * 0)) + ((0 * 1) + (0 * 0))) + ((0 * 0) + (0 * 0)))) - (((((1 * 0) + (0 * 0)) + ((1 * 0) + (0 * 0))) + ((1 * 1) + (0 * 0))) + ((((0 * 0) + (0 * 1)) + ((0 * 0) + (0 * 1))) + ((0 * 0) + (0 * 0))))) = (0 - 1)` | 491 | `has a cell` | `lattice` |
| `lattice_norm_add` | `forall are_1. forall are_2. forall aim_1. forall aim_2. forall bre_1. forall bre_2. forall bim_1. forall bim_2. (((((are_1 + bre_1) * (are_1 + bre_1)) + ((are_2 + bre_2) * (are_2 + bre_2))) + ((((are_1 + bre_1) * (aim_2 + bim_2)) + ((are_2 + bre_2) * (aim_1 + bim_1))) + (((aim_1 + bim_1) * (aim_1 + bim_1)) + ((aim_2 + bim_2) * (aim_2 + bim_2))))) - ((((are_1 + bre_1) * (are_2 + bre_2)) + ((are_2 + bre_2) * (are_1 + bre_1))) + ((((are_1 + bre_1) * (aim_1 + bim_1)) + ((are_2 + bre_2) * (aim_2 + bim_2))) + (((aim_1 + bim_1) * (aim_2 + bim_2)) + ((aim_2 + bim_2) * (aim_1 + bim_1)))))) = ((((((are_1 * are_1) + (are_2 * are_2)) + (((are_1 * aim_2) + (are_2 * aim_1)) + ((aim_1 * aim_1) + (aim_2 * aim_2)))) + (((bre_1 * bre_1) + (bre_2 * bre_2)) + (((bre_1 * bim_2) + (bre_2 * bim_1)) + ((bim_1 * bim_1) + (bim_2 * bim_2))))) + (((((are_1 * bre_1) + (are_2 * bre_2)) + ((are_1 * bre_1) + (are_2 * bre_2))) + ((are_1 * bim_2) + (are_2 * bim_1))) + ((((aim_1 * bim_1) + (aim_2 * bim_2)) + ((aim_1 * bim_1) + (aim_2 * bim_2))) + ((aim_1 * bre_2) + (aim_2 * bre_1))))) - (((((are_1 * are_2) + (are_2 * are_1)) + (((are_1 * aim_1) + (are_2 * aim_2)) + ((aim_1 * aim_2) + (aim_2 * aim_1)))) + (((bre_1 * bre_2) + (bre_2 * bre_1)) + (((bre_1 * bim_1) + (bre_2 * bim_2)) + ((bim_1 * bim_2) + (bim_2 * bim_1))))) + (((((are_1 * bre_2) + (are_2 * bre_1)) + ((are_1 * bre_2) + (are_2 * bre_1))) + ((are_1 * bim_1) + (are_2 * bim_2))) + ((((aim_1 * bim_2) + (aim_2 * bim_1)) + ((aim_1 * bim_2) + (aim_2 * bim_1))) + ((aim_1 * bre_1) + (aim_2 * bre_2))))))` | 70,291 | `has a cell` | `lattice` |
| `lattice_norm_sub` | `forall are_1. forall are_2. forall aim_1. forall aim_2. forall bre_1. forall bre_2. forall bim_1. forall bim_2. (((((are_1 + bre_2) * (are_1 + bre_2)) + ((are_2 + bre_1) * (are_2 + bre_1))) + ((((are_1 + bre_2) * (aim_2 + bim_1)) + ((are_2 + bre_1) * (aim_1 + bim_2))) + (((aim_1 + bim_2) * (aim_1 + bim_2)) + ((aim_2 + bim_1) * (aim_2 + bim_1))))) - ((((are_1 + bre_2) * (are_2 + bre_1)) + ((are_2 + bre_1) * (are_1 + bre_2))) + ((((are_1 + bre_2) * (aim_1 + bim_2)) + ((are_2 + bre_1) * (aim_2 + bim_1))) + (((aim_1 + bim_2) * (aim_2 + bim_1)) + ((aim_2 + bim_1) * (aim_1 + bim_2)))))) = ((((((are_1 * are_1) + (are_2 * are_2)) + (((are_1 * aim_2) + (are_2 * aim_1)) + ((aim_1 * aim_1) + (aim_2 * aim_2)))) + (((bre_1 * bre_1) + (bre_2 * bre_2)) + (((bre_1 * bim_2) + (bre_2 * bim_1)) + ((bim_1 * bim_1) + (bim_2 * bim_2))))) + (((((are_1 * bre_2) + (are_2 * bre_1)) + ((are_1 * bre_2) + (are_2 * bre_1))) + ((are_1 * bim_1) + (are_2 * bim_2))) + ((((aim_1 * bim_2) + (aim_2 * bim_1)) + ((aim_1 * bim_2) + (aim_2 * bim_1))) + ((aim_1 * bre_1) + (aim_2 * bre_2))))) - (((((are_1 * are_2) + (are_2 * are_1)) + (((are_1 * aim_1) + (are_2 * aim_2)) + ((aim_1 * aim_2) + (aim_2 * aim_1)))) + (((bre_1 * bre_2) + (bre_2 * bre_1)) + (((bre_1 * bim_1) + (bre_2 * bim_2)) + ((bim_1 * bim_2) + (bim_2 * bim_1))))) + (((((are_1 * bre_1) + (are_2 * bre_2)) + ((are_1 * bre_1) + (are_2 * bre_2))) + ((are_1 * bim_2) + (are_2 * bim_1))) + ((((aim_1 * bim_1) + (aim_2 * bim_2)) + ((aim_1 * bim_1) + (aim_2 * bim_2))) + ((aim_1 * bre_2) + (aim_2 * bre_1))))))` | 70,293 | `has a cell` | `lattice` |
| `lattice_pythagoras` | `forall are_1. forall are_2. forall aim_1. forall aim_2. forall bre_1. forall bre_2. forall bim_1. forall bim_2. (((((((are_1 * bre_1) + (are_2 * bre_2)) + ((are_1 * bre_1) + (are_2 * bre_2))) + ((are_1 * bim_2) + (are_2 * bim_1))) + ((((aim_1 * bim_1) + (aim_2 * bim_2)) + ((aim_1 * bim_1) + (aim_2 * bim_2))) + ((aim_1 * bre_2) + (aim_2 * bre_1)))) = (((((are_1 * bre_2) + (are_2 * bre_1)) + ((are_1 * bre_2) + (are_2 * bre_1))) + ((are_1 * bim_1) + (are_2 * bim_2))) + ((((aim_1 * bim_2) + (aim_2 * bim_1)) + ((aim_1 * bim_2) + (aim_2 * bim_1))) + ((aim_1 * bre_1) + (aim_2 * bre_2)))) -> (((((are_1 + bre_1) * (are_1 + bre_1)) + ((are_2 + bre_2) * (are_2 + bre_2))) + ((((are_1 + bre_1) * (aim_2 + bim_2)) + ((are_2 + bre_2) * (aim_1 + bim_1))) + (((aim_1 + bim_1) * (aim_1 + bim_1)) + ((aim_2 + bim_2) * (aim_2 + bim_2))))) - ((((are_1 + bre_1) * (are_2 + bre_2)) + ((are_2 + bre_2) * (are_1 + bre_1))) + ((((are_1 + bre_1) * (aim_1 + bim_1)) + ((are_2 + bre_2) * (aim_2 + bim_2))) + (((aim_1 + bim_1) * (aim_2 + bim_2)) + ((aim_2 + bim_2) * (aim_1 + bim_1)))))) = (((((are_1 * are_1) + (are_2 * are_2)) + (((are_1 * aim_2) + (are_2 * aim_1)) + ((aim_1 * aim_1) + (aim_2 * aim_2)))) + (((bre_1 * bre_1) + (bre_2 * bre_2)) + (((bre_1 * bim_2) + (bre_2 * bim_1)) + ((bim_1 * bim_1) + (bim_2 * bim_2))))) - ((((are_1 * are_2) + (are_2 * are_1)) + (((are_1 * aim_1) + (are_2 * aim_2)) + ((aim_1 * aim_2) + (aim_2 * aim_1)))) + (((bre_1 * bre_2) + (bre_2 * bre_1)) + (((bre_1 * bim_1) + (bre_2 * bim_2)) + ((bim_1 * bim_2) + (bim_2 * bim_1))))))) and ((((((are_1 + bre_1) * (are_1 + bre_1)) + ((are_2 + bre_2) * (are_2 + bre_2))) + ((((are_1 + bre_1) * (aim_2 + bim_2)) + ((are_2 + bre_2) * (aim_1 + bim_1))) + (((aim_1 + bim_1) * (aim_1 + bim_1)) + ((aim_2 + bim_2) * (aim_2 + bim_2))))) - ((((are_1 + bre_1) * (are_2 + bre_2)) + ((are_2 + bre_2) * (are_1 + bre_1))) + ((((are_1 + bre_1) * (aim_1 + bim_1)) + ((are_2 + bre_2) * (aim_2 + bim_2))) + (((aim_1 + bim_1) * (aim_2 + bim_2)) + ((aim_2 + bim_2) * (aim_1 + bim_1)))))) = (((((are_1 * are_1) + (are_2 * are_2)) + (((are_1 * aim_2) + (are_2 * aim_1)) + ((aim_1 * aim_1) + (aim_2 * aim_2)))) + (((bre_1 * bre_1) + (bre_2 * bre_2)) + (((bre_1 * bim_2) + (bre_2 * bim_1)) + ((bim_1 * bim_1) + (bim_2 * bim_2))))) - ((((are_1 * are_2) + (are_2 * are_1)) + (((are_1 * aim_1) + (are_2 * aim_2)) + ((aim_1 * aim_2) + (aim_2 * aim_1)))) + (((bre_1 * bre_2) + (bre_2 * bre_1)) + (((bre_1 * bim_1) + (bre_2 * bim_2)) + ((bim_1 * bim_2) + (bim_2 * bim_1)))))) -> (((((are_1 * bre_1) + (are_2 * bre_2)) + ((are_1 * bre_1) + (are_2 * bre_2))) + ((are_1 * bim_2) + (are_2 * bim_1))) + ((((aim_1 * bim_1) + (aim_2 * bim_2)) + ((aim_1 * bim_1) + (aim_2 * bim_2))) + ((aim_1 * bre_2) + (aim_2 * bre_1)))) = (((((are_1 * bre_2) + (are_2 * bre_1)) + ((are_1 * bre_2) + (are_2 * bre_1))) + ((are_1 * bim_1) + (are_2 * bim_2))) + ((((aim_1 * bim_2) + (aim_2 * bim_1)) + ((aim_1 * bim_2) + (aim_2 * bim_1))) + ((aim_1 * bre_1) + (aim_2 * bre_2))))))` | 70,509 | `has a cell` | `lattice` |
| `luma_fits_budget` | `(pictures * (w * h)) <= budget (witness ((pictures * (2 * ((qw + rw) * (qh + rh)))) + rest))` | 143 | `applied` | `divmod` |
| `mask_is_the_fields_top` | `(255 + 1) = 256` | 1 | `applied` | `pow` |
| `max_exists` | `forall a. forall b. exists c. ((c = b and exists k. (a + k) = b) or (c = a and exists k. (b + k) = a))` | 190 | `pending` | `subtract` |
| `merge` | `(x + y) = (x + y)` | 1 | `has a cell` | `eisenstein` |
| `metric_multiplication_is_multiplicative` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. (((((((a1 * c1) + (a2 * c2)) + ((b1 * d2) + (b2 * d1))) - (((a1 * c2) + (a2 * c1)) + ((b1 * d1) + (b2 * d2)))) = ((((a1 * c1) + (a2 * c2)) + ((b2 * d1) + (b1 * d2))) - (((a1 * c2) + (a2 * c1)) + ((b2 * d2) + (b1 * d1)))) and (((((a1 * d2) + (a2 * d1)) + ((b1 * c2) + (b2 * c1))) + ((b1 * d1) + (b2 * d2))) - ((((a1 * d1) + (a2 * d2)) + ((b1 * c1) + (b2 * c2))) + ((b1 * d2) + (b2 * d1)))) = ((((a1 * d2) + (a2 * d1)) + ((b2 * (c1 + d2)) + (b1 * (c2 + d1)))) - (((a1 * d1) + (a2 * d2)) + ((b2 * (c2 + d1)) + (b1 * (c1 + d2)))))) and (((((a1 * d1) + (a2 * d2)) + ((b1 * c1) + (b2 * c2))) + ((b1 * d2) + (b2 * d1))) - ((((a1 * d2) + (a2 * d1)) + ((b1 * c2) + (b2 * c1))) + ((b1 * d1) + (b2 * d2)))) = ((((b1 * c1) + (b2 * c2)) + (((a1 + b2) * d1) + ((a2 + b1) * d2))) - (((b1 * c2) + (b2 * c1)) + (((a1 + b2) * d2) + ((a2 + b1) * d1))))) and (((((a1 * c1) + (a2 * c2)) + ((b1 * d2) + (b2 * d1))) + ((((a1 * d2) + (a2 * d1)) + ((b1 * c2) + (b2 * c1))) + ((b1 * d1) + (b2 * d2)))) - ((((a1 * c2) + (a2 * c1)) + ((b1 * d1) + (b2 * d2))) + ((((a1 * d1) + (a2 * d2)) + ((b1 * c1) + (b2 * c2))) + ((b1 * d2) + (b2 * d1))))) = ((((b1 * d2) + (b2 * d1)) + (((a1 + b2) * (c1 + d2)) + ((a2 + b1) * (c2 + d1)))) - (((b1 * d1) + (b2 * d2)) + (((a1 + b2) * (c2 + d1)) + ((a2 + b1) * (c1 + d2))))))` | 10,045 | `has a cell` | `metric` |
| `metric_norm_is_the_determinant` | `forall a1. forall a2. forall b1. forall b2. ((((a1 * (a1 + b2)) + (a2 * (a2 + b1))) + ((b2 * b2) + (b1 * b1))) - (((a1 * (a2 + b1)) + (a2 * (a1 + b2))) + ((b2 * b1) + (b1 * b2)))) = ((((a1 * a1) + (a2 * a2)) + (((b1 * b1) + (b2 * b2)) + ((a1 * b2) + (a2 * b1)))) - (((a1 * a2) + (a2 * a1)) + (((b1 * b2) + (b2 * b1)) + ((a1 * b1) + (a2 * b2)))))` | 2,311 | `has a cell` | `metric` |
| `metric_pair_add_zero` | `forall a. forall b. ((a + 0) - (b + 0)) = (a - b)` | 23 | `has a cell` | `metric` |
| `metric_split_doubling` | `forall p. forall q. forall r. forall s. forall m. forall n. ((((p + r) + m) + ((p + r) + n)) - (((q + s) + n) + ((q + s) + m))) = (((p + p) + (r + r)) - ((q + q) + (s + s)))` | 354 | `has a cell` | `metric` |
| `metric_wedge_bilinear` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. forall e1. forall e2. forall f1. forall f2. (((a1 * d1) + ((a1 * f1) + ((a2 * d2) + ((a2 * f2) + ((b1 * c2) + ((b1 * e2) + ((b2 * c1) + (b2 * e1)))))))) - ((a1 * d2) + ((a1 * f2) + ((a2 * d1) + ((a2 * f1) + ((b1 * c1) + ((b1 * e1) + ((b2 * c2) + (b2 * e2))))))))) = (((a1 * d1) + ((a2 * d2) + ((b1 * c2) + ((b2 * c1) + ((a1 * f1) + ((a2 * f2) + ((b1 * e2) + (b2 * e1)))))))) - ((a1 * d2) + ((a2 * d1) + ((b1 * c1) + ((b2 * c2) + ((a1 * f2) + ((a2 * f1) + ((b1 * e1) + (b2 * e2)))))))))` | 431 | `has a cell` | `metric` |
| `metric_wedge_is_antisymmetric` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. ((((a1 * d1) + (a2 * d2)) + ((b1 * c2) + (b2 * c1))) - (((a1 * d2) + (a2 * d1)) + ((b1 * c1) + (b2 * c2)))) = ((((c1 * b2) + (c2 * b1)) + ((d1 * a1) + (d2 * a2))) - (((c1 * b1) + (c2 * b2)) + ((d1 * a2) + (d2 * a1))))` | 412 | `has a cell` | `metric` |
| `min_exists` | `forall a. forall b. exists c. ((c = a and exists k. (a + k) = b) or (c = b and exists k. (b + k) = a))` | 190 | `pending` | `subtract` |
| `mirror_identity` | `((((((a1 * (a1 + b2)) + (a2 * (a2 + b1))) + (b1 * b1)) + (b2 * b2)) - ((((a1 * (a2 + b1)) + (a2 * (a1 + b2))) + (b1 * b2)) + (b2 * b1))) = ((((a1 * a1) + (a2 * a2)) + (((b1 * b1) + (b2 * b2)) + ((a1 * b2) + (a2 * b1)))) - (((a1 * a2) + (a2 * a1)) + (((b1 * b2) + (b2 * b1)) + ((a1 * b1) + (a2 * b2))))) and (((((((a1 * b2) + (a2 * b1)) + (b1 * (a1 + b2))) + (b2 * (a2 + b1))) + (b1 * b1)) + (b2 * b2)) - ((((((a1 * b1) + (a2 * b2)) + (b1 * (a2 + b1))) + (b2 * (a1 + b2))) + (b1 * b2)) + (b2 * b1))) = (0 - 0))` | 1,629 | `pending` | `eisenstein` |
| `mul_distinct` | `forall a. forall b. forall m. ((a = b -> false) -> ((a * S(m)) = (b * S(m)) -> false))` | 674 | `has a cell` | `peano` |
| `mul_injective` | `forall a. forall b. forall m. ((S(m) * a) = (S(m) * b) -> a = b)` | 678 | `has a cell` | `peano` |
| `no_zero_factor` | `forall k. forall j. ((j * S(k)) = 0 -> j = 0)` | 20 | `has a cell` | `peano` |
| `norm_mul_at_unconditional` | `exists k. (((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) = ((k * k) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c)))))` | 17,789 | `pending` | `eisenstein` |
| `norm_mul_imag` | `(((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * ((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2))) = ((((((((((((a1 * d1) * (a1 * d2)) + ((a2 * d2) * (a1 * d2))) + ((b1 * c1) * (a1 * d2))) + ((b2 * c2) * (a1 * d2))) + ((b1 * d2) * (a1 * d2))) + ((b2 * d1) * (a1 * d2))) + (((((((a1 * d1) * (a2 * d1)) + ((a2 * d2) * (a2 * d1))) + ((b1 * c1) * (a2 * d1))) + ((b2 * c2) * (a2 * d1))) + ((b1 * d2) * (a2 * d1))) + ((b2 * d1) * (a2 * d1)))) + (((((((a1 * d1) * (b1 * c2)) + ((a2 * d2) * (b1 * c2))) + ((b1 * c1) * (b1 * c2))) + ((b2 * c2) * (b1 * c2))) + ((b1 * d2) * (b1 * c2))) + ((b2 * d1) * (b1 * c2)))) + (((((((a1 * d1) * (b2 * c1)) + ((a2 * d2) * (b2 * c1))) + ((b1 * c1) * (b2 * c1))) + ((b2 * c2) * (b2 * c1))) + ((b1 * d2) * (b2 * c1))) + ((b2 * d1) * (b2 * c1)))) + (((((((a1 * d1) * (b1 * d1)) + ((a2 * d2) * (b1 * d1))) + ((b1 * c1) * (b1 * d1))) + ((b2 * c2) * (b1 * d1))) + ((b1 * d2) * (b1 * d1))) + ((b2 * d1) * (b1 * d1)))) + (((((((a1 * d1) * (b2 * d2)) + ((a2 * d2) * (b2 * d2))) + ((b1 * c1) * (b2 * d2))) + ((b2 * c2) * (b2 * d2))) + ((b1 * d2) * (b2 * d2))) + ((b2 * d1) * (b2 * d2))))` | 683 | `pending` | `eisenstein` |
| `norm_mul_is_multiplicative` | `forall a. forall b. forall c. forall d. ((((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((a * c) + (0 * 0)) + (b * 0)) + (0 * d))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)))) + (((((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d))) + (((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0)))) + ((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)))))) - (((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((a * 0) + (0 * c)) + (b * d)) + (0 * 0))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)))) + (((((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0))) + (((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)))) + ((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0))))))) = ((((((a * a) + (0 * 0)) + (((b * b) + (0 * 0)) + ((a * 0) + (0 * b)))) * (((c * c) + (0 * 0)) + (((d * d) + (0 * 0)) + ((c * 0) + (0 * d))))) + ((((a * 0) + (0 * a)) + (((b * 0) + (0 * b)) + ((a * b) + (0 * 0)))) * (((c * 0) + (0 * c)) + (((d * 0) + (0 * d)) + ((c * d) + (0 * 0)))))) - (((((a * a) + (0 * 0)) + (((b * b) + (0 * 0)) + ((a * 0) + (0 * b)))) * (((c * 0) + (0 * c)) + (((d * 0) + (0 * d)) + ((c * d) + (0 * 0))))) + ((((a * 0) + (0 * a)) + (((b * 0) + (0 * b)) + ((a * b) + (0 * 0)))) * (((c * c) + (0 * 0)) + (((d * d) + (0 * 0)) + ((c * 0) + (0 * d)))))))` | 30,412 | `pending` | `eisenstein` |
| `norm_mul_real` | `(((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * ((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2))) = ((((((((a1 * c1) * (a1 * c2)) + ((a2 * c2) * (a1 * c2))) + ((b1 * d2) * (a1 * c2))) + ((b2 * d1) * (a1 * c2))) + (((((a1 * c1) * (a2 * c1)) + ((a2 * c2) * (a2 * c1))) + ((b1 * d2) * (a2 * c1))) + ((b2 * d1) * (a2 * c1)))) + (((((a1 * c1) * (b1 * d1)) + ((a2 * c2) * (b1 * d1))) + ((b1 * d2) * (b1 * d1))) + ((b2 * d1) * (b1 * d1)))) + (((((a1 * c1) * (b2 * d2)) + ((a2 * c2) * (b2 * d2))) + ((b1 * d2) * (b2 * d2))) + ((b2 * d1) * (b2 * d2))))` | 401 | `pending` | `eisenstein` |
| `norm_mul_z` | `((((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) - 0) = (((((a * c) * (a * c)) + ((3 * (b * d)) * (3 * (b * d)))) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c))))) - (((a * c) * (3 * (b * d))) + ((3 * (b * d)) * (a * c))))` | 7,638 | `pending` | `eisenstein` |
| `one_minus_omega_squared_divides_three` | `exists w1. exists w2. exists w3. exists w4. ((((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w1) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w2)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w4)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w3)) - ((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w2) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w1)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w3)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w4))) = (3 - 0) and (((((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w3) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w4)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w1)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w2)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w4)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w3)) - ((((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w4) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w3)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w2)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w1)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w3)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w4))) = (0 - 0))` | 2,672 | `pending` | `eisenstein_nt` |
| `picture_fits_budget` | `(384 * (A * B)) <= budget (witness (((384 * (A * B)) * kp) + kp2))` | 256 | `applied` | `divmod` |
| `pow_associative` | `forall a. forall m. forall b. forall n. forall c. (a ^ m = b -> (b ^ n = c -> a ^ (m * n) = c))` | 556 | `has a cell` | `peano` |
| `pow_identity` | `a ^ S(0) = a` | 172 | `has a cell` | `pow` |
| `pow_total` | `forall a. forall b. exists c. a ^ b = c` | 10 | `has a cell` | `peano` |
| `power_rule_three` | `((((1 * x) + (x * 1)) * x) + ((x * x) * 1)) = (3 * (x * x))` | 697 | `has a cell` | `dual` |
| `power_rule_two` | `((1 * x) + (x * 1)) = (2 * x)` | 383 | `has a cell` | `dual` |
| `prime_is_not_unit` | `forall x1. forall x2. forall x3. forall x4. (((exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)) -> false) and ((((x1 - x2) = (0 - 0) and (x3 - x4) = (0 - 0)) -> false) and forall p1. forall p2. forall p3. forall p4. forall q1. forall q2. forall q3. forall q4. (exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((p1 * q1) + (p2 * q2)) + (p3 * q4)) + (p4 * q3)) - ((((p1 * q2) + (p2 * q1)) + (p3 * q3)) + (p4 * q4))) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((((p1 * q3) + (p2 * q4)) + (p3 * q1)) + (p4 * q2)) + (p3 * q4)) + (p4 * q3)) - ((((((p1 * q4) + (p2 * q3)) + (p3 * q2)) + (p4 * q1)) + (p3 * q3)) + (p4 * q4)))) -> (exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (p1 - p2) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (p3 - p4)) or exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (q1 - q2) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (q3 - q4)))))) -> (exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)) -> false))` | 7 | `pending` | `eisenstein_nt` |
| `prove_binary_xml_attribute_count_is_exact` | `w = 0 * 65536 + w and S(w) + k = 65536` | 14 | `has a cell` | `machine` |
| `prove_binary_xml_document_is_exact` | `w = 0 * 4294967296 + w and S(w) + k = 4294967296` | 14 | `has a cell` | `machine` |
| `prove_binary_xml_length_is_exact` | `w = 0 * 32768 + w and S(w) + k = 32768` | 14 | `has a cell` | `machine` |
| `prove_codepage_index_is_exact` | `w = 0 * 256 + w and S(w) + k = 256` | 14 | `has a cell` | `machine` |
| `prove_gif_side_is_exact` | `w = 0 * 65536 + w and S(w) + k = 65536` | 14 | `has a cell` | `machine` |
| `prove_pdf_revision_is_exact` | `w = 0 * 256 + w and S(w) + k = 256` | 14 | `has a cell` | `machine` |
| `prove_u16_field_is_exact` | `w = 0 * 65536 + w and S(w) + k = 65536` | 14 | `has a cell` | `machine` |
| `prove_u32_field_is_exact` | `w = 0 * 4294967296 + w and S(w) + k = 4294967296` | 14 | `has a cell` | `machine` |
| `prove_zip_entry_count_is_exact` | `w = 0 * 65536 + w and S(w) + (k + 45535) = 65536` | 53 | `has a cell` | `machine` |
| `prove_zip_length_is_exact` | `w = 0 * 4294967296 + w and S(w) + k = 4294967296` | 14 | `has a cell` | `machine` |
| `pull_factor` | `(2 * (3 * (x * y))) = (6 * (x * y))` | 290 | `pending` | `eisenstein` |
| `quadratic_form_zero` | `forall y. forall x. (((x * x) + (y * y)) = (x * y) -> (x = 0 and y = 0))` | 938 | `pending` | `eisenstein` |
| `quotient_le_dividend` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (q * S(m)) <= a (witness r))` | 238 | `has a cell` | `divmod` |
| `rational_mul_is_coordinatewise` | `forall p. forall x1. forall x2. forall x3. forall x4. ((((((p * x1) + (0 * x2)) + (0 * x4)) + (0 * x3)) - ((((p * x2) + (0 * x1)) + (0 * x3)) + (0 * x4))) = ((p * x1) - (p * x2)) and (((((((p * x3) + (0 * x4)) + (0 * x1)) + (0 * x2)) + (0 * x4)) + (0 * x3)) - ((((((p * x4) + (0 * x3)) + (0 * x2)) + (0 * x1)) + (0 * x3)) + (0 * x4))) = ((p * x3) - (p * x4)))` | 352 | `has a cell` | `eisenstein_nt` |
| `remainder_le_divisor` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and S(r) <= S(m) (witness w))` | 233 | `has a cell` | `divmod` |
| `remainder_le_one` | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and r <= 1 (witness w))` | 258 | `applied` | `divmod` |
| `remainder_under_two` | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and S(r) <= 2 (witness w))` | 251 | `has a cell` | `divmod` |
| `repeated_add` | `(4 * x) = (x + (x + (x + x)))` | 45 | `has a cell` | `peano` |
| `residue_numerator_sharp_third` | `forall x. forall y. forall x2. forall y2. forall m. exists a. exists qx_pos. exists qx_neg. exists b. exists qy_pos. exists qy_neg. exists cx. exists cy. exists u. exists v. exists w. exists z. exists n. ((x + (qx_neg * S(m))) = ((y + (qx_pos * S(m))) + a) and ((x2 + (qy_neg * S(m))) = ((y2 + (qy_pos * S(m))) + b) and (((cx = 0 or cx = 1) and (cy = 0 or cy = 1)) and (((x + (qx_neg * S(m))) - (y + ((qx_pos + cx) * S(m)))) = (u - v) and (((x2 + (qy_neg * S(m))) - (y2 + ((qy_pos + cy) * S(m)))) = (w - z) and ((n + (((2 * (u * v)) + ((u * w) + (v * z))) + (2 * (w * z)))) = ((((u * u) + (v * v)) + ((w * w) + (z * z))) + ((u * z) + (v * w))) and exists kz. ((3 * n) + kz) = (S(m) * S(m))))))))` | 45,803 | `has a cell` | `eisenstein` |
| `shear_inverse_b` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall q1. forall q2. forall x1. forall x2. forall y1. forall y2. (((((2 * (a1 * q1)) + (2 * (a2 * q2))) + b1) + ((2 * (a1 * q2)) + (2 * (a2 * q1)))) - ((((2 * (a1 * q2)) + (2 * (a2 * q1))) + b2) + ((2 * (a1 * q1)) + (2 * (a2 * q2))))) = (b1 - b2)` | 775 | `pending` | `gauss` |
| `shear_inverse_c` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall q1. forall q2. forall x1. forall x2. forall y1. forall y2. (((((((b1 * q1) + (b2 * q2)) + c1) + ((((a1 * q1) + (a2 * q2)) * q1) + (((a1 * q2) + (a2 * q1)) * q2))) + (((((2 * (a1 * q1)) + (2 * (a2 * q2))) + b1) * q2) + ((((2 * (a1 * q2)) + (2 * (a2 * q1))) + b2) * q1))) + ((((a1 * q1) + (a2 * q2)) * q1) + (((a1 * q2) + (a2 * q1)) * q2))) - ((((((b1 * q2) + (b2 * q1)) + c2) + ((((a1 * q1) + (a2 * q2)) * q2) + (((a1 * q2) + (a2 * q1)) * q1))) + (((((2 * (a1 * q1)) + (2 * (a2 * q2))) + b1) * q1) + ((((2 * (a1 * q2)) + (2 * (a2 * q1))) + b2) * q2))) + ((((a1 * q1) + (a2 * q2)) * q2) + (((a1 * q2) + (a2 * q1)) * q1)))) = (c1 - c2)` | 10,924 | `pending` | `gauss` |
| `shear_inverse_one_pulls_a_witness` | `forall y2. forall y1. forall x2. forall x1. ((((((x1 + y2) * (x1 + y2)) + ((x2 + y1) * (x2 + y1))) + ((3 * ((x1 + y2) * y1)) + (3 * ((x2 + y1) * y2)))) + ((3 * (y1 * y1)) + (3 * (y2 * y2)))) - ((((3 * ((x1 + y2) * y2)) + (3 * ((x2 + y1) * y1))) + (2 * ((x1 + y2) * (x2 + y1)))) + (6 * (y1 * y2)))) = (((((((2 * x1) + (3 * x2)) * y2) + (((3 * x1) + (2 * x2)) * y1)) + ((x1 * x1) + (x2 * x2))) + ((((3 * y1) + (4 * y2)) * y2) + (((4 * y1) + (3 * y2)) * y1))) - ((((((2 * x1) + (3 * x2)) * y1) + (((3 * x1) + (2 * x2)) * y2)) + (2 * (x1 * x2))) + ((((3 * y1) + (4 * y2)) * y1) + (((4 * y1) + (3 * y2)) * y2))))` | 8,723 | `pending` | `gauss` |
| `shear_one_pulls_a_witness` | `forall y2. forall y1. forall x2. forall x1. ((((((x1 + y1) * (x1 + y1)) + ((x2 + y2) * (x2 + y2))) + (((x1 + y1) * y1) + ((x2 + y2) * y2))) + ((y1 * y1) + (y2 * y2))) - (((((x1 + y1) * y2) + ((x2 + y2) * y1)) + (2 * ((x1 + y1) * (x2 + y2)))) + (2 * (y1 * y2)))) = (((((3 * (x1 * y1)) + (3 * (x2 * y2))) + ((x1 * x1) + (x2 * x2))) + ((3 * (y1 * y1)) + (3 * (y2 * y2)))) - ((((3 * (x1 * y2)) + (3 * (x2 * y1))) + (2 * (x1 * x2))) + (6 * (y1 * y2))))` | 4,397 | `pending` | `gauss` |
| `shear_two_pulls_a_witness` | `forall y2. forall y1. forall x2. forall x1. ((((((x1 + (2 * y1)) * (x1 + (2 * y1))) + ((x2 + (2 * y2)) * (x2 + (2 * y2)))) + (((x1 + (2 * y1)) * y1) + ((x2 + (2 * y2)) * y2))) + ((y1 * y1) + (y2 * y2))) - (((((x1 + (2 * y1)) * y2) + ((x2 + (2 * y2)) * y1)) + (2 * ((x1 + (2 * y1)) * (x2 + (2 * y2))))) + (2 * (y1 * y2)))) = (((((5 * (x1 * y1)) + (5 * (x2 * y2))) + ((x1 * x1) + (x2 * x2))) + ((7 * (y1 * y1)) + (7 * (y2 * y2)))) - ((((5 * (x1 * y2)) + (5 * (x2 * y1))) + (2 * (x1 * x2))) + (14 * (y1 * y2))))` | 9,205 | `pending` | `gauss` |
| `shift_entry_is_a_bit` | `2 ^ S(S(S(S(S(S(S(S(S(0))))))))) = 512` | 19 | `applied` | `pow` |
| `square_corner` | `forall a. forall b. forall x. forall y. forall N. ((a + x) = N -> ((b + y) = N -> exists corner_x. exists corner_y. exists xr_pos. exists xr_neg. exists yi_pos. exists yi_neg. exists chosen_norm. (((corner_x = 0 or corner_x = 1) and (corner_y = 0 or corner_y = 1)) and ((a - (N * corner_x)) = (xr_pos - xr_neg) and ((b - (N * corner_y)) = (yi_pos - yi_neg) and ((chosen_norm + (((2 * (xr_pos * xr_neg)) + ((xr_pos * yi_pos) + (xr_neg * yi_neg))) + (2 * (yi_pos * yi_neg)))) = ((((xr_pos * xr_pos) + (xr_neg * xr_neg)) + ((yi_pos * yi_pos) + (yi_neg * yi_neg))) + ((xr_pos * yi_neg) + (xr_neg * yi_pos))) and exists kz. ((3 * chosen_norm) + kz) = (N * N)))))))` | 41,277 | `has a cell` | `triangle` |
| `square_of_pair` | `((((q + k) + q) * ((q + k) + q)) - (4 * ((q + k) * q))) = ((k * k) - 0)` | 504 | `pending` | `eisenstein` |
| `sub_exists` | `forall a. forall b. forall k. ((b + k) = a -> exists c. a = (b + c))` | 7 | `pending` | `subtract` |
| `sub_self` | `forall a. a = (a + 0)` | 9 | `pending` | `subtract` |
| `sub_unique` | `forall a. forall b. forall c. forall c2. (a = (b + c) -> (a = (b + c2) -> c = c2))` | 131 | `pending` | `subtract` |
| `sub_zero` | `forall a. a = (0 + a)` | 3 | `pending` | `subtract` |
| `three_four_five_is_a_pythagorean_triple` | `(9 + 16) = (5 * 5)` | 4 | `pending` | `trig` |
| `three_is_one_plus_omega_times_one_minus_omega_squared` | `((3 - 0) = (((((1 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0))) + (0 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)))) + (1 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)))) + (0 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) - ((((1 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1))) + (0 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)))) + (1 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) + (0 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1))))) and (0 - 0) = (((((((1 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0))) + (0 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)))) + (1 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)))) + (0 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)))) + (1 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)))) + (0 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) - ((((((1 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1))) + (0 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) + (1 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)))) + (0 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)))) + (1 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) + (0 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1))))))` | 2,441 | `pending` | `eisenstein_nt` |
| `three_products_are_an_algorithm` | `exists pp1. exists pn1. exists qp1. exists qn1. exists rp1. exists rn1. exists sp1. exists sn1. exists ca1. exists cb1. exists cc1. exists cd1. exists pp2. exists pn2. exists qp2. exists qn2. exists rp2. exists rn2. exists sp2. exists sn2. exists ca2. exists cb2. exists cc2. exists cd2. exists pp3. exists pn3. exists qp3. exists qn3. exists rp3. exists rn3. exists sp3. exists sn3. exists ca3. exists cb3. exists cc3. exists cd3. forall x1. forall x2. forall x3. forall x4. forall y1. forall y2. forall y3. forall y4. ((((((x1 * y1) + (x2 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((x1 * y2) + (x2 * y1)) + (x3 * y3)) + (x4 * y4))) = ((((((((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3))))) * ca1) + ((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4))))) * cb1)) + (0 * cd1)) + (0 * cc1)) + (((((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3))))) * ca2) + ((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4))))) * cb2)) + (0 * cd2)) + (0 * cc2))) + (((((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3))))) * ca3) + ((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4))))) * cb3)) + (0 * cd3)) + (0 * cc3))) - (((((((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3))))) * cb1) + ((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4))))) * ca1)) + (0 * cc1)) + (0 * cd1)) + (((((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3))))) * cb2) + ((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4))))) * ca2)) + (0 * cc2)) + (0 * cd2))) + (((((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3))))) * cb3) + ((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4))))) * ca3)) + (0 * cc3)) + (0 * cd3)))) and (((((((x1 * y3) + (x2 * y4)) + (x3 * y1)) + (x4 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((((x1 * y4) + (x2 * y3)) + (x3 * y2)) + (x4 * y1)) + (x3 * y3)) + (x4 * y4))) = ((((((((((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3))))) * cc1) + ((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4))))) * cd1)) + (0 * ca1)) + (0 * cb1)) + (0 * cd1)) + (0 * cc1)) + (((((((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3))))) * cc2) + ((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4))))) * cd2)) + (0 * ca2)) + (0 * cb2)) + (0 * cd2)) + (0 * cc2))) + (((((((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3))))) * cc3) + ((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4))))) * cd3)) + (0 * ca3)) + (0 * cb3)) + (0 * cd3)) + (0 * cc3))) - (((((((((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3))))) * cd1) + ((((((pp1 * x1) + (pn1 * x2)) + ((qp1 * x3) + (qn1 * x4))) * (((rp1 * y2) + (rn1 * y1)) + ((sp1 * y4) + (sn1 * y3)))) + ((((pp1 * x2) + (pn1 * x1)) + ((qp1 * x4) + (qn1 * x3))) * (((rp1 * y1) + (rn1 * y2)) + ((sp1 * y3) + (sn1 * y4))))) * cc1)) + (0 * cb1)) + (0 * ca1)) + (0 * cc1)) + (0 * cd1)) + (((((((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3))))) * cd2) + ((((((pp2 * x1) + (pn2 * x2)) + ((qp2 * x3) + (qn2 * x4))) * (((rp2 * y2) + (rn2 * y1)) + ((sp2 * y4) + (sn2 * y3)))) + ((((pp2 * x2) + (pn2 * x1)) + ((qp2 * x4) + (qn2 * x3))) * (((rp2 * y1) + (rn2 * y2)) + ((sp2 * y3) + (sn2 * y4))))) * cc2)) + (0 * cb2)) + (0 * ca2)) + (0 * cc2)) + (0 * cd2))) + (((((((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3))))) * cd3) + ((((((pp3 * x1) + (pn3 * x2)) + ((qp3 * x3) + (qn3 * x4))) * (((rp3 * y2) + (rn3 * y1)) + ((sp3 * y4) + (sn3 * y3)))) + ((((pp3 * x2) + (pn3 * x1)) + ((qp3 * x4) + (qn3 * x3))) * (((rp3 * y1) + (rn3 * y2)) + ((sp3 * y3) + (sn3 * y4))))) * cc3)) + (0 * cb3)) + (0 * ca3)) + (0 * cc3)) + (0 * cd3)))))` | 53,520 | `pending` | `eisenstein` |
| `triangle_split` | `forall N. forall b. forall a. ((exists k00a. ((2 * a) + k00a) = (b + N) and exists k00b. ((2 * b) + k00b) = (a + N)) or (exists k10. ((b + N) + k10) = (2 * a) or exists k01. ((a + N) + k01) = (2 * b)))` | 383 | `has a cell` | `triangle` |
| `two_positions_are_two_bits` | `(2 = 512 -> false)` | 3 | `applied` | `pow` |
| `unit_minus_omega` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (0 * v2)) + (0 * v4)) + (1 * v3)) - ((((0 * v2) + (0 * v1)) + (0 * v3)) + (1 * v4))) = (1 - 0) and (((((((0 * v3) + (0 * v4)) + (0 * v1)) + (1 * v2)) + (0 * v4)) + (1 * v3)) - ((((((0 * v4) + (0 * v3)) + (0 * v2)) + (1 * v1)) + (0 * v3)) + (1 * v4))) = (0 - 0))` | 339 | `pending` | `eisenstein_nt` |
| `unit_minus_one` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (1 * v2)) + (0 * v4)) + (0 * v3)) - ((((0 * v2) + (1 * v1)) + (0 * v3)) + (0 * v4))) = (1 - 0) and (((((((0 * v3) + (1 * v4)) + (0 * v1)) + (0 * v2)) + (0 * v4)) + (0 * v3)) - ((((((0 * v4) + (1 * v3)) + (0 * v2)) + (0 * v1)) + (0 * v3)) + (0 * v4))) = (0 - 0))` | 305 | `pending` | `eisenstein_nt` |
| `unit_omega` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((0 * v2) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (1 - 0) and (((((((0 * v3) + (0 * v4)) + (1 * v1)) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((((0 * v4) + (0 * v3)) + (1 * v2)) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (0 - 0))` | 357 | `pending` | `eisenstein_nt` |
| `z_add_assoc` | `(((a + c) + e) - ((b + d) + f)) = ((a + (c + e)) - (b + (d + f)))` | 57 | `has a cell` | `z` |
| `z_add_zero` | `((a + 0) - (b + 0)) = (a - b)` | 21 | `pending` | `z` |
| `z_cancel_right` | `(((a + c) - (b + d)) = ((e + c) - (f + d)) -> (a - b) = (e - f))` | 213 | `has a cell` | `z` |
| `z_distinct` | `((1 - 2) = (0 - 0) -> false)` | 15 | `has a cell` | `z` |
| `z_injective` | `((a - 0) = (c - 0) -> a = c)` | 20 | `has a cell` | `z` |
| `z_le_add` | `forall a. forall b. forall c. forall d. forall e. forall f. forall k. ((a + d) <= (c + b) (witness k) -> ((a + e) + (d + f)) <= ((c + e) + (b + f)) (witness k))` | 152 | `has a cell` | `zorder` |
| `z_le_refl` | `forall a. forall b. (a + b) <= (a + b) (witness 0)` | 10 | `pending` | `zorder` |
| `z_le_scale` | `forall a. forall b. forall c. forall d. forall k. forall m. ((a + d) <= (c + b) (witness k) -> ((a * m) + (d * m)) <= ((c * m) + (b * m)) (witness (k * m)))` | 256 | `has a cell` | `zorder` |

## Definitions and abbreviations

A statement above is only readable if its notation is. There are three kinds of name in this
tree that are not theorems, and none of them adds an axiom: the kernel has no rule that
believes a definition, and a definition that reached a proof would fail the kernel's own
check in `mk`.

### The kernel's proposition forms, and what they abbreviate

| printed | the term behind it |
| --- | --- |
| `a = b` | `Prop::Eq` |
| `a <= b (witness k)` | `Prop::Le(a, b, k)`: the equation `a + k = b`, witness included |
| `a ^ b = c` | `Prop::Pow(a, b, c)` |
| `(a - b) = (c - d)` | `Prop::ZEq(a, b, c, d)`: the integer `a - b` equals `c - d`, which is `a + d = c + b` |
| `a = q * k + r and r + w = k` | the division relation `divmod(a, k, q, r, w)`; the kernel's second equation is `S(r) + w = k` (see below) |
| `(p and q)`, `(p or q)`, `(p -> q)`, `false` | `Prop::And`, `Or`, `Imp`, `False` |
| `forall x. p`, `forall (xs : d). p`, `exists x. p` | `Prop::All`, `AllOf`, `Exists` |

Built from those, and printed as the equations they are:

| name | where | what it is |
| --- | --- | --- |
| `sub(a, b, c)` | `subtract.rs:22` | `Prop::Eq(a, b + c)`: `a = b + c`, subtraction as a relation |
| `min_rel(a, b, m)` | `subtract.rs:91` | `(m = a and exists k. a + k = b) or (m = b and exists k. b + k = a)` |
| `abs_rel(a, b, c)` | `subtract.rs:216` | `sub(a, b, c) or sub(b, a, c)` |
| `divmod(a, k, q, r, w)` | `divmod.rs:19` | `a = q * k + r and S(r) + w = k` |
| `even n` | `parity.rs:35` | `exists k. n = 2 * k` |
| `odd n` | `parity.rs:43` | `exists k. n = 2 * k + 1` |
| `fact n` | `data.rs` | a defined function over `Nat`, folded: `fact(0) = S(0)`, `fact(S(n)) = S(n) * fact(n)` |

### Declared types, their constructors, and the functions defined over them

Printed from the environments the tree builds (`Env::signatures`, `Env::functions`), so this
is what a theorem proved under one of them is a theorem about.

| environment | type | constructors |
| --- | --- | --- |
| `c3::c3_environment()` | `C3` | `c3_e`, `c3_g`, `c3_g2` |
| `c3::sign_environment()` | `C3` | `c3_e`, `c3_g`, `c3_g2` |
|  | `SignNat` | `sn_zero`, `sn_succ(self)` |
|  | `R7` | `r7_0`, `r7_1`, `r7_2`, `r7_3`, `r7_4`, `r7_5`, `r7_6` |
|  | `C4` | `c4_e`, `c4_g`, `c4_g2`, `c4_none` |
| `kraft::kraft_environment()` | `PrefixTree` | `prefix_empty`, `prefix_leaf`, `prefix_split(self, self)` |
|  | `KraftDepth` | `depth_zero`, `depth_next(self)` |
|  | `KraftDepthList` | `depth_nil`, `depth_cons(KraftDepth, self)` |

The folds defined over them, by name: `c3_mul_e`, `c3_mul_g`, `c3_mul_g2`, `c3_code` over
`C3`; `sn_add`, `r7_inc`, `r7_of`, `c4_of`, `c4_code` over the sign environment;
`kraft_denominator_predecessor`, `kraft_numerator`, `kraft_slack`, `kraft_internal_nodes`,
`kraft_cap`, `kraft_max_depth`, `kraft_leaf_depths`, `depth_two_pow_grow`, `kraft_leaf_gap`
over `PrefixTree`; `depth_parent`,
`depth_measure`, `depth_add`, `depth_excess`, `depth_two_pow`, `depth_two_pow_pred`,
`depth_weight`, `depth_diff`, `depth_weight_witness` over `KraftDepth`; `depth_shift`,
`depth_append`, `depth_excess_sum`, `depth_count`, `depth_weight_slack`, `depth_sum` over
`KraftDepthList`. Each one is checked against its signature by the termination check, and
each one's meaning is part of the result of any theorem proved under its environment.

The proof language's own definitions (`def name (x : Nat) : Nat := body`, and
`def name (n : Nat) : Prop := body`) are notation the reader rewrites away before the kernel
sees a term: `crates/burhan/proofs/double.burhan` registers `double`, `quad` and `positive`,
and `Defs::expand` unfolds each one. None of them is a library theorem and none is in any
`derived()` list.

## The definitions the statements are written with

A statement is only readable if its notation is. These are the definitions behind the
notation, each with the file and line that declares it, printed the way the kernel prints it.

| name | where | what it is |
| --- | --- | --- |
| `ZEq(a, b, c, d)` | `kernel.rs` (`Prop`) | `(a - b) = (c - d)`, which the kernel reads as `a + d = c + b`: an integer as a pair of naturals |
| `divmod(a, k, q, r, w)` | `divmod.rs:19` | `a = q * k + r and S(r) + w = k`: the division is a definition, and every theorem about it takes it as a hypothesis |
| `element_eq(x, y)` | `eisenstein.rs:3449` | equality of two `Coords`: four naturals, the pair of pairs |
| `element_norm(x, n)` | `eisenstein_nt.rs:899` | `N(x) = n` with the norm as a natural |
| `norm_coordinates(a1, a2, b1, b2)` | `z.rs:725` | the two coordinates of `N(a1 - a2 + (b1 - b2)w)` as a pair of terms |
| `self_double(x)` | `eisenstein.rs:6725` | `x + x = 2*x`, a four-rule chain; called from its test and from no registered theorem |

The theorems that carry the division, with their counters:

| theorem | statement | `Thm::steps` | `Thm::occurrences` | state |
| --- | --- | --- | --- | --- |
| `divmod_identity` | `forall a. a = a * S(0) + 0 and S(0) + 0 = S(0)` | 191 | 191 | `emittable` |
| `divmod_total` | `forall m. forall a. exists w. exists r. exists q. a = q * S(m) + r and S(r) + w = S(m)` | 217 | 220 | `emittable` |
| `divmod_unique` | `forall a. forall k. forall q1. forall r1. forall w1. forall q2. forall r2. forall w2. (a = q1 * k + r1 and S(r1) + w1 = k -> (a = q2 * k + r2 and S(r2) + w2 = k -> (q1 = q2 and r1 = r2)))` | 1,598 | 8,744 | `emittable` |
| `euclidean_division` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (S(r) <= S(m) (witness w) and forall q2. forall r2. forall w2. (a = q2 * S(m) + r2 and S(r2) + w2 = S(m) -> (q2 = q and r2 = r))))` | 1,814 | 17,759 | `emittable` |
| `nearest_division` | `forall m. forall a. exists q. exists d. exists v. (((a + d) = (S(q) * S(m)) or ((q * S(m)) + d) = a) and ((2 * d) + v) = S(m))` | 739 | 1,469 | `emittable` |
| `divmod_bounds` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (q <= a (witness ((q * (r + w)) + r)) and S(r) <= S(m) (witness w)))` | 467 | 679 | `emittable` |

### The measured routes, and the counter each number came from

`docs/burhan-routes-measured.md` carries the same state measured on `t2::polynomial`, and
`crates/burhan/examples/measure_shear_t2.rs` is the harness that builds it:
`cargo run --release -p burhan --example measure_shear_t2 -- shape|lhs|rhs|prove`. The state is
96 monomials a side, 66 distinct, 30 runs of like terms, and the two normal forms are one
term of 66 summands.

| state | route | `steps()` | `occurrences()` | tree |
| --- | --- | --- | --- | --- |
| 96 monomials, left side | `t2::polynomial` | 401,553 | 401,579 | `a536fcac` |
| 96 monomials, right side | `t2::polynomial` | 396,518 | 396,544 | `a536fcac` |
| the identity: both sides and the `trans` between them | `t2::polynomial` | 798,125 | 798,125 | `a536fcac` |

Both counters are written down because they differ on these derivations, and a number is
only comparable to one read off the same counter. The memory beside it: one side a process,
27 MB and 25 MB peak, 1.2 s each.

The 1,047 MB and the 761,440 steps in the same document belong to a route that is gone:
`ring::collect_side` on 96 monomials collecting into 66, on the tree that still had
`ring.rs`, removed in `a19ab833`. The comparison the document draws is between a route that
can be measured and one that cannot, and it says so.

### Written, not on main yet

Two statements were written and are on no ref of this repository: `element_euclid` and
`element_to_region`. They are recorded here because the record is what this page is for, and
they are marked for what they are: the text is the request's, not something this page read out
of the tree.

**`element_euclid(alpha, beta)`** - `beta != 0 -> exists q. N(alpha - q*beta) < N(beta)`, and
'smallest' carried by a witness of the shape `N(alpha - q*beta) = nr and N(beta) = nb and
S(nr) + j = nb`.

**`element_divmod(alpha, beta, q, r, w, nr, nb)`** - the definition the statement above is
written against. `nr` and `nb` are parameters and not locally bound because the remainder's
norm and the divisor's norm are named in the witness, and a name the witness uses has to be a
name the statement has.

**`element_to_region(alpha, beta)`** - `beta != 0 -> exists q, exists n, exists N.
N(alpha - q*beta) = n and N(beta) = N and 3*n <= N*N`, again with a witness.

Tree: `e0a7ee5c`. **Checked at `8ce33113`** with
`git grep -n 'element_euclid\|element_to_region' origin/main -- crates/burhan/src`, which
finds nothing: neither has a line, a counter or a row in the index above.

**`coordinate_division` is not in that list, and this page said it was.** It is on main at
`eisenstein.rs:7066`, with a scripted twin `coordinate_division_scripted` at
`eisenstein.rs:7126` and a test module at `7160` - checked at `8ce33113` with
`git grep -n 'coordinate_division' origin/main -- crates/burhan/src`. What is missing is not
the code but the registration: `git grep -n '"coordinate_division"'` finds no row in any
`derived()` list, so it has no counter and no row in the index. The absence was in the
register, not in the tree, and a reader who grepped would have found the function.

### The chain that stands, link by link

This is the one place the whole chain is written down, because it is the part that gets lost
between rounds: every link is proved or measured, and the chain still does not close.

**1. The division that exists divides the wrong thing.** `coordinate_division` divides on the
coordinates of `alpha * conj(beta)`. The region lemmas need coordinates of `alpha - q*beta`.
The two differ by the multiplication, and that is the whole gap. `coordinate_division` is on
main at `eisenstein.rs:7066` (checked at `8ce33113` with `git grep -n 'coordinate_division'
origin/main -- crates/burhan/src`) and it is **not registered**, so it has no row and no
counter: the gap is in the register, not in the code.

**2. One divisor, one `q`, and the remainder in two places.** The divisor is `S(m)` with
`S(m) = N(beta) = N`, the same `q` serves both sides, and the remainder's norm appears once as
`n` and once as `nr` depending on which statement you are reading. The region lemmas are
stated over `q`, `kd`, `k` and `N` - `region_sharp` at `eisenstein.rs:3725` is
`n = kd*kd + (q+kd)*q -> (((q+kd)+q)+k) = N -> 2*(q+kd) <= q+N -> exists k. 3*n + k = N*N` -
and `selection` at `eisenstein.rs:4305` and `distance_le_of_region` at `eisenstein.rs:3538`
are stated the same way, in those names and not in `u1, u2, v1, v2`.

**3. Moving the remainder across the multiplication** needs
`N(alpha - q*beta) * N(beta) = N(alpha*conj(beta) - q*N(beta))`, which is multiplicativity and
nothing else.

**4. The multiplicativity that is proved is on the other carrier.** `norm_mul_z`
(`eisenstein.rs:5353`, `Thm::steps()` 7,638, `Thm::occurrences()` 29,370, zero hypotheses,
`emittable`) is stated over `(a*a + 3*(b*b)) * (c*c + 3*(d*d))` - the norm of `Z[sqrt(-3)]`.
The region work is on `Z[omega]`, whose norm is `a*a - a*b + b*b`. **The difference is a
factor of 4**: `4*(a*a - a*b + b*b) = (2*a - b)*(2*a - b) + 3*(b*b)`, so the two carriers are
the same lattice scaled, and a proof cannot simply be carried across.

**5. The statements that would carry it exist.** All three are `emittable` with zero
hypotheses, and all three are rows of the index above:

| theorem | place | `Thm::occurrences` | `Thm::steps` |
| --- | --- | --- | --- |
| `two_u_is_x` | `eisenstein.rs:1858` | 1,808 | 418 |
| `four_v_is_k_plus_x` | `eisenstein.rs:1902` | 6,946 | 1,348 |
| `k_is_four_v_minus_two_u` | `eisenstein.rs:2168` | 9,212 | 1,694 |

Counters read per row from the index built at `f8b1a6bb`; the places are the source lines
`builder_call` resolved. What is missing is the step that joins link 4 to link 5, not the
pieces on either side.

### The pairs round: new against old

A round looking for a finished pair to sweep - a new statement that could replace an old one
outright - came back with four findings, and the answer is that no pair is ready. The two
counters in the first row are `f8b1a6bb`'s and are rows of this index (`norm_mul_at` 7,525
`Thm::steps` / 31,431 `Thm::occurrences`, `norm_mul_z` 7,638 / 29,370); the call-site counts in
the second row are the same tree's.

| new | old | the measured difference | verdict |
| --- | --- | --- | --- |
| `norm_mul_z` 7,638 `Thm::steps()` / 29,370 `Thm::occurrences()`, zero hypotheses | `norm_mul_at` 7,525 / 31,431, one premise `(3*(b*d) + k) = ...` and a free `k` | 113 steps and 2,061 occurrences apart, and one hypothesis fewer on the new one | not a replacement: one is conditional and the other is not |
| `t2::polynomial` (`t2.rs:585`), one call site | `prove::polynomial` (`prove.rs:654`), one call site | one call site each; 10 mentions against 14 | no pair: neither is retired, and the counts that matter are equal |
| `expand_all` + `same_terms_flat`, 18 call sites | `ring::collect_side` + `prove::sum_equal`, removed in `a19ab833` | the old route cannot be measured again: 1,047 MB and 761,440 steps were recorded before it went | the general route is what the tree calls |
| - | `sum_equal` | no `fn` of that name in `crates/burhan/src` | nothing to replace |

**`sum_equal` is not there to be replaced.** No `fn sum_equal` exists in `crates/burhan/src`;
`affine.rs:31` and `affine.rs:397` both say it went with the `ring` normaliser it wrapped,
removed in `a19ab833`.

**`norm_mul_z` is not a replacement for `norm_mul_at`.** They are different statements on the
same carrier: `norm_mul_at` (`eisenstein.rs:1697`, 7,525 steps / 31,431 occurrences) carries a
premise `(3*(b*d) + k) = ...` and a free `k`; `norm_mul_z` (`eisenstein.rs:5353`, 7,638 /
29,370) has zero hypotheses. One is conditional and one is not, so neither can stand in for
the other's rows.

**`t2::polynomial` is used from one place.** `crate::t2::polynomial` is called at
`eisenstein.rs:1162-1163`, in the theorem whose comment at `eisenstein.rs:5522` names it. The
older normaliser `prove::polynomial` (`prove.rs:654`) also has one call site, `prove.rs:1569`,
in the decision procedure. Counting mentions rather than call sites gives 14 in `prove.rs`
and 10 in `t2.rs`, which measures prose and not use.

**The general route is called from 18 places.** `expand_all` and `same_terms_flat` - the pair
the general route in `abstraction-cost.md` is built from - have 18 call sites at `f8b1a6bb`:
`eisenstein.rs` 9, at 3428, 5480, 5481, 5551, 6189, 6190, 6194, 6195 and 6304; `measure.rs`
6, at 53, 54, 55, 216, 235 and 236; `z.rs` 3, at 555, 556 and 557. Counted by `grep -n` for
either name over the three files and taking the lines that call one of them. Counting mentions
instead of call sites gives 34 (18 in `eisenstein.rs`, 12 in `measure.rs`, 4 in `z.rs`), which
adds the two definitions and the comments about them. So the general route is the one in use,
and `t2::polynomial` - one call site - is the newcomer.

### The `term_type` defect: the guard is not a safety gate

`term_type` is `kernel.rs:886`, and the comment above it (`kernel.rs:883-885`) says what it is
worth: a variable's type is not known there, so the check says nothing about it. `Expr::Lit`
is `Nat`; `Succ` passes its argument's type through; `Add` and `Mul` return a type only when
both sides agree; `Apply` returns `None`; a variable returns nothing at all.

So `assume` (`artifact.rs:400`, which hands the proposition straight to `kernel::assume`)
takes any proposition, and `check_prop` (`data.rs:580`) checks that every symbol in it is
declared - by name and arity, through `check_term` - and nothing about types. Variables are
untyped throughout.

**No theorem was accepted because of it**: the guard is not what keeps the kernel consistent,
the rules are, and a wrongly typed term fails at the rule that needs its type. The cost is in
expressiveness, not in soundness: a statement that needs a typed variable cannot be written,
and the format says so rather than pretending.

### Present, and not registered

`four_form_z` is in `t2.rs` and is in no `derived()` list, so it has no row in this index and
no counter to quote. It is not alone: the whole `t2` layer - `Int` as a pair of terms,
`polynomial`, `z_eq_by_identity`, the shear and the slice - is outside `catalogue::MODULES`,
which is why the 798,125 above is a harness number and not an index number. That is the case
for registering `t2`: a theorem nobody registers is a theorem the pin, the matrix and this
page cannot see, and the routes measured on it cannot be compared with anything that is.

## The rules the proofs follow, and the evidence for each

Five rules came out of reading the tree, and each one is visible in the index rather than
asserted:

**1. Division is a definition, not a computation.** `divmod.rs:19` builds a `Prop`, and every
theorem about it takes the division as a hypothesis: `divmod_total` and `divmod_unique` are
about a division a caller supplied, and nothing in the module divides two numerals. The
evidence is the statements: `euclidean_division` concludes `exists w. exists r. exists q. (a =
q * S(m) + r and S(r) + w = S(m) and ...)`, and its hypotheses are none.

**2. "The remainder is smaller" is a witness, not an inequality.** The second equation is
`S(r) + w = k`: the room under the divisor is a term the theorem produces, not a `<=` it
asserts. Every one of the 21 rows whose statement carries the division prints that equation,
and the printer writes the successor now (see the note on `peano::show` above).

**3. The norm is an integer, not a natural.** `norm_z` (`eisenstein.rs:789`) states it as
`ZEq`, and `norm_nat` is the version that carries the witness `k` of the subtraction. So there
is no `norm_nonneg` in this library: a statement that the norm is not negative has nothing to
be about, because a `ZEq` pair has no sign.

**4. Nothing is proved by induction on a representative.** The quotient a division needs
arrives as an `exists` witness: `divmod_total`'s conclusion is `exists w. exists r. exists q.`
and its proof hands the kernel a term, not a recursive function over pairs.

**5. Every fact about the integers is a linear equation between naturals.** The only integer
form in the kernel is `ZEq`, and `peano::show` prints it as `(a - b) = (c - d)`: no negative
numeral, no subtraction, no sign. 65 of the 278 rows print that form.

## How a theorem is named, and where it goes

Merged from `crates/burhan/docs/library.md` (115 lines).

**The name is the statement read aloud, shortest first.** `a * b = b * a` is `mul_comm`;
`a <= b` when some `k` makes `a + k = b` is `le_of_eq`, `le_trans`, `le_antisym`.

**Operation first, property second**: `add_assoc`, `le_antisym`, `divmod_total`, `pow_unique`.
When the statement is about a carrier, the carrier is the first word: `z_trans`, `z_le_add`.
**`_all` closes the scheme** (`zero_sum_all`, `pow_add_all`) and **`_at` is the instance**
(`add_comm_at`), which is a helper and is not registered unless the instance is a claim of its
own. A theorem about a program fact names the fact, not the code: `picture_fits_budget`,
`mask_is_the_fields_top`, `aligned16_stride`. The binding to the site is `contracts.rs` and
`gates/contracts.tsv`, not the name.

**One statement, one name**, and **the index follows the library**: a theorem the tree proves
and calls is registered even when another entry registers the same statement. `le_of_eq` and
`mul_distrib_right` were demoted on 13 December 2026 and put back the same day for that reason.

The module that owns the operation a statement is written with:

| module | owns |
| --- | --- |
| `affine` | affine maps over the integer pairs: identity, composition, and the adjugate |
| `c3` | a declared three-element type with its multiplication table, read by folds |
| `data` | the declared types, the termination check, and `fact` over `Nat` |
| `divmod` | division, its remainder, and the ceilings built on it |
| `dual` | the dual numbers: one generator that squares to zero, and the derivation rules |
| `eisenstein` | the norm on the Eisenstein integers, the arithmetic, and the distances |
| `eisenstein_nt` | divides, unit, associate, prime and irreducible, with their laws |
| `fraction` | fractions as representatives, and the equivalence the order respects |
| `gauss` | the shear that carries a binary form, and the discriminant it keeps |
| `grassmann` | the exterior algebra, one integer coordinate per subset of the basis |
| `kraft` | the Kraft inequality on finite binary prefix trees, and the depth weights |
| `lattice` | the triangle law, the polarisation, and Pythagoras over `Z[w]` |
| `machine` | the readers' and writers' constants: `256`, `65536`, `4294967296` and the fields |
| `metric` | the Gram matrix on `Z[w]`, and the polar forms |
| `order` | `<=` on the naturals |
| `parity` | `even` and `odd`, and the disjunction that every natural is one of them |
| `peano` | `+`, `*`, and the numerals |
| `perm` | the named permutation chains an arithmetic identity needs |
| `pow` | `a ^ b = c` |
| `subtract` | subtraction as `a = b + c`, and `min`, `max`, `abs` as disjunctions over it |
| `total` | totality: every case is zero or a successor, and `<=` is total |
| `trig` | the law of cosines as distances squared: the 60, 120 and 3-4-5 cases |
| `triangle` | the sharp third: the fundamental triangle, its split, and the bound attained |
| `tensor` | the multiplication tensor of `Z[omega]` as eight integers, and rank <= 2 |
| `tropical` | the first layer of the tropical algebra over `min` |
| `z` | the integer pair, its equality and its arithmetic |
| `zorder` | `<=` on the integer pair |

A new carrier gets a new module with its own `derived()` list, named in `catalogue::MODULES`;
`catalogue --check` scans for a `derived()` the table does not name, so a module cannot be left
out of the index by forgetting that line.

**What the index cannot do:** it lists what is registered. On 13 December 2026 the tree held
128 functions that build a theorem that no list named and no helper row accounted for - the
tactics in `prove.rs`, the builders the modules keep, and the lemma libraries in `kraft`, `pi`
and `fraction`. That is the number printed at the top of every `catalogue` run; it is 20 today,
and the 20 are named at the end of this page.

## The witness loop: how an existential is closed

Merged from `crates/burhan/docs/witness-loop.md` (67 lines, numbers on `a1ab2d67`).
`exists_intro` (`kernel.rs:699`) takes the body, the name, a witness term, and a theorem of the
body at that witness; it substitutes and compares (`kernel.rs:700-705`), so a premise about
anything else is refused. `exists_elim` (`kernel.rs:712`) opens the existential on a fresh
variable and the branch proves the goal under the body at that variable; a witness that occurs
in the goal or in another hypothesis is refused.

The loop on `shift_fits_from` (`bounds.rs:141`): five `all_elim`s instantiate `pow_monotone`
(`bounds.rs:121-127`), three `imp_elim`s leave an existential (`bounds.rs:128`), the code reads
its shape and assumes the body at the eigenvariable (`bounds.rs:133-138`), the branch builds the
witness `eigen + lit(room)` with `room = max - top_value` (`bounds.rs:143`), the premise is
`le_trans` with `lit_le(top_value, max)` (`bounds.rs:142`), and `exists_intro` closes it.

**A SAT solver is not part of it and cannot be.** Of the 38 sites of `exists_intro` in
`crates/burhan/src`, zero have a closed body: every one sits inside a universally quantified
theorem, and in every site the witness is built from the case's own terms - a variable
(`total.rs:47`), `zero()` (`total.rs:122`), `seven()` (`tiff.rs:70`), a product
(`eisenstein.rs:267`), a sum (`bounds.rs:143`), or the output of a division (`divmod.rs:249`).
Nothing proposes a witness.

## Kernel traps

Merged from `docs/kernel-traps.md` (128 lines): sixteen traps in the interface, each three
lines there - the signature, the trap, the rule. One line each here.

1. `exists_intro` takes the body, not the `Exists`: passing an `Exists` nests a quantifier.
2. `exists_elim` takes the branch that still assumes the body, not an implication.
3. `at_witness` reads the inequality out of the `exists` body, not from your terms.
4. `le_congr_left` and `le_congr_right` are not general rewriting.
5. `le_cancel_right(a, b, c, j)` has `Add` in its premise, so `2b` becomes `b+b` first.
6. `add_assoc_at` needs `sym` on the opening step of a chain, not on the closing one.
7. `rewrite_in(e, eq)` replaces the first occurrence only.
8. `mul_zero_at(x)` is `x*0 = 0`, not `0*x = 0`.
9. `conclude` collects the premises' hypotheses, not their conclusions.
10. `induction` needs the step to carry the hypothesis even when it is unused.
11. `le_congr_left` wants `new = old`; `le_congr_right` wants `old = new`.
12. A fold whose parameter changes in the recursive call passes `define` and stops
    `induction_on`: if you plan to induct on the function, the parameter stays fixed.
13. The induction hypothesis is a hypothesis of the case, not an `imp_intro` in front of it.
14. A mechanical edit justified by dead code does not carry its justification across a rebase.
15. **Open the left factor first**: a square of a binomial goes 1,499 steps to 1,052.
16. `distributed` opens brackets; it does not carry a sum of monomials to a normal form.

The last two are the cost traps: the expensive derivation is the avoidable one, and a step
count is a fact about the derivation, not about the statement.

## Routes that were removed, and cannot be measured again

`a19ab833` ("burhan: ring is gone, and the proofs that leaned on it with it") deleted
`ring.rs` and `gauss.rs`. Two functions went with them: `prove::sum_equal` and
`ring::collect_side` (`ring.rs:655`). A cost quoted for either route is a cost nobody can
re-measure on this tree: the code that produced it is not here. The two removed routes, 
their figures and the caveats on those figures are recorded in `docs/removed-routes.md`.

## The routes, measured against each other

Merged from `docs/burhan-routes-measured.md`, `docs/triangle-route-measured.md`,
`docs/sharp-third-assembly.md`, `crates/burhan/docs/abstraction-cost.md` and
`crates/burhan/docs/numeral-separation-bound.md`. Every number keeps the tree it was measured
on; none of them is a row of this index.

**Two routes for one identity, and the two counters disagree** (`abstraction-cost.md`, tree
`4d434d22`): the multiplicativity of the Eisenstein norm, specialised through `norm_mul_z`
costs 7,638 `Thm::steps()` and 29,370 `Thm::occurrences()`; the general route through
`expand_all` and `same_terms_flat` costs 24,809 of each. By steps the specialised route is
3.25x cheaper; by occurrences the general route is 1.18x cheaper, and `gates/catalogue.tsv`
pins occurrences. These are the numbers of a route that was abandoned: `ring` the tactic was
removed in `a19ab833` because it failed as a route. Z is a ring, and the algebra here is that
ring, built its own way; the normaliser that builds proofs is `expand_all` with
`same_terms_flat`.

**The shear, 96 monomials** (`burhan-routes-measured.md`, tree `a536fcac`, harness
`crates/burhan/examples/measure_shear_t2.rs`, 1.2 s, 27 MB and 25 MB of terms): left side
401,553 `Thm::steps()` against 401,579 `Thm::occurrences()`; right side 396,518 against
396,544; the identity 798,125 and 798,125.

**The triangle against the square** (`triangle-route-measured.md`), occurrences. The document
records no tree beside these numbers, so they are a record of a measurement nobody can point at
a commit for, and no command on this page re-measures them: the route has no `derived()` list
and no row of its own.

| route | pieces | `Thm::occurrences` |
| --- | --- | --- |
| triangle, three cases | 70,454 + 42,529 + 42,441 | 155,424 |
| triangle, with its split | + 389 | 155,813 |
| triangle, with the fold | + 1,915 | **157,728** |
| square, four corners | 70,454 + 42,529 + 42,441 + 70,454 | 225,878 |
| square, with its selection | + 6,100 | 231,978 |
| six times `region_sharp` | 6 x 35,022 | 210,132 |

**The sharp third, piece by piece** (`sharp-third-assembly.md`, Arabic, occurrences; the
document records no tree, and the pieces that are registered theorems carry their own counters
in the table above):
`region_same` 70,454, `region_mixed` 35,570, `region_sharp` 35,022, `four_sum_square`
14,776, `four_sum_form` 7,182, `selection` 6,100, `distance_le_of_region` 983, `squares_zero`
191, `zero_or_succ` 9, `sharp_bound_attained` 7. Measured but **not in the chain**:
`residue_point` 37,741, a number about a function and not a theorem. **Checked at `8ce33113`:**
`git grep -n 'fn element_mul\|fn mul_element\|norm_mul_mixed' origin/main -- crates/burhan/src`
finds neither an element multiplication nor `norm_mul_mixed`, so those two are not built. The
link pieces are built and registered - `distance_le_of_region` (`eisenstein.rs:3498`) and
`coordinates_of_divides` (`eisenstein_nt.rs:1194`) - so what is missing is the assembly, not
the pieces. This page said the link was not in the tree; the pieces were, and the claim was
wrong.

**Two numerals, and the gap that never appears** (`numeral-separation-bound.md`, `Thm::steps()`):
the `Lit` route is 3 steps at every gap from 1 to 12; the `Succ` route is 3 steps when one side
is `0`, and `3 + min(m, n)` when both sides are nonzero. So the cost tracks the smaller numeral
and not the difference. The floor of 3 is a hand argument over the rule list, **not**
machine-checked; the table is.

## The artifact format

Merged from `crates/burhan/docs/burhan-artifact.md` (193 lines). A proof artifact is a kernel
derivation written down, not a proof search. UTF-8, one item per line, fields separated by one
tab, blank lines ignored, no comments. The first non-blank line is the version line and nothing
else: `burhan-artifact 1`.

The sections, in the only spelling the parser accepts: `env` (once, before the first `assume`
and the first `step`; carries the count), `inductive` and `ctor` for the types, `assume` for the
hypotheses (each named in the header), `step` (id, rule by the name `kernel.rs` gives it, args as
S-expressions separated by `;`, premises as ordered ids separated by `,`, and a conclusion that
is a claim, checked and not trusted), and exactly one `theorem` naming the step whose conclusion
it claims.

Terms are canonical S-expressions, one term one spelling: `0`, `1`, `2`; `(var x)`;
`(succ t)`; `(+ a b)`; `(* a b)`; `(sym NAME t;t)`; `(param A)`; `(self)`; `(named T t;t)`;
`(arrow t;t)`. Propositions: `(= a b)`, `(<= a b k)`, `(all x p)`, `(and p q)`, `(or p q)`.
Every refusal in the document has a test that breaks it, and the format is frozen at the first
export: nothing arrives later as a version 2.

## The working method

Merged from `crates/burhan/docs/working-method.md` (52 lines). Three rules, and they are the
reason this page is shaped the way it is.

1. **A dead idea keeps its reason.** A route that was measured and dropped stays written down
   with the number that killed it, or the next person pays for it again.
2. **Every number says what kind of number it is**: which counter, which tree, and whether it
   was measured, recorded or checked by hand.
3. **A review answers in a table.** Prose that says `cheaper` without the two numbers beside it
   is not an answer.

## The metric thread in `Z[omega]`

Merged from `docs/metric-in-z-omega.md` (195 lines, numbers on `189d77c`). The form
`a^2 - ab + b^2` with its matrix `G`; `B` and `W` in three agreeing forms; the identity with its
two trigonometric readings; Brahmagupta one substitution away (`brahma` 21,074 occurrences,
`brahma_left_norm` 6,709, `brahma_right_norm` 11,687 - 87.3% of the work carried on the two
sides separately); `four_norm_le` 10,284 and `four_norm_lt_square` 1,983; `cosines_at_120` 108
and `cosines_at_60` 293; the general law of cosines 189,834 by search and not in the tree.
Checked by hand: `u^T G u = a^2 - ab + b^2` over 289 pairs in `[-8, 8]`; the two constants over
nine cases in `{-1/2, 0, 1/2}`; the covering radius squared of the hexagonal lattice, `1/3`,
exact at `(2 + w)/3` with a 200,000-point sample. **Not in the tree:** the substitution from
Brahmagupta to the norm form, and the statement it would give.

## Branches, and what each one came to

Merged from `docs/branches-measured.md` (34 lines): 22 branches, every one of them superseded,
each with its sha and commit count. The test is the same for all of them - no function in
`crates/burhan/src` that `main` lacks - except `wip/normmul2`, superseded because its
`measure.rs` is older than the one on `main` (232 lines against 240). The table stays in that
file because it is a list of shas, not a fact about the library.

## The README's costs that are not theorems of this tree

Merged from `docs/removed-theorems.md` (74 lines, measured against `cargo xtask catalogue
--dump-rows` on `75f898d3`: 199 rows). `crates/burhan/README.md` states a cost for each theorem,
and some of those names are no longer theorems here, so a reader cannot check them from the
README alone. Fourteen went with `a19ab833` ("ring is gone, and the proofs that leaned on it
with it") and the dead code in `85e89784`; the fifteenth, `kraft_weight_extension` (README line
153, cost 1,738), was never in the tree's history. The largest costs that left with `ring`:
`norm_is_nonzero_of_not_zero` 209,595, `norm_zero_only_at_zero` 209,581, `norm_is_nat` 76,650,
`norm_nonneg` 76,591, `conj_is_multiplicative` 39,467, `eisenstein_norm_difference_free` 18,565,
`mul_is_commutative` 13,343, `square_nonneg` 6,525. The per-name table with README line numbers
stays in that file.

**One name in that list is a trap, and it was checked at `8ce33113`:** `mul_is_commutative` is
**back in the tree as a different theorem**. `git grep -n '"mul_is_commutative"'
origin/main -- crates/burhan/src` finds it registered in `eisenstein_nt`
(`eisenstein_nt.rs:1484`), and it is not the one the README prices at 13,343. So a reader who
greps the name finds a `mul_is_commutative` and concludes the README is current. The other
thirteen names return nothing.

## Edge cases and small lemmas

The theorems at the bottom of the cost scale, and the ones about constants the program uses.
They are here because a library measured only in headline results loses the corner cases a
reader needs when a proof fails.

| theorem | statement | `Thm::steps` | `Thm::occurrences` | module |
| --- | --- | --- | --- | --- |
| `c3_g2_times_g2` | `c3_mul_g2(c3_g2()) = c3_g()` | 1 | 1 | `c3` |
| `c3_g_times_g` | `c3_mul_g(c3_g()) = c3_g2()` | 1 | 1 | `c3` |
| `derivation_is_a_product_rule` | `((1 * y) + (x * 1)) = ((1 * y) + (x * 1))` | 1 | 1 | `dual` |
| `derivation_is_additive` | `(1 + 1) = (1 + 1)` | 1 | 1 | `dual` |
| `fact_succ` | `fact(S(n)) = (S(n) * fact(n))` | 1 | 1 | `data` |
| `fact_zero` | `fact(0) = S(0)` | 1 | 1 | `data` |
| `mask_is_the_fields_top` | `(255 + 1) = 256` | 1 | 1 | `pow` |
| `merge` | `(x + y) = (x + y)` | 1 | 1 | `eisenstein` |
| `rewrite_in` | `(x + y) = (x + y)` | 1 | 1 | `eisenstein` |
| `aligned16_least` | `(A * 16) <= (w + 15) (witness d)` | 2 | 2 | `divmod` |
| `aligned16_stride` | `w <= (A * 16) (witness u)` | 2 | 2 | `divmod` |
| `ceil_two_costs_one` | `(c * 2) <= (a + 1) (witness d2)` | 2 | 2 | `divmod` |
| `ceil_two_covers` | `a <= (c * 2) (witness u2)` | 2 | 2 | `divmod` |
| `le_add_right` | `x <= (x + c) (witness c)` | 2 | 2 | `divmod` |

The `applied` claims, about the constants the readers and writers use (`256`, `65536`,
`4294967296`, `32768`, the GIF side, the PDF revision, the zip entry count, the picture
budget):

| theorem | statement | `Thm::steps` | module |
| --- | --- | --- | --- |
| `add_succ` | `forall __m. (__m + S(n)) = S((__m + n))` | 14 | `peano` |
| `c3_g2_is_not_e` | `(c3_g2() = c3_e() -> false)` | 11 | `c3` |
| `c3_g_is_not_e` | `(c3_g() = c3_e() -> false)` | 11 | `c3` |
| `c3_g_is_not_g2` | `(c3_g() = c3_g2() -> false)` | 11 | `c3` |
| `c3_square_of_g2_is_one` | `(c3_mul_g2(c3_g2()) = c3_e() -> c3_g2() = c3_e())` | 18 | `c3` |
| `c3_square_of_g_is_one` | `(c3_mul_g(c3_g()) = c3_e() -> c3_g() = c3_e())` | 18 | `c3` |
| `ceil_by_eight_exists` | `forall n. forall q. forall r. forall w. (n = q * S(7) + r and S(r) + w = S(7) -> exists c. exists u. exists d. (n <= (c * S(7)) (witness u) and (c * S(7)) <= (n + 7) (witness d)))` | 255 | `divmod` |
| `ceil_costs_one` | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and (a + r) <= (a + 1) (witness w))` | 292 | `divmod` |
| `le_add_right` | `x <= (x + c) (witness c)` | 2 | `divmod` |
| `le_of_eq` | `a <= b (witness 0)` | 12 | `order` |
| `lit_le` | `7 <= 9 (witness 2)` | 2 | `order` |
| `luma_fits_budget` | `(pictures * (w * h)) <= budget (witness ((pictures * (2 * ((qw + rw) * (qh + rh)))) + rest))` | 143 | `divmod` |
| `mask_is_the_fields_top` | `(255 + 1) = 256` | 1 | `pow` |
| `mul_succ` | `forall __m. (__m * S(n)) = ((__m * n) + __m)` | 76 | `peano` |
| `picture_fits_budget` | `(384 * (A * B)) <= budget (witness (((384 * (A * B)) * kp) + kp2))` | 256 | `divmod` |
| `remainder_le_one` | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and r <= 1 (witness w))` | 258 | `divmod` |
| `shift_entry_is_a_bit` | `2 ^ S(S(S(S(S(S(S(S(S(0))))))))) = 512` | 19 | `pow` |
| `the_sign_cannot_be_closed` | `(forall sx. forall sy. (c4_of(r7_of(sx)) = c4_e() -> (c4_of(r7_of(sy)) = c4_e() -> c4_of(r7_of(sn_add(sx, sy))) = c4_e())) -> false)` | 27 | `c3` |
| `two_positions_are_two_bits` | `(2 = 512 -> false)` | 3 | `pow` |
| `z_add_congr` | `((a + e) - (b + f)) = ((c + g) - (d + h))` | 139 | `z` |

### The theorems no `derived()` list names

`cargo xtask catalogue` prints the number at the top of every run: `unregistered: 18`. These
are functions in `crates/burhan/src` that build a theorem and that no list registers and no
helper row accounts for. They are the part of the tree this index does not reach, printed
here so the gap stays a list of names and not only a number:

- `divmod.rs::close_division`
- `divmod.rs::close_division_named`
- `divmod.rs::divmod_congr_divisor`
- `divmod.rs::divmod_congr_left`
- `divmod.rs::quotient_eq`
- `divmod.rs::remainder_eq`
- `eisenstein.rs::residue_mod`
- `peano.rs::add_assoc_all`
- `peano.rs::add_comm_all`
- `peano.rs::add_succ_all`
- `peano.rs::chain`
- `peano.rs::distrib_all`
- `peano.rs::mul_comm_all`
- `peano.rs::no_zero_factor_all`
- `pow.rs::pow_identity`
- `prove.rs::lift`
- `z.rs::z_add_assoc`
- `z.rs::z_add_comm`
- `z.rs::z_cancel_right`
- `z.rs::z_injective`

One more theorem is printed by the census and registered nowhere:
`gates/catalogue-outside.tsv` declares `pua_policy_minimum` (module `pua_policy`, the Unicode
private-use policy theorem), whose module keeps no `derived()` list at all.

## The division rows

Every theorem whose statement carries the division relation, with the printed sentence beside
the term the kernel holds. The two are the same text: before the printer was fixed the left
column dropped the successor on the remainder (`0 + 0 = S(0)` for `S(0) + 0 = S(0)`) and this
table is where that showed.

| theorem | printed by `peano::show` | the kernel's term |
| --- | --- | --- |
| `ceil_by_eight_exists` | `forall n. forall q. forall r. forall w. (n = q * S(7) + r and S(r) + w = S(7) -> exists c. exists u. exists d. (n <= (c * S(7)) (witness u) and (c * S(7)) <= (n + 7) (witness d)))` | `forall n. forall q. forall r. forall w. (n = q * S(7) + r and S(r) + w = S(7) -> exists c. exists u. exists d. (n <= (c * S(7)) (witness u) and (c * S(7)) <= (n + 7) (witness d)))` |
| `ceil_costs_one` | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and (a + r) <= (a + 1) (witness w))` | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and (a + r) <= (a + 1) (witness w))` |
| `divmod_bounds` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (q <= a (witness ((q * (r + w)) + r)) and S(r) <= S(m) (witness w)))` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (q <= a (witness ((q * (r + w)) + r)) and S(r) <= S(m) (witness w)))` |
| `divmod_congr_divisor` | `a = a * k2 + 0 and S(0) + 0 = k2` | `a = a * k2 + 0 and S(0) + 0 = k2` |
| `divmod_congr_left` | `a2 = a * S(0) + 0 and S(0) + 0 = S(0)` | `a2 = a * S(0) + 0 and S(0) + 0 = S(0)` |
| `divmod_identity` | `forall a. a = a * S(0) + 0 and S(0) + 0 = S(0)` | `forall a. a = a * S(0) + 0 and S(0) + 0 = S(0)` |
| `divmod_total` | `forall m. forall a. exists w. exists r. exists q. a = q * S(m) + r and S(r) + w = S(m)` | `forall m. forall a. exists w. exists r. exists q. a = q * S(m) + r and S(r) + w = S(m)` |
| `divmod_unique` | `forall a. forall k. forall q1. forall r1. forall w1. forall q2. forall r2. forall w2. (a = q1 * k + r1 and S(r1) + w1 = k -> (a = q2 * k + r2 and S(r2) + w2 = k -> (q1 = q2 and r1 = r2)))` | `forall a. forall k. forall q1. forall r1. forall w1. forall q2. forall r2. forall w2. (a = q1 * k + r1 and S(r1) + w1 = k -> (a = q2 * k + r2 and S(r2) + w2 = k -> (q1 = q2 and r1 = r2)))` |
| `euclidean_division` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (S(r) <= S(m) (witness w) and forall q2. forall r2. forall w2. (a = q2 * S(m) + r2 and S(r2) + w2 = S(m) -> (q2 = q and r2 = r))))` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (S(r) <= S(m) (witness w) and forall q2. forall r2. forall w2. (a = q2 * S(m) + r2 and S(r2) + w2 = S(m) -> (q2 = q and r2 = r))))` |
| `prove_binary_xml_attribute_count_is_exact` | `w = 0 * 65536 + w and S(w) + k = 65536` | `w = 0 * 65536 + w and S(w) + k = 65536` |
| `prove_binary_xml_document_is_exact` | `w = 0 * 4294967296 + w and S(w) + k = 4294967296` | `w = 0 * 4294967296 + w and S(w) + k = 4294967296` |
| `prove_binary_xml_length_is_exact` | `w = 0 * 32768 + w and S(w) + k = 32768` | `w = 0 * 32768 + w and S(w) + k = 32768` |
| `prove_codepage_index_is_exact` | `w = 0 * 256 + w and S(w) + k = 256` | `w = 0 * 256 + w and S(w) + k = 256` |
| `prove_gif_side_is_exact` | `w = 0 * 65536 + w and S(w) + k = 65536` | `w = 0 * 65536 + w and S(w) + k = 65536` |
| `prove_pdf_revision_is_exact` | `w = 0 * 256 + w and S(w) + k = 256` | `w = 0 * 256 + w and S(w) + k = 256` |
| `prove_u16_field_is_exact` | `w = 0 * 65536 + w and S(w) + k = 65536` | `w = 0 * 65536 + w and S(w) + k = 65536` |
| `prove_u32_field_is_exact` | `w = 0 * 4294967296 + w and S(w) + k = 4294967296` | `w = 0 * 4294967296 + w and S(w) + k = 4294967296` |
| `prove_zip_entry_count_is_exact` | `w = 0 * 65536 + w and S(w) + (k + 45535) = 65536` | `w = 0 * 65536 + w and S(w) + (k + 45535) = 65536` |
| `prove_zip_length_is_exact` | `w = 0 * 4294967296 + w and S(w) + k = 4294967296` | `w = 0 * 4294967296 + w and S(w) + k = 4294967296` |
| `quotient_le_dividend` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (q * S(m)) <= a (witness r))` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (q * S(m)) <= a (witness r))` |
| `remainder_le_divisor` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and S(r) <= S(m) (witness w))` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and S(r) <= S(m) (witness w))` |
| `remainder_le_one` | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and r <= 1 (witness w))` | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and r <= 1 (witness w))` |
| `remainder_under_two` | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and S(r) <= 2 (witness w))` | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and S(r) <= 2 (witness w))` |

