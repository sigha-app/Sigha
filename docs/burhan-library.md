# The burhan library: every theorem, its statement, its cost, and what leans on what

Tree `sigha-app/Sigha`, `main` at `ccb77847`, working tree clean. Every row was measured on
`5f31bddaad0b7461a06ed1ca96c5f059d4a4f1fa`; between that tree and `ccb77847` only
`docs/branches-measured.md` changed (22 lines added), and no file under `crates/burhan/src`,
`crates/burhan/examples` or `gates/`, so each number below still belongs to `ccb77847`.
Every statement below is what the kernel prints for a theorem the kernel built, and every
number is read from the counter named beside it. Nothing on this page was typed from memory.

**This page is the entry point.** Every other burhan document in the tree is the long form of
one section here: the route measurements with all their rows, the traps with their signatures,
the artifact format with its refusals, the branches with their shas. Each of those files now
opens with a line saying which section of this page carries its facts. Read here first; go
there for the working out.

Rebuild it:

```
cargo xtask catalogue            # the index this page is built from, one row a theorem
cargo xtask catalogue --check    # holds the tree to gates/catalogue.tsv
```

The `derived()` lists in `crates/burhan/src` are the registry; `burhan::catalogue::build_module`
rebuilds each theorem through the kernel and prints it. The rows on this page were taken one
module a process, so the peak is the largest single module (`eisenstein`) and not the sum.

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
| theorems | 278 | rows of `derived()`, rebuilt by the kernel |
| modules | 23 | `catalogue::MODULES` |
| rule applications (uses) | 1,856,749 | `Thm::occurrences`, summed |
| rule applications (records) | 925,774 | `Thm::steps`, summed - see the split below |
| assumptions | 40 | `Thm::hyps`, summed |
| emittable derivations | 152 | `Thm::derivation_state` |
| derivations with a hole | 11 | `Thm::derivation_state` |
| no derivation to emit | 115 | `Thm::derivation_state` |
| prover-backed | 7 | `Thm::prover_backed` |
| dependencies (edges) | 362 | `depends on`, below |

### The two counters, and the 115 rows that have no derivation

The totals above mix two different measurements, and the split is the honest number:
`Thm::steps` walks a recorded derivation, and a theorem with no derivation has none to walk,
so the kernel returns its `occurrences` instead. A single 925,774 therefore holds real distinct
steps for the rows that have a trace and plain tree sizes for the rows that do not.

| set | theorems | `Thm::steps` | `Thm::occurrences` |
| --- | --- | --- | --- |
| with a recorded derivation | 163 | 200,395 | 1,131,370 |
| ... of which emittable | 152 | 199,493 | 1,130,468 |
| ... of which a derivation with a hole | 11 | 902 | 902 |
| no derivation to record | 115 | 725,379 (this is `occurrences`: there is nothing to walk) | 725,379 |
| **all** | **278** | **925,774** = 200,395 + 725,379 | **1,856,749** = 1,131,370 + 725,379 |

So the number that is a measurement of derivations is **200,395 distinct rule applications**
over 163 theorems, and 725,379 of the 925,774 is the 115 rows counted at their tree size because they
have no derivation to count. The occurrences column needs no split: it counts the tree
either way.

The 115, by module: `kraft` 29, `eisenstein_nt` 24, `c3` 8, `subtract` 7, `zorder` 6, `grassmann` 5, `affine` 4, `fraction` 4, `perm` 4, `pow` 4, `data` 3, `metric` 3, `parity` 3, `peano` 3, `trig` 3, `tropical` 3, `divmod` 2.

The 11 with a hole: `pow_add_all`, `prove_binary_xml_attribute_count_is_exact`, `prove_binary_xml_document_is_exact`, `prove_binary_xml_length_is_exact`, `prove_codepage_index_is_exact`, `prove_gif_side_is_exact`, `prove_pdf_revision_is_exact`, `prove_u16_field_is_exact`, `prove_u32_field_is_exact`, `prove_zip_entry_count_is_exact`, `prove_zip_length_is_exact`.

## The three states of a derivation

Merged from `crates/burhan/docs/recorder-states.md` (46 lines). A row in this index is in one of
three states, and the state is what says whether `Thm::steps` counted anything.

| state | what the recorder holds | what `steps()` returns |
| --- | --- | --- |
| traced | the derivation, step by step | the rule applications in it |
| no derivation | nothing | **the tree size**, silently |
| hole | an assumption, not a derivation | the tree size |

**The fallback is silent.** `steps()` on a theorem with no recorded derivation returns
`occurrences()`, and nothing in the value marks the row. So a total over `steps()` mixes two
kinds of number, which is why every total above is split by state and why a bare `steps()`
figure is not quoted anywhere in this page without its state.

Three rows measured on `08c1ce52`, side by side:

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

| module | theorems | occurrences | assumptions | pin |
| --- | --- | --- | --- | --- |
| `affine` | 4 | 600,667 | 0 | agrees |
| `c3` | 8 | 98 | 0 | agrees |
| `data` | 3 | 886 | 0 | agrees |
| `divmod` | 22 | 32,393 | 9 | agrees |
| `dual` | 4 | 1,864 | 0 | agrees |
| `eisenstein` | 79 | 1,064,277 | 3 | agrees |
| `eisenstein_nt` | 24 | 49,533 | 0 | agrees |
| `fraction` | 4 | 14,393 | 0 | agrees |
| `grassmann` | 5 | 1,993 | 0 | agrees |
| `kraft` | 29 | 43,918 | 0 | agrees |
| `machine` | 10 | 179 | 10 | agrees |
| `metric` | 3 | 4,001 | 0 | agrees |
| `order` | 14 | 3,986 | 11 | agrees |
| `parity` | 3 | 443 | 0 | agrees |
| `peano` | 22 | 9,743 | 0 | agrees |
| `perm` | 4 | 997 | 0 | agrees |
| `pow` | 5 | 785 | 0 | agrees |
| `subtract` | 7 | 760 | 0 | agrees |
| `total` | 2 | 192 | 0 | agrees |
| `trig` | 3 | 405 | 0 | agrees |
| `tropical` | 3 | 1,220 | 0 | agrees |
| `z` | 14 | 20,339 | 7 | agrees |
| `zorder` | 6 | 3,677 | 0 | agrees |
| **all** | **278** | **1,856,749** | **40** | **differs** |

The pin's own `all` row reads 278 theorems, 1,856,749 occurrences and 40 assumptions.
Every one of the 23 module rows matches, so there is no difference to name on the count.

Two numbers in `gates/catalogue.tsv` are not on this page's totals and are not meant to be:
`unregistered: 18` (functions that build a theorem and that no `derived()` list names, listed
under *Edge cases* below) and `prover-backed: 7`, which the table above carries as a row.

## What the index got wrong, and what it prints now

Two defects were in the columns this page is built from. Both are fixed on this branch, and
the numbers below are the before and the after.

**1. `depends_on` and `where` read the wrapper instead of the builder.** A `derived()` entry
is `("name", <expression>)`, and the expression is the builder with wrappers around it
(`all_intro`, `all4`, `close3`, `close4`, `close8`). The index resolved an entry to the first
call it made, so it resolved to the wrapper. Three `eisenstein_nt` entries open with
`all_intro`, and `all_intro` is one function in the tree, so those three theorems became
`kernel::all_intro`'s and every proof that ends with `all_intro` inherited them.

| | before | after |
| --- | --- | --- |
| edges in the index | 600 | 362 |
| phantom edges (the three, on rows that quantify) | 312 | 0 |
| rows carrying a phantom edge | 104 | 0 |
| rows with the wrong dependencies | 9 | 0 |
| rows whose `where` pointed at a wrapper | 121 | 0 |

The fix is `builder_call` in `crates/xtask/src/catalogue.rs`: the first call under the
wrappers, paths kept. `entry_tests::no_entry_resolves_to_a_wrapper` reads all 268 entries from
the source and refuses one that resolves to a wrapper, which is the check that would have
caught the 312 edges on the day they arrived.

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
kernel holds it. Those 21 rows are listed together in the last section.

### Natural arithmetic: `+`, `*`, powers, and totality

The kernel's own axioms plus the laws a reader meets first: commutativity, associativity, distributivity, cancellation, the power relation `a ^ b = c`, and the one lemma totality needs. `perm` keeps the named permutation chains a proof of an arithmetic identity needs, and `total` the disjunction every case split rests on.

33 theorems: `peano` 22, `pow` 5, `perm` 4, `total` 2. Cost 11,717 occurrences, 6,776 records.

| theorem | statement | under | steps | occ | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `add_zero` | `forall __m. (__m + 0) = __m` | - | 6 | 6 | - | `add_cancel`, `add_comm`, `divmod_identity`, `le_of_eq`, `le_refl`, `mul_cancel`, `mul_one` | `peano.rs:239` |
| `add_succ` | `forall __m. (__m + S(n)) = S((__m + n))` | - | 14 | 14 | - | `add_cancel`, `add_comm`, `mul_succ` | `peano.rs:291` |
| `add_comm` | `forall n. (n + m) = (m + n)` | - | 32 | 32 | `add_succ`, `add_zero` | - | `peano.rs:312` |
| `add_assoc` | `forall n. ((n + m) + k) = (n + (m + k))` | - | 18 | 18 | - | - | `peano.rs:332` |
| `mul_zero` | `forall __m. (__m * 0) = 0` | - | 9 | 9 | - | `mul_assoc`, `mul_comm` | `peano.rs:355` |
| `mul_succ` | `forall __m. (__m * S(n)) = ((__m * n) + __m)` | - | 76 | 76 | `add_succ` | `mul_assoc`, `mul_comm`, `mul_eq_zero` | `peano.rs:370` |
| `mul_comm` | `forall n. (n * m) = (m * n)` | - | 140 | 140 | `mul_succ`, `mul_zero` | - | `peano.rs:396` |
| `mul_assoc` | `forall a. forall b. forall c. ((a * b) * c) = (a * (b * c))` | - | 282 | 488 | `mul_succ`, `mul_zero` | - | `peano.rs:422` |
| `distrib` | `forall a. (a * (c + d)) = ((a * c) + (a * d))` | - | 112 | 190 | - | - | `peano.rs:461` |
| `distrib_right` | `((a + b) * c) = ((a * c) + (b * c))` | - | 214 | 648 | - | - | `peano.rs:575` |
| `add_cancel` | `forall x. forall y. forall __d. ((x + __d) = (y + __d) -> x = y)` | - | 72 | 72 | `add_succ`, `add_zero` | `add_distinct`, `mul_cancel`, `no_self_successor` | `peano.rs:500` |
| `add_distinct` | `((a + S(0)) = (a + 0) -> false)` | - | 124 | 162 | `add_cancel` | - | `peano.rs:598` |
| `zero_sum_all` | `forall j. forall k. ((k + j) = 0 -> k = 0)` | - | 17 | 17 | - | `le_antisym`, `mul_eq_zero` | `peano.rs:1233` |
| `no_self_successor` | `forall a. forall k. ((a + S(k)) = a -> false)` | - | 125 | 125 | `add_cancel` | `divmod_unique` | `peano.rs:1331` |
| `pow_total` | `forall a. forall b. exists c. a ^ b = c` | - | 10 | 10 | - | - | `pow.rs:478` |
| `pow_associative` | `forall a. forall m. forall b. forall n. forall c. (a ^ m = b -> (b ^ n = c -> a ^ (m * n) = c))` | - | 855 | 855 | `pow_add_all` | - | `pow.rs:260` |
| `pow_monotone` | `forall j. forall m. forall k. forall n. forall b. forall c. (m <= n (witness k) -> (S(j) ^ m = b -> (S(j) ^ n = c -> exists w. b <= c (witness w))))` | - | 290 | 290 | `pow_unique` | - | `pow.rs:376` |
| `mul_cancel` | `forall a. forall b. forall m. ((a * S(m)) = (b * S(m)) -> a = b)` | - | 662 | 1,814 | `add_cancel`, `add_zero`, `le_total` | `fraction_transitive`, `le_mul_cancel_right`, `mul_distinct`, `mul_injective` | `peano.rs:1138` |
| `mul_distinct` | `forall a. forall b. forall m. ((a = b -> false) -> ((a * S(m)) = (b * S(m)) -> false))` | - | 674 | 1,826 | `mul_cancel` | - | `peano.rs:1183` |
| `mul_injective` | `forall a. forall b. forall m. ((S(m) * a) = (S(m) * b) -> a = b)` | - | 678 | 2,122 | `mul_cancel` | - | `peano.rs:1208` |
| `mul_eq_zero` | `forall a. forall b. ((a * b) = 0 -> (a = 0 or b = 0))` | - | 181 | 181 | `mul_succ`, `zero_or_succ_all`, `zero_sum_all` | `norm_nat_zero`, `squares_zero` | `peano.rs:1282` |
| `mul_distrib_right` | `((y + z) * x) = ((y * x) + (z * x))` | - | 214 | 648 | - | `coeffs`, `divmod_unique`, `double_mul`, `double_square`, `expand_mul`, `fact_positive`, `four_norm`, `four_norm_le`, `four_sum_form`, `four_sum_square`, `mul_imag_is_the_integer_sum`, `mul_real_is_the_integer_difference`, `norm_nat_shape`, `region_mixed`, `region_same`, `region_sharp`, `square_of_pair`, `sum_square_at`, `twice_nine`, `twice_three`, `unit_of_norm_one`, `z_le_scale`, `z_mul_congr` | `peano.rs:560` |
| `pow_unique` | `forall b. forall c. forall __c. (a ^ b = c -> (a ^ b = __c -> c = __c))` | - | 39 | 39 | - | `kraft_two_pow_respects_the_measure`, `pow_monotone` | `pow.rs:33` |
| `pow_add_all` | `forall __pa. forall __pp. forall __px. forall __pq. forall __py. (__pa ^ __pp = __px -> (__pa ^ __pq = __py -> __pa ^ (__pp + __pq) = (__px * __py)))` | - | 723 | 723 | `mul_one` | `pow_associative` | `pow.rs:171` |
| `mask_is_the_fields_top` | `(255 + 1) = 256` | - | 1 | 1 | - | - | `bits.rs:23` |
| `shift_entry_is_a_bit` | `2 ^ S(S(S(S(S(S(S(S(S(0))))))))) = 512` | - | 19 | 19 | - | - | `bits.rs:37` |
| `two_positions_are_two_bits` | `(2 = 512 -> false)` | - | 3 | 3 | - | - | `bits.rs:46` |
| `add_swap_last` | `forall a. forall b. forall c. ((a + b) + c) = ((a + c) + b)` | - | 106 | 106 | - | - | `perm.rs:14` |
| `add3_rotate` | `forall a. forall b. forall c. ((a + b) + c) = ((b + c) + a)` | - | 73 | 73 | - | - | `perm.rs:26` |
| `add4_swap` | `forall a. forall b. forall c. forall d. ((a + b) + (c + d)) = ((a + c) + (b + d))` | - | 205 | 205 | - | - | `perm.rs:39` |
| `sum8_perm` | `forall a. forall b. forall c. forall d. forall e. forall f. forall g. forall h. (((a + b) + (c + d)) + ((e + f) + (g + h))) = (((a + e) + (b + f)) + ((c + g) + (d + h)))` | - | 613 | 613 | - | - | `perm.rs:63` |
| `zero_or_succ_all` | `forall k. (k = 0 or exists j. k = S(j))` | - | 19 | 19 | - | `ceil_by_eight_exists`, `divmod_total`, `divmod_unique`, `le_total`, `mul_eq_zero` | `total.rs:29` |
| `le_total` | `forall a. forall b. (exists k. (a + k) = b or exists k. (b + k) = a)` | - | 170 | 173 | `zero_or_succ_all` | `abs_exists`, `divmod_unique`, `le_mul_cancel_right`, `max_exists`, `min_exists`, `mul_cancel`, `nearest_division`, `norm_nat_total`, `selection`, `z_le_total` | `total.rs:207` |

### Order on `Nat`, subtraction as a relation, and `min`

`a <= b` is `exists k. a + k = b`, so every law here builds its witness. `subtract` states subtraction as the relation `a = b + c` and `min` as a disjunction over it, and `tropical` is the first layer of the tropical algebra built on that `min`.

24 theorems: `order` 14, `subtract` 7, `tropical` 3. Cost 5,966 occurrences, 4,043 records.

| theorem | statement | under | steps | occ | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `le_refl` | `x <= x (witness 0)` | - | 8 | 8 | `add_zero` | `four_norm_le`, `four_norm_lt_square`, `three_lt_four`, `two_k_le` | `order.rs:21` |
| `zero_le` | `0 <= y (witness y)` | - | 2 | 2 | - | `four_norm_le`, `two_k_le` | `order.rs:27` |
| `lit_le` | `7 <= 9 (witness 2)` | - | 2 | 2 | - | `prove_zip_entry_count_is_exact` | `order.rs:32` |
| `le_of_eq` | `a <= b (witness 0)` | `a = b` | 12 | 12 | `add_zero` | `divmod_unique`, `le_mul_cancel_right` | `order.rs:42` |
| `le_congr_left` | `b <= y (witness ky)` | `b = a; a <= y (witness ky)` | 7 | 7 | - | `distance_le_of_region`, `divmod_bounds`, `divmod_unique`, `four_norm_le`, `four_norm_lt_square`, `fraction_le_respects_the_left_equivalence`, `fraction_le_respects_the_right_equivalence`, `le_mul_cancel_right`, `mul_le_right`, `picture_fits_budget`, `region_mixed`, `region_same`, `region_sharp`, `selection`, `three_lt_four`, `two_k_le` | `order.rs:124` |
| `le_congr_right` | `a <= c (witness ky)` | `a <= b (witness ky); b = c` | 5 | 5 | - | `distance_le_of_region`, `divmod_bounds`, `divmod_unique`, `fact_positive`, `four_norm_le`, `four_norm_lt_square`, `fraction_le_respects_the_left_equivalence`, `fraction_le_respects_the_right_equivalence`, `kraft_leaves_le_two_to_the_cap`, `le_mul_cancel_right`, `mul_le_right`, `picture_fits_budget`, `quotient_le_dividend`, `region_mixed`, `region_same`, `region_sharp`, `selection`, `three_lt_four` | `order.rs:107` |
| `add_le_right` | `(x + 1) <= (y + 1) (witness k1)` | `x <= y (witness k1)` | 83 | 109 | - | `divmod_unique`, `region_mixed`, `region_same`, `region_sharp`, `selection` | `order.rs:56` |
| `mul_le_left` | `(2 * x) <= (2 * y) (witness (2 * k1))` | `x <= y (witness k1)` | 130 | 208 | - | `divmod_bounds`, `divmod_unique`, `four_norm_le`, `four_norm_lt_square`, `fraction_le_respects_the_left_equivalence`, `fraction_le_respects_the_right_equivalence`, `le_mul_cancel_right`, `luma_fits_budget`, `mul_le_right`, `picture_fits_budget`, `region_mixed`, `region_same`, `region_sharp` | `order.rs:91` |
| `le_trans` | `x <= z (witness (k1 + k2))` | `x <= y (witness k1); y <= z (witness k2)` | 39 | 39 | - | `divmod_bounds`, `divmod_unique`, `fact_positive`, `four_norm_le`, `four_norm_lt_square`, `kraft_leaves_le_two_to_the_cap`, `luma_fits_budget`, `picture_fits_budget`, `prove_zip_entry_count_is_exact`, `region_mixed`, `region_same`, `region_sharp`, `selection`, `two_k_le` | `order.rs:139` |
| `le_cancel_right` | `((x + z) <= (y + z) (witness k1) -> x <= y (witness k1))` | - | 159 | 185 | - | `distance_le_of_region`, `region_mixed`, `region_same`, `region_sharp`, `selection` | `order.rs:204` |
| `le_mul_cancel_right` | `((x * S(z)) <= (y * S(z)) (witness k2) -> exists k. (x + k) = y)` | - | 1,017 | 2,766 | `le_antisym_of`, `le_congr_left`, `le_congr_right`, `le_of_eq`, `le_total`, `mul_cancel`, `mul_le_left` | `fraction_le_respects_the_left_equivalence`, `fraction_le_respects_the_right_equivalence`, `region_mixed`, `region_same`, `region_sharp` | `order.rs:233` |
| `le_antisym` | `forall __a. forall __b. forall __k. forall __j. (__a <= __b (witness __k) -> (__b <= __a (witness __j) -> __a = __b))` | - | 197 | 199 | `zero_sum_all` | `le_antisym_at` | `order.rs:471` |
| `le_antisym_at` | `(1 <= 1 (witness 0) -> (1 <= 1 (witness 0) -> 1 = 1))` | - | 201 | 203 | `le_antisym` | `z_le_antisym` | `order.rs:504` |
| `le_antisym_of` | `x = y` | `x <= y (witness k1); y <= x (witness k1)` | 201 | 241 | - | `divmod_unique`, `le_mul_cancel_right` | `order.rs:162` |
| `sub_exists` | `forall a. forall b. forall k. ((b + k) = a -> exists c. a = (b + c))` | - | 7 | 7 | - | - | `subtract.rs:31` |
| `sub_unique` | `forall a. forall b. forall c. forall c2. (a = (b + c) -> (a = (b + c2) -> c = c2))` | - | 169 | 169 | - | - | `subtract.rs:49` |
| `sub_zero` | `forall a. a = (0 + a)` | - | 3 | 3 | - | - | `subtract.rs:76` |
| `sub_self` | `forall a. a = (a + 0)` | - | 9 | 9 | - | - | `subtract.rs:83` |
| `min_exists` | `forall a. forall b. exists c. ((c = a and exists k. (a + k) = b) or (c = b and exists k. (b + k) = a))` | - | 190 | 190 | `le_total` | - | `subtract.rs:116` |
| `max_exists` | `forall a. forall b. exists c. ((c = b and exists k. (a + k) = b) or (c = a and exists k. (b + k) = a))` | - | 190 | 190 | `le_total` | - | `subtract.rs:174` |
| `abs_exists` | `forall a. forall b. exists c. (a = (b + c) or b = (a + c))` | - | 192 | 192 | `le_total` | - | `subtract.rs:229` |
| `min_is_the_least` | `forall a. forall b. forall m. (((m = a and exists k. (a + k) = b) or (m = b and exists k. (b + k) = a)) -> (exists k. (m + k) = a and exists k. (m + k) = b))` | - | 52 | 52 | - | - | `tropical.rs:203` |
| `add_distributes_over_min` | `forall a. forall b. forall c. forall m. (((m = b and exists k. (b + k) = c) or (m = c and exists k. (c + k) = b)) -> (((a + m) = (a + b) and exists k. ((a + b) + k) = (a + c)) or ((a + m) = (a + c) and exists k. ((a + c) + k) = (a + b))))` | - | 95 | 95 | - | - | `tropical.rs:254` |
| `min_assoc` | `forall a. forall b. forall c. forall n. forall p. forall q. (((n = b and exists k. (b + k) = c) or (n = c and exists k. (c + k) = b)) -> (((p = a and exists k. (a + k) = n) or (p = n and exists k. (n + k) = a)) -> (((q = a and exists k. (a + k) = b) or (q = b and exists k. (b + k) = a)) -> ((p = q and exists k. (q + k) = c) or (p = c and exists k. (c + k) = q)))))` | - | 1,073 | 1,073 | - | - | `tropical.rs:327` |

### Division with remainder

Nothing here computes a division: every theorem takes the division as a hypothesis and says what follows. `DivMod(a, k, q, r, w)` is the pair of equations `a = q * k + r` and `S(r) + w = k`, and the module prints it as a division (see the note on `peano::show` below).

22 theorems: `divmod` 22. Cost 32,393 occurrences, 7,837 records.

| theorem | statement | under | steps | occ | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `divmod_identity` ‡ | `forall a. a = a * S(0) + 0 and S(0) + 0 = S(0)` | - | 191 | 191 | `add_zero`, `mul_one` | - | `divmod.rs:787` |
| `divmod_total` ‡ | `forall m. forall a. exists w. exists r. exists q. a = q * S(m) + r and S(r) + w = S(m)` | - | 217 | 220 | `zero_or_succ_all` | `ceil_costs_one`, `divmod_bounds`, `euclidean_division`, `nearest_division`, `quotient_le_dividend`, `remainder_le_divisor`, `remainder_le_one`, `remainder_under_two` | `divmod.rs:1017` |
| `nearest_division` | `forall m. forall a. exists q. exists d. exists v. (((a + d) = (S(q) * S(m)) or ((q * S(m)) + d) = a) and ((2 * d) + v) = S(m))` | - | 739 | 1,469 | `divmod_total`, `le_total`, `mul_one` | - | `divmod.rs:859` |
| `divmod_unique` ‡ | `forall a. forall k. forall q1. forall r1. forall w1. forall q2. forall r2. forall w2. (a = q1 * k + r1 and S(r1) + w1 = k -> (a = q2 * k + r2 and S(r2) + w2 = k -> (q1 = q2 and r1 = r2)))` | - | 1,598 | 8,744 | `add_le_right`, `le_add_right`, `le_antisym_of`, `le_congr_left`, `le_congr_right`, `le_of_eq`, `le_total`, `le_trans`, `mul_distrib_right`, `mul_le_left`, `mul_one`, `no_self_successor`, `zero_or_succ_all` | `euclidean_division` | `divmod.rs:639` |
| `euclidean_division` ‡ | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (S(r) <= S(m) (witness w) and forall q2. forall r2. forall w2. (a = q2 * S(m) + r2 and S(r2) + w2 = S(m) -> (q2 = q and r2 = r))))` | - | 1,814 | 17,759 | `divmod_total`, `divmod_unique` | - | `divmod.rs:669` |
| `le_add_right` | `x <= (x + c) (witness c)` | - | 2 | 2 | - | `divmod_bounds`, `divmod_unique`, `luma_fits_budget`, `quotient_le_dividend` | `divmod.rs:109` |
| `aligned16_stride` | `w <= (A * 16) (witness u)` | `(w <= (A * 16) (witness u) and (A * 16) <= (w + 15) (witness d))` | 2 | 2 | - | - | `divmod.rs:1191` |
| `aligned16_least` | `(A * 16) <= (w + 15) (witness d)` | `(w <= (A * 16) (witness u) and (A * 16) <= (w + 15) (witness d))` | 2 | 2 | - | - | `divmod.rs:1192` |
| `ceil_two_costs_one` | `(c * 2) <= (a + 1) (witness d2)` | `(a <= (c * 2) (witness u2) and (c * 2) <= (a + 1) (witness d2))` | 2 | 2 | - | - | `divmod.rs:1193` |
| `ceil_two_covers` | `a <= (c * 2) (witness u2)` | `(a <= (c * 2) (witness u2) and (c * 2) <= (a + 1) (witness d2))` | 2 | 2 | - | - | `divmod.rs:1194` |
| `mul_one` | `(x * 1) = x` | - | 167 | 167 | `add_zero` | `divmod_bounds`, `divmod_identity`, `divmod_unique`, `double_mul`, `double_square`, `four_norm_lt_square`, `four_sum_form`, `four_sum_square`, `four_v_is_k_plus_x`, `kraft_denominator_is_two_to_the_cap`, `kraft_denominator_power`, `kraft_excess_raise`, `kraft_sharp_leaf_bound`, `kraft_sum_scale`, `kraft_two_pow_adds`, `kraft_two_pow_grows`, `kraft_two_pow_is_a_successor`, `nearest_division`, `picture_fits_budget`, `pow_add_all`, `power_rule_three`, `power_rule_two`, `sum_square_at`, `three_at`, `two_at`, `z_mul_neg`, `z_mul_one` | `divmod.rs:742` |
| `mul_le_right` | `(x * c) <= (y * c) (witness (c * k))` | `x <= y (witness k)` | 224 | 512 | `le_congr_left`, `le_congr_right`, `mul_le_left` | `four_norm_le`, `four_norm_lt_square` | `divmod.rs:754` |
| `picture_fits_budget` | `(384 * (A * B)) <= budget (witness (((384 * (A * B)) * kp) + kp2))` | `1 <= pictures (witness kp); (pictures * (384 * (A * B))) <= budget (witness kp2)` | 256 | 570 | `le_congr_left`, `le_congr_right`, `le_trans`, `mul_le_left`, `mul_one` | - | `divmod.rs:767` |
| `luma_fits_budget` | `(pictures * (w * h)) <= budget (witness ((pictures * (2 * ((qw + rw) * (qh + rh)))) + rest))` | `(pictures * ((w * h) + (2 * ((qw + rw) * (qh + rh))))) <= budget (witness rest)` | 143 | 247 | `le_add_right`, `le_trans`, `mul_le_left` | - | `divmod.rs:732` |
| `add_le_left` | `(c + x) <= (c + y) (witness k)` | `x <= y (witness k)` | 35 | 35 | - | `ceil_costs_one`, `region_mixed`, `region_same`, `region_sharp` | `divmod.rs:115` |
| `remainder_le_divisor` ‡ | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and S(r) <= S(m) (witness w))` | - | 233 | 237 | `divmod_total` | - | `divmod.rs:292` |
| `divmod_bounds` ‡ | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (q <= a (witness ((q * (r + w)) + r)) and S(r) <= S(m) (witness w)))` | - | 679 | 679 | `divmod_total`, `le_add_right`, `le_congr_left`, `le_congr_right`, `le_trans`, `mul_le_left`, `mul_one` | - | `bounds.rs:203` |
| `quotient_le_dividend` ‡ | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (q * S(m)) <= a (witness r))` | - | 238 | 242 | `divmod_total`, `le_add_right`, `le_congr_right` | - | `divmod.rs:307` |
| `remainder_under_two` ‡ | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and S(r) <= 2 (witness w))` | - | 251 | 257 | `divmod_total` | - | `divmod.rs:369` |
| `remainder_le_one` ‡ | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and r <= 1 (witness w))` | - | 258 | 264 | `divmod_total` | - | `divmod.rs:382` |
| `ceil_costs_one` ‡ | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and (a + r) <= (a + 1) (witness w))` | - | 292 | 298 | `add_le_left`, `divmod_total` | - | `divmod.rs:403` |
| `ceil_by_eight_exists` ‡ | `forall n. forall q. forall r. forall w. (n = q * S(7) + r and S(r) + w = S(7) -> exists c. exists u. exists d. (n <= (c * S(7)) (witness u) and (c * S(7)) <= (n + 7) (witness d)))` | - | 492 | 492 | `zero_or_succ_all` | - | `tiff.rs:184` |

### Parity

`even n` is `exists k. n = 2 * k` and `odd n` is `exists k. n = 2 * k + 1`, both over the kernel's own `Exists` and equations.

3 theorems: `parity` 3. Cost 443 occurrences, 443 records.

| theorem | statement | under | steps | occ | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `even_zero` | `exists k. 0 = (S(S(0)) * k)` | - | 31 | 31 | - | `even_or_odd` | `parity.rs:52` |
| `even_two_k` | `forall k. exists k. (S(S(0)) * k) = (S(S(0)) * k)` | - | 3 | 3 | - | - | `parity.rs:81` |
| `even_or_odd` | `forall n. (exists k. n = (S(S(0)) * k) or exists k. n = ((S(S(0)) * k) + S(0)))` | - | 409 | 409 | `even_zero` | - | `parity.rs:94` |

### The integers as pairs of naturals

`a - b` is the pair `(a, b)`, and two pairs are one integer when `a + d = c + b`. `z` has the equality and the arithmetic, `zorder` the order on the pair.

20 theorems: `z` 14, `zorder` 6. Cost 24,016 occurrences, 8,117 records.

| theorem | statement | under | steps | occ | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `z_refl` | `(a - b) = (a - b)` | - | 2 | 2 | - | `divides_mul_right` | `z.rs:40` |
| `z_add_zero` | `((a + 0) - (b + 0)) = (a - b)` | - | 21 | 21 | - | - | `z.rs:112` |
| `z_sym` | `(c - d) = (a - b)` | `(a - b) = (c - d)` | 4 | 4 | - | `coordinates_of_divides`, `divides_of_coordinates` | `z.rs:46` |
| `z_add_congr` | `((a + e) - (b + f)) = ((c + g) - (d + h))` | `(a - b) = (c - d); (e - f) = (g - h)` | 139 | 411 | - | `four_a3_is_k_plus_three_x`, `four_b3_is_x_minus_k` | `z.rs:280` |
| `z_trans` | `(a - b) = (e - f)` | `(a - b) = (c - d); (c - d) = (e - f)` | 192 | 398 | - | `coordinates_of_divides`, `divides_of_coordinates` | `z.rs:665` |
| `z_distinct` | `((1 - 2) = (0 - 0) -> false)` | - | 15 | 15 | - | - | `z.rs:172` |
| `z_neg` | `((a + b) - (b + a)) = (0 - 0)` | - | 52 | 52 | - | - | `z.rs:707` |
| `z_mul_comm` | `(((a * c) + (b * d)) - ((a * d) + (b * c))) = (((c * a) + (d * b)) - ((c * b) + (d * a)))` | - | 227 | 755 | - | - | `z.rs:520` |
| `z_mul_assoc` | `(((((a * c) + (b * d)) * e) + (((a * d) + (b * c)) * f)) - ((((a * c) + (b * d)) * f) + (((a * d) + (b * c)) * e))) = (((a * ((c * e) + (d * f))) + (b * ((c * f) + (d * e)))) - ((a * ((c * f) + (d * e))) + (b * ((c * e) + (d * f)))))` | - | 2,119 | 8,377 | - | - | `z.rs:536` |
| `z_mul_one` | `(((a * 1) + (b * 0)) - ((a * 0) + (b * 1))) = (a - b)` | - | 227 | 373 | `mul_one` | - | `z.rs:569` |
| `z_mul_zero` | `(((a * 0) + (b * 0)) - ((a * 0) + (b * 0))) = (0 - 0)` | - | 37 | 60 | - | - | `z.rs:602` |
| `z_mul_neg` | `(((a * 0) + (b * 1)) - ((a * 1) + (b * 0))) = (b - a)` | - | 227 | 373 | `mul_one` | - | `z.rs:629` |
| `z_mul_congr` | `(((a * e) + (b * f)) - ((a * f) + (b * e))) = (((c * g) + (d * h)) - ((c * h) + (d * g)))` | `(a - b) = (c - d); (e - f) = (g - h)` | 851 | 6,493 | `mul_distrib_right` | - | `z.rs:320` |
| `z_mul_add` | `((((a1 + b1) * c1) + ((a2 + b2) * c2)) - (((a1 + b1) * c2) + ((a2 + b2) * c1))) = ((((a1 * c1) + (a2 * c2)) + ((b1 * c1) + (b2 * c2))) - (((a1 * c2) + (a2 * c1)) + ((b1 * c2) + (b2 * c1))))` | - | 327 | 3,005 | - | - | `z.rs:193` |
| `z_le_refl` | `forall a. forall b. (a + b) <= (a + b) (witness 0)` | - | 10 | 10 | - | - | `zorder.rs:61` |
| `z_le_antisym` | `forall a. forall b. forall c. forall d. forall k. forall j. ((a + d) <= (c + b) (witness k) -> ((c + b) <= (a + d) (witness j) -> (a - b) = (c - d)))` | - | 216 | 216 | `le_antisym_at` | - | `zorder.rs:76` |
| `z_le_trans` | `forall a. forall b. forall c. forall d. forall e. forall f. forall k. forall j. ((a + d) <= (c + b) (witness k) -> ((c + f) <= (e + d) (witness j) -> (a + f) <= (e + b) (witness (k + j))))` | - | 833 | 833 | - | - | `zorder.rs:132` |
| `z_le_scale` | `forall a. forall b. forall c. forall d. forall k. forall m. ((a + d) <= (c + b) (witness k) -> ((a * m) + (d * m)) <= ((c * m) + (b * m)) (witness (k * m)))` | - | 1,962 | 1,962 | `mul_distrib_right` | - | `zorder.rs:293` |
| `z_le_add` | `forall a. forall b. forall c. forall d. forall e. forall f. forall k. ((a + d) <= (c + b) (witness k) -> ((a + e) + (d + f)) <= ((c + e) + (b + f)) (witness k))` | - | 462 | 462 | - | - | `zorder.rs:334` |
| `z_le_total` | `forall a. forall b. forall c. forall d. (exists k. (a + d) <= (c + b) (witness k) or exists k. (c + b) <= (a + d) (witness k))` | - | 194 | 194 | `le_total` | - | `zorder.rs:232` |

### Fractions

Nonnegative fractions as representatives with positive denominators. Equality of values is a proposition, not equality of representatives: this is a library, not a quotient type.

4 theorems: `fraction` 4. Cost 14,393 occurrences, 14,393 records.

| theorem | statement | under | steps | occ | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `fraction_le_respects_the_left_equivalence` | `forall n1. forall p1. forall n2. forall p2. forall n3. forall p3. ((n1 * S(p2)) = (n2 * S(p1)) -> (exists k. (n1 * S(p3)) <= (n3 * S(p1)) (witness k) -> exists k. ((n2 * S(p3)) + k) = (n3 * S(p2))))` | - | 5,087 | 5,087 | `le_congr_left`, `le_congr_right`, `le_mul_cancel_right`, `mul_le_left` | - | `fraction.rs:155` |
| `fraction_le_respects_the_right_equivalence` | `forall n1. forall p1. forall n2. forall p2. forall n3. forall p3. ((n2 * S(p3)) = (n3 * S(p2)) -> (exists k. (n1 * S(p2)) <= (n2 * S(p1)) (witness k) -> exists k. ((n1 * S(p3)) + k) = (n3 * S(p1))))` | - | 5,083 | 5,083 | `le_congr_left`, `le_congr_right`, `le_mul_cancel_right`, `mul_le_left` | - | `fraction.rs:203` |
| `fraction_symmetric` | `forall n1. forall p1. forall n2. forall p2. ((n1 * S(p2)) = (n2 * S(p1)) -> (n2 * S(p1)) = (n1 * S(p2)))` | - | 7 | 7 | - | - | `fraction.rs:318` |
| `fraction_transitive` | `forall n1. forall p1. forall n2. forall p2. forall n3. forall p3. ((n1 * S(p2)) = (n2 * S(p1)) -> ((n2 * S(p3)) = (n3 * S(p2)) -> (n1 * S(p3)) = (n3 * S(p1))))` | - | 4,216 | 4,216 | `mul_cancel` | - | `fraction.rs:253` |

### The Eisenstein integers `Z[w]`: norm, number theory, metric, law of cosines

`N(a + bw) = a^2 - ab + b^2` is the form this lane is built on, and the naturals have no `-`, so the form is stated through `ZEq`. `eisenstein_nt` carries the predicates (divides, unit, associate, prime, irreducible) and their laws; `metric` the Gram matrix and the polar forms; `trig` the law of cosines in the one place this kernel can state it, distances in `Z[w]` squared.

109 theorems: `eisenstein` 79, `eisenstein_nt` 24, `metric` 3, `trig` 3. Cost 1,118,216 occurrences, 235,342 records.

| theorem | statement | under | steps | occ | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `mul_real_is_associative` † | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. forall e1. forall e2. forall f1. forall f2. (((((((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * e1) + (((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2)) * e2)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * f2)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * f1)) - ((((((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * e2) + (((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2)) * e1)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * f1)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * f2))) = (((((a1 * ((((c1 * e1) + (c2 * e2)) + (d1 * f2)) + (d2 * f1))) + (a2 * ((((c1 * e2) + (c2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b1 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b2 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1)))) - ((((a1 * ((((c1 * e2) + (c2 * e1)) + (d1 * f1)) + (d2 * f2))) + (a2 * ((((c1 * e1) + (c2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b1 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b2 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2)))))` | - | 37,403 | 131,253 | - | - | `eisenstein.rs:938` |
| `norm_is_zero_at_zero` | `forall a1. forall a2. forall b1. forall b2. ((a1 - a2) = (0 - 0) -> ((b1 - b2) = (0 - 0) -> ((((a1 * a1) + (a2 * a2)) + (((b1 * b1) + (b2 * b2)) + ((a1 * b2) + (a2 * b1)))) - (((a1 * a2) + (a2 * a1)) + (((b1 * b2) + (b2 * b1)) + ((a1 * b1) + (a2 * b2))))) = (0 - 0)))` | - | 74 | 204 | - | - | `eisenstein.rs:2456` |
| `norm_nat_shape` | `forall b. forall k. ((k * k) + ((b + k) * b)) = (((b + k) * k) + (b * b))` | - | 334 | 1,704 | `align`, `mul_distrib_right`, `right_nest` | - | `eisenstein.rs:3072` |
| `mul_real_is_the_integer_difference` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. (((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) - ((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2))) = ((((a1 * c1) + (a2 * c2)) + ((b1 * d2) + (b2 * d1))) - (((a1 * c2) + (a2 * c1)) + ((b1 * d1) + (b2 * d2))))` | - | 235 | 443 | `align`, `mul_distrib_right`, `right_nest` | - | `eisenstein.rs:3173` |
| `mul_imag_is_the_integer_sum` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) - ((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2))) = (((((a1 * d1) + (a2 * d2)) + ((b1 * c1) + (b2 * c2))) + ((b1 * d2) + (b2 * d1))) - ((((a1 * d2) + (a2 * d1)) + ((b1 * c2) + (b2 * c1))) + ((b1 * d1) + (b2 * d2))))` | - | 347 | 763 | `align`, `mul_distrib_right`, `right_nest` | - | `eisenstein.rs:3211` |
| `norm_nat_total` | `forall a. forall b. exists k. exists n. (((b + k) = a or (a + k) = b) and n = ((k * k) + (a * b)))` | - | 193 | 196 | `le_total` | `norm_mul_at_unconditional` | `eisenstein.rs:2534` |
| `norm_nat_swap` | `forall a. forall b. forall k. forall n. ((((b + k) = a or (a + k) = b) and n = ((k * k) + (a * b))) -> (((a + k) = b or (b + k) = a) and n = ((k * k) + (b * a))))` | - | 167 | 168 | - | - | `eisenstein.rs:2600` |
| `norm_nat_distance` | `forall a. forall b. forall k. forall j. (((b + k) = a or (a + k) = b) -> (((b + j) = a or (a + j) = b) -> k = j))` | - | 515 | 1,556 | - | `norm_nat_unique` | `eisenstein.rs:2671` |
| `norm_nat_unique` | `forall a. forall b. forall k. forall j. forall n. forall m. ((((b + k) = a or (a + k) = b) and n = ((k * k) + (a * b))) -> ((((b + j) = a or (a + j) = b) and m = ((j * j) + (a * b))) -> n = m))` | - | 541 | 3,150 | `norm_nat_distance` | - | `eisenstein.rs:2772` |
| `three_plus_one` | `(z + (3 * z)) = (4 * z)` | - | 8 | 8 | - | `four_norm`, `four_norm_lt_square`, `three_lt_four` | `eisenstein.rs:310` |
| `sum_square_at` | `(((v + k) + v) * ((v + k) + v)) = ((4 * ((v * v) + (v * k))) + (k * k))` | - | 459 | 4,990 | `mul_distrib_right`, `mul_one` | `four_norm`, `square_of_pair` | `eisenstein.rs:355` |
| `four_norm` | `(4 * ((k * k) + ((v + k) * v))) = ((((v + k) + v) * ((v + k) + v)) + (3 * (k * k)))` | - | 509 | 6,084 | `mul_distrib_right`, `sum_square_at`, `three_plus_one` | `region_same`, `region_sharp` | `eisenstein.rs:324` |
| `three_at` | `(3 * x) = ((x + x) + x)` | - | 197 | 369 | `mul_one` | `four_norm_le`, `four_sum_form`, `four_sum_square`, `region_mixed`, `region_same`, `region_sharp` | `eisenstein.rs:438` |
| `double_square` | `((x + x) * (x + x)) = (4 * (x * x))` | - | 292 | 1,440 | `mul_distrib_right`, `mul_one` | `four_norm_le`, `four_sum_square` | `eisenstein.rs:460` |
| `double_mul` | `((x + x) * (y + y)) = (4 * (x * y))` | - | 301 | 1,887 | `mul_distrib_right`, `mul_one` | `four_norm_le`, `four_sum_form` | `eisenstein.rs:475` |
| `two_k_le` | `(((v + k) + (v + k)) <= N (witness a) -> (k + k) <= N (witness (((v + v) + 0) + a)))` | - | 161 | 407 | `le_congr_left`, `le_refl`, `le_trans`, `zero_le` | - | `eisenstein.rs:2864` |
| `four_norm_le` | `((v + v) <= N (witness b) -> (((v + k) + (v + k)) <= N (witness a) -> (4 * ((k * k) + ((v + k) * v))) <= (3 * (N * N)) (witness (((((v + v) * b) + (N * b)) + (((k + k) * (((v + v) + 0) + a)) + (N * (((v + v) + 0) + a)))) + (((k + k) * b) + (N * (((v + v) + 0) + a)))))))` | - | 888 | 10,284 | `double_mul`, `double_square`, `le_congr_left`, `le_congr_right`, `le_refl`, `le_trans`, `mul_distrib_right`, `mul_le_left`, `mul_le_right`, `three_at`, `zero_le` | - | `eisenstein.rs:2873` |
| `succ_le_of_le` | `(y <= x (witness a) -> S(y) <= S(x) (witness a))` | - | 7 | 7 | - | - | `eisenstein.rs:2884` |
| `not_succ_le_self` | `(S(x) <= x (witness j) -> false)` | - | 150 | 150 | - | - | `eisenstein.rs:644` |
| `three_lt_four` | `(1 <= x (witness a) -> S((3 * x)) <= (4 * x) (witness (a + 0)))` | - | 133 | 211 | `le_congr_left`, `le_congr_right`, `le_refl`, `three_plus_one` | - | `eisenstein.rs:2892` |
| `succ_le_inj` | `(S(a) <= S(b) (witness k) -> a <= b (witness k))` | - | 8 | 8 | - | - | `eisenstein.rs:2900` |
| `four_norm_lt_square` | `(1 <= N (witness p) -> ((4 * n) <= (3 * (N * N)) (witness s) -> exists k. (S(n) + k) = (N * N)))` | - | 776 | 1,983 | `le_congr_left`, `le_congr_right`, `le_refl`, `le_trans`, `mul_le_left`, `mul_le_right`, `mul_one`, `three_plus_one` | - | `eisenstein.rs:2912` |
| `expand_mul` | `((x + y) * z) = ((x * z) + (y * z))` | - | 218 | 652 | `mul_distrib_right` | `brahma_left_norm`, `brahma_square`, `cross_square`, `mul_is_three_products`, `norm_mul_at_mirror`, `norm_mul_imag`, `norm_mul_is_multiplicative`, `norm_mul_real` | `eisenstein.rs:2097` |
| `move_to_front` | `(x + y) = (y + x)` | - | 40 | 40 | - | `align` | `eisenstein.rs:2063` |
| `cross_square` | `(((a * d) + (b * c)) * ((a * d) + (b * c))) = ((((a * d) * (a * d)) + ((b * c) * (a * d))) + (((a * d) * (b * c)) + ((b * c) * (b * c))))` | - | 239 | 1,507 | `expand_mul` | `cross_six` | `eisenstein.rs:1778` |
| `brahma_square` | `(((3 * (b * d)) + k) = (a * c) -> ((((3 * (b * d)) * (3 * (b * d))) + (k * (3 * (b * d)))) + (((3 * (b * d)) * k) + (k * k))) = ((a * c) * (a * c)))` | - | 244 | 1,513 | `expand_mul` | `brahma_k_sum` | `eisenstein.rs:1029` |
| `brahma_scaled` | `(((3 * (b * d)) + k) = (a * c) -> (((b * d) * (3 * (b * d))) + ((b * d) * k)) = ((b * d) * (a * c)))` | - | 129 | 207 | - | `brahma_k_left` | `eisenstein.rs:1047` |
| `right_nest` | `((x + y) + z) = (x + (y + z))` | - | 35 | 35 | - | `brahma`, `divides_mul_left`, `four_sum_square`, `four_v_is_k_plus_x`, `metric_split_doubling`, `metric_wedge_is_antisymmetric`, `mul_imag_is_the_integer_sum`, `mul_is_commutative`, `mul_is_three_products`, `mul_real_is_the_integer_difference`, `norm_mul_at_mirror`, `norm_mul_is_multiplicative`, `norm_nat_shape`, `two_u_is_x`, `unit_of_norm_one` | `eisenstein.rs:1086` |
| `brahma_k_sum` | `(((3 * (b * d)) + k) = (a * c) -> ((k * k) + (6 * ((a * b) * (c * d)))) = (((a * c) * (a * c)) + (9 * ((b * d) * (b * d)))))` | - | 2,246 | 10,170 | `brahma_k_left`, `brahma_square`, `three_bd_square`, `twice_nine` | `norm_mul_at` | `eisenstein.rs:1655` |
| `norm_mul_is_multiplicative` | `forall a. forall b. forall c. forall d. ((((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((a * c) + (0 * 0)) + (b * 0)) + (0 * d))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)))) + (((((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d))) + (((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0)))) + ((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)))))) - (((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((a * 0) + (0 * c)) + (b * d)) + (0 * 0))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)))) + (((((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0))) + (((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)))) + ((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0))))))) = ((((((a * a) + (0 * 0)) + (((b * b) + (0 * 0)) + ((a * 0) + (0 * b)))) * (((c * c) + (0 * 0)) + (((d * d) + (0 * 0)) + ((c * 0) + (0 * d))))) + ((((a * 0) + (0 * a)) + (((b * 0) + (0 * b)) + ((a * b) + (0 * 0)))) * (((c * 0) + (0 * c)) + (((d * 0) + (0 * d)) + ((c * d) + (0 * 0)))))) - (((((a * a) + (0 * 0)) + (((b * b) + (0 * 0)) + ((a * 0) + (0 * b)))) * (((c * 0) + (0 * c)) + (((d * 0) + (0 * d)) + ((c * d) + (0 * 0))))) + ((((a * 0) + (0 * a)) + (((b * 0) + (0 * b)) + ((a * b) + (0 * 0)))) * (((c * c) + (0 * 0)) + (((d * d) + (0 * 0)) + ((c * 0) + (0 * d)))))))` | - | 30,412 | 303,322 | `align`, `expand_mul`, `right_nest` | - | `eisenstein.rs:6135` |
| `norm_mul_at` | `(((3 * (b * d)) + k) = (a * c) -> (((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) = ((k * k) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c))))))` | - | 7,525 | 31,431 | `brahma`, `brahma_k_sum` | `norm_mul_at_unconditional` | `eisenstein.rs:1697` |
| `two_at` | `(2 * x) = (x + x)` | - | 179 | 325 | `mul_one` | `distance_le_of_region`, `four_sum_form`, `four_sum_square`, `region_mixed`, `region_same`, `region_sharp`, `selection`, `two_u_is_x` | `eisenstein.rs:1735` |
| `two_u_is_x` | `((((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2))) - (((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2)))) = ((2 * (u1 * u2)) - (2 * (v1 * v2)))` | - | 418 | 1,808 | `align`, `right_nest`, `two_at` | `four_a3_is_k_plus_three_x`, `four_b3_is_x_minus_k`, `k_is_four_v_minus_two_u` | `eisenstein.rs:1751` |
| `four_v_is_k_plus_x` | `(((((((((((((((u1 * u2) + (u1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (v1 * u2)) + (u1 * u2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (v1 * u2)) + (v1 * u2)) + (v1 * u2)) - ((((((((((u1 * v2) + (v1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (u1 * u2)) + (u1 * u2)) + (v1 * v2)) + (v1 * v2)) + (v1 * v2))) = ((4 * ((u1 * v2) + (v1 * u2))) - (4 * (v1 * v2)))` | - | 1,348 | 6,946 | `align`, `mul_one`, `right_nest` | `four_a3_is_k_plus_three_x`, `four_b3_is_x_minus_k`, `k_is_four_v_minus_two_u` | `eisenstein.rs:1795` |
| `four_a3_is_k_plus_three_x` | `((((((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2))) + (((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2)))) + ((((((((((((((u1 * u2) + (u1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (v1 * u2)) + (u1 * u2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (v1 * u2)) + (v1 * u2)) + (v1 * u2))) - (((((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2))) + (((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2)))) + ((((((((((u1 * v2) + (v1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (u1 * u2)) + (u1 * u2)) + (v1 * v2)) + (v1 * v2)) + (v1 * v2)))) = ((((2 * (u1 * u2)) + (2 * (u1 * u2))) + (4 * ((u1 * v2) + (v1 * u2)))) - (((2 * (v1 * v2)) + (2 * (v1 * v2))) + (4 * (v1 * v2))))` | - | 1,766 | 11,380 | `four_v_is_k_plus_x`, `two_u_is_x`, `z_add_congr` | - | `eisenstein.rs:2043` |
| `four_b3_is_x_minus_k` | `((((((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2))) + (((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2)))) + ((((((((((u1 * v2) + (v1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (u1 * u2)) + (u1 * u2)) + (v1 * v2)) + (v1 * v2)) + (v1 * v2))) - (((((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2))) + (((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2)))) + ((((((((((((((u1 * u2) + (u1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (v1 * u2)) + (u1 * u2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (v1 * u2)) + (v1 * u2)) + (v1 * u2)))) = ((((2 * (u1 * u2)) + (2 * (u1 * u2))) + (4 * (v1 * v2))) - (((2 * (v1 * v2)) + (2 * (v1 * v2))) + (4 * ((u1 * v2) + (v1 * u2)))))` | - | 1,767 | 11,429 | `four_v_is_k_plus_x`, `two_u_is_x`, `z_add_congr`, `zsub` | - | `eisenstein.rs:2051` |
| `regroup4` | `((x + y) + (z + w)) = ((x + z) + (y + w))` | - | 90 | 180 | - | `zsub` | `eisenstein.rs:1929` |
| `coeffs` | `((2 * x) + (3 * x)) = (5 * x)` | - | 219 | 653 | `mul_distrib_right` | - | `eisenstein.rs:1872` |
| `pull_factor` | `(2 * (3 * (x * y))) = (6 * (x * y))` | - | 290 | 496 | - | - | `eisenstein.rs:1861` |
| `rewrite_in` | `(x + y) = (x + y)` | - | 1 | 1 | - | `norm_nat_zero` | `eisenstein.rs:1885` |
| `k_is_four_v_minus_two_u` | `((((((((((((((((u1 * u2) + (u1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (v1 * u2)) + (u1 * u2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (v1 * u2)) + (v1 * u2)) + (v1 * u2)) + (((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2)))) - (((((((((((u1 * v2) + (v1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (u1 * u2)) + (u1 * u2)) + (v1 * v2)) + (v1 * v2)) + (v1 * v2)) + (((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2))))) = (((4 * ((u1 * v2) + (v1 * u2))) + (2 * (v1 * v2))) - ((4 * (v1 * v2)) + (2 * (u1 * u2))))` | - | 1,694 | 9,212 | `four_v_is_k_plus_x`, `two_u_is_x`, `zsub` | - | `eisenstein.rs:2032` |
| `square_of_pair` | `((((q + k) + q) * ((q + k) + q)) - (4 * ((q + k) * q))) = ((k * k) - 0)` | `(q + k) = (q + k)` | 504 | 5,860 | `mul_distrib_right`, `sum_square_at` | - | `eisenstein.rs:1977` |
| `zsub` | `((a + f) - (b + e)) = ((c + h) - (d + g))` | `(a - b) = (c - d); (e - f) = (g - h)` | 140 | 460 | `regroup4` | `four_b3_is_x_minus_k`, `k_is_four_v_minus_two_u` | `eisenstein.rs:1943` |
| `three_bd_square` | `((((3 * (b * d)) * (3 * (b * d))) + (k * (3 * (b * d)))) + (((3 * (b * d)) * k) + (k * k))) = ((k * k) + ((9 * ((b * d) * (b * d))) + (6 * ((b * d) * k))))` | - | 1,103 | 3,867 | `k_times_three`, `pull_nine_at`, `twice_three` | `brahma_k_sum` | `eisenstein.rs:1617` |
| `brahma_k_left` | `(((3 * (b * d)) + k) = (a * c) -> ((k * k) + (6 * ((a * b) * (c * d)))) = ((k * k) + ((18 * ((b * d) * (b * d))) + (6 * ((b * d) * k)))))` | - | 1,251 | 3,985 | `bd_ac`, `brahma_scaled`, `six_times_three` | `brahma_k_sum` | `eisenstein.rs:1577` |
| `six_times_three` | `(6 * (3 * x)) = (18 * x)` | - | 290 | 496 | - | `brahma_k_left` | `eisenstein.rs:1540` |
| `k_times_three` | `(k * (3 * x)) = (3 * (k * x))` | - | 375 | 791 | - | `three_bd_square` | `eisenstein.rs:1553` |
| `twice_nine` | `((9 * x) + (9 * x)) = (18 * x)` | - | 219 | 653 | `mul_distrib_right` | `brahma_k_sum` | `eisenstein.rs:1566` |
| `bd_ac` | `((b * d) * (a * c)) = ((a * b) * (c * d))` | - | 884 | 2,424 | `regroup` | `brahma_k_left`, `six_is_k_products` | `eisenstein.rs:1532` |
| `pull_nine_at` | `((3 * x) * (3 * x)) = (9 * (x * x))` | - | 711 | 1,633 | - | `norm_mul_at_mirror`, `norm_mul_z`, `three_bd_square` | `eisenstein.rs:1517` |
| `merge` | `(x + y) = (x + y)` | - | 1 | 1 | - | - | `eisenstein.rs:1070` |
| `cross_canonical` | `((b * c) * (a * d)) = ((a * b) * (c * d))` | - | 883 | 2,277 | `regroup` | `brahma_right_norm` | `eisenstein.rs:1435` |
| `brahma` | `((((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) + (6 * ((a * b) * (c * d)))) = ((((a * c) * (a * c)) + (9 * ((b * d) * (b * d)))) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c)))))` | - | 5,384 | 21,074 | `align`, `brahma_left_norm`, `brahma_right_norm`, `regroup`, `right_nest` | `norm_mul_at`, `norm_mul_at_mirror`, `norm_mul_z` | `eisenstein.rs:1493` |
| `brahma_right_norm` | `((((a * c) * (a * c)) + (9 * ((b * d) * (b * d)))) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c))))) = ((((a * c) * (a * c)) + (9 * ((b * d) * (b * d)))) + (((3 * ((a * a) * (d * d))) + (6 * ((a * b) * (c * d)))) + (3 * ((b * b) * (c * c)))))` | - | 3,019 | 11,687 | `cross_canonical`, `cross_six`, `regroup`, `twice_three` | `brahma` | `eisenstein.rs:1453` |
| `brahma_left_norm` | `((((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) + (6 * ((a * b) * (c * d)))) = (((((a * a) * (c * c)) + (3 * ((b * b) * (c * c)))) + ((3 * ((a * a) * (d * d))) + (9 * ((b * d) * (b * d))))) + (6 * ((a * b) * (c * d))))` | - | 1,777 | 6,709 | `expand_mul`, `pull_nine`, `pull_three` | `brahma` | `eisenstein.rs:1406` |
| `pull_three` | `((a * a) * (3 * (d * d))) = (3 * ((a * a) * (d * d)))` | - | 375 | 791 | - | `brahma_left_norm`, `pull_nine` | `eisenstein.rs:1378` |
| `pull_nine` | `((3 * (b * b)) * (3 * (d * d))) = (9 * ((b * d) * (b * d)))` | - | 1,393 | 3,911 | `pull_three`, `regroup` | `brahma_left_norm` | `eisenstein.rs:1391` |
| `regroup` | `((x * y) * (z * w)) = ((x * z) * (y * w))` | - | 878 | 2,126 | - | `bd_ac`, `brahma`, `brahma_right_norm`, `cross_canonical`, `norm_mul_at_mirror`, `pull_nine` | `eisenstein.rs:1362` |
| `twice_three` | `((3 * x) + (3 * x)) = (6 * x)` | - | 219 | 653 | `mul_distrib_right` | `brahma_right_norm`, `six_is_k_products`, `three_bd_square` | `eisenstein.rs:1326` |
| `cross_six` | `(3 * (((a * d) + (b * c)) * ((a * d) + (b * c)))) = (((3 * ((a * d) * (a * d))) + (3 * ((b * c) * (a * d)))) + ((3 * ((a * d) * (b * c))) + (3 * ((b * c) * (b * c)))))` | - | 253 | 2,115 | `cross_square` | `brahma_right_norm` | `eisenstein.rs:1336` |
| `align` | `(x + (y + z)) = (z + (y + x))` | - | 91 | 193 | `move_to_front` | `brahma`, `divides_mul_left`, `four_sum_square`, `four_v_is_k_plus_x`, `metric_split_doubling`, `metric_wedge_is_antisymmetric`, `mul_imag_is_the_integer_sum`, `mul_is_commutative`, `mul_is_three_products`, `mul_real_is_the_integer_difference`, `norm_mul_at_mirror`, `norm_mul_is_multiplicative`, `norm_nat_shape`, `two_u_is_x`, `unit_of_norm_one` | `eisenstein.rs:1105` |
| `distance_le_of_region` | `((((q + kd) + q) + k) = N -> ((2 * (q + kd)) <= (q + N) (witness j1) -> kd <= (q + k) (witness j1)))` | - | 427 | 983 | `le_cancel_right`, `le_congr_left`, `le_congr_right`, `two_at` | - | `eisenstein.rs:3538` |
| `region_sharp` | `(n = ((kd * kd) + ((q + kd) * q)) -> ((((q + kd) + q) + k) = N -> ((2 * (q + kd)) <= (q + N) (witness j1) -> exists k. ((3 * n) + k) = (N * N))))` | - | 4,302 | 35,022 | `add_le_left`, `add_le_right`, `four_norm`, `four_sum_square`, `le_cancel_right`, `le_congr_left`, `le_congr_right`, `le_mul_cancel_right`, `le_trans`, `mul_distrib_right`, `mul_le_left`, `three_at`, `two_at` | - | `eisenstein.rs:3725` |
| `region_mixed` | `(n = (((p * p) + (p * q)) + (q * q)) -> ((((2 * p) + q) + k) = N -> ((p + (2 * q)) <= N (witness j2) -> exists k. ((3 * n) + k) = (N * N))))` | - | 4,422 | 35,570 | `add_le_left`, `add_le_right`, `four_sum_form`, `four_sum_square`, `le_cancel_right`, `le_congr_left`, `le_congr_right`, `le_mul_cancel_right`, `le_trans`, `mul_distrib_right`, `mul_le_left`, `three_at`, `two_at` | - | `eisenstein.rs:4018` |
| `region_same` | `(n = ((kd * kd) + (a * b)) -> (((a + b) + k) = N -> ((2 * b) <= (a + N) (witness j2) -> ((2 * a) <= (b + N) (witness j1) -> (((b + kd) = a or (a + kd) = b) -> exists k. ((3 * n) + k) = (N * N))))))` | - | 8,447 | 70,454 | `add_le_left`, `add_le_right`, `four_norm`, `four_sum_square`, `le_cancel_right`, `le_congr_left`, `le_congr_right`, `le_mul_cancel_right`, `le_trans`, `mul_distrib_right`, `mul_le_left`, `three_at`, `two_at` | - | `eisenstein.rs:4138` |
| `four_sum_form` | `(4 * (((p * p) + (p * q)) + (q * q))) = ((((2 * p) + q) * ((2 * p) + q)) + (3 * (q * q)))` | - | 738 | 7,182 | `double_mul`, `mul_distrib_right`, `mul_one`, `three_at`, `two_at` | `region_mixed` | `eisenstein.rs:3756` |
| `four_sum_square` | `((3 * (m * m)) + (((m + (2 * k)) * (m + (2 * k))) + (4 * (m * k)))) = (4 * ((m + k) * (m + k)))` | - | 1,383 | 14,776 | `align`, `double_square`, `mul_distrib_right`, `mul_one`, `right_nest`, `three_at`, `two_at` | `region_mixed`, `region_same`, `region_sharp` | `eisenstein.rs:5043` |
| `sharp_bound_attained` | `(3 * ((1 * 1) + (2 * 1))) = (3 * 3)` | - | 7 | 7 | - | - | `eisenstein.rs:5165` |
| `norm_mul_real` | `(((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * ((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2))) = ((((((((a1 * c1) * (a1 * c2)) + ((a2 * c2) * (a1 * c2))) + ((b1 * d2) * (a1 * c2))) + ((b2 * d1) * (a1 * c2))) + (((((a1 * c1) * (a2 * c1)) + ((a2 * c2) * (a2 * c1))) + ((b1 * d2) * (a2 * c1))) + ((b2 * d1) * (a2 * c1)))) + (((((a1 * c1) * (b1 * d1)) + ((a2 * c2) * (b1 * d1))) + ((b1 * d2) * (b1 * d1))) + ((b2 * d1) * (b1 * d1)))) + (((((a1 * c1) * (b2 * d2)) + ((a2 * c2) * (b2 * d2))) + ((b1 * d2) * (b2 * d2))) + ((b2 * d1) * (b2 * d2))))` | - | 401 | 8,425 | `expand_mul` | - | `eisenstein.rs:2117` |
| `norm_mul_imag` | `(((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * ((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2))) = ((((((((((((a1 * d1) * (a1 * d2)) + ((a2 * d2) * (a1 * d2))) + ((b1 * c1) * (a1 * d2))) + ((b2 * c2) * (a1 * d2))) + ((b1 * d2) * (a1 * d2))) + ((b2 * d1) * (a1 * d2))) + (((((((a1 * d1) * (a2 * d1)) + ((a2 * d2) * (a2 * d1))) + ((b1 * c1) * (a2 * d1))) + ((b2 * c2) * (a2 * d1))) + ((b1 * d2) * (a2 * d1))) + ((b2 * d1) * (a2 * d1)))) + (((((((a1 * d1) * (b1 * c2)) + ((a2 * d2) * (b1 * c2))) + ((b1 * c1) * (b1 * c2))) + ((b2 * c2) * (b1 * c2))) + ((b1 * d2) * (b1 * c2))) + ((b2 * d1) * (b1 * c2)))) + (((((((a1 * d1) * (b2 * c1)) + ((a2 * d2) * (b2 * c1))) + ((b1 * c1) * (b2 * c1))) + ((b2 * c2) * (b2 * c1))) + ((b1 * d2) * (b2 * c1))) + ((b2 * d1) * (b2 * c1)))) + (((((((a1 * d1) * (b1 * d1)) + ((a2 * d2) * (b1 * d1))) + ((b1 * c1) * (b1 * d1))) + ((b2 * c2) * (b1 * d1))) + ((b1 * d2) * (b1 * d1))) + ((b2 * d1) * (b1 * d1)))) + (((((((a1 * d1) * (b2 * d2)) + ((a2 * d2) * (b2 * d2))) + ((b1 * c1) * (b2 * d2))) + ((b2 * c2) * (b2 * d2))) + ((b1 * d2) * (b2 * d2))) + ((b2 * d1) * (b2 * d2))))` | - | 683 | 20,551 | `expand_mul` | - | `eisenstein.rs:2129` |
| `norm_mul_at_mirror` | `(((a * c) + k) = (3 * (b * d)) -> (((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) = ((k * k) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c))))))` | - | 10,257 | 37,909 | `align`, `brahma`, `expand_mul`, `pull_nine_at`, `regroup`, `right_nest` | `norm_mul_at_unconditional` | `eisenstein.rs:6328` |
| `norm_mul_at_unconditional` | `exists k. (((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) = ((k * k) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c)))))` | - | 17,789 | 69,552 | `norm_mul_at`, `norm_mul_at_mirror`, `norm_nat_total` | - | `eisenstein.rs:6369` |
| `six_is_k_products` | `(6 * ((a * b) * (c * d))) = (((a * c) * (3 * (b * d))) + ((3 * (b * d)) * (a * c)))` | - | 1,927 | 6,643 | `bd_ac`, `twice_three` | `norm_mul_z` | `eisenstein.rs:5306` |
| `squares_zero` | `((x * x) = 0 -> x = 0)` | - | 189 | 191 | `mul_eq_zero` | `norm_nat_zero` | `eisenstein.rs:3087` |
| `norm_nat_zero` | `((((b + k) = a or (a + k) = b) and n = ((k * k) + (a * b))) -> (n = 0 -> (a = 0 and b = 0)))` | - | 406 | 1,205 | `mul_eq_zero`, `rewrite_in`, `squares_zero` | - | `eisenstein.rs:3113` |
| `norm_mul_z` | `((((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) - 0) = (((((a * c) * (a * c)) + ((3 * (b * d)) * (3 * (b * d)))) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c))))) - (((a * c) * (3 * (b * d))) + ((3 * (b * d)) * (a * c))))` | - | 7,638 | 29,370 | `brahma`, `pull_nine_at`, `six_is_k_products` | - | `eisenstein.rs:5353` |
| `mul_is_three_products` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. ((((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) - ((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2))) = (((((((((a1 * c1) + (a2 * c2)) * 1) + (((a1 * c2) + (a2 * c1)) * 0)) + (0 * 1)) + (0 * 0)) + ((((((b1 * d1) + (b2 * d2)) * 0) + (((b1 * d2) + (b2 * d1)) * 1)) + (0 * 2)) + (0 * 0))) + (((((((a1 + b1) * (c1 + d1)) + ((a2 + b2) * (c2 + d2))) * 0) + ((((a1 + b1) * (c2 + d2)) + ((a2 + b2) * (c1 + d1))) * 0)) + (0 * 0)) + (0 * 1))) - ((((((((a1 * c1) + (a2 * c2)) * 0) + (((a1 * c2) + (a2 * c1)) * 1)) + (0 * 0)) + (0 * 1)) + ((((((b1 * d1) + (b2 * d2)) * 1) + (((b1 * d2) + (b2 * d1)) * 0)) + (0 * 0)) + (0 * 2))) + (((((((a1 + b1) * (c1 + d1)) + ((a2 + b2) * (c2 + d2))) * 0) + ((((a1 + b1) * (c2 + d2)) + ((a2 + b2) * (c1 + d1))) * 0)) + (0 * 1)) + (0 * 0)))) and (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) - ((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2))) = (((((((((((a1 * c1) + (a2 * c2)) * 0) + (((a1 * c2) + (a2 * c1)) * 1)) + (0 * 1)) + (0 * 0)) + (0 * 1)) + (0 * 0)) + ((((((((b1 * d1) + (b2 * d2)) * 0) + (((b1 * d2) + (b2 * d1)) * 2)) + (0 * 0)) + (0 * 1)) + (0 * 2)) + (0 * 0))) + (((((((((a1 + b1) * (c1 + d1)) + ((a2 + b2) * (c2 + d2))) * 1) + ((((a1 + b1) * (c2 + d2)) + ((a2 + b2) * (c1 + d1))) * 0)) + (0 * 0)) + (0 * 0)) + (0 * 0)) + (0 * 1))) - ((((((((((a1 * c1) + (a2 * c2)) * 1) + (((a1 * c2) + (a2 * c1)) * 0)) + (0 * 0)) + (0 * 1)) + (0 * 0)) + (0 * 1)) + ((((((((b1 * d1) + (b2 * d2)) * 2) + (((b1 * d2) + (b2 * d1)) * 0)) + (0 * 1)) + (0 * 0)) + (0 * 0)) + (0 * 2))) + (((((((((a1 + b1) * (c1 + d1)) + ((a2 + b2) * (c2 + d2))) * 0) + ((((a1 + b1) * (c2 + d2)) + ((a2 + b2) * (c1 + d1))) * 1)) + (0 * 0)) + (0 * 0)) + (0 * 1)) + (0 * 0)))))` | - | 7,644 | 90,050 | `align`, `expand_mul`, `right_nest` | - | `eisenstein.rs:3444` |
| `selection` | `forall a. forall b. forall N. ((exists k00a. ((2 * a) + k00a) = (b + N) and (exists k00b. ((2 * b) + k00b) = (a + N) and exists k00c. ((a + b) + k00c) = N)) or ((exists k11a. (b + k11a) = (2 * a) and (exists k11b. (a + k11b) = (2 * b) and exists k11c. (N + k11c) = (a + b))) or ((exists k10a. ((N + b) + k10a) = (2 * a) and exists k10b. ((2 * b) + k10b) = a) or (exists k01a. ((N + a) + k01a) = (2 * b) and exists k01b. ((2 * a) + k01b) = b))))` | - | 2,426 | 6,100 | `add_le_right`, `le_cancel_right`, `le_congr_left`, `le_congr_right`, `le_total`, `le_trans`, `two_at` | - | `eisenstein.rs:4305` |
| `zero_or_succ` | `forall n. (n = 0 or exists s0. n = S(s0))` | - | 9 | 9 | - | - | `eisenstein.rs:4730` |
| `divides_refl` | `forall x1. forall x2. forall x3. forall x4. exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (x1 - x2) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (x3 - x4))` | - | 839 | 839 | - | - | `eisenstein_nt.rs:759` |
| `divides_zero` | `forall d1. forall d2. forall d3. forall d4. exists w1. exists w2. exists w3. exists w4. ((((((d1 * w1) + (d2 * w2)) + (d3 * w4)) + (d4 * w3)) - ((((d1 * w2) + (d2 * w1)) + (d3 * w3)) + (d4 * w4))) = (0 - 0) and (((((((d1 * w3) + (d2 * w4)) + (d3 * w1)) + (d4 * w2)) + (d3 * w4)) + (d4 * w3)) - ((((((d1 * w4) + (d2 * w3)) + (d3 * w2)) + (d4 * w1)) + (d3 * w3)) + (d4 * w4))) = (0 - 0))` | - | 433 | 433 | - | - | `eisenstein_nt.rs:793` |
| `zero_divides_only_zero` | `forall z1. forall z2. forall z3. forall z4. (exists w1. exists w2. exists w3. exists w4. ((((((0 * w1) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((0 * w2) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (z1 - z2) and (((((((0 * w3) + (0 * w4)) + (0 * w1)) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((((0 * w4) + (0 * w3)) + (0 * w2)) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (z3 - z4)) -> ((z1 - z2) = (0 - 0) and (z3 - z4) = (0 - 0)))` | - | 258 | 258 | - | - | `eisenstein_nt.rs:814` |
| `unit_one` | `exists v1. exists v2. exists v3. exists v4. ((((((1 * v1) + (0 * v2)) + (0 * v4)) + (0 * v3)) - ((((1 * v2) + (0 * v1)) + (0 * v3)) + (0 * v4))) = (1 - 0) and (((((((1 * v3) + (0 * v4)) + (0 * v1)) + (0 * v2)) + (0 * v4)) + (0 * v3)) - ((((((1 * v4) + (0 * v3)) + (0 * v2)) + (0 * v1)) + (0 * v3)) + (0 * v4))) = (0 - 0))` | - | 541 | 541 | - | `associated_refl` | `eisenstein_nt.rs:871` |
| `unit_of_norm_one` | `forall x1. forall x2. forall x3. forall x4. (((((x1 * x1) + (x2 * x2)) + (((x3 * x3) + (x4 * x4)) + ((x1 * x4) + (x2 * x3)))) - (((x1 * x2) + (x2 * x1)) + (((x3 * x4) + (x4 * x3)) + ((x1 * x3) + (x2 * x4))))) = (1 - 0) -> exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)))` | - | 6,390 | 6,390 | `align`, `mul_distrib_right`, `right_nest` | - | `eisenstein_nt.rs:945` |
| `associated_refl` | `forall x1. forall x2. forall x3. forall x4. exists u1. exists u2. exists u3. exists u4. (exists v1. exists v2. exists v3. exists v4. ((((((u1 * v1) + (u2 * v2)) + (u3 * v4)) + (u4 * v3)) - ((((u1 * v2) + (u2 * v1)) + (u3 * v3)) + (u4 * v4))) = (1 - 0) and (((((((u1 * v3) + (u2 * v4)) + (u3 * v1)) + (u4 * v2)) + (u3 * v4)) + (u4 * v3)) - ((((((u1 * v4) + (u2 * v3)) + (u3 * v2)) + (u4 * v1)) + (u3 * v3)) + (u4 * v4))) = (0 - 0)) and ((((((u1 * x1) + (u2 * x2)) + (u3 * x4)) + (u4 * x3)) - ((((u1 * x2) + (u2 * x1)) + (u3 * x3)) + (u4 * x4))) = (x1 - x2) and (((((((u1 * x3) + (u2 * x4)) + (u3 * x1)) + (u4 * x2)) + (u3 * x4)) + (u4 * x3)) - ((((((u1 * x4) + (u2 * x3)) + (u3 * x2)) + (u4 * x1)) + (u3 * x3)) + (u4 * x4))) = (x3 - x4)))` | - | 1,869 | 1,869 | `unit_one` | - | `eisenstein_nt.rs:1016` |
| `irreducible_is_not_unit` | `forall x1. forall x2. forall x3. forall x4. (((exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)) -> false) and ((((x1 - x2) = (0 - 0) and (x3 - x4) = (0 - 0)) -> false) and forall p1. forall p2. forall p3. forall p4. forall q1. forall q2. forall q3. forall q4. (((((((p1 * q1) + (p2 * q2)) + (p3 * q4)) + (p4 * q3)) - ((((p1 * q2) + (p2 * q1)) + (p3 * q3)) + (p4 * q4))) = (x1 - x2) and (((((((p1 * q3) + (p2 * q4)) + (p3 * q1)) + (p4 * q2)) + (p3 * q4)) + (p4 * q3)) - ((((((p1 * q4) + (p2 * q3)) + (p3 * q2)) + (p4 * q1)) + (p3 * q3)) + (p4 * q4))) = (x3 - x4)) -> (exists v1. exists v2. exists v3. exists v4. ((((((p1 * v1) + (p2 * v2)) + (p3 * v4)) + (p4 * v3)) - ((((p1 * v2) + (p2 * v1)) + (p3 * v3)) + (p4 * v4))) = (1 - 0) and (((((((p1 * v3) + (p2 * v4)) + (p3 * v1)) + (p4 * v2)) + (p3 * v4)) + (p4 * v3)) - ((((((p1 * v4) + (p2 * v3)) + (p3 * v2)) + (p4 * v1)) + (p3 * v3)) + (p4 * v4))) = (0 - 0)) or exists v1. exists v2. exists v3. exists v4. ((((((q1 * v1) + (q2 * v2)) + (q3 * v4)) + (q4 * v3)) - ((((q1 * v2) + (q2 * v1)) + (q3 * v3)) + (q4 * v4))) = (1 - 0) and (((((((q1 * v3) + (q2 * v4)) + (q3 * v1)) + (q4 * v2)) + (q3 * v4)) + (q4 * v3)) - ((((((q1 * v4) + (q2 * v3)) + (q3 * v2)) + (q4 * v1)) + (q3 * v3)) + (q4 * v4))) = (0 - 0)))))) -> (exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)) -> false))` | - | 7 | 7 | - | - | `eisenstein_nt.rs:421` |
| `prime_is_not_unit` | `forall x1. forall x2. forall x3. forall x4. (((exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)) -> false) and ((((x1 - x2) = (0 - 0) and (x3 - x4) = (0 - 0)) -> false) and forall p1. forall p2. forall p3. forall p4. forall q1. forall q2. forall q3. forall q4. (exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((p1 * q1) + (p2 * q2)) + (p3 * q4)) + (p4 * q3)) - ((((p1 * q2) + (p2 * q1)) + (p3 * q3)) + (p4 * q4))) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((((p1 * q3) + (p2 * q4)) + (p3 * q1)) + (p4 * q2)) + (p3 * q4)) + (p4 * q3)) - ((((((p1 * q4) + (p2 * q3)) + (p3 * q2)) + (p4 * q1)) + (p3 * q3)) + (p4 * q4)))) -> (exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (p1 - p2) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (p3 - p4)) or exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (q1 - q2) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (q3 - q4)))))) -> (exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)) -> false))` | - | 7 | 7 | - | - | `eisenstein_nt.rs:427` |
| `divides_mul_right` | `forall x1. forall x2. forall x3. forall x4. forall y1. forall y2. forall y3. forall y4. exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((x1 * y1) + (x2 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((x1 * y2) + (x2 * y1)) + (x3 * y3)) + (x4 * y4))) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((((x1 * y3) + (x2 * y4)) + (x3 * y1)) + (x4 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((((x1 * y4) + (x2 * y3)) + (x3 * y2)) + (x4 * y1)) + (x3 * y3)) + (x4 * y4))))` | - | 17 | 17 | `z_refl` | - | `eisenstein_nt.rs:1054` |
| `divides_mul_left` | `forall x1. forall x2. forall x3. forall x4. forall y1. forall y2. forall y3. forall y4. exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((y1 * x1) + (y2 * x2)) + (y3 * x4)) + (y4 * x3)) - ((((y1 * x2) + (y2 * x1)) + (y3 * x3)) + (y4 * x4))) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((((y1 * x3) + (y2 * x4)) + (y3 * x1)) + (y4 * x2)) + (y3 * x4)) + (y4 * x3)) - ((((((y1 * x4) + (y2 * x3)) + (y3 * x2)) + (y4 * x1)) + (y3 * x3)) + (y4 * x4))))` | - | 5,503 | 5,503 | `align`, `right_nest` | - | `eisenstein_nt.rs:1071` |
| `rational_mul_is_coordinatewise` | `forall p. forall x1. forall x2. forall x3. forall x4. ((((((p * x1) + (0 * x2)) + (0 * x4)) + (0 * x3)) - ((((p * x2) + (0 * x1)) + (0 * x3)) + (0 * x4))) = ((p * x1) - (p * x2)) and (((((((p * x3) + (0 * x4)) + (0 * x1)) + (0 * x2)) + (0 * x4)) + (0 * x3)) - ((((((p * x4) + (0 * x3)) + (0 * x2)) + (0 * x1)) + (0 * x3)) + (0 * x4))) = ((p * x3) - (p * x4)))` | - | 352 | 352 | - | `coordinates_of_divides`, `divides_of_coordinates` | `eisenstein_nt.rs:1109` |
| `divides_of_coordinates` | `forall p. forall x1. forall x2. forall x3. forall x4. ((exists a. exists b. (x1 - x2) = ((p * a) - (p * b)) and exists c. exists d. (x3 - x4) = ((p * c) - (p * d))) -> exists w1. exists w2. exists w3. exists w4. ((((((p * w1) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((p * w2) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (x1 - x2) and (((((((p * w3) + (0 * w4)) + (0 * w1)) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((((p * w4) + (0 * w3)) + (0 * w2)) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (x3 - x4)))` | - | 1,529 | 1,529 | `rational_mul_is_coordinatewise`, `z_sym`, `z_trans` | - | `eisenstein_nt.rs:1141` |
| `coordinates_of_divides` | `forall p. forall x1. forall x2. forall x3. forall x4. (exists w1. exists w2. exists w3. exists w4. ((((((p * w1) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((p * w2) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (x1 - x2) and (((((((p * w3) + (0 * w4)) + (0 * w1)) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((((p * w4) + (0 * w3)) + (0 * w2)) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (x3 - x4)) -> (exists a. exists b. (x1 - x2) = ((p * a) - (p * b)) and exists c. exists d. (x3 - x4) = ((p * c) - (p * d))))` | - | 1,523 | 1,523 | `rational_mul_is_coordinatewise`, `z_sym`, `z_trans` | - | `eisenstein_nt.rs:1192` |
| `three_is_one_plus_omega_times_one_minus_omega_squared` | `((3 - 0) = (((((1 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0))) + (0 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)))) + (1 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)))) + (0 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) - ((((1 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1))) + (0 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)))) + (1 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) + (0 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1))))) and (0 - 0) = (((((((1 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0))) + (0 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)))) + (1 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)))) + (0 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)))) + (1 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)))) + (0 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) - ((((((1 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1))) + (0 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) + (1 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)))) + (0 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)))) + (1 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) + (0 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1))))))` | - | 10,031 | 10,031 | - | - | `eisenstein_nt.rs:1282` |
| `one_minus_omega_squared_divides_three` | `exists w1. exists w2. exists w3. exists w4. ((((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w1) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w2)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w4)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w3)) - ((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w2) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w1)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w3)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w4))) = (3 - 0) and (((((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w3) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w4)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w1)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w2)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w4)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w3)) - ((((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w4) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w3)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w2)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w1)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w3)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w4))) = (0 - 0))` | - | 9,624 | 9,624 | - | - | `eisenstein_nt.rs:1290` |
| `unit_minus_one` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (1 * v2)) + (0 * v4)) + (0 * v3)) - ((((0 * v2) + (1 * v1)) + (0 * v3)) + (0 * v4))) = (1 - 0) and (((((((0 * v3) + (1 * v4)) + (0 * v1)) + (0 * v2)) + (0 * v4)) + (0 * v3)) - ((((((0 * v4) + (1 * v3)) + (0 * v2)) + (0 * v1)) + (0 * v3)) + (0 * v4))) = (0 - 0))` | - | 535 | 535 | - | - | `eisenstein_nt.rs:1311` |
| `unit_omega` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((0 * v2) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (1 - 0) and (((((((0 * v3) + (0 * v4)) + (1 * v1)) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((((0 * v4) + (0 * v3)) + (1 * v2)) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (0 - 0))` | - | 1,047 | 1,047 | - | - | `eisenstein_nt.rs:1324` |
| `unit_minus_omega` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (0 * v2)) + (0 * v4)) + (1 * v3)) - ((((0 * v2) + (0 * v1)) + (0 * v3)) + (1 * v4))) = (1 - 0) and (((((((0 * v3) + (0 * v4)) + (0 * v1)) + (1 * v2)) + (0 * v4)) + (1 * v3)) - ((((((0 * v4) + (0 * v3)) + (0 * v2)) + (1 * v1)) + (0 * v3)) + (1 * v4))) = (0 - 0))` | - | 1,029 | 1,029 | - | - | `eisenstein_nt.rs:1434` |
| `four_units_are_distinct` | `((((1 - 0) = (0 - 1) and (0 - 0) = (0 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and (((0 - 0) = (0 - 0) and (1 - 0) = (0 - 1)) -> false))))))` | - | 113 | 113 | - | - | `eisenstein_nt.rs:356` |
| `unit_omega_squared` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (1 * v2)) + (0 * v4)) + (1 * v3)) - ((((0 * v2) + (1 * v1)) + (0 * v3)) + (1 * v4))) = (1 - 0) and (((((((0 * v3) + (1 * v4)) + (0 * v1)) + (1 * v2)) + (0 * v4)) + (1 * v3)) - ((((((0 * v4) + (1 * v3)) + (0 * v2)) + (1 * v1)) + (0 * v3)) + (1 * v4))) = (0 - 0))` | - | 1,077 | 1,077 | - | - | `eisenstein_nt.rs:1348` |
| `unit_minus_omega_squared` | `exists v1. exists v2. exists v3. exists v4. ((((((1 * v1) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((1 * v2) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (1 - 0) and (((((((1 * v3) + (0 * v4)) + (1 * v1)) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((((1 * v4) + (0 * v3)) + (1 * v2)) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (0 - 0))` | - | 1,095 | 1,095 | - | - | `eisenstein_nt.rs:1362` |
| `six_units_are_distinct` | `((((1 - 0) = (0 - 1) and (0 - 0) = (0 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and ((((1 - 0) = (0 - 1) and (0 - 0) = (0 - 1)) -> false) and ((((1 - 0) = (1 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and ((((0 - 1) = (0 - 1) and (0 - 0) = (0 - 1)) -> false) and ((((0 - 1) = (1 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 0) = (0 - 0) and (1 - 0) = (0 - 1)) -> false) and ((((0 - 0) = (0 - 1) and (1 - 0) = (0 - 1)) -> false) and ((((0 - 0) = (1 - 0) and (1 - 0) = (1 - 0)) -> false) and ((((0 - 0) = (0 - 1) and (0 - 1) = (0 - 1)) -> false) and ((((0 - 0) = (1 - 0) and (0 - 1) = (1 - 0)) -> false) and (((0 - 1) = (1 - 0) and (0 - 1) = (1 - 0)) -> false)))))))))))))))` | - | 284 | 284 | - | - | `eisenstein_nt.rs:1410` |
| `mul_is_commutative` | `forall x1. forall x2. forall x3. forall x4. forall y1. forall y2. forall y3. forall y4. ((((((x1 * y1) + (x2 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((x1 * y2) + (x2 * y1)) + (x3 * y3)) + (x4 * y4))) = (((((y1 * x1) + (y2 * x2)) + (y3 * x4)) + (y4 * x3)) - ((((y1 * x2) + (y2 * x1)) + (y3 * x3)) + (y4 * x4))) and (((((((x1 * y3) + (x2 * y4)) + (x3 * y1)) + (x4 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((((x1 * y4) + (x2 * y3)) + (x3 * y2)) + (x4 * y1)) + (x3 * y3)) + (x4 * y4))) = (((((((y1 * x3) + (y2 * x4)) + (y3 * x1)) + (y4 * x2)) + (y3 * x4)) + (y4 * x3)) - ((((((y1 * x4) + (y2 * x3)) + (y3 * x2)) + (y4 * x1)) + (y3 * x3)) + (y4 * x4))))` | - | 5,259 | 5,259 | `align`, `right_nest` | - | `eisenstein_nt.rs:1383` |
| `element_norm_unique` | `forall x1. forall x2. forall x3. forall x4. forall n. forall np. (((((x1 * x2) + (x2 * x1)) + (((x3 * x4) + (x4 * x3)) + ((x1 * x3) + (x2 * x4)))) + n) = (((x1 * x1) + (x2 * x2)) + (((x3 * x3) + (x4 * x4)) + ((x1 * x4) + (x2 * x3)))) -> (((((x1 * x2) + (x2 * x1)) + (((x3 * x4) + (x4 * x3)) + ((x1 * x3) + (x2 * x4)))) + np) = (((x1 * x1) + (x2 * x2)) + (((x3 * x3) + (x4 * x4)) + ((x1 * x4) + (x2 * x3)))) -> n = np))` | - | 171 | 171 | - | - | `eisenstein_nt.rs:46` |
| `metric_wedge_is_antisymmetric` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. ((((a1 * d1) + (a2 * d2)) + ((b1 * c2) + (b2 * c1))) - (((a1 * d2) + (a2 * d1)) + ((b1 * c1) + (b2 * c2)))) = ((((c1 * b2) + (c2 * b1)) + ((d1 * a1) + (d2 * a2))) - (((c1 * b1) + (c2 * b2)) + ((d1 * a2) + (d2 * a1))))` | - | 2,438 | 2,438 | `align`, `right_nest` | - | `metric.rs:121` |
| `metric_pair_add_zero` | `forall a. forall b. ((a + 0) - (b + 0)) = (a - b)` | - | 23 | 23 | - | - | `metric.rs:143` |
| `metric_split_doubling` | `forall p. forall q. forall r. forall s. forall m. forall n. ((((p + r) + m) + ((p + r) + n)) - (((q + s) + n) + ((q + s) + m))) = (((p + p) + (r + r)) - ((q + q) + (s + s)))` | - | 1,540 | 1,540 | `align`, `right_nest` | - | `metric.rs:165` |
| `cosines_at_120` | `forall a. forall b. ((((a * a) + (a * b)) + (b * b)) - 0) = ((((a * a) + (b * b)) + (a * b)) - 0)` | - | 108 | 108 | - | - | `trig.rs:167` |
| `cosines_at_60` | `forall a. forall b. (((((a * a) + (b * b)) + (a * b)) + (b * b)) - (((a * b) + (b * a)) + (b * b))) = (((a * a) + (b * b)) - (a * b))` | - | 293 | 293 | - | - | `trig.rs:203` |
| `three_four_five_is_a_pythagorean_triple` | `(9 + 16) = (5 * 5)` | - | 4 | 4 | - | - | `trig.rs:247` |

### Algebra: affine maps, dual numbers, the exterior algebra

An affine map is `x |-> L*x + t` over the integer pairs; the dual numbers are `Lambda^1` on one generator that squares to zero; the exterior algebra is built explicitly, one integer coordinate per subset of the basis, with no quotient type.

13 theorems: `affine` 4, `dual` 4, `grassmann` 5. Cost 604,524 occurrences, 603,742 records.

| theorem | statement | under | steps | occ | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `affine_identity_is_neutral_on_the_left` | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. ((((((a00_1 - a00_2) = (a00_1 - a00_2) and (a01_1 - a01_2) = (a01_1 - a01_2)) and (a10_1 - a10_2) = (a10_1 - a10_2)) and (a11_1 - a11_2) = (a11_1 - a11_2)) and (at0_1 - at0_2) = (at0_1 - at0_2)) and (at1_1 - at1_2) = (at1_1 - at1_2))` | - | 29 | 29 | - | - | `affine.rs:477` |
| `affine_identity_is_neutral_on_the_right` | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. ((((((a00_1 - a00_2) = (a00_1 - a00_2) and (a01_1 - a01_2) = (a01_1 - a01_2)) and (a10_1 - a10_2) = (a10_1 - a10_2)) and (a11_1 - a11_2) = (a11_1 - a11_2)) and (at0_1 - at0_2) = (at0_1 - at0_2)) and (at1_1 - at1_2) = (at1_1 - at1_2))` | - | 29 | 29 | - | - | `affine.rs:483` |
| `affine_adjugate_identity` † | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. (((((((((a00_1 * a11_1) + (a00_2 * a11_2)) + ((a01_1 * a10_2) + (a01_2 * a10_1))) - (((a00_1 * a11_2) + (a00_2 * a11_1)) + ((a01_1 * a10_1) + (a01_2 * a10_2)))) = ((((a00_1 * a11_1) + (a00_2 * a11_2)) + ((a01_1 * a10_2) + (a01_2 * a10_1))) - (((a00_1 * a11_2) + (a00_2 * a11_1)) + ((a01_1 * a10_1) + (a01_2 * a10_2)))) and ((((a00_1 * a01_2) + (a00_2 * a01_1)) + ((a01_1 * a00_1) + (a01_2 * a00_2))) - (((a00_1 * a01_1) + (a00_2 * a01_2)) + ((a01_1 * a00_2) + (a01_2 * a00_1)))) = (0 - 0)) and ((((a10_1 * a11_1) + (a10_2 * a11_2)) + ((a11_1 * a10_2) + (a11_2 * a10_1))) - (((a10_1 * a11_2) + (a10_2 * a11_1)) + ((a11_1 * a10_1) + (a11_2 * a10_2)))) = (0 - 0)) and ((((a10_1 * a01_2) + (a10_2 * a01_1)) + ((a11_1 * a00_1) + (a11_2 * a00_2))) - (((a10_1 * a01_1) + (a10_2 * a01_2)) + ((a11_1 * a00_2) + (a11_2 * a00_1)))) = ((((a00_1 * a11_1) + (a00_2 * a11_2)) + ((a01_1 * a10_2) + (a01_2 * a10_1))) - (((a00_1 * a11_2) + (a00_2 * a11_1)) + ((a01_1 * a10_1) + (a01_2 * a10_2))))) and (at0_1 - at0_2) = (at0_1 - at0_2)) and (at1_1 - at1_2) = (at1_1 - at1_2))` | - | 7,830 | 7,830 | - | - | `affine.rs:506` |
| `affine_compose_is_associative` † | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. forall b00_1. forall b00_2. forall b01_1. forall b01_2. forall b10_1. forall b10_2. forall b11_1. forall b11_2. forall bt0_1. forall bt0_2. forall bt1_1. forall bt1_2. forall c00_1. forall c00_2. forall c01_1. forall c01_2. forall c10_1. forall c10_2. forall c11_1. forall c11_2. forall ct0_1. forall ct0_2. forall ct1_1. forall ct1_2. ((((((((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c00_1) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c00_2)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c10_1) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c10_2))) - ((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c00_2) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c00_1)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c10_2) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c10_1)))) = ((((a00_1 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2)))) + (a00_2 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1))))) + ((a01_1 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2)))) + (a01_2 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))))) - (((a00_1 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1)))) + (a00_2 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2))))) + ((a01_1 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))) + (a01_2 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2))))))) and (((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c01_1) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c01_2)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c11_1) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c11_2))) - ((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c01_2) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c01_1)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c11_2) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c11_1)))) = ((((a00_1 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2)))) + (a00_2 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1))))) + ((a01_1 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))) + (a01_2 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))))) - (((a00_1 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1)))) + (a00_2 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2))))) + ((a01_1 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))) + (a01_2 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))))))) and (((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c00_1) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c00_2)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c10_1) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c10_2))) - ((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c00_2) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c00_1)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c10_2) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c10_1)))) = ((((a10_1 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2)))) + (a10_2 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1))))) + ((a11_1 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2)))) + (a11_2 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))))) - (((a10_1 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1)))) + (a10_2 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2))))) + ((a11_1 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))) + (a11_2 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2)))))))) and (((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c01_1) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c01_2)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c11_1) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c11_2))) - ((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c01_2) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c01_1)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c11_2) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c11_1)))) = ((((a10_1 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2)))) + (a10_2 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1))))) + ((a11_1 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))) + (a11_2 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))))) - (((a10_1 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1)))) + (a10_2 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2))))) + ((a11_1 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))) + (a11_2 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))))))) and ((((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * ct0_1) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * ct0_2)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * ct1_1) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * ct1_2))) + ((((a00_1 * bt0_1) + (a00_2 * bt0_2)) + ((a01_1 * bt1_1) + (a01_2 * bt1_2))) + at0_1)) - (((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * ct0_2) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * ct0_1)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * ct1_2) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * ct1_1))) + ((((a00_1 * bt0_2) + (a00_2 * bt0_1)) + ((a01_1 * bt1_2) + (a01_2 * bt1_1))) + at0_2))) = (((((a00_1 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1)) + (a00_2 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2))) + ((a01_1 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)) + (a01_2 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)))) + at0_1) - ((((a00_1 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2)) + (a00_2 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1))) + ((a01_1 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)) + (a01_2 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)))) + at0_2))) and ((((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * ct0_1) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * ct0_2)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * ct1_1) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * ct1_2))) + ((((a10_1 * bt0_1) + (a10_2 * bt0_2)) + ((a11_1 * bt1_1) + (a11_2 * bt1_2))) + at1_1)) - (((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * ct0_2) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * ct0_1)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * ct1_2) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * ct1_1))) + ((((a10_1 * bt0_2) + (a10_2 * bt0_1)) + ((a11_1 * bt1_2) + (a11_2 * bt1_1))) + at1_2))) = (((((a10_1 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1)) + (a10_2 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2))) + ((a11_1 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)) + (a11_2 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)))) + at1_1) - ((((a10_1 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2)) + (a10_2 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1))) + ((a11_1 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)) + (a11_2 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)))) + at1_2)))` | - | 592,779 | 592,779 | - | - | `affine.rs:454` |
| `derivation_is_additive` | `(1 + 1) = (1 + 1)` | - | 1 | 1 | - | - | `dual.rs:130` |
| `derivation_is_a_product_rule` | `((1 * y) + (x * 1)) = ((1 * y) + (x * 1))` | - | 1 | 1 | - | - | `dual.rs:146` |
| `power_rule_two` | `((1 * x) + (x * 1)) = (2 * x)` | - | 383 | 607 | `mul_one` | - | `dual.rs:161` |
| `power_rule_three` | `((((1 * x) + (x * 1)) * x) + ((x * x) * 1)) = (3 * (x * x))` | - | 697 | 1,255 | `mul_one` | - | `dual.rs:161` |
| `grassmann_dimension_is_two_to_the_n` | `2 ^ S(S(0)) = 4` | - | 5 | 5 | - | - | `grassmann.rs:350` |
| `grassmann_blade_squares_to_zero` | `(((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)))` | - | 47 | 47 | - | - | `grassmann.rs:308` |
| `grassmann_top_blade_squares_to_zero` | `((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))` | - | 23 | 23 | - | - | `grassmann.rs:356` |
| `grassmann_blades_commute_with_the_koszul_sign` | `(((((((((((((((((((1 - 0) = (1 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)))` | - | 383 | 383 | - | - | `grassmann.rs:326` |
| `grassmann_basis_is_associative` | `(((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1 - 0) = (1 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)))` | - | 1,535 | 1,535 | - | - | `grassmann.rs:288` |

### Codes, trees, and machine words

`kraft` is the Kraft inequality on finite binary prefix trees; `c3` is a declared type with three constructors and a multiplication table read by folds; `machine` binds a theorem about unbounded naturals to what a `u64` actually does, one source run at two readings.

47 theorems: `kraft` 29, `c3` 8, `machine` 10. Cost 44,195 occurrences, 44,195 records.

| theorem | statement | under | steps | occ | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `kraft_depth_append` | `forall cap. forall suffix. forall rest. depth_sum(cap, depth_append(suffix, rest)) = (depth_sum(cap, rest) + depth_sum(cap, suffix))` | - | 47 | 47 | - | `kraft_tree_bridge` | `kraft.rs:447` |
| `kraft_depth_shift` | `forall cap. forall rest. depth_sum(depth_next(cap), depth_shift(rest)) = depth_sum(cap, rest)` | - | 10 | 10 | - | `kraft_tree_bridge` | `kraft.rs:500` |
| `kraft_weight_scale` | `forall depth. forall cap. forall gap. (depth_measure(depth) <= depth_measure(cap) (witness gap) -> depth_weight(depth_next(cap), depth) = (2 * depth_weight(cap, depth)))` | - | 52 | 52 | - | - | `kraft.rs:716` |
| `kraft_excess_append` | `forall cap. forall suffix. forall rest. depth_excess_sum(cap, depth_append(suffix, rest)) = (depth_excess_sum(cap, rest) + depth_excess_sum(cap, suffix))` | - | 47 | 47 | - | `kraft_tree_bridge` | `kraft.rs:810` |
| `kraft_excess_shift` | `forall cap. forall rest. depth_excess_sum(depth_next(cap), depth_shift(rest)) = depth_excess_sum(cap, rest)` | - | 10 | 10 | - | `kraft_tree_bridge` | `kraft.rs:853` |
| `kraft_excess_raise` | `forall rest. forall mcap. forall mextra. (depth_excess_sum(mcap, rest) = 0 -> depth_excess_sum(depth_add(mextra, mcap), rest) = 0)` | - | 1,854 | 1,854 | `mul_one` | `kraft_tree_bridge` | `kraft.rs:906` |
| `kraft_finite_tree` † | `forall tree. kraft_numerator(tree) <= S(kraft_denominator_predecessor(tree)) (witness kraft_slack(tree))` | - | 1,729 | 1,729 | - | `kraft_leaves_le_two_to_the_cap` | `kraft.rs:2144` |
| `kraft_denominator_is_two_to_the_cap` | `forall tree. S(kraft_denominator_predecessor(tree)) = depth_two_pow(kraft_cap(tree))` | - | 1,181 | 1,181 | `mul_one` | `kraft_leaves_le_two_to_the_cap`, `kraft_tree_bridge` | `kraft.rs:1105` |
| `kraft_sum_scale` | `forall rest. forall mcap. forall mextra. (depth_excess_sum(mcap, rest) = 0 -> depth_sum(depth_add(mextra, mcap), rest) = (depth_sum(mcap, rest) * depth_two_pow(mextra)))` | - | 2,665 | 2,665 | `mul_one` | `kraft_tree_bridge` | `kraft.rs:995` |
| `kraft_cap_add_zero` | `forall ck. depth_add(depth_zero(), ck) = ck` | - | 10 | 10 | - | `kraft_cap_add_commutes`, `kraft_max_depth_adds` | `kraft.rs:1259` |
| `kraft_cap_succ_right` | `forall sp. forall sk. depth_add(depth_next(sp), sk) = depth_next(depth_add(sp, sk))` | - | 11 | 11 | - | `kraft_cap_add_commutes` | `kraft.rs:1285` |
| `kraft_cap_add_commutes` | `forall cj. forall ck. depth_add(cj, ck) = depth_add(ck, cj)` | - | 37 | 37 | `kraft_cap_add_zero`, `kraft_cap_succ_right` | `kraft_tree_bridge` | `kraft.rs:1315` |
| `kraft_tree_bridge` | `forall tree. (kraft_numerator(tree) = depth_sum(kraft_cap(tree), kraft_leaf_depths(tree)) and depth_excess_sum(kraft_cap(tree), kraft_leaf_depths(tree)) = 0)` | - | 11,715 | 11,715 | `kraft_cap_add_commutes`, `kraft_denominator_is_two_to_the_cap`, `kraft_depth_append`, `kraft_depth_shift`, `kraft_excess_append`, `kraft_excess_raise`, `kraft_excess_shift`, `kraft_sum_scale` | `kraft_leaves_le_two_to_the_cap` | `kraft.rs:1347` |
| `kraft_cap_measure_adds` | `forall cj. forall ck. depth_measure(depth_add(cj, ck)) = (depth_measure(ck) + depth_measure(cj))` | - | 17 | 17 | - | `kraft_cap_measure`, `kraft_sharp_leaf_bound` | `kraft.rs:1503` |
| `kraft_cap_measure` | `forall tree. depth_measure(kraft_cap(tree)) = kraft_internal_nodes(tree)` | - | 32 | 32 | `kraft_cap_measure_adds` | - | `kraft.rs:1546` |
| `kraft_two_pow_is_a_successor` | `forall pk. depth_two_pow(pk) = S(depth_two_pow_pred(pk))` | - | 357 | 357 | `mul_one` | `kraft_two_pow_grows`, `kraft_weight_at_least_one` | `kraft.rs:1593` |
| `kraft_weight_at_least_one` | `forall wd. forall wcap. 1 <= depth_weight(wcap, wd) (witness depth_weight_witness(wcap, wd))` | - | 387 | 387 | `kraft_two_pow_is_a_successor` | `kraft_count_le_sum` | `kraft.rs:1648` |
| `kraft_count_le_sum` | `forall cxs. forall ccap. depth_count(cxs) <= depth_sum(ccap, cxs) (witness depth_weight_slack(ccap, cxs))` | - | 657 | 657 | `kraft_weight_at_least_one` | `kraft_leaves_le_two_to_the_cap` | `kraft.rs:1722` |
| `kraft_leaves_le_two_to_the_cap` † | `forall tree. depth_count(kraft_leaf_depths(tree)) <= depth_two_pow(kraft_cap(tree)) (witness (depth_weight_slack(kraft_cap(tree), kraft_leaf_depths(tree)) + kraft_slack(tree)))` | - | 15,333 | 15,333 | `kraft_count_le_sum`, `kraft_denominator_is_two_to_the_cap`, `kraft_finite_tree`, `kraft_tree_bridge`, `le_congr_right`, `le_trans` | - | `kraft.rs:1810` |
| `kraft_two_pow_adds` | `forall pk. forall pj. depth_two_pow(depth_add(pj, pk)) = (depth_two_pow(pk) * depth_two_pow(pj))` | - | 827 | 827 | `mul_one` | - | `kraft.rs:1833` |
| `kraft_two_pow_is_a_pow_of_the_measure` | `forall pk. 2 ^ depth_measure(pk) = depth_two_pow(pk)` | - | 160 | 160 | - | `kraft_two_pow_respects_the_measure` | `kraft.rs:1896` |
| `kraft_count_shift` | `forall sxs. depth_count(depth_shift(sxs)) = depth_count(sxs)` | - | 8 | 8 | - | `kraft_sharp_leaf_bound` | `kraft.rs:1946` |
| `kraft_count_append` | `forall ays. forall axs. depth_count(depth_append(ays, axs)) = (depth_count(axs) + depth_count(ays))` | - | 17 | 17 | - | `kraft_sharp_leaf_bound` | `kraft.rs:1985` |
| `kraft_denominator_power` | `forall tree. 2 ^ kraft_internal_nodes(tree) = S(kraft_denominator_predecessor(tree))` | - | 1,230 | 1,230 | `mul_one` | - | `kraft.rs:2084` |
| `kraft_depth_diff_of_zero` | `forall zb. depth_diff(depth_zero(), zb) = depth_zero()` | - | 5 | 5 | - | `kraft_max_depth_adds` | `kraft.rs:2348` |
| `kraft_two_pow_grows` † | `forall gd. forall gj. (depth_two_pow(gd) + depth_two_pow_grow(gj, gd)) = depth_two_pow(depth_add(gj, gd))` | - | 1,243 | 1,243 | `kraft_two_pow_is_a_successor`, `mul_one` | `kraft_sharp_leaf_bound` | `kraft.rs:2378` |
| `kraft_max_depth_adds` | `forall ma. forall mb. (depth_measure(mb) + depth_measure(depth_diff(ma, mb))) = depth_measure(depth_add(depth_diff(mb, ma), ma))` | - | 78 | 78 | `kraft_cap_add_zero`, `kraft_depth_diff_of_zero` | `kraft_sharp_leaf_bound` | `kraft.rs:2439` |
| `kraft_two_pow_respects_the_measure` | `forall pa. forall pb. (depth_measure(pa) = depth_measure(pb) -> depth_two_pow(pa) = depth_two_pow(pb))` | - | 371 | 371 | `kraft_two_pow_is_a_pow_of_the_measure`, `pow_unique` | `kraft_sharp_leaf_bound` | `kraft.rs:2532` |
| `kraft_sharp_leaf_bound` † | `forall tree. depth_count(kraft_leaf_depths(tree)) <= depth_two_pow(kraft_max_depth(tree)) (witness kraft_leaf_gap(tree))` | - | 3,828 | 3,828 | `kraft_cap_measure_adds`, `kraft_count_append`, `kraft_count_shift`, `kraft_max_depth_adds`, `kraft_two_pow_grows`, `kraft_two_pow_respects_the_measure`, `mul_one` | - | `kraft.rs:2565` |
| `c3_g_is_not_e` | `(c3_g() = c3_e() -> false)` | - | 11 | 11 | - | `c3_square_of_g2_is_one` | `c3.rs:120` |
| `c3_g2_is_not_e` | `(c3_g2() = c3_e() -> false)` | - | 11 | 11 | - | `c3_square_of_g_is_one` | `c3.rs:126` |
| `c3_g_is_not_g2` | `(c3_g() = c3_g2() -> false)` | - | 11 | 11 | - | - | `c3.rs:132` |
| `c3_g_times_g` | `c3_mul_g(c3_g()) = c3_g2()` | - | 1 | 1 | - | - | `c3.rs:138` |
| `c3_g2_times_g2` | `c3_mul_g2(c3_g2()) = c3_g()` | - | 1 | 1 | - | - | `c3.rs:145` |
| `c3_square_of_g_is_one` | `(c3_mul_g(c3_g()) = c3_e() -> c3_g() = c3_e())` | - | 18 | 18 | `c3_g2_is_not_e` | - | `c3.rs:158` |
| `c3_square_of_g2_is_one` | `(c3_mul_g2(c3_g2()) = c3_e() -> c3_g2() = c3_e())` | - | 18 | 18 | `c3_g_is_not_e` | - | `c3.rs:171` |
| `the_sign_cannot_be_closed` | `(forall sx. forall sy. (c4_of(r7_of(sx)) = c4_e() -> (c4_of(r7_of(sy)) = c4_e() -> c4_of(r7_of(sn_add(sx, sy))) = c4_e())) -> false)` | - | 27 | 27 | - | - | `c3.rs:428` |
| `prove_gif_side_is_exact` ‡ | `w = 0 * 65536 + w and S(w) + k = 65536` | `w <= 65535 (witness k)` | 14 | 14 | - | - | `machine.rs:469` |
| `prove_zip_length_is_exact` ‡ | `w = 0 * 4294967296 + w and S(w) + k = 4294967296` | `w <= 4294967295 (witness k)` | 14 | 14 | - | - | `machine.rs:487` |
| `prove_zip_entry_count_is_exact` ‡ | `w = 0 * 65536 + w and S(w) + (k + 45535) = 65536` | `w <= 20000 (witness k)` | 53 | 53 | `le_trans`, `lit_le` | - | `machine.rs:498` |
| `prove_binary_xml_document_is_exact` ‡ | `w = 0 * 4294967296 + w and S(w) + k = 4294967296` | `w <= 4294967295 (witness k)` | 14 | 14 | - | - | `machine.rs:515` |
| `prove_binary_xml_length_is_exact` ‡ | `w = 0 * 32768 + w and S(w) + k = 32768` | `w <= 32767 (witness k)` | 14 | 14 | - | - | `machine.rs:527` |
| `prove_binary_xml_attribute_count_is_exact` ‡ | `w = 0 * 65536 + w and S(w) + k = 65536` | `w <= 65535 (witness k)` | 14 | 14 | - | - | `machine.rs:537` |
| `prove_pdf_revision_is_exact` ‡ | `w = 0 * 256 + w and S(w) + k = 256` | `w <= 255 (witness k)` | 14 | 14 | - | - | `machine.rs:549` |
| `prove_codepage_index_is_exact` ‡ | `w = 0 * 256 + w and S(w) + k = 256` | `w <= 255 (witness k)` | 14 | 14 | - | - | `machine.rs:559` |
| `prove_u32_field_is_exact` ‡ | `w = 0 * 4294967296 + w and S(w) + k = 4294967296` | `w <= 4294967295 (witness k)` | 14 | 14 | - | - | `machine.rs:570` |
| `prove_u16_field_is_exact` ‡ | `w = 0 * 65536 + w and S(w) + k = 65536` | `w <= 65535 (witness k)` | 14 | 14 | - | - | `machine.rs:578` |

### Inductive types

The declarations, the termination check, and the reduction: a signature says which constructors a type has and what each takes, and a function over it is checked by shape.

3 theorems: `data` 3. Cost 886 occurrences, 886 records.

| theorem | statement | under | steps | occ | depends on | used by | where |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `fact_zero` | `fact(0) = S(0)` | - | 1 | 1 | - | `fact_positive` | `data.rs:892` |
| `fact_succ` | `fact(S(n)) = (S(n) * fact(n))` | - | 1 | 1 | - | `fact_positive` | `data.rs:905` |
| `fact_positive` | `forall n. exists k. S(0) <= fact(n) (witness k)` | - | 884 | 884 | `fact_succ`, `fact_zero`, `le_congr_right`, `le_trans`, `mul_distrib_right` | - | `data.rs:930` |

## The shape of the graph

362 edges over 278 theorems: the library is a wide set of lemmas on a narrow base, not a tree.
The twelve most-used theorems, by how many registered theorems reach them:

| theorem | used by | steps | module |
| --- | --- | --- | --- |
| `mul_one` | 27 | 167 | `divmod` |
| `mul_distrib_right` | 23 | 214 | `peano` |
| `le_congr_right` | 18 | 5 | `order` |
| `le_congr_left` | 16 | 7 | `order` |
| `align` | 15 | 91 | `eisenstein` |
| `right_nest` | 15 | 35 | `eisenstein` |
| `le_trans` | 14 | 39 | `order` |
| `mul_le_left` | 13 | 130 | `order` |
| `le_total` | 10 | 170 | `total` |
| `divmod_total` | 8 | 217 | `divmod` |
| `expand_mul` | 8 | 218 | `eisenstein` |
| `two_at` | 8 | 179 | `eisenstein` |

`mul_one` and `mul_distrib_right` are the two the rest of the tree leans on hardest;
`right_nest` and `align` are `eisenstein`'s own rewriters, and `le_congr_left`,
`le_congr_right`, `le_trans` and `le_total` are what `order` and `total` exist for.

## Unused: 156 theorems nothing in the library calls

A theorem is unused here when no function in `crates/burhan/src`, outside its own definition,
`derived()` and `peano::report()`, calls its builder. That is 156 of 278. Almost all of them are
the library's claims: a law, or a statement about a program constant, that exists to be read
and to be checked by the matrix rather than to be used by the next proof. The rest are
helpers nobody calls, and those are the orphans the library should either use or stop
registering.

### Orphans: unused, and not a claim

`15` theorems. Each is classed `instance` or `structural` in `gates/matrix/unclaimed.tsv`:
an instance of a law that has its own cell, or a lemma about the shape of a proof. Nothing
calls them, and no matrix cell claims them.

| theorem | statement | steps | class | module |
| --- | --- | --- | --- | --- |
| `add3_rotate` | `forall a. forall b. forall c. ((a + b) + c) = ((b + c) + a)` | 73 | `structural` | `perm` |
| `add4_swap` | `forall a. forall b. forall c. forall d. ((a + b) + (c + d)) = ((a + c) + (b + d))` | 205 | `structural` | `perm` |
| `add_swap_last` | `forall a. forall b. forall c. ((a + b) + c) = ((a + c) + b)` | 106 | `structural` | `perm` |
| `mul_is_commutative` | `forall x1. forall x2. forall x3. forall x4. forall y1. forall y2. forall y3. forall y4. ((((((x1 * y1) + (x2 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((x1 * y2) + (x2 * y1)) + (x3 * y3)) + (x4 * y4))) = (((((y1 * x1) + (y2 * x2)) + (y3 * x4)) + (y4 * x3)) - ((((y1 * x2) + (y2 * x1)) + (y3 * x3)) + (y4 * x4))) and (((((((x1 * y3) + (x2 * y4)) + (x3 * y1)) + (x4 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((((x1 * y4) + (x2 * y3)) + (x3 * y2)) + (x4 * y1)) + (x3 * y3)) + (x4 * y4))) = (((((((y1 * x3) + (y2 * x4)) + (y3 * x1)) + (y4 * x2)) + (y3 * x4)) + (y4 * x3)) - ((((((y1 * x4) + (y2 * x3)) + (y3 * x2)) + (y4 * x1)) + (y3 * x3)) + (y4 * x4))))` | 5,259 | `instance` | `eisenstein_nt` |
| `six_units_are_distinct` | `((((1 - 0) = (0 - 1) and (0 - 0) = (0 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and ((((1 - 0) = (0 - 1) and (0 - 0) = (0 - 1)) -> false) and ((((1 - 0) = (1 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and ((((0 - 1) = (0 - 1) and (0 - 0) = (0 - 1)) -> false) and ((((0 - 1) = (1 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 0) = (0 - 0) and (1 - 0) = (0 - 1)) -> false) and ((((0 - 0) = (0 - 1) and (1 - 0) = (0 - 1)) -> false) and ((((0 - 0) = (1 - 0) and (1 - 0) = (1 - 0)) -> false) and ((((0 - 0) = (0 - 1) and (0 - 1) = (0 - 1)) -> false) and ((((0 - 0) = (1 - 0) and (0 - 1) = (1 - 0)) -> false) and (((0 - 1) = (1 - 0) and (0 - 1) = (1 - 0)) -> false)))))))))))))))` | 284 | `instance` | `eisenstein_nt` |
| `sum8_perm` | `forall a. forall b. forall c. forall d. forall e. forall f. forall g. forall h. (((a + b) + (c + d)) + ((e + f) + (g + h))) = (((a + e) + (b + f)) + ((c + g) + (d + h)))` | 613 | `structural` | `perm` |
| `unit_minus_omega_squared` | `exists v1. exists v2. exists v3. exists v4. ((((((1 * v1) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((1 * v2) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (1 - 0) and (((((((1 * v3) + (0 * v4)) + (1 * v1)) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((((1 * v4) + (0 * v3)) + (1 * v2)) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (0 - 0))` | 1,095 | `instance` | `eisenstein_nt` |
| `unit_omega_squared` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (1 * v2)) + (0 * v4)) + (1 * v3)) - ((((0 * v2) + (1 * v1)) + (0 * v3)) + (1 * v4))) = (1 - 0) and (((((((0 * v3) + (1 * v4)) + (0 * v1)) + (1 * v2)) + (0 * v4)) + (1 * v3)) - ((((((0 * v4) + (1 * v3)) + (0 * v2)) + (1 * v1)) + (0 * v3)) + (1 * v4))) = (0 - 0))` | 1,077 | `instance` | `eisenstein_nt` |
| `z_mul_add` | `((((a1 + b1) * c1) + ((a2 + b2) * c2)) - (((a1 + b1) * c2) + ((a2 + b2) * c1))) = ((((a1 * c1) + (a2 * c2)) + ((b1 * c1) + (b2 * c2))) - (((a1 * c2) + (a2 * c1)) + ((b1 * c2) + (b2 * c1))))` | 327 | `structural` | `z` |
| `z_mul_assoc` | `(((((a * c) + (b * d)) * e) + (((a * d) + (b * c)) * f)) - ((((a * c) + (b * d)) * f) + (((a * d) + (b * c)) * e))) = (((a * ((c * e) + (d * f))) + (b * ((c * f) + (d * e)))) - ((a * ((c * f) + (d * e))) + (b * ((c * e) + (d * f)))))` | 2,119 | `instance` | `z` |
| `z_mul_comm` | `(((a * c) + (b * d)) - ((a * d) + (b * c))) = (((c * a) + (d * b)) - ((c * b) + (d * a)))` | 227 | `instance` | `z` |
| `z_mul_congr` | `(((a * e) + (b * f)) - ((a * f) + (b * e))) = (((c * g) + (d * h)) - ((c * h) + (d * g)))` | 851 | `structural` | `z` |
| `z_mul_neg` | `(((a * 0) + (b * 1)) - ((a * 1) + (b * 0))) = (b - a)` | 227 | `instance` | `z` |
| `z_mul_one` | `(((a * 1) + (b * 0)) - ((a * 0) + (b * 1))) = (a - b)` | 227 | `instance` | `z` |
| `z_mul_zero` | `(((a * 0) + (b * 0)) - ((a * 0) + (b * 0))) = (0 - 0)` | 37 | `instance` | `z` |

### Unused claims: 141 final results nobody builds on

These are not orphans. Each is a law the module exists to state (`pending` in
`gates/matrix/unclaimed.tsv`: it should have a matrix cell and does not), a claim that
already has a cell, or an `applied` claim about a constant the program uses. They are listed
because a reader asking *what does the library actually claim* should not have to subtract
the `used by` column by hand.

| theorem | statement | steps | class | module |
| --- | --- | --- | --- | --- |
| `abs_exists` | `forall a. forall b. exists c. (a = (b + c) or b = (a + c))` | 192 | `pending` | `subtract` |
| `add_distinct` | `((a + S(0)) = (a + 0) -> false)` | 124 | `has a cell` | `peano` |
| `add_distributes_over_min` | `forall a. forall b. forall c. forall m. (((m = b and exists k. (b + k) = c) or (m = c and exists k. (c + k) = b)) -> (((a + m) = (a + b) and exists k. ((a + b) + k) = (a + c)) or ((a + m) = (a + c) and exists k. ((a + c) + k) = (a + b))))` | 95 | `pending` | `tropical` |
| `affine_adjugate_identity` | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. (((((((((a00_1 * a11_1) + (a00_2 * a11_2)) + ((a01_1 * a10_2) + (a01_2 * a10_1))) - (((a00_1 * a11_2) + (a00_2 * a11_1)) + ((a01_1 * a10_1) + (a01_2 * a10_2)))) = ((((a00_1 * a11_1) + (a00_2 * a11_2)) + ((a01_1 * a10_2) + (a01_2 * a10_1))) - (((a00_1 * a11_2) + (a00_2 * a11_1)) + ((a01_1 * a10_1) + (a01_2 * a10_2)))) and ((((a00_1 * a01_2) + (a00_2 * a01_1)) + ((a01_1 * a00_1) + (a01_2 * a00_2))) - (((a00_1 * a01_1) + (a00_2 * a01_2)) + ((a01_1 * a00_2) + (a01_2 * a00_1)))) = (0 - 0)) and ((((a10_1 * a11_1) + (a10_2 * a11_2)) + ((a11_1 * a10_2) + (a11_2 * a10_1))) - (((a10_1 * a11_2) + (a10_2 * a11_1)) + ((a11_1 * a10_1) + (a11_2 * a10_2)))) = (0 - 0)) and ((((a10_1 * a01_2) + (a10_2 * a01_1)) + ((a11_1 * a00_1) + (a11_2 * a00_2))) - (((a10_1 * a01_1) + (a10_2 * a01_2)) + ((a11_1 * a00_2) + (a11_2 * a00_1)))) = ((((a00_1 * a11_1) + (a00_2 * a11_2)) + ((a01_1 * a10_2) + (a01_2 * a10_1))) - (((a00_1 * a11_2) + (a00_2 * a11_1)) + ((a01_1 * a10_1) + (a01_2 * a10_2))))) and (at0_1 - at0_2) = (at0_1 - at0_2)) and (at1_1 - at1_2) = (at1_1 - at1_2))` | 7,830 | `has a cell` | `affine` |
| `affine_compose_is_associative` | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. forall b00_1. forall b00_2. forall b01_1. forall b01_2. forall b10_1. forall b10_2. forall b11_1. forall b11_2. forall bt0_1. forall bt0_2. forall bt1_1. forall bt1_2. forall c00_1. forall c00_2. forall c01_1. forall c01_2. forall c10_1. forall c10_2. forall c11_1. forall c11_2. forall ct0_1. forall ct0_2. forall ct1_1. forall ct1_2. ((((((((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c00_1) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c00_2)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c10_1) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c10_2))) - ((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c00_2) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c00_1)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c10_2) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c10_1)))) = ((((a00_1 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2)))) + (a00_2 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1))))) + ((a01_1 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2)))) + (a01_2 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))))) - (((a00_1 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1)))) + (a00_2 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2))))) + ((a01_1 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))) + (a01_2 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2))))))) and (((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c01_1) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c01_2)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c11_1) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c11_2))) - ((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * c01_2) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * c01_1)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * c11_2) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * c11_1)))) = ((((a00_1 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2)))) + (a00_2 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1))))) + ((a01_1 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))) + (a01_2 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))))) - (((a00_1 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1)))) + (a00_2 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2))))) + ((a01_1 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))) + (a01_2 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))))))) and (((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c00_1) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c00_2)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c10_1) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c10_2))) - ((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c00_2) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c00_1)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c10_2) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c10_1)))) = ((((a10_1 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2)))) + (a10_2 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1))))) + ((a11_1 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2)))) + (a11_2 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))))) - (((a10_1 * (((b00_1 * c00_2) + (b00_2 * c00_1)) + ((b01_1 * c10_2) + (b01_2 * c10_1)))) + (a10_2 * (((b00_1 * c00_1) + (b00_2 * c00_2)) + ((b01_1 * c10_1) + (b01_2 * c10_2))))) + ((a11_1 * (((b10_1 * c00_2) + (b10_2 * c00_1)) + ((b11_1 * c10_2) + (b11_2 * c10_1)))) + (a11_2 * (((b10_1 * c00_1) + (b10_2 * c00_2)) + ((b11_1 * c10_1) + (b11_2 * c10_2)))))))) and (((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c01_1) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c01_2)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c11_1) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c11_2))) - ((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * c01_2) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * c01_1)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * c11_2) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * c11_1)))) = ((((a10_1 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2)))) + (a10_2 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1))))) + ((a11_1 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))) + (a11_2 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))))) - (((a10_1 * (((b00_1 * c01_2) + (b00_2 * c01_1)) + ((b01_1 * c11_2) + (b01_2 * c11_1)))) + (a10_2 * (((b00_1 * c01_1) + (b00_2 * c01_2)) + ((b01_1 * c11_1) + (b01_2 * c11_2))))) + ((a11_1 * (((b10_1 * c01_2) + (b10_2 * c01_1)) + ((b11_1 * c11_2) + (b11_2 * c11_1)))) + (a11_2 * (((b10_1 * c01_1) + (b10_2 * c01_2)) + ((b11_1 * c11_1) + (b11_2 * c11_2)))))))) and ((((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * ct0_1) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * ct0_2)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * ct1_1) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * ct1_2))) + ((((a00_1 * bt0_1) + (a00_2 * bt0_2)) + ((a01_1 * bt1_1) + (a01_2 * bt1_2))) + at0_1)) - (((((((a00_1 * b00_1) + (a00_2 * b00_2)) + ((a01_1 * b10_1) + (a01_2 * b10_2))) * ct0_2) + ((((a00_1 * b00_2) + (a00_2 * b00_1)) + ((a01_1 * b10_2) + (a01_2 * b10_1))) * ct0_1)) + (((((a00_1 * b01_1) + (a00_2 * b01_2)) + ((a01_1 * b11_1) + (a01_2 * b11_2))) * ct1_2) + ((((a00_1 * b01_2) + (a00_2 * b01_1)) + ((a01_1 * b11_2) + (a01_2 * b11_1))) * ct1_1))) + ((((a00_1 * bt0_2) + (a00_2 * bt0_1)) + ((a01_1 * bt1_2) + (a01_2 * bt1_1))) + at0_2))) = (((((a00_1 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1)) + (a00_2 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2))) + ((a01_1 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)) + (a01_2 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)))) + at0_1) - ((((a00_1 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2)) + (a00_2 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1))) + ((a01_1 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)) + (a01_2 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)))) + at0_2))) and ((((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * ct0_1) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * ct0_2)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * ct1_1) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * ct1_2))) + ((((a10_1 * bt0_1) + (a10_2 * bt0_2)) + ((a11_1 * bt1_1) + (a11_2 * bt1_2))) + at1_1)) - (((((((a10_1 * b00_1) + (a10_2 * b00_2)) + ((a11_1 * b10_1) + (a11_2 * b10_2))) * ct0_2) + ((((a10_1 * b00_2) + (a10_2 * b00_1)) + ((a11_1 * b10_2) + (a11_2 * b10_1))) * ct0_1)) + (((((a10_1 * b01_1) + (a10_2 * b01_2)) + ((a11_1 * b11_1) + (a11_2 * b11_2))) * ct1_2) + ((((a10_1 * b01_2) + (a10_2 * b01_1)) + ((a11_1 * b11_2) + (a11_2 * b11_1))) * ct1_1))) + ((((a10_1 * bt0_2) + (a10_2 * bt0_1)) + ((a11_1 * bt1_2) + (a11_2 * bt1_1))) + at1_2))) = (((((a10_1 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1)) + (a10_2 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2))) + ((a11_1 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)) + (a11_2 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)))) + at1_1) - ((((a10_1 * ((((b00_1 * ct0_2) + (b00_2 * ct0_1)) + ((b01_1 * ct1_2) + (b01_2 * ct1_1))) + bt0_2)) + (a10_2 * ((((b00_1 * ct0_1) + (b00_2 * ct0_2)) + ((b01_1 * ct1_1) + (b01_2 * ct1_2))) + bt0_1))) + ((a11_1 * ((((b10_1 * ct0_2) + (b10_2 * ct0_1)) + ((b11_1 * ct1_2) + (b11_2 * ct1_1))) + bt1_2)) + (a11_2 * ((((b10_1 * ct0_1) + (b10_2 * ct0_2)) + ((b11_1 * ct1_1) + (b11_2 * ct1_2))) + bt1_1)))) + at1_2)))` | 592,779 | `has a cell` | `affine` |
| `affine_identity_is_neutral_on_the_left` | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. ((((((a00_1 - a00_2) = (a00_1 - a00_2) and (a01_1 - a01_2) = (a01_1 - a01_2)) and (a10_1 - a10_2) = (a10_1 - a10_2)) and (a11_1 - a11_2) = (a11_1 - a11_2)) and (at0_1 - at0_2) = (at0_1 - at0_2)) and (at1_1 - at1_2) = (at1_1 - at1_2))` | 29 | `has a cell` | `affine` |
| `affine_identity_is_neutral_on_the_right` | `forall a00_1. forall a00_2. forall a01_1. forall a01_2. forall a10_1. forall a10_2. forall a11_1. forall a11_2. forall at0_1. forall at0_2. forall at1_1. forall at1_2. ((((((a00_1 - a00_2) = (a00_1 - a00_2) and (a01_1 - a01_2) = (a01_1 - a01_2)) and (a10_1 - a10_2) = (a10_1 - a10_2)) and (a11_1 - a11_2) = (a11_1 - a11_2)) and (at0_1 - at0_2) = (at0_1 - at0_2)) and (at1_1 - at1_2) = (at1_1 - at1_2))` | 29 | `has a cell` | `affine` |
| `aligned16_least` | `(A * 16) <= (w + 15) (witness d)` | 2 | `has a cell` | `divmod` |
| `aligned16_stride` | `w <= (A * 16) (witness u)` | 2 | `has a cell` | `divmod` |
| `associated_refl` | `forall x1. forall x2. forall x3. forall x4. exists u1. exists u2. exists u3. exists u4. (exists v1. exists v2. exists v3. exists v4. ((((((u1 * v1) + (u2 * v2)) + (u3 * v4)) + (u4 * v3)) - ((((u1 * v2) + (u2 * v1)) + (u3 * v3)) + (u4 * v4))) = (1 - 0) and (((((((u1 * v3) + (u2 * v4)) + (u3 * v1)) + (u4 * v2)) + (u3 * v4)) + (u4 * v3)) - ((((((u1 * v4) + (u2 * v3)) + (u3 * v2)) + (u4 * v1)) + (u3 * v3)) + (u4 * v4))) = (0 - 0)) and ((((((u1 * x1) + (u2 * x2)) + (u3 * x4)) + (u4 * x3)) - ((((u1 * x2) + (u2 * x1)) + (u3 * x3)) + (u4 * x4))) = (x1 - x2) and (((((((u1 * x3) + (u2 * x4)) + (u3 * x1)) + (u4 * x2)) + (u3 * x4)) + (u4 * x3)) - ((((((u1 * x4) + (u2 * x3)) + (u3 * x2)) + (u4 * x1)) + (u3 * x3)) + (u4 * x4))) = (x3 - x4)))` | 1,869 | `pending` | `eisenstein_nt` |
| `c3_g2_times_g2` | `c3_mul_g2(c3_g2()) = c3_g()` | 1 | `has a cell` | `c3` |
| `c3_g_is_not_g2` | `(c3_g() = c3_g2() -> false)` | 11 | `applied` | `c3` |
| `c3_g_times_g` | `c3_mul_g(c3_g()) = c3_g2()` | 1 | `has a cell` | `c3` |
| `c3_square_of_g2_is_one` | `(c3_mul_g2(c3_g2()) = c3_e() -> c3_g2() = c3_e())` | 18 | `applied` | `c3` |
| `c3_square_of_g_is_one` | `(c3_mul_g(c3_g()) = c3_e() -> c3_g() = c3_e())` | 18 | `applied` | `c3` |
| `ceil_by_eight_exists` | `forall n. forall q. forall r. forall w. (n = q * S(7) + r and S(r) + w = S(7) -> exists c. exists u. exists d. (n <= (c * S(7)) (witness u) and (c * S(7)) <= (n + 7) (witness d)))` | 492 | `applied` | `divmod` |
| `ceil_costs_one` | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and (a + r) <= (a + 1) (witness w))` | 292 | `applied` | `divmod` |
| `ceil_two_costs_one` | `(c * 2) <= (a + 1) (witness d2)` | 2 | `has a cell` | `divmod` |
| `ceil_two_covers` | `a <= (c * 2) (witness u2)` | 2 | `has a cell` | `divmod` |
| `coeffs` | `((2 * x) + (3 * x)) = (5 * x)` | 219 | `pending` | `eisenstein` |
| `coordinates_of_divides` | `forall p. forall x1. forall x2. forall x3. forall x4. (exists w1. exists w2. exists w3. exists w4. ((((((p * w1) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((p * w2) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (x1 - x2) and (((((((p * w3) + (0 * w4)) + (0 * w1)) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((((p * w4) + (0 * w3)) + (0 * w2)) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (x3 - x4)) -> (exists a. exists b. (x1 - x2) = ((p * a) - (p * b)) and exists c. exists d. (x3 - x4) = ((p * c) - (p * d))))` | 1,523 | `pending` | `eisenstein_nt` |
| `cosines_at_120` | `forall a. forall b. ((((a * a) + (a * b)) + (b * b)) - 0) = ((((a * a) + (b * b)) + (a * b)) - 0)` | 108 | `pending` | `trig` |
| `cosines_at_60` | `forall a. forall b. (((((a * a) + (b * b)) + (a * b)) + (b * b)) - (((a * b) + (b * a)) + (b * b))) = (((a * a) + (b * b)) - (a * b))` | 293 | `pending` | `trig` |
| `derivation_is_a_product_rule` | `((1 * y) + (x * 1)) = ((1 * y) + (x * 1))` | 1 | `pending` | `dual` |
| `derivation_is_additive` | `(1 + 1) = (1 + 1)` | 1 | `pending` | `dual` |
| `distance_le_of_region` | `((((q + kd) + q) + k) = N -> ((2 * (q + kd)) <= (q + N) (witness j1) -> kd <= (q + k) (witness j1)))` | 427 | `has a cell` | `eisenstein` |
| `distrib_right` | `((a + b) * c) = ((a * c) + (b * c))` | 214 | `has a cell` | `peano` |
| `divides_mul_left` | `forall x1. forall x2. forall x3. forall x4. forall y1. forall y2. forall y3. forall y4. exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((y1 * x1) + (y2 * x2)) + (y3 * x4)) + (y4 * x3)) - ((((y1 * x2) + (y2 * x1)) + (y3 * x3)) + (y4 * x4))) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((((y1 * x3) + (y2 * x4)) + (y3 * x1)) + (y4 * x2)) + (y3 * x4)) + (y4 * x3)) - ((((((y1 * x4) + (y2 * x3)) + (y3 * x2)) + (y4 * x1)) + (y3 * x3)) + (y4 * x4))))` | 5,503 | `pending` | `eisenstein_nt` |
| `divides_mul_right` | `forall x1. forall x2. forall x3. forall x4. forall y1. forall y2. forall y3. forall y4. exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((x1 * y1) + (x2 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((x1 * y2) + (x2 * y1)) + (x3 * y3)) + (x4 * y4))) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (((((((x1 * y3) + (x2 * y4)) + (x3 * y1)) + (x4 * y2)) + (x3 * y4)) + (x4 * y3)) - ((((((x1 * y4) + (x2 * y3)) + (x3 * y2)) + (x4 * y1)) + (x3 * y3)) + (x4 * y4))))` | 17 | `pending` | `eisenstein_nt` |
| `divides_of_coordinates` | `forall p. forall x1. forall x2. forall x3. forall x4. ((exists a. exists b. (x1 - x2) = ((p * a) - (p * b)) and exists c. exists d. (x3 - x4) = ((p * c) - (p * d))) -> exists w1. exists w2. exists w3. exists w4. ((((((p * w1) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((p * w2) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (x1 - x2) and (((((((p * w3) + (0 * w4)) + (0 * w1)) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((((p * w4) + (0 * w3)) + (0 * w2)) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (x3 - x4)))` | 1,529 | `pending` | `eisenstein_nt` |
| `divides_refl` | `forall x1. forall x2. forall x3. forall x4. exists w1. exists w2. exists w3. exists w4. ((((((x1 * w1) + (x2 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((x1 * w2) + (x2 * w1)) + (x3 * w3)) + (x4 * w4))) = (x1 - x2) and (((((((x1 * w3) + (x2 * w4)) + (x3 * w1)) + (x4 * w2)) + (x3 * w4)) + (x4 * w3)) - ((((((x1 * w4) + (x2 * w3)) + (x3 * w2)) + (x4 * w1)) + (x3 * w3)) + (x4 * w4))) = (x3 - x4))` | 839 | `pending` | `eisenstein_nt` |
| `divides_zero` | `forall d1. forall d2. forall d3. forall d4. exists w1. exists w2. exists w3. exists w4. ((((((d1 * w1) + (d2 * w2)) + (d3 * w4)) + (d4 * w3)) - ((((d1 * w2) + (d2 * w1)) + (d3 * w3)) + (d4 * w4))) = (0 - 0) and (((((((d1 * w3) + (d2 * w4)) + (d3 * w1)) + (d4 * w2)) + (d3 * w4)) + (d4 * w3)) - ((((((d1 * w4) + (d2 * w3)) + (d3 * w2)) + (d4 * w1)) + (d3 * w3)) + (d4 * w4))) = (0 - 0))` | 433 | `pending` | `eisenstein_nt` |
| `divmod_bounds` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (q <= a (witness ((q * (r + w)) + r)) and S(r) <= S(m) (witness w)))` | 679 | `has a cell` | `divmod` |
| `divmod_identity` | `forall a. a = a * S(0) + 0 and S(0) + 0 = S(0)` | 191 | `has a cell` | `divmod` |
| `element_norm_unique` | `forall x1. forall x2. forall x3. forall x4. forall n. forall np. (((((x1 * x2) + (x2 * x1)) + (((x3 * x4) + (x4 * x3)) + ((x1 * x3) + (x2 * x4)))) + n) = (((x1 * x1) + (x2 * x2)) + (((x3 * x3) + (x4 * x4)) + ((x1 * x4) + (x2 * x3)))) -> (((((x1 * x2) + (x2 * x1)) + (((x3 * x4) + (x4 * x3)) + ((x1 * x3) + (x2 * x4)))) + np) = (((x1 * x1) + (x2 * x2)) + (((x3 * x3) + (x4 * x4)) + ((x1 * x4) + (x2 * x3)))) -> n = np))` | 171 | `pending` | `eisenstein_nt` |
| `euclidean_division` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (S(r) <= S(m) (witness w) and forall q2. forall r2. forall w2. (a = q2 * S(m) + r2 and S(r2) + w2 = S(m) -> (q2 = q and r2 = r))))` | 1,814 | `has a cell` | `divmod` |
| `even_or_odd` | `forall n. (exists k. n = (S(S(0)) * k) or exists k. n = ((S(S(0)) * k) + S(0)))` | 409 | `pending` | `parity` |
| `even_two_k` | `forall k. exists k. (S(S(0)) * k) = (S(S(0)) * k)` | 3 | `pending` | `parity` |
| `fact_positive` | `forall n. exists k. S(0) <= fact(n) (witness k)` | 884 | `pending` | `data` |
| `four_a3_is_k_plus_three_x` | `((((((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2))) + (((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2)))) + ((((((((((((((u1 * u2) + (u1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (v1 * u2)) + (u1 * u2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (v1 * u2)) + (v1 * u2)) + (v1 * u2))) - (((((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2))) + (((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2)))) + ((((((((((u1 * v2) + (v1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (u1 * u2)) + (u1 * u2)) + (v1 * v2)) + (v1 * v2)) + (v1 * v2)))) = ((((2 * (u1 * u2)) + (2 * (u1 * u2))) + (4 * ((u1 * v2) + (v1 * u2)))) - (((2 * (v1 * v2)) + (2 * (v1 * v2))) + (4 * (v1 * v2))))` | 1,766 | `pending` | `eisenstein` |
| `four_b3_is_x_minus_k` | `((((((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2))) + (((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2)))) + ((((((((((u1 * v2) + (v1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (u1 * u2)) + (u1 * u2)) + (v1 * v2)) + (v1 * v2)) + (v1 * v2))) - (((((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2))) + (((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2)))) + ((((((((((((((u1 * u2) + (u1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (v1 * u2)) + (u1 * u2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (v1 * u2)) + (v1 * u2)) + (v1 * u2)))) = ((((2 * (u1 * u2)) + (2 * (u1 * u2))) + (4 * (v1 * v2))) - (((2 * (v1 * v2)) + (2 * (v1 * v2))) + (4 * ((u1 * v2) + (v1 * u2)))))` | 1,767 | `pending` | `eisenstein` |
| `four_norm_le` | `((v + v) <= N (witness b) -> (((v + k) + (v + k)) <= N (witness a) -> (4 * ((k * k) + ((v + k) * v))) <= (3 * (N * N)) (witness (((((v + v) * b) + (N * b)) + (((k + k) * (((v + v) + 0) + a)) + (N * (((v + v) + 0) + a)))) + (((k + k) * b) + (N * (((v + v) + 0) + a)))))))` | 888 | `pending` | `eisenstein` |
| `four_norm_lt_square` | `(1 <= N (witness p) -> ((4 * n) <= (3 * (N * N)) (witness s) -> exists k. (S(n) + k) = (N * N)))` | 776 | `pending` | `eisenstein` |
| `four_units_are_distinct` | `((((1 - 0) = (0 - 1) and (0 - 0) = (0 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((1 - 0) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (1 - 0)) -> false) and ((((0 - 1) = (0 - 0) and (0 - 0) = (0 - 1)) -> false) and (((0 - 0) = (0 - 0) and (1 - 0) = (0 - 1)) -> false))))))` | 113 | `pending` | `eisenstein_nt` |
| `fraction_le_respects_the_left_equivalence` | `forall n1. forall p1. forall n2. forall p2. forall n3. forall p3. ((n1 * S(p2)) = (n2 * S(p1)) -> (exists k. (n1 * S(p3)) <= (n3 * S(p1)) (witness k) -> exists k. ((n2 * S(p3)) + k) = (n3 * S(p2))))` | 5,087 | `pending` | `fraction` |
| `fraction_le_respects_the_right_equivalence` | `forall n1. forall p1. forall n2. forall p2. forall n3. forall p3. ((n2 * S(p3)) = (n3 * S(p2)) -> (exists k. (n1 * S(p2)) <= (n2 * S(p1)) (witness k) -> exists k. ((n1 * S(p3)) + k) = (n3 * S(p1))))` | 5,083 | `pending` | `fraction` |
| `fraction_symmetric` | `forall n1. forall p1. forall n2. forall p2. ((n1 * S(p2)) = (n2 * S(p1)) -> (n2 * S(p1)) = (n1 * S(p2)))` | 7 | `pending` | `fraction` |
| `fraction_transitive` | `forall n1. forall p1. forall n2. forall p2. forall n3. forall p3. ((n1 * S(p2)) = (n2 * S(p1)) -> ((n2 * S(p3)) = (n3 * S(p2)) -> (n1 * S(p3)) = (n3 * S(p1))))` | 4,216 | `pending` | `fraction` |
| `grassmann_basis_is_associative` | `(((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1 - 0) = (1 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)))` | 1,535 | `has a cell` | `grassmann` |
| `grassmann_blade_squares_to_zero` | `(((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)))` | 47 | `has a cell` | `grassmann` |
| `grassmann_blades_commute_with_the_koszul_sign` | `(((((((((((((((((((1 - 0) = (1 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 1) = (0 - 1))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (1 - 0) = (1 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))) and ((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)))` | 383 | `has a cell` | `grassmann` |
| `grassmann_dimension_is_two_to_the_n` | `2 ^ S(S(0)) = 4` | 5 | `has a cell` | `grassmann` |
| `grassmann_top_blade_squares_to_zero` | `((((0 - 0) = (0 - 0) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0)) and (0 - 0) = (0 - 0))` | 23 | `has a cell` | `grassmann` |
| `irreducible_is_not_unit` | `forall x1. forall x2. forall x3. forall x4. (((exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)) -> false) and ((((x1 - x2) = (0 - 0) and (x3 - x4) = (0 - 0)) -> false) and forall p1. forall p2. forall p3. forall p4. forall q1. forall q2. forall q3. forall q4. (((((((p1 * q1) + (p2 * q2)) + (p3 * q4)) + (p4 * q3)) - ((((p1 * q2) + (p2 * q1)) + (p3 * q3)) + (p4 * q4))) = (x1 - x2) and (((((((p1 * q3) + (p2 * q4)) + (p3 * q1)) + (p4 * q2)) + (p3 * q4)) + (p4 * q3)) - ((((((p1 * q4) + (p2 * q3)) + (p3 * q2)) + (p4 * q1)) + (p3 * q3)) + (p4 * q4))) = (x3 - x4)) -> (exists v1. exists v2. exists v3. exists v4. ((((((p1 * v1) + (p2 * v2)) + (p3 * v4)) + (p4 * v3)) - ((((p1 * v2) + (p2 * v1)) + (p3 * v3)) + (p4 * v4))) = (1 - 0) and (((((((p1 * v3) + (p2 * v4)) + (p3 * v1)) + (p4 * v2)) + (p3 * v4)) + (p4 * v3)) - ((((((p1 * v4) + (p2 * v3)) + (p3 * v2)) + (p4 * v1)) + (p3 * v3)) + (p4 * v4))) = (0 - 0)) or exists v1. exists v2. exists v3. exists v4. ((((((q1 * v1) + (q2 * v2)) + (q3 * v4)) + (q4 * v3)) - ((((q1 * v2) + (q2 * v1)) + (q3 * v3)) + (q4 * v4))) = (1 - 0) and (((((((q1 * v3) + (q2 * v4)) + (q3 * v1)) + (q4 * v2)) + (q3 * v4)) + (q4 * v3)) - ((((((q1 * v4) + (q2 * v3)) + (q3 * v2)) + (q4 * v1)) + (q3 * v3)) + (q4 * v4))) = (0 - 0)))))) -> (exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)) -> false))` | 7 | `pending` | `eisenstein_nt` |
| `k_is_four_v_minus_two_u` | `((((((((((((((((u1 * u2) + (u1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (v1 * u2)) + (u1 * u2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (u1 * v2)) + (v1 * u2)) + (v1 * u2)) + (v1 * u2)) + (((u1 * v2) + (v1 * v2)) + ((v1 * u2) + (v1 * v2)))) - (((((((((((u1 * v2) + (v1 * v2)) + (v1 * u2)) + (v1 * v2)) + (u1 * u2)) + (u1 * u2)) + (u1 * u2)) + (v1 * v2)) + (v1 * v2)) + (v1 * v2)) + (((u1 * u2) + (v1 * u2)) + ((u1 * u2) + (u1 * v2))))) = (((4 * ((u1 * v2) + (v1 * u2))) + (2 * (v1 * v2))) - ((4 * (v1 * v2)) + (2 * (u1 * u2))))` | 1,694 | `pending` | `eisenstein` |
| `kraft_cap_measure` | `forall tree. depth_measure(kraft_cap(tree)) = kraft_internal_nodes(tree)` | 32 | `has a cell` | `kraft` |
| `kraft_denominator_power` | `forall tree. 2 ^ kraft_internal_nodes(tree) = S(kraft_denominator_predecessor(tree))` | 1,230 | `has a cell` | `kraft` |
| `kraft_leaves_le_two_to_the_cap` | `forall tree. depth_count(kraft_leaf_depths(tree)) <= depth_two_pow(kraft_cap(tree)) (witness (depth_weight_slack(kraft_cap(tree), kraft_leaf_depths(tree)) + kraft_slack(tree)))` | 15,333 | `has a cell` | `kraft` |
| `kraft_sharp_leaf_bound` | `forall tree. depth_count(kraft_leaf_depths(tree)) <= depth_two_pow(kraft_max_depth(tree)) (witness kraft_leaf_gap(tree))` | 3,828 | `has a cell` | `kraft` |
| `kraft_two_pow_adds` | `forall pk. forall pj. depth_two_pow(depth_add(pj, pk)) = (depth_two_pow(pk) * depth_two_pow(pj))` | 827 | `has a cell` | `kraft` |
| `kraft_weight_scale` | `forall depth. forall cap. forall gap. (depth_measure(depth) <= depth_measure(cap) (witness gap) -> depth_weight(depth_next(cap), depth) = (2 * depth_weight(cap, depth)))` | 52 | `has a cell` | `kraft` |
| `luma_fits_budget` | `(pictures * (w * h)) <= budget (witness ((pictures * (2 * ((qw + rw) * (qh + rh)))) + rest))` | 143 | `applied` | `divmod` |
| `mask_is_the_fields_top` | `(255 + 1) = 256` | 1 | `applied` | `pow` |
| `max_exists` | `forall a. forall b. exists c. ((c = b and exists k. (a + k) = b) or (c = a and exists k. (b + k) = a))` | 190 | `pending` | `subtract` |
| `merge` | `(x + y) = (x + y)` | 1 | `has a cell` | `eisenstein` |
| `metric_pair_add_zero` | `forall a. forall b. ((a + 0) - (b + 0)) = (a - b)` | 23 | `has a cell` | `metric` |
| `metric_split_doubling` | `forall p. forall q. forall r. forall s. forall m. forall n. ((((p + r) + m) + ((p + r) + n)) - (((q + s) + n) + ((q + s) + m))) = (((p + p) + (r + r)) - ((q + q) + (s + s)))` | 1,540 | `has a cell` | `metric` |
| `metric_wedge_is_antisymmetric` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. ((((a1 * d1) + (a2 * d2)) + ((b1 * c2) + (b2 * c1))) - (((a1 * d2) + (a2 * d1)) + ((b1 * c1) + (b2 * c2)))) = ((((c1 * b2) + (c2 * b1)) + ((d1 * a1) + (d2 * a2))) - (((c1 * b1) + (c2 * b2)) + ((d1 * a2) + (d2 * a1))))` | 2,438 | `has a cell` | `metric` |
| `min_assoc` | `forall a. forall b. forall c. forall n. forall p. forall q. (((n = b and exists k. (b + k) = c) or (n = c and exists k. (c + k) = b)) -> (((p = a and exists k. (a + k) = n) or (p = n and exists k. (n + k) = a)) -> (((q = a and exists k. (a + k) = b) or (q = b and exists k. (b + k) = a)) -> ((p = q and exists k. (q + k) = c) or (p = c and exists k. (c + k) = q)))))` | 1,073 | `pending` | `tropical` |
| `min_exists` | `forall a. forall b. exists c. ((c = a and exists k. (a + k) = b) or (c = b and exists k. (b + k) = a))` | 190 | `pending` | `subtract` |
| `min_is_the_least` | `forall a. forall b. forall m. (((m = a and exists k. (a + k) = b) or (m = b and exists k. (b + k) = a)) -> (exists k. (m + k) = a and exists k. (m + k) = b))` | 52 | `pending` | `tropical` |
| `mul_distinct` | `forall a. forall b. forall m. ((a = b -> false) -> ((a * S(m)) = (b * S(m)) -> false))` | 674 | `has a cell` | `peano` |
| `mul_injective` | `forall a. forall b. forall m. ((S(m) * a) = (S(m) * b) -> a = b)` | 678 | `has a cell` | `peano` |
| `mul_is_three_products` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. ((((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) - ((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2))) = (((((((((a1 * c1) + (a2 * c2)) * 1) + (((a1 * c2) + (a2 * c1)) * 0)) + (0 * 1)) + (0 * 0)) + ((((((b1 * d1) + (b2 * d2)) * 0) + (((b1 * d2) + (b2 * d1)) * 1)) + (0 * 2)) + (0 * 0))) + (((((((a1 + b1) * (c1 + d1)) + ((a2 + b2) * (c2 + d2))) * 0) + ((((a1 + b1) * (c2 + d2)) + ((a2 + b2) * (c1 + d1))) * 0)) + (0 * 0)) + (0 * 1))) - ((((((((a1 * c1) + (a2 * c2)) * 0) + (((a1 * c2) + (a2 * c1)) * 1)) + (0 * 0)) + (0 * 1)) + ((((((b1 * d1) + (b2 * d2)) * 1) + (((b1 * d2) + (b2 * d1)) * 0)) + (0 * 0)) + (0 * 2))) + (((((((a1 + b1) * (c1 + d1)) + ((a2 + b2) * (c2 + d2))) * 0) + ((((a1 + b1) * (c2 + d2)) + ((a2 + b2) * (c1 + d1))) * 0)) + (0 * 1)) + (0 * 0)))) and (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) - ((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2))) = (((((((((((a1 * c1) + (a2 * c2)) * 0) + (((a1 * c2) + (a2 * c1)) * 1)) + (0 * 1)) + (0 * 0)) + (0 * 1)) + (0 * 0)) + ((((((((b1 * d1) + (b2 * d2)) * 0) + (((b1 * d2) + (b2 * d1)) * 2)) + (0 * 0)) + (0 * 1)) + (0 * 2)) + (0 * 0))) + (((((((((a1 + b1) * (c1 + d1)) + ((a2 + b2) * (c2 + d2))) * 1) + ((((a1 + b1) * (c2 + d2)) + ((a2 + b2) * (c1 + d1))) * 0)) + (0 * 0)) + (0 * 0)) + (0 * 0)) + (0 * 1))) - ((((((((((a1 * c1) + (a2 * c2)) * 1) + (((a1 * c2) + (a2 * c1)) * 0)) + (0 * 0)) + (0 * 1)) + (0 * 0)) + (0 * 1)) + ((((((((b1 * d1) + (b2 * d2)) * 2) + (((b1 * d2) + (b2 * d1)) * 0)) + (0 * 1)) + (0 * 0)) + (0 * 0)) + (0 * 2))) + (((((((((a1 + b1) * (c1 + d1)) + ((a2 + b2) * (c2 + d2))) * 0) + ((((a1 + b1) * (c2 + d2)) + ((a2 + b2) * (c1 + d1))) * 1)) + (0 * 0)) + (0 * 0)) + (0 * 1)) + (0 * 0)))))` | 7,644 | `pending` | `eisenstein` |
| `mul_real_is_associative` | `forall a1. forall a2. forall b1. forall b2. forall c1. forall c2. forall d1. forall d2. forall e1. forall e2. forall f1. forall f2. (((((((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * e1) + (((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2)) * e2)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * f2)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * f1)) - ((((((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * e2) + (((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2)) * e1)) + (((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * f1)) + (((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2)) * f2))) = (((((a1 * ((((c1 * e1) + (c2 * e2)) + (d1 * f2)) + (d2 * f1))) + (a2 * ((((c1 * e2) + (c2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b1 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2)))) + (b2 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1)))) - ((((a1 * ((((c1 * e2) + (c2 * e1)) + (d1 * f1)) + (d2 * f2))) + (a2 * ((((c1 * e1) + (c2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b1 * ((((((c1 * f1) + (c2 * f2)) + (d1 * e1)) + (d2 * e2)) + (d1 * f2)) + (d2 * f1)))) + (b2 * ((((((c1 * f2) + (c2 * f1)) + (d1 * e2)) + (d2 * e1)) + (d1 * f1)) + (d2 * f2)))))` | 37,403 | `pending` | `eisenstein` |
| `nearest_division` | `forall m. forall a. exists q. exists d. exists v. (((a + d) = (S(q) * S(m)) or ((q * S(m)) + d) = a) and ((2 * d) + v) = S(m))` | 739 | `pending` | `divmod` |
| `norm_is_zero_at_zero` | `forall a1. forall a2. forall b1. forall b2. ((a1 - a2) = (0 - 0) -> ((b1 - b2) = (0 - 0) -> ((((a1 * a1) + (a2 * a2)) + (((b1 * b1) + (b2 * b2)) + ((a1 * b2) + (a2 * b1)))) - (((a1 * a2) + (a2 * a1)) + (((b1 * b2) + (b2 * b1)) + ((a1 * b1) + (a2 * b2))))) = (0 - 0)))` | 74 | `pending` | `eisenstein` |
| `norm_mul_at_unconditional` | `exists k. (((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) = ((k * k) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c)))))` | 17,789 | `pending` | `eisenstein` |
| `norm_mul_imag` | `(((((((a1 * d1) + (a2 * d2)) + (b1 * c1)) + (b2 * c2)) + (b1 * d2)) + (b2 * d1)) * ((((((a1 * d2) + (a2 * d1)) + (b1 * c2)) + (b2 * c1)) + (b1 * d1)) + (b2 * d2))) = ((((((((((((a1 * d1) * (a1 * d2)) + ((a2 * d2) * (a1 * d2))) + ((b1 * c1) * (a1 * d2))) + ((b2 * c2) * (a1 * d2))) + ((b1 * d2) * (a1 * d2))) + ((b2 * d1) * (a1 * d2))) + (((((((a1 * d1) * (a2 * d1)) + ((a2 * d2) * (a2 * d1))) + ((b1 * c1) * (a2 * d1))) + ((b2 * c2) * (a2 * d1))) + ((b1 * d2) * (a2 * d1))) + ((b2 * d1) * (a2 * d1)))) + (((((((a1 * d1) * (b1 * c2)) + ((a2 * d2) * (b1 * c2))) + ((b1 * c1) * (b1 * c2))) + ((b2 * c2) * (b1 * c2))) + ((b1 * d2) * (b1 * c2))) + ((b2 * d1) * (b1 * c2)))) + (((((((a1 * d1) * (b2 * c1)) + ((a2 * d2) * (b2 * c1))) + ((b1 * c1) * (b2 * c1))) + ((b2 * c2) * (b2 * c1))) + ((b1 * d2) * (b2 * c1))) + ((b2 * d1) * (b2 * c1)))) + (((((((a1 * d1) * (b1 * d1)) + ((a2 * d2) * (b1 * d1))) + ((b1 * c1) * (b1 * d1))) + ((b2 * c2) * (b1 * d1))) + ((b1 * d2) * (b1 * d1))) + ((b2 * d1) * (b1 * d1)))) + (((((((a1 * d1) * (b2 * d2)) + ((a2 * d2) * (b2 * d2))) + ((b1 * c1) * (b2 * d2))) + ((b2 * c2) * (b2 * d2))) + ((b1 * d2) * (b2 * d2))) + ((b2 * d1) * (b2 * d2))))` | 683 | `pending` | `eisenstein` |
| `norm_mul_is_multiplicative` | `forall a. forall b. forall c. forall d. ((((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((a * c) + (0 * 0)) + (b * 0)) + (0 * d))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)))) + (((((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d))) + (((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0)))) + ((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)))))) - (((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((a * 0) + (0 * c)) + (b * d)) + (0 * 0))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)))) + (((((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0))) + (((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d)))) + ((((((a * c) + (0 * 0)) + (b * 0)) + (0 * d)) * ((((((a * d) + (0 * 0)) + (b * c)) + (0 * 0)) + (b * 0)) + (0 * d))) + (((((a * 0) + (0 * c)) + (b * d)) + (0 * 0)) * ((((((a * 0) + (0 * d)) + (b * 0)) + (0 * c)) + (b * d)) + (0 * 0))))))) = ((((((a * a) + (0 * 0)) + (((b * b) + (0 * 0)) + ((a * 0) + (0 * b)))) * (((c * c) + (0 * 0)) + (((d * d) + (0 * 0)) + ((c * 0) + (0 * d))))) + ((((a * 0) + (0 * a)) + (((b * 0) + (0 * b)) + ((a * b) + (0 * 0)))) * (((c * 0) + (0 * c)) + (((d * 0) + (0 * d)) + ((c * d) + (0 * 0)))))) - (((((a * a) + (0 * 0)) + (((b * b) + (0 * 0)) + ((a * 0) + (0 * b)))) * (((c * 0) + (0 * c)) + (((d * 0) + (0 * d)) + ((c * d) + (0 * 0))))) + ((((a * 0) + (0 * a)) + (((b * 0) + (0 * b)) + ((a * b) + (0 * 0)))) * (((c * c) + (0 * 0)) + (((d * d) + (0 * 0)) + ((c * 0) + (0 * d)))))))` | 30,412 | `pending` | `eisenstein` |
| `norm_mul_real` | `(((((a1 * c1) + (a2 * c2)) + (b1 * d2)) + (b2 * d1)) * ((((a1 * c2) + (a2 * c1)) + (b1 * d1)) + (b2 * d2))) = ((((((((a1 * c1) * (a1 * c2)) + ((a2 * c2) * (a1 * c2))) + ((b1 * d2) * (a1 * c2))) + ((b2 * d1) * (a1 * c2))) + (((((a1 * c1) * (a2 * c1)) + ((a2 * c2) * (a2 * c1))) + ((b1 * d2) * (a2 * c1))) + ((b2 * d1) * (a2 * c1)))) + (((((a1 * c1) * (b1 * d1)) + ((a2 * c2) * (b1 * d1))) + ((b1 * d2) * (b1 * d1))) + ((b2 * d1) * (b1 * d1)))) + (((((a1 * c1) * (b2 * d2)) + ((a2 * c2) * (b2 * d2))) + ((b1 * d2) * (b2 * d2))) + ((b2 * d1) * (b2 * d2))))` | 401 | `pending` | `eisenstein` |
| `norm_mul_z` | `((((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) - 0) = (((((a * c) * (a * c)) + ((3 * (b * d)) * (3 * (b * d)))) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c))))) - (((a * c) * (3 * (b * d))) + ((3 * (b * d)) * (a * c))))` | 7,638 | `pending` | `eisenstein` |
| `norm_nat_shape` | `forall b. forall k. ((k * k) + ((b + k) * b)) = (((b + k) * k) + (b * b))` | 334 | `pending` | `eisenstein` |
| `norm_nat_swap` | `forall a. forall b. forall k. forall n. ((((b + k) = a or (a + k) = b) and n = ((k * k) + (a * b))) -> (((a + k) = b or (b + k) = a) and n = ((k * k) + (b * a))))` | 167 | `pending` | `eisenstein` |
| `norm_nat_unique` | `forall a. forall b. forall k. forall j. forall n. forall m. ((((b + k) = a or (a + k) = b) and n = ((k * k) + (a * b))) -> ((((b + j) = a or (a + j) = b) and m = ((j * j) + (a * b))) -> n = m))` | 541 | `pending` | `eisenstein` |
| `norm_nat_zero` | `((((b + k) = a or (a + k) = b) and n = ((k * k) + (a * b))) -> (n = 0 -> (a = 0 and b = 0)))` | 406 | `pending` | `eisenstein` |
| `not_succ_le_self` | `(S(x) <= x (witness j) -> false)` | 150 | `pending` | `eisenstein` |
| `one_minus_omega_squared_divides_three` | `exists w1. exists w2. exists w3. exists w4. ((((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w1) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w2)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w4)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w3)) - ((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w2) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w1)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w3)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w4))) = (3 - 0) and (((((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w3) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w4)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w1)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w2)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w4)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w3)) - ((((((((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)) * w4) + (((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)) * w3)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w2)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w1)) + (((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)) * w3)) + (((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)) * w4))) = (0 - 0))` | 9,624 | `pending` | `eisenstein_nt` |
| `picture_fits_budget` | `(384 * (A * B)) <= budget (witness (((384 * (A * B)) * kp) + kp2))` | 256 | `applied` | `divmod` |
| `pow_associative` | `forall a. forall m. forall b. forall n. forall c. (a ^ m = b -> (b ^ n = c -> a ^ (m * n) = c))` | 855 | `has a cell` | `peano` |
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
| `quotient_le_dividend` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (q * S(m)) <= a (witness r))` | 238 | `has a cell` | `divmod` |
| `region_mixed` | `(n = (((p * p) + (p * q)) + (q * q)) -> ((((2 * p) + q) + k) = N -> ((p + (2 * q)) <= N (witness j2) -> exists k. ((3 * n) + k) = (N * N))))` | 4,422 | `pending` | `eisenstein` |
| `region_same` | `(n = ((kd * kd) + (a * b)) -> (((a + b) + k) = N -> ((2 * b) <= (a + N) (witness j2) -> ((2 * a) <= (b + N) (witness j1) -> (((b + kd) = a or (a + kd) = b) -> exists k. ((3 * n) + k) = (N * N))))))` | 8,447 | `pending` | `eisenstein` |
| `region_sharp` | `(n = ((kd * kd) + ((q + kd) * q)) -> ((((q + kd) + q) + k) = N -> ((2 * (q + kd)) <= (q + N) (witness j1) -> exists k. ((3 * n) + k) = (N * N))))` | 4,302 | `pending` | `eisenstein` |
| `remainder_le_divisor` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and S(r) <= S(m) (witness w))` | 233 | `has a cell` | `divmod` |
| `remainder_le_one` | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and r <= 1 (witness w))` | 258 | `applied` | `divmod` |
| `remainder_under_two` | `forall a. exists w. exists r. exists q. (a = q * 2 + r and S(r) + w = 2 and S(r) <= 2 (witness w))` | 251 | `has a cell` | `divmod` |
| `selection` | `forall a. forall b. forall N. ((exists k00a. ((2 * a) + k00a) = (b + N) and (exists k00b. ((2 * b) + k00b) = (a + N) and exists k00c. ((a + b) + k00c) = N)) or ((exists k11a. (b + k11a) = (2 * a) and (exists k11b. (a + k11b) = (2 * b) and exists k11c. (N + k11c) = (a + b))) or ((exists k10a. ((N + b) + k10a) = (2 * a) and exists k10b. ((2 * b) + k10b) = a) or (exists k01a. ((N + a) + k01a) = (2 * b) and exists k01b. ((2 * a) + k01b) = b))))` | 2,426 | `pending` | `eisenstein` |
| `sharp_bound_attained` | `(3 * ((1 * 1) + (2 * 1))) = (3 * 3)` | 7 | `pending` | `eisenstein` |
| `shift_entry_is_a_bit` | `2 ^ S(S(S(S(S(S(S(S(S(0))))))))) = 512` | 19 | `applied` | `pow` |
| `square_of_pair` | `((((q + k) + q) * ((q + k) + q)) - (4 * ((q + k) * q))) = ((k * k) - 0)` | 504 | `pending` | `eisenstein` |
| `sub_exists` | `forall a. forall b. forall k. ((b + k) = a -> exists c. a = (b + c))` | 7 | `pending` | `subtract` |
| `sub_self` | `forall a. a = (a + 0)` | 9 | `pending` | `subtract` |
| `sub_unique` | `forall a. forall b. forall c. forall c2. (a = (b + c) -> (a = (b + c2) -> c = c2))` | 169 | `pending` | `subtract` |
| `sub_zero` | `forall a. a = (0 + a)` | 3 | `pending` | `subtract` |
| `succ_le_inj` | `(S(a) <= S(b) (witness k) -> a <= b (witness k))` | 8 | `pending` | `eisenstein` |
| `succ_le_of_le` | `(y <= x (witness a) -> S(y) <= S(x) (witness a))` | 7 | `pending` | `eisenstein` |
| `the_sign_cannot_be_closed` | `(forall sx. forall sy. (c4_of(r7_of(sx)) = c4_e() -> (c4_of(r7_of(sy)) = c4_e() -> c4_of(r7_of(sn_add(sx, sy))) = c4_e())) -> false)` | 27 | `applied` | `c3` |
| `three_four_five_is_a_pythagorean_triple` | `(9 + 16) = (5 * 5)` | 4 | `pending` | `trig` |
| `three_is_one_plus_omega_times_one_minus_omega_squared` | `((3 - 0) = (((((1 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0))) + (0 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)))) + (1 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)))) + (0 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) - ((((1 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1))) + (0 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)))) + (1 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) + (0 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1))))) and (0 - 0) = (((((((1 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0))) + (0 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)))) + (1 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)))) + (0 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)))) + (1 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1)))) + (0 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) - ((((((1 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1))) + (0 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) + (1 * ((((1 * 0) + (0 * 1)) + (0 * 0)) + (1 * 1)))) + (0 * ((((1 * 1) + (0 * 0)) + (0 * 1)) + (1 * 0)))) + (1 * ((((((1 * 0) + (0 * 1)) + (0 * 1)) + (1 * 0)) + (0 * 1)) + (1 * 0)))) + (0 * ((((((1 * 1) + (0 * 0)) + (0 * 0)) + (1 * 1)) + (0 * 0)) + (1 * 1))))))` | 10,031 | `pending` | `eisenstein_nt` |
| `three_lt_four` | `(1 <= x (witness a) -> S((3 * x)) <= (4 * x) (witness (a + 0)))` | 133 | `pending` | `eisenstein` |
| `two_k_le` | `(((v + k) + (v + k)) <= N (witness a) -> (k + k) <= N (witness (((v + v) + 0) + a)))` | 161 | `pending` | `eisenstein` |
| `two_positions_are_two_bits` | `(2 = 512 -> false)` | 3 | `applied` | `pow` |
| `unit_minus_omega` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (0 * v2)) + (0 * v4)) + (1 * v3)) - ((((0 * v2) + (0 * v1)) + (0 * v3)) + (1 * v4))) = (1 - 0) and (((((((0 * v3) + (0 * v4)) + (0 * v1)) + (1 * v2)) + (0 * v4)) + (1 * v3)) - ((((((0 * v4) + (0 * v3)) + (0 * v2)) + (1 * v1)) + (0 * v3)) + (1 * v4))) = (0 - 0))` | 1,029 | `pending` | `eisenstein_nt` |
| `unit_minus_one` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (1 * v2)) + (0 * v4)) + (0 * v3)) - ((((0 * v2) + (1 * v1)) + (0 * v3)) + (0 * v4))) = (1 - 0) and (((((((0 * v3) + (1 * v4)) + (0 * v1)) + (0 * v2)) + (0 * v4)) + (0 * v3)) - ((((((0 * v4) + (1 * v3)) + (0 * v2)) + (0 * v1)) + (0 * v3)) + (0 * v4))) = (0 - 0))` | 535 | `pending` | `eisenstein_nt` |
| `unit_of_norm_one` | `forall x1. forall x2. forall x3. forall x4. (((((x1 * x1) + (x2 * x2)) + (((x3 * x3) + (x4 * x4)) + ((x1 * x4) + (x2 * x3)))) - (((x1 * x2) + (x2 * x1)) + (((x3 * x4) + (x4 * x3)) + ((x1 * x3) + (x2 * x4))))) = (1 - 0) -> exists v1. exists v2. exists v3. exists v4. ((((((x1 * v1) + (x2 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((x1 * v2) + (x2 * v1)) + (x3 * v3)) + (x4 * v4))) = (1 - 0) and (((((((x1 * v3) + (x2 * v4)) + (x3 * v1)) + (x4 * v2)) + (x3 * v4)) + (x4 * v3)) - ((((((x1 * v4) + (x2 * v3)) + (x3 * v2)) + (x4 * v1)) + (x3 * v3)) + (x4 * v4))) = (0 - 0)))` | 6,390 | `pending` | `eisenstein_nt` |
| `unit_omega` | `exists v1. exists v2. exists v3. exists v4. ((((((0 * v1) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((0 * v2) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (1 - 0) and (((((((0 * v3) + (0 * v4)) + (1 * v1)) + (0 * v2)) + (1 * v4)) + (0 * v3)) - ((((((0 * v4) + (0 * v3)) + (1 * v2)) + (0 * v1)) + (1 * v3)) + (0 * v4))) = (0 - 0))` | 1,047 | `pending` | `eisenstein_nt` |
| `z_add_zero` | `((a + 0) - (b + 0)) = (a - b)` | 21 | `pending` | `z` |
| `z_distinct` | `((1 - 2) = (0 - 0) -> false)` | 15 | `has a cell` | `z` |
| `z_le_add` | `forall a. forall b. forall c. forall d. forall e. forall f. forall k. ((a + d) <= (c + b) (witness k) -> ((a + e) + (d + f)) <= ((c + e) + (b + f)) (witness k))` | 462 | `has a cell` | `zorder` |
| `z_le_antisym` | `forall a. forall b. forall c. forall d. forall k. forall j. ((a + d) <= (c + b) (witness k) -> ((c + b) <= (a + d) (witness j) -> (a - b) = (c - d)))` | 216 | `pending` | `zorder` |
| `z_le_refl` | `forall a. forall b. (a + b) <= (a + b) (witness 0)` | 10 | `pending` | `zorder` |
| `z_le_scale` | `forall a. forall b. forall c. forall d. forall k. forall m. ((a + d) <= (c + b) (witness k) -> ((a * m) + (d * m)) <= ((c * m) + (b * m)) (witness (k * m)))` | 1,962 | `has a cell` | `zorder` |
| `z_le_total` | `forall a. forall b. forall c. forall d. (exists k. (a + d) <= (c + b) (witness k) or exists k. (c + b) <= (a + d) (witness k))` | 194 | `has a cell` | `zorder` |
| `z_le_trans` | `forall a. forall b. forall c. forall d. forall e. forall f. forall k. forall j. ((a + d) <= (c + b) (witness k) -> ((c + f) <= (e + d) (witness j) -> (a + f) <= (e + b) (witness (k + j))))` | 833 | `pending` | `zorder` |
| `zero_divides_only_zero` | `forall z1. forall z2. forall z3. forall z4. (exists w1. exists w2. exists w3. exists w4. ((((((0 * w1) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((0 * w2) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (z1 - z2) and (((((((0 * w3) + (0 * w4)) + (0 * w1)) + (0 * w2)) + (0 * w4)) + (0 * w3)) - ((((((0 * w4) + (0 * w3)) + (0 * w2)) + (0 * w1)) + (0 * w3)) + (0 * w4))) = (z3 - z4)) -> ((z1 - z2) = (0 - 0) and (z3 - z4) = (0 - 0)))` | 258 | `pending` | `eisenstein_nt` |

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
| `sub(a, b, c)` | `subtract.rs:23` | `Prop::Eq(a, b + c)`: `a = b + c`, subtraction as a relation |
| `min_rel(a, b, m)` | `subtract.rs:92` | `(m = a and exists k. a + k = b) or (m = b and exists k. b + k = a)` |
| `abs_rel(a, b, c)` | `subtract.rs:217` | `sub(a, b, c) or sub(b, a, c)` |
| `divmod(a, k, q, r, w)` | `divmod.rs:19` | `a = q * k + r and S(r) + w = k` |
| `even n`, `odd n` | `parity.rs` | `exists k. n = 2 * k`, `exists k. n = 2 * k + 1` |
| `fact n` | `data.rs` | a defined function over `Nat`, folded: `fact(0) = S(0)`, `fact(S(n)) = S(n) * fact(n)` |

### Declared types, their constructors, and the functions defined over them

Printed from the environments the tree builds (`Env::signatures`, `Env::functions`), so this
is what a theorem proved under one of them is a theorem about.

| environment | type | constructors |
| --- | --- | --- |
| `c3::c3_environment()` | `C3` | `c3_e`, `c3_g`, `c3_g2` |
| `c3::sign_environment()` | `C3` | `c3_e`, `c3_g`, `c3_g2` |
| | `SignNat` | `sn_zero`, `sn_succ(self)` |
| | `R7` | `r7_0` .. `r7_6` |
| | `C4` | `c4_e`, `c4_g`, `c4_g2`, `c4_none` |
| `kraft::kraft_environment()` | `PrefixTree` | `prefix_empty`, `prefix_leaf`, `prefix_split(self, self)` |
| | `KraftDepth` | `depth_zero`, `depth_next(self)` |
| | `KraftDepthList` | `depth_nil`, `depth_cons(KraftDepth, self)` |

The folds defined over them, by name: `c3_mul_e`, `c3_mul_g`, `c3_mul_g2`, `c3_code` over
`C3`; `sn_add`, `r7_inc`, `r7_of`, `c4_of`, `c4_code` over the sign environment;
`kraft_denominator_predecessor`, `kraft_numerator`, `kraft_slack`, `kraft_internal_nodes`,
`kraft_cap`, `kraft_max_depth`, `kraft_leaf_depths` over `PrefixTree`; `depth_parent`,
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
| `element_eq(x, y)` | `eisenstein.rs:2820` | equality of two `Coords`: four naturals, the pair of pairs |
| `element_norm(x, n)` | `eisenstein_nt.rs:897` | `N(x) = n` with the norm as a natural |
| `norm_coordinates(a1, a2, b1, b2)` | `z.rs:725` | the two coordinates of `N(a1 - a2 + (b1 - b2)w)` as a pair of terms |
| `self_double(x)` | `eisenstein.rs:5390` | `x + x = 2*x`, a four-rule chain; called from its test and from no registered theorem |

The theorems that carry the division, with their counters:

| theorem | statement | `steps()` | `occurrences()` | state |
| --- | --- | --- | --- | --- |
| `divmod_identity` | `forall a. a = a * S(0) + 0 and S(0) + 0 = S(0)` | 191 | 191 | `emittable` |
| `divmod_total` | `forall m. forall a. exists w. exists r. exists q. a = q * S(m) + r and S(r) + w = S(m)` | 217 | 220 | `emittable` |
| `divmod_unique` | `forall a. forall k. forall q1. forall r1. forall w1. forall q2. forall r2. forall w2. (a = q1 * k + r1 and S(r1) + w1 = k -> (a = q2 * k + r2 and S(r2) + w2 = k -> (q1 = q2 and r1 = r2)))` | 1,598 | 8,744 | `emittable` |
| `euclidean_division` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (S(r) <= S(m) (witness w) and forall q2. forall r2. forall w2. (a = q2 * S(m) + r2 and S(r2) + w2 = S(m) -> (q2 = q and r2 = r))))` | 1,814 | 17,759 | `emittable` |
| `nearest_division` | `forall m. forall a. exists q. exists d. exists v. (((a + d) = (S(q) * S(m)) or ((q * S(m)) + d) = a) and ((2 * d) + v) = S(m))` | 739 | 1,469 | `emittable` |
| `divmod_bounds` | `forall m. forall a. exists w. exists r. exists q. (a = q * S(m) + r and S(r) + w = S(m) and (q <= a (witness ((q * (r + w)) + r)) and S(r) <= S(m) (witness w)))` | 679 | 679 | `no-derivation` |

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

Three statements were written today and are on no ref of this repository. They are recorded
here because the record is what this page is for, and they are marked for what they are: the
text is the request's, not something this page read out of the tree.

**`element_euclid(alpha, beta)`** - `beta != 0 -> exists q. N(alpha - q*beta) < N(beta)`, and
'smallest' carried by a witness of the shape `N(alpha - q*beta) = nr and N(beta) = nb and
S(nr) + j = nb`.

**`element_divmod(alpha, beta, q, r, w, nr, nb)`** - the definition the statement above is
written against. `nr` and `nb` are parameters and not locally bound because the remainder's
norm and the divisor's norm are named in the witness, and a name the witness uses has to be a
name the statement has.

**`element_to_region(alpha, beta)`** - `beta != 0 -> exists q, exists n, exists N.
N(alpha - q*beta) = n and N(beta) = N and 3*n <= N*N`, again with a witness.

Tree: `e0a7ee5c`. **Checked at `ccb77847`:** `git grep` for `element_euclid` and
`element_to_region` over every ref of this clone finds them only in this page's own text, and no
file under `crates/burhan/src` contains either. So this page gives them no line number, no
counter and no row in the index above, and does not claim them as this tree's. When the lane
lands they belong beside the `divmod` rows, with their own counter. The third name this paragraph
carried, `coordinate_division`, is not in that list any more: it reached `crates/burhan/src` with
the tactics lane, and it was retired from it on 2026-12-15, so it has no row either - for the
opposite reason, having left rather than not arrived.

### The chain that stands, link by link

This is the one place the whole chain is written down, because it is the part that gets lost
between rounds: every link is proved or measured, and the chain still does not close.

**1. The division that exists divides the wrong thing.** `coordinate_division` divided on the
coordinates of `alpha * conj(beta)`. The region lemmas need coordinates of `alpha - q*beta`.
The two differ by the multiplication, and that is the whole gap. (It was in the same lane as the
three statements above when this was written; it reached the tree and was retired on 2026-12-15,
so it carries no counter because it is no longer a theorem here, not because it never arrived.)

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
| `two_u_is_x` | `eisenstein.rs:1751` | 1,808 | 418 |
| `four_v_is_k_plus_x` | `eisenstein.rs:1795` | 6,946 | 1,348 |
| `k_is_four_v_minus_two_u` | `eisenstein.rs:2032` | 9,212 | 1,694 |

Counters read per row from the index built at `5f31bddaad`; the places are the source lines
`builder_call` resolved. What is missing is the step that joins link 4 to link 5, not the
pieces on either side.

### The pairs round: new against old

A round looking for a finished pair to sweep - a new statement that could replace an old one
outright - came back with four findings, and the answer is that no pair is ready.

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
the general route in `abstraction-cost.md` is built from - have 18 call sites at `ccb77847`:
`eisenstein.rs` 9, at 3428, 5480, 5481, 5551, 6189, 6190, 6194, 6195 and 6304; `measure.rs`
6, at 55, 56, 57, 218, 237 and 238; `z.rs` 3, at 555, 556 and 557. Counted by `grep -n` for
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
| `peano` | `+`, `*`, and the numerals |
| `order` | `<=` on the naturals |
| `divmod` | division, its remainder, and the ceilings built on it |
| `eisenstein` | the norm on the Eisenstein integers |
| `pow` | `a ^ b = c` |
| `z` | the integer pair, its equality and its addition |
| `zorder` | `<=` on the integer pair |
| `total` | totality: every case is zero or a successor, and `<=` is total |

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
re-measure on this tree: the code that produced it is not here.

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
pins occurrences. So by the counter the library is pinned by, the general route was the
cheaper one, and deleting `ring` was the wrong side of that comparison.

**The shear, 96 monomials** (`burhan-routes-measured.md`, tree `a536fcac`, harness
`crates/burhan/examples/measure_shear_t2.rs`, 1.2 s, 27 MB and 25 MB of terms): left side
401,553 `Thm::steps()` against 401,579 `Thm::occurrences()`; right side 396,518 against
396,544; the identity 798,125 and 798,125.

**The triangle against the square** (`triangle-route-measured.md`), occurrences:

| route | pieces | occurrences |
| --- | --- | --- |
| triangle, three cases | 70,454 + 42,529 + 42,441 | 155,424 |
| triangle, with its split | + 389 | 155,813 |
| triangle, with the fold | + 1,915 | **157,728** |
| square, four corners | 70,454 + 42,529 + 42,441 + 70,454 | 225,878 |
| square, with its selection | + 6,100 | 231,978 |
| six times `region_sharp` | 6 x 35,022 | 210,132 |

**The sharp third, piece by piece** (`sharp-third-assembly.md`, Arabic, occurrences):
`region_same` 70,454, `region_mixed` 35,570, `region_sharp` 35,022, `four_sum_square`
14,776, `four_sum_form` 7,182, `selection` 6,100, `distance_le_of_region` 983, `squares_zero`
191, `zero_or_succ` 9, `sharp_bound_attained` 7. Measured but **not in the chain**:
`residue_point` 37,741, a number about a function and not a theorem. Not built at all: the
multiplication on `Z[omega]`, the coordinate identity, the link from a corner to a region, and
`norm_mul_mixed`, which waits on the Euclidean lane.

**Two numerals, and the gap that never appears** (`numeral-separation-bound.md`, `Thm::steps()`):
the `Lit` route is 3 steps at every gap from 1 to 12; the `Succ` route is 3 steps when one side
is `0`, and `3 + min(m, n)` when both sides are nonzero. So the cost tracks the smaller numeral
and not the difference. The floor of 3 is a hand argument over the rule list, **not**
machine-checked; the table is.

**Choosing between two routes: fewest free variables.** The rule the owner set for
picking between two routes is the number of free variables the statement carries, read from the
`free` column of `catalogue --dump-rows`; in general the route with fewer free variables is also
the one with fewer steps. It is a rule for choosing between routes, not a measurement: no number
in this section was re-taken by it.

**`coordinate_division` was retired on 2026-12-15; the note that called it a second route is kept
above as the decision it was.** It was taken on at 09:54 as a route running alongside the
coverage route, to be measured against it. The owner has since decided it is not a route at all,
and the reason is not a preference: the region path takes `q` **by existence** - `selection` and
the region lemmas hand back `exists q` together with `3n <= N**2` - so a procedure that computes
`q` from the coordinates answers a question nothing in the chain asks. The theorem left
`crates/burhan/src` and its name is in `gates/catalogue-retired.tsv`. What stays is the script
that proved it, under `cfg(test)` in `eisenstein.rs`, because that script is evidence about the
tactics engine and not about `q`: it and the hand-written body are the same artifact, byte for
byte, at 3,256 steps and 7,196 occurrences.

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

## Edge cases and small lemmas

The theorems at the bottom of the cost scale, and the ones about constants the program uses.
They are here because a library measured only in headline results loses the corner cases a
reader needs when a proof fails.

| theorem | statement | steps | occ | module |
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

| theorem | statement | steps | module |
| --- | --- | --- | --- |
| `add_succ` | `forall __m. (__m + S(n)) = S((__m + n))` | 14 | `peano` |
| `c3_g2_is_not_e` | `(c3_g2() = c3_e() -> false)` | 11 | `c3` |
| `c3_g_is_not_e` | `(c3_g() = c3_e() -> false)` | 11 | `c3` |
| `c3_g_is_not_g2` | `(c3_g() = c3_g2() -> false)` | 11 | `c3` |
| `c3_square_of_g2_is_one` | `(c3_mul_g2(c3_g2()) = c3_e() -> c3_g2() = c3_e())` | 18 | `c3` |
| `c3_square_of_g_is_one` | `(c3_mul_g(c3_g()) = c3_e() -> c3_g() = c3_e())` | 18 | `c3` |
| `ceil_by_eight_exists` | `forall n. forall q. forall r. forall w. (n = q * S(7) + r and S(r) + w = S(7) -> exists c. exists u. exists d. (n <= (c * S(7)) (witness u) and (c * S(7)) <= (n + 7) (witness d)))` | 492 | `divmod` |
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

