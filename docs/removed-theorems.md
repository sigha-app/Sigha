# The names the README gives a cost that are not theorems of this tree

Its facts are carried in the one library page, `docs/burhan-library.md`, section *The README's costs that are not theorems of this tree*. The long form stays here.

`crates/burhan/README.md` says what each theorem costs in kernel applications. Some of
the names it carries are no longer theorems of this tree, and a reader who meets one
there has no way to find out from the README alone. This page is the list.

Measured against `cargo xtask catalogue --dump-rows` on `75f898d3`: 199 rows.

## 1. Names that are no longer in the code at all

The function is not in `crates/burhan/src`, and the catalogue does not carry the name.
Fourteen went with `a19ab833` ("burhan: ring is gone, and the proofs that leaned on it
with it") and the dead code that followed in `85e89784`; the fifteenth was never in the
tree's history.

| name | README line | cost it states | where it went |
| --- | --- | --- | --- |
| `add_is_commutative` | 349 | 909 | removed in `a19ab833` |
| `conj_is_multiplicative` | 385 | 39,467 | removed in `a19ab833` |
| `eisenstein_norm_difference_free` | 332 | 18,565 | removed in `a19ab833` |
| `kraft_weight_extension` | 153 | 1738 | never in the tree |
| `mul_is_commutative` | 381 | 13,343 | removed in `a19ab833` |
| `mul_real_is_the_integer_difference` | 359 | 2,325 | removed in `a19ab833` |
| `norm_is_nat` | 406 | 76,650 | removed in `a19ab833` |
| `norm_is_nonzero_of_not_zero` | 391 | 209,595 | removed in `a19ab833` |
| `norm_nat_shape` | 328 | 1819 | removed in `a19ab833` |
| `norm_nonneg` | 341 | 76,591 | removed in `a19ab833` |
| `norm_zero_only_at_zero` | 394 | 209,581 | removed in `a19ab833` |
| `square_nonneg` | 336 | 6,525 | removed in `a19ab833` |
| `z_le_add_zero` | 312 | 898 | removed in `a19ab833` |
| `z_mul_eq_zero` | 315 | 18,350 | removed in `a19ab833` |
| `z_mul_sub` | 354 | 5,186 | removed in `a19ab833` |

## 2. Names that are a helper row, not a registered theorem

The function is in the tree and carries a row in `gates/matrix/helpers.tsv`, which is
what the matrix gate asks of a function that takes arguments and is not a theorem of a
cell. It is not in a `derived()` list, so it is not in the library index and it has no
cost of its own - the number in the README is the number of a call the index no longer
names.

| name | README line | cost it states | what it is |
| --- | --- | --- | --- |
| `kraft_cap_add_commutes` | 149 | 37 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_cap_add_zero` | 150 | 10 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_cap_measure` | 148 | 32 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_cap_measure_adds` | 148 | 17 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_cap_succ_right` | 149 | 11 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_count_le_sum` | 155 | 657 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_denominator_is_two_to_the_cap` | 147 | 1181 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_depth_append` | 150 | 47 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_depth_diff_of_zero` | 168 | 5 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_depth_shift` | 150 | 10 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_excess_append` | 151 | 47 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_excess_raise` | 152 | 1854 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_excess_shift` | 151 | 10 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_finite_tree` | 147 | 1729 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_max_depth_adds` | 170 | 78 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_sum_scale` | 152 | 2665 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_tree_bridge` | 156 | 11715 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_two_pow_grows` | 169 | 1243 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_two_pow_is_a_successor` | 154 | 357 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_two_pow_respects_the_measure` | 174 | 371 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_weight_at_least_one` | 154 | 387 | helper row in `gates/matrix/helpers.tsv` |
| `kraft_weight_scale` | 153 | 52 | helper row in `gates/matrix/helpers.tsv` |

## 3. A cost that moved

| name | README says | the tree says |
| --- | --- | --- |
| `z_mul_add` | 4,905 | 3,005 |

That one is a theorem that is still here, so the number is corrected in the README
rather than listed here.
