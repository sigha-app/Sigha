# The identity path, measured

`kernel::identity` is one rule that decides a proposition whose two sides are one
polynomial written two ways. It reads two shapes: `Eq(a, b)` and
`ZEq(a, b, c, d)` at the cross sums `a + d` and `c + b`. The normal form is a sum
of monomials, each a coefficient and a sorted list of factors, with like
monomials collected, so `2 * a` and `a + a` are one monomial and the kernel says
so in one step.

## The numbers (branch `lane/kernel-identity`, `crates/burhan/src/catalogue.rs`)

Measured over the 325 theorems the catalogue registers, by a scratch test that
strips the `All`/`Imp` wrappers of each statement, asks `identity` for the body,
and rebuilds the wrappers:

| | count |
|---|---|
| total theorems | 325 |
| closed by `identity` alone | **103** (102 direct, 1 after one premise) |
| steps for those 103 | **320** |
| left: the body is an equation | 63 |
| left: the body is not an equation | 159 |

The 63 equations that are not decided split by the shape of their terms:

| shape | count |
|---|---|
| only variables, numerals, `+`, `*` - the premises are needed | 32 |
| a `Sym` (a declared or recursive function) | 23 |
| a `Succ` | 4 |
| `Succ` and `Sym` | 4 |

## The counter, before and after

For the 102 theorems `identity` closes, the same three counters on the library's
own proof and on the identity proof: variables, claims (hypotheses), steps.

**All 102 have the same variables and the same claims: zero change. The only
number that moves is the steps.** 558,689 steps in the library's proofs, 301 in
the identity proofs - 558,388 steps saved, and not one variable or claim less.

So `identity` is a shorter proof of the same shape, not a change of shape.

| theorem | old vars | old claims | old steps | new vars | new claims | new steps | saved |
|---|---|---|---|---|---|---|---|
| `eisenstein::mul_imag_is_associative` | 0 | 0 | 127981 | 0 | 0 | 13 | 127968 |
| `lattice::lattice_norm_sub` | 0 | 0 | 70293 | 0 | 0 | 9 | 70284 |
| `lattice::lattice_norm_add` | 0 | 0 | 70291 | 0 | 0 | 9 | 70282 |
| `lattice::lattice_form_is_norm_difference` | 0 | 0 | 64279 | 0 | 0 | 9 | 64270 |
| `gauss::disc_is_preserved_by_the_shear` | 0 | 0 | 59167 | 0 | 0 | 13 | 59154 |
| `eisenstein::mul_real_is_associative` | 0 | 0 | 37403 | 0 | 0 | 13 | 37390 |
| `eisenstein::norm_mul_is_multiplicative` | 0 | 0 | 30412 | 0 | 0 | 5 | 30407 |
| `lattice::lattice_form_diagonal` | 0 | 0 | 11489 | 0 | 0 | 5 | 11484 |
| `gauss::shear_inverse_c` | 0 | 0 | 10924 | 0 | 0 | 13 | 10911 |
| `gauss::shear_two_pulls_a_witness` | 0 | 0 | 9205 | 0 | 0 | 5 | 9200 |
| `gauss::shear_inverse_one_pulls_a_witness` | 0 | 0 | 8723 | 0 | 0 | 5 | 8718 |
| `eisenstein::norm_mul_z` | 4 | 0 | 7638 | 4 | 0 | 1 | 7637 |
| `eisenstein::brahma` | 4 | 0 | 5384 | 4 | 0 | 1 | 5383 |
| `gauss::shear_one_pulls_a_witness` | 0 | 0 | 4397 | 0 | 0 | 5 | 4392 |
| `eisenstein::brahma_right_norm` | 4 | 0 | 3019 | 4 | 0 | 1 | 3018 |
| `metric::metric_norm_is_the_determinant` | 0 | 0 | 2311 | 0 | 0 | 5 | 2306 |
| `z::z_mul_assoc` | 6 | 0 | 2119 | 6 | 0 | 1 | 2118 |
| `eisenstein::six_is_k_products` | 4 | 0 | 1927 | 4 | 0 | 1 | 1926 |
| `eisenstein::brahma_left_norm` | 4 | 0 | 1777 | 4 | 0 | 1 | 1776 |
| `eisenstein::four_b3_is_x_minus_k` | 4 | 0 | 1767 | 4 | 0 | 1 | 1766 |
| `eisenstein::four_a3_is_k_plus_three_x` | 4 | 0 | 1766 | 4 | 0 | 1 | 1765 |
| `eisenstein::k_is_four_v_minus_two_u` | 4 | 0 | 1694 | 4 | 0 | 1 | 1693 |
| `eisenstein::pull_nine` | 2 | 0 | 1393 | 2 | 0 | 1 | 1392 |
| `eisenstein::four_sum_square` | 2 | 0 | 1383 | 2 | 0 | 1 | 1382 |
| `eisenstein::four_v_is_k_plus_x` | 4 | 0 | 1348 | 4 | 0 | 1 | 1347 |
| `eisenstein::three_bd_square` | 3 | 0 | 1103 | 3 | 0 | 1 | 1102 |
| `gauss::disc_is_preserved_by_the_rotation` | 0 | 0 | 931 | 0 | 0 | 13 | 918 |
| `eisenstein::bd_ac` | 4 | 0 | 884 | 4 | 0 | 1 | 883 |
| `eisenstein::cross_canonical` | 4 | 0 | 883 | 4 | 0 | 1 | 882 |
| `eisenstein::regroup` | 4 | 0 | 878 | 4 | 0 | 1 | 877 |
| `gauss::shear_inverse_b` | 0 | 0 | 775 | 0 | 0 | 13 | 762 |
| `eisenstein::four_sum_form` | 2 | 0 | 738 | 2 | 0 | 1 | 737 |
| `eisenstein::pull_nine_at` | 1 | 0 | 711 | 1 | 0 | 1 | 710 |
| `dual::power_rule_three` | 1 | 0 | 697 | 1 | 0 | 1 | 696 |
| `eisenstein::norm_mul_imag` | 8 | 0 | 683 | 8 | 0 | 1 | 682 |
| `eisenstein::four_norm` | 2 | 0 | 509 | 2 | 0 | 1 | 508 |
| `eisenstein::square_of_pair` | 2 | 1 | 504 | 2 | 0 | 1 | 503 |
| `lattice::lattice_form_one_omega` | 0 | 0 | 491 | 0 | 0 | 1 | 490 |
| `eisenstein::sum_square_at` | 2 | 0 | 459 | 2 | 0 | 1 | 458 |
| `metric::metric_wedge_bilinear` | 0 | 0 | 431 | 0 | 0 | 13 | 418 |
| `eisenstein::two_u_is_x` | 4 | 0 | 418 | 4 | 0 | 1 | 417 |
| `metric::metric_wedge_is_antisymmetric` | 0 | 0 | 412 | 0 | 0 | 9 | 403 |
| `eisenstein::norm_mul_real` | 8 | 0 | 401 | 8 | 0 | 1 | 400 |
| `dual::power_rule_two` | 1 | 0 | 383 | 1 | 0 | 1 | 382 |
| `eisenstein::k_times_three` | 2 | 0 | 375 | 2 | 0 | 1 | 374 |
| `eisenstein::pull_three` | 2 | 0 | 375 | 2 | 0 | 1 | 374 |
| `metric::metric_split_doubling` | 0 | 0 | 354 | 0 | 0 | 7 | 347 |
| `eisenstein::mul_imag_is_the_integer_sum` | 0 | 0 | 347 | 0 | 0 | 9 | 338 |
| `eisenstein::norm_nat_shape` | 0 | 0 | 334 | 0 | 0 | 3 | 331 |
| `z::z_mul_add` | 6 | 0 | 327 | 6 | 0 | 1 | 326 |
| `eisenstein::double_mul` | 2 | 0 | 301 | 2 | 0 | 1 | 300 |
| `eisenstein::double_square` | 1 | 0 | 292 | 1 | 0 | 1 | 291 |
| `eisenstein::pull_factor` | 2 | 0 | 290 | 2 | 0 | 1 | 289 |
| `eisenstein::six_times_three` | 1 | 0 | 290 | 1 | 0 | 1 | 289 |
| `peano::mul_assoc` | 0 | 0 | 282 | 0 | 0 | 4 | 278 |
| `eisenstein::cross_six` | 4 | 0 | 253 | 4 | 0 | 1 | 252 |
| `eisenstein::cross_square` | 4 | 0 | 239 | 4 | 0 | 1 | 238 |
| `eisenstein::mul_real_is_the_integer_difference` | 0 | 0 | 235 | 0 | 0 | 9 | 226 |
| `z::z_mul_comm` | 4 | 0 | 227 | 4 | 0 | 1 | 226 |
| `z::z_mul_one` | 2 | 0 | 227 | 2 | 0 | 1 | 226 |
| `z::z_mul_neg` | 2 | 0 | 227 | 2 | 0 | 1 | 226 |
| `eisenstein::coeffs` | 1 | 0 | 219 | 1 | 0 | 1 | 218 |
| `eisenstein::twice_nine` | 1 | 0 | 219 | 1 | 0 | 1 | 218 |
| `eisenstein::twice_three` | 1 | 0 | 219 | 1 | 0 | 1 | 218 |
| `eisenstein::expand_mul` | 3 | 0 | 218 | 3 | 0 | 1 | 217 |
| `peano::distrib_right` | 3 | 0 | 214 | 3 | 0 | 1 | 213 |
| `peano::mul_distrib_right` | 3 | 0 | 214 | 3 | 0 | 1 | 213 |
| `eisenstein::three_at` | 1 | 0 | 197 | 1 | 0 | 1 | 196 |
| `eisenstein::two_at` | 1 | 0 | 179 | 1 | 0 | 1 | 178 |
| `trig::cosines_at_60` | 0 | 0 | 177 | 0 | 0 | 3 | 174 |
| `divmod::mul_one` | 1 | 0 | 167 | 1 | 0 | 1 | 166 |
| `perm::sum8_perm` | 0 | 0 | 173 | 0 | 0 | 9 | 164 |
| `peano::mul_comm` | 1 | 0 | 140 | 1 | 0 | 2 | 138 |
| `peano::distrib` | 2 | 0 | 112 | 2 | 0 | 2 | 110 |
| `perm::add4_swap` | 0 | 0 | 101 | 0 | 0 | 5 | 96 |
| `eisenstein::align` | 3 | 0 | 91 | 3 | 0 | 1 | 90 |
| `eisenstein::regroup4` | 4 | 0 | 90 | 4 | 0 | 1 | 89 |
| `trig::cosines_at_120` | 0 | 0 | 82 | 0 | 0 | 3 | 79 |
| `perm::add_swap_last` | 0 | 0 | 80 | 0 | 0 | 4 | 76 |
| `perm::add3_rotate` | 0 | 0 | 73 | 0 | 0 | 4 | 69 |
| `z::z_add_assoc` | 6 | 0 | 57 | 6 | 0 | 1 | 56 |
| `z::z_neg` | 2 | 0 | 52 | 2 | 0 | 1 | 51 |
| `eisenstein::move_to_front` | 2 | 0 | 40 | 2 | 0 | 1 | 39 |
| `z::z_mul_zero` | 2 | 0 | 37 | 2 | 0 | 1 | 36 |
| `eisenstein::right_nest` | 3 | 0 | 35 | 3 | 0 | 1 | 34 |
| `peano::add_comm` | 1 | 0 | 32 | 1 | 0 | 2 | 30 |
| `metric::metric_pair_add_zero` | 0 | 0 | 23 | 0 | 0 | 3 | 20 |
| `z::z_add_zero` | 2 | 0 | 21 | 2 | 0 | 1 | 20 |
| `peano::add_assoc` | 2 | 0 | 18 | 2 | 0 | 2 | 16 |
| `eisenstein::three_plus_one` | 1 | 0 | 8 | 1 | 0 | 1 | 7 |
| `peano::mul_zero` | 0 | 0 | 9 | 0 | 0 | 2 | 7 |
| `subtract::sub_self` | 0 | 0 | 9 | 0 | 0 | 2 | 7 |
| `eisenstein::sharp_bound_attained` | 0 | 0 | 7 | 0 | 0 | 1 | 6 |
| `peano::add_zero` | 0 | 0 | 6 | 0 | 0 | 2 | 4 |
| `trig::three_four_five_is_a_pythagorean_triple` | 0 | 0 | 4 | 0 | 0 | 1 | 3 |
| `subtract::sub_zero` | 0 | 0 | 3 | 0 | 0 | 2 | 1 |
| `z::z_refl` | 2 | 0 | 2 | 2 | 0 | 1 | 1 |
| `dual::derivation_is_additive` | 0 | 0 | 1 | 0 | 0 | 1 | 0 |
| `dual::derivation_is_a_product_rule` | 2 | 0 | 1 | 2 | 0 | 1 | 0 |
| `eisenstein::rewrite_in` | 2 | 0 | 1 | 2 | 0 | 1 | 0 |
| `eisenstein::merge` | 2 | 0 | 1 | 2 | 0 | 1 | 0 |
| `pow::mask_is_the_fields_top` | 0 | 0 | 1 | 0 | 0 | 1 | 0 |

## The auxiliary variables inside the proof

The statement's free variables do not change (the statement does not change), so
they say nothing about the proof. What the proof carries inside is the binders it
introduces: every `all_intro` in a derivation binds one variable, and every
`induction` binds its own and opens two cases.

Counted with `Thm::rule_uses()` over the 103 theorems `identity` decides:

| | library proof | identity proof |
|---|---|---|
| `all_intro` applications | 207,473 | 0 |
| `induction` applications | 84,404 | 0 |
| `all_elim` applications | 291,678 | 0 |

So the old proofs introduce **291,877 auxiliary binders** between them - 2,834 a
theorem on average, and 46,451 in `eisenstein::norm_mul_is_multiplicative` alone -
and the identity proof introduces none. The count is applications, not distinct
names: a name can be introduced more than once in one derivation.

## What is not measured yet

- **The premises, term-shaped.** A premise of the form `variable = term` can be
  substituted into the goal and `identity` then closes it:
  `eisenstein::norm_sum_of_two` closes in 18 steps that way. A premise of the
  form `term = term` (`(3 * (b * d)) + k = (a * c)`) needs `subst_eq` to rewrite a
  subterm, and the harness that does it does not compile yet. That is the bulk of
  the 32.
- **`convert` before `identity`.** `convert` needs a `data::Env`, and a catalogue
  entry carries only the statement, not the environment of its module. The 31
  theorems whose terms hold a `Sym` or a `Succ` cannot be measured until each
  module exposes the environment its theorems were built in.

## The rules this path does not use

Not yet measured, and therefore not yet deleted. The list of kernel rules that
become unused is the number that comes after the two rows above.
