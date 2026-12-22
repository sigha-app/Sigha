# The forward pass, one law per step

This is the chain `Model::forward_opt` runs, in order, with what is proved about each
step today. Three states and no fourth:

* **proved** - an entry in `crates/burhan/library.proofs` states the law that step is.
* **partial** - a law covers part of the step (the sum, the product) and nothing states
  the step itself.
* **not stated** - no sentence about it exists anywhere: the code is the only description.

The count at the bottom is the point of the page. A step that is "only code" is not a
scandal on its own; a step nobody has written down is where a wrong choice has nothing
to contradict it.

| # | Step | What it computes | State | Where |
|---|---|---|---|---|
| 1 | Embedding | a row lookup from the token table | not stated | `crates/rutrix/src/model.rs` `forward_opt` |
| 2 | RMSNorm | `x / sqrt(mean(x*x) + eps) * w` | partial | `sqrt_exists_bound` (146 steps, 8 aux) for the root; the mean and the division are not stated. `rmsnorm_into`, `model.rs:118` |
| 3 | Three projections | `wq`, `wk`, `wv` matvec, plus bias | partial | `widening_split_bilinear` (5 steps, 4 aux), `q4_dot_common_factor` (7, 6) |
| 4 | RoPE on q and k | the rotation by `pos`, per head | **proved** | `rope_composition_real_first`, `_real_second`, `_imag_first`, `_imag_second` (9 steps, 8 aux each) |
| 5 | Score and scale | `q.k / sqrt(head_dim)` | partial | the dot is `widening_split_bilinear`; the division is not stated |
| 6 | Softmax | subtract the max, exponentiate, divide by the sum | partial | `max2_exists` (33/2), `max2_attained` (9/3), `max2_upper` (23/3) for the max; `exp` has no entry and neither does the division. `softmax_inplace`, `model.rs:150` |
| 7 | Weighted sum | `sum p_i * v_i` over the cached rows | partial | the sum is the dot law; "the weights sum to one" is not stated |
| 8 | Output projection | `wo` matvec | partial | as 3 |
| 9 | Residual | `x + y` | not stated | `forward_opt`, the two `+=` loops |
| 10 | MLP | gate and up matvecs, `silu(gate) * up`, down matvec | partial | the matvecs as 3; `silu` is not stated (`model.rs:146`) |
| 11 | Final norm | as 2, with `out_norm` | partial | as 2: `sqrt_exists_bound` for the root, nothing for the mean or the division |
| 12 | Tied output | the vocabulary matvec against the embedding table | partial | as 3; that the two tables are one is not stated |

## What the proved steps say

RoPE is the only step with a law about the step itself, and it says the thing that
matters: the rotation applied twice is the rotation by the doubled angle, in the pair
encoding the naturals force, at nine steps and eight aux vars per coordinate. It does
not say anything about f32, and it does not say the tables are the ones the code reads.

The quantization constants are not a step in this table but they sit under steps 3, 5,
8, 10 and 12: `rutrix_q8_accumulator_bound` (2 steps, 0 aux) bounds the integer
accumulator of a block, `rutrix_dequant_linear_at_block` (66, 65) says a block's
contribution is the scale times the integer dot, and `rutrix_block_layout_arithmetic`
(5, 0) states the block sizes. Those three are what makes the projections' arithmetic
checkable at all.

## What is missing, in the order it matters

**The division.** Softmax is the only division in the chain and there is no division in
the language: `Le` is an existential on the naturals and there is no `/`. So step 6 is
not "hard", it is unwritable, and steps 2, 5 and 11 carry a division each for the same
reason. The one division the library does state is inside a definition - `IsRho2` names
the relation and `dimension_law_rho2_notation` reads it back as an equation - which is
the pattern the softmax would need.

**The choice of the largest.** `argmax` and the max subtraction inside softmax pick one
row by comparing f32 values. Nothing states what "the largest" is, and the surface has
no order on the reals at all.

**The transcendental.** `exp` in softmax and `silu` in the MLP are not polynomials, so
no identity in this language can state them; what can be stated is their bounds.

**The composition.** No entry says that the chain of twelve steps computes what the
model says it computes. Every law above is about one step; the assembly is code.

## The count

Twelve steps. **One is proved** (RoPE, four entries). **Nine are partial** - the three
projections, the score, the weighted sum, the output projection, the MLP and the tied
output rest on the bilinear dot law, which states the sum and not the matrix; RMSNorm
and the final norm rest on `sqrt_exists_bound` for the root and have nothing for the
mean or the division; softmax rests on `max2_exists`, `max2_attained` and `max2_upper`
for the choice of the largest and has nothing for `exp` or the normalising division.
**Two are not stated at all**: the embedding and the residual.

The first version of this table said six partial and five not stated, and it was
wrong: it was built by searching for the step names, and the entries are named for the
mathematics. `sqrt_exists_bound` is the integer square root; the max entries are
`max2_*`; neither carries the word the step carries.
