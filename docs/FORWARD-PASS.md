# The forward pass, one law per step

This is the chain `Model::forward_opt` runs, in order, with what is proved about each
step today. Three states and no fourth:

* **proved** - an entry in `crates/burhan/library.proofs` states the law that step is.
* **partial** - a law covers part of the step and something the step needs is not stated.
* **not stated** - no sentence about it exists anywhere: the code is the only description.

Every row was found with `burhan-index`, which searches a phrase across the entries' own
notes, names and goals and scores a note above a name, because this library is named for
the mathematics and not for the step. `burhan-index --fixture` pins the lookups this page
depends on, so a row that goes stale fails a check and not a reader.

**Count: 1 proved, 11 partial, 0 not stated.** The previous version of this page said
1 proved, 9 partial, 2 not stated: two of those states were wrong, and so was the reason
given for the four rows that carry a division. What changed is in the next section.

| # | Step | What it computes | State | Where |
|---|---|---|---|---|
| 1 | Embedding | a row lookup from the token table | partial | `prodf_pointwise` (86 steps, 7 aux): an arbitrary function is applied at an arbitrary index and two tables are compared pointwise. `sum_of_shift_for_a_function` (21/5) writes `\i. f(n + i)`. Missing: a table defined by cases. `burhan-index "lookup"` and `"index"` return no entry with the word in a name or a goal. |
| 2 | RMSNorm | `x / sqrt(mean(x*x) + eps) * w` | partial | `sqrt_exists_bound` (146/8) for the integer root; `rmsnorm_divisor_is_zero_or_succ` (9/3) for the join between the root and the division: the root is zero or a successor, which is exactly the premise `q_pos_mul_inverse` (4/2) needs before the scale is a rational; `sum_of_constant` (15/4) for the mean. Missing: a root in the rationals. |
| 3 | Three projections | `wq`, `wk`, `wv` matvec, plus bias | partial | `widening_split_bilinear` (5/4), `q4_dot_common_factor` (7/6); the bias add is `sum_bias_add_at_128` (3/2) at the model's width; under them `rutrix_q8_accumulator_bound` (2/0), `rutrix_dequant_linear_at_block` (66/65), `rutrix_block_layout_arithmetic` (5/0). Missing: the accumulator bound over a whole row rather than one block. |
| 4 | RoPE on q and k | the rotation by `pos`, per head | **proved** | `rope_composition_real_first`, `_real_second`, `_imag_first`, `_imag_second` (9 steps, 8 aux each). |
| 5 | Score and scale | `q.k / sqrt(head_dim)` | partial | `widening_split_bilinear` (5/4) for the dot; `q_pos_mul_inverse` (4/2) for the division; `sqrt_exists_bound` (146/8) for the root. Missing: the rational root. |
| 6 | Softmax | subtract the max, exponentiate, divide by the sum | partial | `max2_exists` (33/2), `max2_attained` (9/3), `max2_upper` (23/3) for the max; `sum_pointwise` (86/7) for the sum; `q_pos_mul_inverse` (4/2) for the division. Missing: `exp`. `burhan-index "power"` returns the laws of `^`, `pow_add` (57/9) first; `"series"`, `"periodic"` and `"approximation"` return no entry at all. |
| 7 | Weighted sum | `sum p_i * v_i` over the cached rows | partial | `sum_pointwise` (86/7), `sum_composed_summand_step` (4/3), `sum_common_denominator_at_32` (3/2) for the weights summing to one at the head's width, `widening_split_bilinear` (5/4). Missing: the per-index division as a step. |
| 8 | Output projection | `wo` matvec | partial | as 3. |
| 9 | Residual | `x + y` | partial | `sub_shift` (4/3): a difference is its integer up to a common shift, which is what a residual leaves alone. `01_comm_add` (3/2) for the addition. Missing: the layer's two loops as a step. |
| 10 | MLP | gate and up matvecs, `silu(gate) * up`, down matvec | partial | the matvecs as 3. Missing: `silu`, which is `exp` again. |
| 11 | Final norm | as 2, with `out_norm` | partial | as 2. |
| 12 | Tied output | the vocabulary matvec against the embedding table | partial | as 3. Missing: that the two tables are one. `burhan-index "tied"` returns `covering_square` (5) and `divmod_shift_omega_squared` (5), and no entry states it. |

## What changed, and why four rows were wrong

The old page said the residual and the embedding were not stated, and that the divisions
were unwritable. All three were the same mistake: a search by the step's name.

* **The residual is `sub_shift`, 4 steps and 3 aux.** "A pair is that integer up to a
  common shift" is the residual's algebraic content, and it was in the library the whole
  time.
* **The embedding is `prodf_pointwise`, 86/7.** A table is a function and a lookup is an
  application, and this entry is a law about an arbitrary function applied at an
  arbitrary index. `sum_of_shift_for_a_function` (21/5) is the cheaper witness that the
  surface quantifies over a function of the index.
* **The division is `q_pos_mul_inverse`, 4 steps and 2 aux**, and `q_ord_mul_inverse`
  (22/4) for the signed case. The old page said there is no division in the language.
  There is no division *operator*; there is a multiplicative inverse in the rationals,
  and every division in this chain is a multiplication by one.
* **Composition is a term.** `sum_composed_summand_step` (4/3) is the defining clause of
  `sum` at the summand `\i. f(g(i))`, a lambda whose body applies `f` to an application
  of `g`, and it costs the same 4 steps and 3 aux as the clause at a plain summand.

## How a step is written now

`burhan-step` is the framework: a step is declared once, with the four things it has.

```
step! {
    name: "rmsnorm_divisor_is_zero_or_succ",
    goal: "forall n. forall k. forall r. (k*k + r = S(n)) -> ((k = 0) \\/ (exists j. k = S(j)))",
    witnesses: [],
    cites: ["zero_or_succ"],
    tail: ["elim k"],
    steps: 9,
    aux: 3
}
```

`burhan-step --check` renders the script, runs it through `kernel::run_script` and compares
the measured pair with the declared one: `6 steps, 6 passed, 0 failed`. `--emit NAME`
prints the library entry and the probes row from the same declaration, so the three places
a step's number appears are one number.

The body is one string per line, and a `have` block is one string whose lines are
separated by a newline and indented two spaces, so a step with blocks between its
citations is declared, not hand-written:

```
body: [
    "have p1 : (Le(u, N))\n  cite le_of_succ_le\n  elim u N",
    "have p2 : (Le(v, N))\n  cite le_of_succ_le\n  elim v N",
    "cite covering_norm_bound",
    "all_elim N", "all_elim u", "all_elim v",
    "have n1 : ((exists k. v + k = N) -> <the conclusion>)\n  imp_elim",
    "have n2 : (<the conclusion>)\n  imp_elim",
    "assumption",
]
```

`covering_norm_bound_succ` (51 steps, 3 aux) is declared that way and `--check` reproduces
its numbers exactly: three citations and two `have` blocks between them, which is the
shape the three-cite steps in this library actually have.

## Fixed size or one induction, on the numbers

The model's sizes are fixed, so a law can be stated at a numeral instead of over every `n`.
Measured on the common-denominator law, `sum(\i. f(i)*d, n) = sum(f, n)*d`:

| size | steps | aux | reductions |
|---|---|---|---|
| n = 2 | 3 | 2 | 39 |
| n = 4 | 3 | 2 | 81 |
| n = 8 | 3 | 2 | 165 |
| n = 32 | 3 | 2 | 669 |
| n = 128 | 3 | 2 | 2685 |
| n = 256 | refused | | the reduction ran past its 200000-step budget |
| every n (one induction) | 16 | 5 | 49 |

The steps do not grow with the size: the unrolling is paid in reductions, at about 21 per
instance, and the step count is the same 3 at 2 as at 128. So the fear that 128 unrollings
cost sixty thousand steps is wrong - it costs three steps and 2685 reductions.

What is true is the other half: at **256, the vocabulary width, the unrolling is refused
outright** by the normalizer's budget, and the bias at 256 is refused the same way. One
induction covers every size, 256 included, in 16 steps and 49 reductions. So the trade is
three steps and 2685 reductions for d = 128 against sixteen steps and 49 reductions for
every size, and the induction is the cheaper proof by a factor of fifty in reductions and
the only one that reaches 256. The fixed-size entries are in the library because they are
the shape the model's own width has and they cost almost nothing; they are not a
replacement for the general law where the width is 256.

## What the proved step says

RoPE is the only step with a law about the step itself, and it says the thing that
matters: the rotation applied twice is the rotation by the doubled angle, in the pair
encoding the naturals force, at nine steps and eight aux vars per coordinate. It does
not say anything about f32, and it does not say the tables are the ones the code reads.

The quantization constants are not a step in this table but they sit under steps 3, 5,
8, 10 and 12: `rutrix_q8_accumulator_bound` (2 steps, 0 aux) bounds the integer
accumulator of a block, `rutrix_dequant_linear_at_block` (66, 65) says a block's
contribution is the scale times the integer dot, and `rutrix_block_layout_arithmetic`
(5, 0) states the block sizes.

## What is still missing, and it is one thing

**The transcendental.** `exp` in softmax and `silu` in the MLP are not polynomials, and
`^` here takes a natural exponent on a natural base, so there is no exponential at a
rational argument and no entry that could be one. This is the only wall left in the
table that a search does not remove: every other row's gap is a statement nobody has
written, and this one is a term the language does not have.

Two smaller gaps, both writable and both unwritten: a finite table defined by cases
(row 1), and a bijection on the indices (row 7's "the weights sum to one" and the
permutation law `prodf_permuted_three` records as reachable).

## The count

One proved, eleven partial, none unstated. A step that is "only code" is where a wrong
choice has nothing to contradict it, and there is now no such step in this chain; what
is left is one term the language lacks and two statements nobody has written.
