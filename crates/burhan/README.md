# burhan 0.1.0

Burhan is intended to grow toward an independent, offline proof assistant inspired
by Lean's developer experience, not as a Lean-compatible implementation or Lean
kernel clone. See [ROADMAP.md](ROADMAP.md) for the staged specification.

A small proof kernel in Rust (std only, two dependencies: `sigha-limits`, whose `rgba_bytes` it certifies, and `sigha-base`, for the `law!` macro the crate's catch-all arms declare with - a macro, so nothing of it is called; no Lean). It checks proof steps; it does not try sample values.

The initial source-language slice is in `source`: it parses theorem, example,
and definition declarations into a public AST with source spans. Source starts
with `burhan 1`; `Module::encode` emits a canonical versioned source form.
`environment` indexes named declarations and rejects duplicate names. The chain
reader rejects unknown or duplicate sections and reused input/step IDs. These
are syntax and structure checks only: they do not elaborate types or validate
source proofs; the kernel remains the only source of theorem values.

First property: if x <= 2^63-1 then every Add and Mul node of `2*x+1` is <= u64::MAX, so the u64 function never overflows.

Second property, on code the tree really calls: if `w` and `h` are `u32` and `(w*h)*4 <= 320_000_000` (the budget `util::check_pixels` enforces), then every node of `sigha_limits::rgba_bytes` stays inside u64, so the byte count of an RGBA8 raster is the true one and `None` happens exactly when it does not fit.

Third property, on code that writes a file, and it is one proof at every field
width: a narrowing write is exact under the field's own width. Given
`w <= 2^bits - 1`, dividing `w` by `2^bits` has quotient zero and remainder `w`
(`machine::prove_field_is_exact`), and one past the bound the field carries
zero. Six writers are bound to it, each through its own guard and its own
constant, in the three shapes a guard takes: `gif_write::encode_with` (`MAX_SIDE`),
`mp4_write`'s `avc1_entry` (`u16::MAX`) and `mpegts_mux`'s packet length
(`u16::MAX`) refuse a value over the bound; `mp4_write`'s five durations
(`u32::MAX`) clamp to it with a `min` before the cast; and `mp4_write`'s movie
header widens the field to 64 bits one past it. The guard is the whole difference
between a correct file and a number the file states and the picture does not
have.
Fourth property, the first one about a bound the code states as a length: an
index is in range when it is below a count and the count is at most the length.
`machine::prove_index_in_range` derives that from the fifteen rules, and the site
it is bound to is `cavlc_enc::write_residual`, which walks
`levels.iter().take(max)` over a `&[i32; 16]` with `max` of 16, 15 or 4 by block
kind. A count past the array is refused rather than assumed, and the type itself
is the binding's business, not the logic's.

## The prover

`src/prove.rs` answers a goal with a proof nobody wrote. The goal is a source
declaration (`theorem add_comm_goal (a b : Nat) : a + b = b + a := by auto`), it is
lowered to the kernel's own `Prop`, and the prover searches: each library fact is a
theorem the kernel already proves, read as `lhs = rhs` at fresh variables, and one
step replaces a subterm that matches `lhs` with `rhs` - or the other way round -
lifting the step to the whole term with `add_congr`/`mul_congr`. A chain of steps
is closed with `trans`, and the value it hands back is a `Thm`: a goal the prover
did not prove cannot be reported as proved, because there is nothing else it can
return. Fourteen laws, the kernel's own numeral rules, a reducing pass, a polynomial normal
form, two bounds (depth and expansions), and an induction path that is wired but that
no goal in the fragment needs: a goal outside all of it is `unsolved`, not guessed.

Measured on the corpus in the module's tests: 41 of 41 goals closed unaided - the
fourteen arithmetic laws, ground arithmetic (`2 * 3 = 6`), `a * 2 = a + a`,
`(a + b) * 2 = a * 2 + b * 2`, `(a+b)*(a+b) = a*a + a*b + b*a + b*b`, permutations
of up to ten summands, `(a+b+c)*(a+b+c)` and `(a+b+c+d)*(a+b+c+d)` - and a false
goal (`a + b = a`) answered `unsolved`. The whole corpus takes under a second.

Two things make that reachable. `simplify` applies the laws that only reduce until
nothing changes, so the numerals are read as successors before the search starts
(six rewrites of `a * 2` that no search has to find). The search then runs from
both ends and stops where the two meet, which is the same chain at half the width. `burhan-prove
<file>` prints one line per goal and exits non-zero if any was not proved.

## Run
    cargo test --offline
    cargo run --offline --example prove_double
    cargo run --offline --example axioms      # the trusted list and what is derived
    cargo xtask catalogue                    # every theorem: statement, cost, file:line, deps
    cargo run --offline --example definitions # a name is unfolded, then checked
    cargo run --offline --bin burhan-prove -- goals.burhan   # a file of `by auto` goals

## Layout
- src/prove.rs   the prover: goals in, kernel-checked proofs out. Thirteen laws read
  off `peano`'s own theorems, a bounded rewrite search, and `check_source` for a
  whole file of `:= by auto` goals
- src/kernel.rs  the rules (Thm has private fields; only a rule builds one): 47 of them,
  in three lists - 24 arithmetic axioms, 22 logic rules and 1 numeral computation - and
  the module comment at the top of the file names every one. The last two logic rules are
  the inductive pair: `convert`, which proves an equation by computation, and
  `induction_on`, which is a declared type's elimination principle
- src/data.rs    inductive types: a declared signature, the positivity check, functions by
  structural recursion with the termination check, and the delta/iota reduction `convert`
  certifies. It builds no theorem: the two rules that read it are in the kernel
- src/peano.rs   the theorems built from those rules, and `TRUSTED`, which names 35 of
  the 45: the arithmetic axioms, the arrow's two directions, the disjunction's three,
  the conjunction's three, the false lane's two, the existential lane's two, `lit_ne`
  and the power lane's five. `mul_eq_zero` (181) is the integral-domain fact the
  integer norm needs: `a * b = 0` leaves `a = 0` or `b = 0`, read off `zero_sum_at`
  once `b` is split into zero and a successor - the hypothesis on `a * m` is never
  read, so no induction is needed
- src/catalogue.rs  the library index: every theorem the seven `derived()` lists
  register, with the statement the kernel prints, its step count, its hypotheses and
  the theorems its proof calls. `cargo xtask catalogue` prints it, `cargo xtask
  catalogue --check` holds it to `gates/catalogue.tsv`, and
  [docs/library.md](docs/library.md) is the naming and placement convention it assumes
- src/pow.rs     powers: `Pow(a, b, c)` is `a ^ b = c`, unique in `c` by a theorem, and
  computable at two numerals by stepping the rules
- src/order.rs   `<=`, derived from its definition: `a <= b` when some `k` makes `a + k = b`
- src/machine.rs one generic source `double_plus_one<T: Arith>` run at u64 and at Expr; certificate checker
- src/z.rs       integers as pairs: `(a, b)` is `a - b`, and `a + d = c + b` is what makes
  two pairs the same integer. Addition, and transitivity: two integer equalities compose.
  The product is `(a*e + b*f, a*f + b*e)`, and it costs: the formula itself 2, the
  identity with `1` 373 (which is `mul_one`'s own cost), the product with zero 60, with
  `-1` 373 (the same `mul_one`), well-definedness 8391 under two hypotheses,
  commutativity 1125 and distribution over a sum 3123. Well-definedness is the one that
  needed a chain rather than a normal form: the two hypotheses are `a + d = c + b` and
  `e + h = g + f`, no pair of the goal's eight products appears in either, and adding the
  single product `d*e` to both sides is what puts a pair in reach of each of the four
  multiplied equations. The prover was given those four as rewrite rules over the whole
  goal first, and at depth 12 with a 400,000-state budget the search was killed for
  memory: a search over this shape is not runnable, which is a result and not a failure.
  The four rewrites are written out, and the rearrangement around each one is `same_sum`,
  the normal form at the terms in hand with no search and no hypothesis.
- src/contracts.rs  the contracts the readers' guards rest on: one entry per guard,
  `file::function`, the bound the guard admits and the width of the field a value
  under it fits, proved by `bounds::cast_fits`. `gates/contracts.tsv` holds the
  guards' own numbers and `cargo xtask contracts --check` holds the two together
- src/counterexample.rs  `find` searches explicit inclusive input ranges for a
  counterexample to an equation. Pass a natural-number function as an expanded
  `Expr` (use `Defs::term` for named definitions), and refer to its value in the
  equation as `__output`. Only `Exhausted` means every tuple in the supplied
  domain was checked without a witness. A budget cut or overflow is `Incomplete`;
  an equation or input outside the supported fragment is `Unsupported`. None of
  these results is a kernel proof. The RGBA example checks all 66,049 dimension
  pairs from `0..=256` against the in-tree implementation.
- `src/fraction.rs` is a library of nonnegative fractions with equality by
  cross multiplication. A denominator is always a successor. Addition and
  multiplication preserve equality of values even if either representative
  changes. This is not a general quotient type; signed fractions and subtraction
  are outside this module.
- `src/pua_policy.rs` proves that a pair of natural numbers has a unique
  minimum under the lexicographic key `(is_private_use, value)`, independent
  of input order. Membership expands to the three inclusive ranges in
  [Unicode D49](https://unicode.org/versions/Unicode17.0.0/core-spec/chapter-3/).
  Unicode defines membership, not the choice policy. This theorem is about the
  policy on `Nat`. It does not verify a Rust comparator on `u32`.
- `src/kraft.rs` proves the binary Kraft bound on finite prefix trees. The
  theorem returns its defining environment and proves `numerator + slack =
  denominator` for the positive denominator of the dyadic mass, with the bound
  `numerator <= denominator` written as a witness. The internal count is a
  `KraftDepth` value, and `denominator = 2^cap` is proved separately, so no
  equality between the constructor zero and the numeral is assumed.
  A name in these lists that is not a theorem of this tree any more is listed in
  [`docs/removed-theorems.md`](../../docs/removed-theorems.md), with what happened to it.
  What each theorem costs, in kernel applications, with no hypotheses anywhere:
  `kraft_finite_tree` 1729, `kraft_denominator_is_two_to_the_cap` 1181,
  `kraft_cap_measure` 32, `kraft_cap_measure_adds` 17,
  `kraft_cap_add_commutes` 37, `kraft_cap_succ_right` 11,
  `kraft_cap_add_zero` 10, `kraft_depth_append` 47, `kraft_depth_shift` 10,
  `kraft_excess_append` 47, `kraft_excess_shift` 10,
  `kraft_excess_raise` 1854, `kraft_sum_scale` 2665,
  `kraft_weight_scale` 52, `kraft_weight_extension` 1738,
  `kraft_two_pow_is_a_successor` 357, `kraft_weight_at_least_one` 387,
  `kraft_count_le_sum` 657,
  and `kraft_tree_bridge` 11715, which carries the leaf-depth sum and the
  bound on every depth in one induction. Prefix freedom
  comes from the tree shape, not from validating external codeword lists.

  The sharp form is `kraft_sharp_leaf_bound`, 3828 kernel applications:
  `forall tree. count (leaf_depths tree) <= 2^L (witness kraft_leaf_gap tree)`,
  with `L = max_depth tree` the deepest leaf. It counts the deepest codeword
  instead of the splits, so it is the bound a size check wants. The witness is
  the fold `kraft_leaf_gap`, which carries `2^L - n` down the tree: a leaf adds
  one codeword and no power, an empty branch one unit of power and no codeword,
  and a split doubles the power while each side's gap carries what its own depth
  leaves over. Three lemmas carry the step, and none of them needs a
  multiplication lemma: `kraft_depth_diff_of_zero` 5 (the difference saturates),
  `kraft_two_pow_grows` 1243 (`2^d + grow(d, j) = 2^(d + j)`, a fold on the depth
  `depth_add` recurses on), and `kraft_max_depth_adds` 78 (the larger of two
  depths is the smaller plus the difference, at the level of `depth_measure`, so
  both children of a split are inside the parent's depth without deciding which
  is larger: a fold cannot compare two arguments, so `max` is this equation and
  not a definition). `kraft_two_pow_respects_the_measure` 371 reads the power as
  a function of the measure, which is what lets the right-hand child use the same
  parent depth. No subtraction, no logarithm, no real number, and no new kernel
  rule.

  **The kernel compares terms literally, not up to normalization**, so every
  name, every shape and every direction is part of the proof. Three
  consequences, each of which cost real time in this module:

  1. *A claim has to be written in the shape its recursion produces.*
     `induction_on` compares each premise's conclusion with the case it belongs
     to literally, so the same fold call in the same argument order and the
     same witness term are what it accepts; build each case with `le_elim` and
     `le_intro` over an equation chain rather than with the congruence
     helpers. A fold that moves another argument down as the scrutinee goes up
     (`depth_weight` moves the cap down as the depth goes up) cannot be proved
     with that argument free in the goal, because
     `weight(cap, depth_next(wd))` reduces to `weight(parent(cap), wd)` and not
     to the hypothesis at `weight(cap, wd)`; quantify it inside the claim and
     instantiate it in the step. `depth_sum` does not move the cap at all
     (`sum cap (cons d xs) = weight cap d + sum cap xs`), so the two folds need
     different claims and a proof written for one is refused by the other.
  2. *The induction hypothesis is assumed at the constructor's binder, not at
     the induction variable.* `induction_on` hands back
     `subst(claim, var, Expr::var(binder))`, so assuming the claim at the
     variable the induction is on leaves a premise whose hypothesis is at a
     different term and the step is refused.
  3. *A lemma is used in the direction the goal needs.* `add_assoc_at` and
     `sym(&add_assoc_at(..))` are different steps; a chain whose middle terms
     are `(1 + c) + rest` and `1 + (c + rest)` fails at `trans` when the step
     between them is the reversed lemma.
  4. *A fold's rule names the parameter's own binder.* A case body that
     mentions a variable the fold did not bind is refused, so the zero arm
     writes `Expr::var("other")`, not the enclosing function's variable.
  5. *A fold call puts the parameters first and the scrutinee last.*
     `weight(cap, depth)` is `depth_weight(cap, depth)`, and a self-call in a
     rule must repeat that order, or the definition is refused for calling
     itself on a term that is not the constructor's argument.
  6. *A fold cannot case split on a second argument.* `max(d, k)` has no fold
     definition here (`max(DS p, other) = DS(max(p, other))` computes
     `other + d`), and neither has subtraction on `Nat`, which would need a
     predecessor `Expr` does not have. On `KraftDepth` the parent is itself a
     fold, so `depth_diff(cap, depth)` is writable and `max` comes from it.
  7. *A codomain is part of the interface.* `excess` returns a `Nat`, not a
     `KraftDepth`, so mixing it with `uadd` leaves a term that does not
     reduce.
  8. *`pow_congr` rewrites from left to right.* `sym` there reverses the
     meaning of the step rather than tidying it.

  **Three of the gates are generated from the tree and not written beside it.**
  `cargo xtask graph` writes `docs/code-map.md` from the modules, their `mod`
  and `use` lines and the path expressions in them; `cargo xtask matrix` writes
  the statements page and the cell data from the cells; and
  `gates/matrix/helpers.tsv` holds a fingerprint per helper, which moves when a
  helper's body moves. Every `--check` compares the file with the tree, so adding
  a module, a `use` or a helper is a change to a generated file as well as to the
  code: a pull request that edits only the code is a pull request whose gate is
  red, and the fix belongs in the branch and not in the merge queue.

  **Four more shapes the tools impose, each measured here.** `zero_mul_ax(n)`
  is `0 * n = 0` and `peano::mul_zero_at(n)` is `n * 0 = 0`; putting the wrong
  one in an `add_congr` builds a chain whose middle term is `a*1 + 0*b` instead
  of `a*1 + b*0`, which `add_congr` accepts because it is a true equation, and
  the mistake surfaces two steps later as `trans: the middle terms differ`.
  `z_intro(a, b, c, d, proof)` wants `a + d = c + b`, so the product's own two
  coordinates go in first and the integer they are equal to second:
  `z_intro(&left, &right, a, b, &eq)`. `convert` compares after normalization
  but returns the equation between the terms it was given, so
  `refl(&gap(&split))` is `GAP(SPLIT l r) = GAP(SPLIT l r)` and not its
  unfolding; a chain that needs the unfolded shape has to carry its own
  `convert`, or `trans` refuses two sides that look equal. And `induction_on`
  refuses a motive whose binder is the induction variable
  (`subst: the binder shadows the variable being replaced`): the motive holds
  the variable free, and the `all` comes from the induction's result.

  9. *A helper's binder names are part of its interface.* `peano::zero_sum_at(k, j)`
     states `k + j = 0 -> k = 0` under binders named `j` and `k`, so a call that
     passes a term mentioning `k` as the second argument is refused before it is
     made - `Shape("subst: the term would be captured by a binder")`, which is the
     kernel's capture check and not a proof that failed. Measured in
     `eisenstein::closes_to_zero`, which needs both summands of a zero sum: the
     second one is read off the equation instead (`j = j + 0 = j + k = 0`), because
     `zero_sum_at(j, k)` cannot be called at all.

  **A case body shared as a lemma costs more than two copies of it, measured.**
  `mul_cancel` splits `a` and `b` with `le_total` and runs the same argument in each
  branch. Written as one closed lemma (`forall __x __y __n j. __x + j = __y ->
  __x*S(__n) = __y*S(__n) -> __x = __y`) and instantiated at `(a, b, m)` and at
  `(b, a, m)`, the three theorems measured on 13 December 2026 are `mul_cancel`
  1,814 -> 1,842, `mul_distinct` 1,826 -> 1,854, `mul_injective` 2,122 -> 2,150 -
  every one 28 steps worse, with the statements, the hypotheses and the free
  variables unchanged. `Thm::steps` counts the nodes of the derivation tree, and
  `all_elim` carries its premise's whole subtree into the conclusion, so a lemma
  used twice is two copies plus the instantiations. What a representation can save
  here is a case, not a copy. The split itself is irreducible - two naturals with
  no difference to cancel have no other way in - and `le_total` is where the
  witness comes from. Where a representation does pay is where it removes the split
  rather than the repetition: `norm_nat_swap` is 168 steps and no case because the
  distance is a variable, and the six sign chambers the norm would need are two
  because `(u - v)² + u*v` has no subtraction in it.

  The lemma above also carries a second measured shape of the binder trap:
  `cancel_of_sum` at `(b, a, m)` is refused with `subst: the term would be captured
  by a binder` when its binders are named `a`, `b`, `m`, because the term `b` names
  the binder it is being substituted past. Its binders are `__x`, `__y`, `__n` for
  that reason, and a lemma meant to be used at a permutation of its own variables
  has to be written that way from the start.

  On the other side, `prove::prove` closes any rearrangement of `+` and `*` over
  named variables. Building the goal over the names, proving it, and
  `all_elim`-ing the values (`proved_at` here) gave
  `(x + x) + (y + y) = (x + y) + (x + y)` and
  `(a + b) + ((c + d) + (e + f)) = (a + (c + d)) + (b + (e + f))` with no
  hand-written chain, and it is what the integer product will lean on.

  **`cargo xtask laws` reads a `match` by its arms' patterns, not by the `_`.**
  The catch-all law counts every arm whose pattern ends in `(_)` - a variant
  with an ignored payload is a shape the arm answers for - so in `term_type`
  the arm that carries the declaration is `Expr::Lit(_)`, and a declaration on
  the last arm (`Expr::Var(_) | Expr::App(_, _)`) is counted as a declaration
  with no arm beside it, because that pattern ends in `, _)`. The shape the
  gate reads is the one `defs.rs` already had: the declaration as the first
  statement of the arm's block. The limits half of the same gate wants the
  declaration to be *the statement above the line the site is on*, so a site
  inside a multi-line expression - `succ_lit`'s `checked_add` after `fmt`
  split it - has to sit in a block whose first statement the declaration is.


- src/artifact.rs  checks the [v1 proof format](docs/burhan-artifact.md) by replaying
  each step through the kernel. `Proof::artifact` renders the recorded auto derivation
  without rerunning search. Replay reports header declarations separately from the
  hypotheses that remain open. V1 does not encode function definitions.
- src/zorder.rs  the order on the integers: `a - b` is at most `c - d` exactly when
  `a + d <= c + b`, written as the kernel's own `<=` between the two sums, so no rule is
  added. Reflexive, antisymmetric, transitive and total, and it survives adding the same
  integer to both sides and multiplying both sides by a natural. The two `z` cells that
  said `z.rs` has no order (`monotone`, `total`) are proved here, and `z_le_neg`
  (94) is the negation: an integer at most zero, negated, is at least zero - the
  same `a <= b` with the zero clauses on the other ends. `z_le_add_zero` (898) is the
  sum: two nonnegative integers whose sum is zero are both zero, read off
  `add_cancel_at` once `z_le_elim` has handed each inequality its sum.
  `z_mul_eq_zero` (18,350) is the integral-domain fact for the pairs: a product is
  zero only when a factor is. Both factors are read against zero, which `z_le_total`
  decides for each, and each of the four cases substitutes the sign's equation into
  both sides so the two sides differ by one `ku * kv`, which `add_cancel_at` removes
  and `mul_eq_zero` splits - a sign split, four polynomial identities, and no new
  rule
- src/eisenstein.rs  the norm of `a + bω` as a natural number. `a² − ab + b²` has a
  subtraction in it and the naturals have none, so the form is written `k*k + a*b`,
  with the difference `a - b` standing in as the witness `k` that `b <= a` carries.
  The form does not decide which coordinate is larger, so the relation carries both
  directions and `k` is the distance; `norm_nat_total` (196) hands the distance over
  from `le_total`, `norm_nat_swap` (168) says the value does not depend on the order
  of the pair, and `norm_nat_distance` (1556) with `norm_nat_unique` (3150) say it is
  one value per pair. `norm_nat_shape` (1819) is `(a − b)² + ab = a*(a − b) + b²`.
  A term here is `0`, `+` and `*` over variables, so a function of the pair would be
  a polynomial, and no polynomial without a subtraction in it equals this form: the
  value is carried the way `<=` and division carry theirs, written down and shown to
  be the only one. `eisenstein_norm_difference_free` (18,565) is the integer half:
  the norm as `z::norm_coordinates` writes it is the same integer as
  `(u − v)² + u*v` at `u = a1 - a2` and `v = b1 - b2`, which is the shape the sign
  split reads, since a square is never negative and the product decides the rest.
  `square_nonneg` (6,525) is the first brick of the sign split: `(a1*a2 + a2*a1) <=
  (a1*a1 + a2*a2)` with the distance between the coordinates squared as the witness,
  so the square of an integer is never negative - two branches from `le_total`, one
  polynomial identity each, and the hypothesis is put inside the products with
  `mul_congr` rather than substituted.
  `norm_nonneg` (76,591) is the first half of item two: `exists k. ZLe(0, 0,
  norm_first, norm_second, k)`, the norm is never negative. Two cases, and neither is
  on a numeral: with `u*v >= 0` the norm is `(u - v)² + u*v`, two nonnegative integers;
  with `u*v <= 0` it is `u² + v² + (-(u*v))`, three. `square_nonneg` gives the squares
  their witnesses and `z_le_neg` reads the negated product off the order, so the sign
  split costs two cases and no new polynomial.
  `add_coordinates` is the sum of two elements, coordinate-wise - the element's
  addition was never defined in this tree, only `z_add_congr` for integers - and
  `add_is_commutative` (909) is the first check on it: each coordinate is a sum of
  two naturals on either side, one `sum_equal` at degree one per axis.
  In `z`: `z_mul_add` (3,005) is the product over a sum with the sum on the left,
  `(p + q)*r = p*r + q*r` - `z_mul_distrib` states the element-level shape and this
  is the plain one a chain over three factors needs when it splits a sum apart -
  and `z_mul_sub` (5,186) is the product over a difference, `(p - q)*r = p*r -
  q*r`, which the tree did not have - `z_mul_distrib` is the same law over a sum
  and nothing covered the difference. Degree two in six coordinates, one
  `same_sum`. It is what lets a coordinate of a product of three elements be
  written out without ever expanding a term of three factors.
  `mul_real_is_the_integer_difference` (2,325) and `mul_imag_is_the_integer_sum`
  (5,989) are the step that makes the product's associativity an integer question:
  a coordinate of `x*y` is `z_mul` at the two halves with a subtraction between
  them, which is exactly the bounds `mul_coordinates` writes, so each is one
  `sum_equal` at degree two. `z_mul` itself is `z_refl` at the product's
  coordinates - the formula and nothing else - so these two hand `z_mul_assoc`,
  `z_mul_comm` and `distrib` the shape they work on, and the regrouping of three
  elements then happens at the integers instead of in one degree-three expansion.
  `mul_real_is_associative` (131,253) is one axis of associativity, closed by
  `prove::prove` meeting the two sides in its own normal form rather than by
  expanding them: the search reports no rewrite chain because there is none to
  report. The other axis is NOT built - the same call on the `w` coordinate is
  killed for memory (SIGKILL) at every limit tried: (depth 12, budget 40,000),
  (8, 4,000) and (4, 600). Cutting the goal down does not move it: with the
  left side split into `R*F + I*(E-F)` and the right into `A*Iy + B*(Ry-Iy)`,
  two summands a side, the same call at (8, 4,000) is killed in about ten
  seconds, so the four summands a side the real axis closes are not the whole
  story of what the search can reach. So the two axes of one identity do not cost the same,
  and a builder killed by the OS with no refusal message is indistinguishable from
  a crash: that is a defect in the prover, not in the mathematics, and it is why
  the cost of an identity here is quoted as coordinates times monomials rather
  than as a degree.
  `mul_is_commutative` (13,343) is the product in `Z[w]` not depending on the order:
  `ac - bd` and `ca - db` are the same integer, one `sum_equal` per axis at degree
  two. The product's four coordinates are `mul_coordinates`, the pair form of
  `(ac - bd) + (ad + bc - bd)w`.
  `conj_is_multiplicative` (39,467) is the conjugate of a product being the product
  of the conjugates: `conj(x)` is `(a - b, -b)`, so both sides are the same integer
  on each axis and each is one `sum_equal`. Degree two in the eight coordinates,
  which is the point: the degree-four identity `N(x*y) = N(x)*N(y)` in one
  `sum_equal` hits `prove::expand`'s monomial limit, so the multiplicativity is
  built through this instead.
  `norm_is_nonzero_of_not_zero` (209,595) is the contrapositive of the zero
  direction and the last piece of the norm's positivity: never negative
  (`norm_nonneg`), zero only at zero, and nonzero away from zero.
  `norm_zero_only_at_zero` (209,581) is the other direction: a norm of zero leaves
  both coordinates zero. `eisenstein_norm_difference_free` reads `nx = ny` as
  `second = first`, the sign split is `norm_nonneg`'s, and in each case the norm's
  witness is an explicit sum - `k1 + m` or `k1 + (k2 + m)` - so the norm being zero
  is that sum being zero, `zero_sum_at` splits it, and each piece is one pair
  product that `z_mul_eq_zero` turns into a factor. In the `u*v >= 0` case the
  product gives one coordinate and the square gives `u = v`; in the other case each
  coordinate comes out of its own square.
  `norm_is_zero_at_zero` (204) is one direction of `N = 0` iff the element is zero:
  an element whose two coordinates are equal to zero has norm zero, because
  substituting `a1 = a2` and `b1 = b2` lands both sides of the norm on the same six
  products.
  `norm_is_nat` (76,650) is what the two halves were for: `exists n. ZEq(norm_first,
  norm_second, n, 0)`, the norm's integer value is a natural number, and the witness is
  the one `norm_nonneg` handed over - nothing new is chosen.
  No rule is added and the three pinned numbers do not move.
- src/total.rs   totality of `<=`: `zero_or_succ` is the case split as a theorem, and
  `le_total` is `forall a b. exists k. a + k = b or exists k. b + k = a`. No rule and
  no entry in `TRUSTED`: both are proved
- src/neg.rs     negation as notation over the arrow: `not p` is `p -> False`, stated by
  `imp_intro` and used by `imp_elim`. No rule, no entry in `TRUSTED`
- src/defs.rs    definitions: a checked table of `name | parameters | body`, unfolded before
  the kernel sees a term. A name is notation, never a rule
- src/pi.rs      the Pi layer: sorts with levels, dependent function types, a bidirectional
  checker and definitional equality as beta plus alpha. A second layer above the kernel, not in
  it: that layer adds no rule and moves none of the three pinned numbers
- tests/implication.rs 1 test: `imp_intro` and `imp_elim`, the step each of them must refuse, and the cancellation they unlock
- tests/bounds.rs 5 tests: the four bounds lemmas at the widths the readers write, and the two H.264 constants the readers refuse past, proved at the number `sigha-limits` carries
- tests/proofs.rs 18 tests: accepts bound 2^63-1; rejects 2^63, forged numerals, broken chains, missing/wrong/extra-hypothesis certificates, x*x+1; three that the certified count is the one the tree calls; the division transports; the integer rung

## Limits
- The prover is a rewriter: no case analysis, no arithmetic decision procedure, and
  only the fourteen laws in `prove::library()`. It proves equations between terms over
  `0`, `+` and `*`, and it closes a sum or a product by normal form before it searches.
  Its induction path is wired (`prove_by_induction`: a base, a step that carries the
  hypothesis as a rewrite rule, `kernel::induction`) and no goal in the corpus needs it,
  because every law it would induct over is already a theorem in `peano`; a goal that
  needs induction, or that is not an equation, comes back `unsolved`.
- The source surface writes `S(a)` and `a ^ b`, and `a ^ b = c` lowers to the kernel's
  `Pow(a, b, c)` - a power is a relation and not a term. A power goal is closed by
  computing the power forward (`pow_zero`, one `pow_succ` per step, each step's product
  normalised, `pow_congr` to carry the result to the stated value), so the exponent has
  to be a numeral.
- A polynomial normal form decides the fragment `+`/`*` over variables with no numeral
  and no successor: two different normal forms refute the goal, so a false identity is
  answered instead of searched (measured: `a + b = a` went from 1.7 s of budget to 1 ms).
  The restriction is the soundness argument - `2 * a` and `a + a` are equal in the
  naturals and have different normal forms here - so a goal with a numeral is left to the
  search rather than decided wrongly.
- A goal with a hypothesis (`p -> q`) assumes `p` and proves `q` with it as a rewrite
  rule, then discharges it with `imp_intro`, which refuses a premise that does not carry
  the hypothesis.
- `prove::pi_statement` elaborates a declaration's statement to a type of the Pi layer,
  one Pi per binder, and `pi::infer` types it as `Prop`. The proof term the prover
  returns is checked against the Pi type `pi::Term::all` states - one leading Pi, then
  the kernel proposition - which is the shape that atom has.
- The normal form is a decision, not a proof: it says the two sides are equal, and the
  search still has to get there through laws the kernel checks. A proof-producing
  normaliser (assoc/comm merge lemmas) is the next step, and the measured boundary is
  why: `(a+b+c) * (a+b+c)` with nine summands is past what the search reaches - it did
  not finish in 30 s - while `(a+b) * (c+d)` closes in 4 rewrites.
- `prove_by_induction` is wired: a base at zero, a step at the successor with the
  proposition itself as a rewrite rule, and `kernel::induction` between them. No goal in
  the corpus needs it - every law it would induct over is already a theorem in `peano` -
  so the tests call it directly rather than through the corpus. The first goals that will
  need it are about a variable exponent or a recursive definition, and the language has
  neither yet.
- Naturals with +, *, <= only. No subtraction, division, signed types, loops or proof search. Proofs are written by hand. `forall` and induction exist; induction is on one named variable at a time, not a general induction schema. Integers exist as pairs of naturals in `z`: there is no subtraction operation, but two integer equalities compose (`z_trans`), which is what the arrow and cancellation were proved for - `(a + f) + d = (e + b) + d` gives `a + f = e + b` by `peano::add_cancel`, and `+`'s own laws carry the two premises into that shape. The arrow itself is `Prop::Imp` with `imp_intro` and `imp_elim`. A disjunction exists too: `Prop::Or` with `or_intro_left`, `or_intro_right` and `or_elim`, so a case split can be stated and taken, and a disjunction goes under a binder and substitutes like any other `Prop`. A conjunction exists too: `Prop::And` with `and_intro`, `and_elim_left` and `and_elim_right`, so two facts can be held as one and taken apart again, and it goes under a binder and substitutes like any other `Prop`. Negation is that arrow to `Prop::False` (`src/neg.rs`), stated and used with the same two rules, and `False` is reachable: `succ_ne_zero` refutes `S(a) = 0`, so `not (S(x) = 0)` is a theorem about every term. `lit_ne` refutes `1 = 2` the same way: two different numerals are different, and the rule that says so is arithmetic rather than logic. An existential exists too: `Prop::Exists` with `exists_intro`, which takes the witness, and `exists_elim`, which opens one under a variable of the branch's own and refuses a name that escapes into the goal or into another hypothesis, so `exists k. a + k = b` can be stated and both directions used, which is what an inequality stated without a witness in hand needs. What is still closed: the logic is intuitionistic, so `p or not p` and `not (not p) -> p` are not provable and are not meant to be. The first theorem that needed a split is `le_total` (`forall a b. a <= b or b <= a`), and it is proved in `src/total.rs` from `zero_or_succ`, which is the split itself as a theorem: every natural is zero or a successor. Both are theorems, so nothing here is trusted that was not trusted before.
- The kernel is reviewed only by its author, not formally verified. **24 rules are trusted**, in three lists: **14 arithmetic axioms** (the two equations defining +, the two defining *, `succ_congr`/`succ_lit`/`succ_inj`, `succ_ne_zero`, which says zero is not a successor, and `lit_ne`, which says two different numerals are different, `pow_zero`/`pow_succ`/`pow_zero_inv`/`pow_succ_inv`, which write a power as `a ^ b = c` and open it again, `pow_congr`, which carries a power across an equation, `le_intro`/`le_elim` defining `<=` as `a + k = b`, and `z_intro`/`z_elim` defining equality of integer pairs by `a + d = c + b`), **10 logic rules** (`assume`, `refl`, `sym`, `trans`, `add_congr`, `mul_congr`, `subst_eq`, which rewrites a proposition under an equation, `all_elim`, `all_intro`, `induction`, the arrow's `imp_intro`/`imp_elim`, the disjunction's `or_intro_left`/`or_intro_right`/`or_elim`, the conjunction's `and_intro`/`and_elim_left`/`and_elim_right`, `false_elim`, the way out of `False`, and `exists_intro`/`exists_elim`, which state an existential from a witness and open one under an eigenvariable, and `identity`, which decides an equation between two polynomial terms by their common normal form), and **1 numeral computation** (`eval_lit`); the **2 inductive rules** `convert` (`Eq(a, b)` when the two terms have the same normal form under delta and iota) and `induction_on` (the elimination principle of a declared inductive type, one premise per constructor) are two of the twenty-four. `divmod_intro`/`divmod_eq`/`divmod_lt` and `ceil_intro`/`ceil_up`/`ceil_down` are compositions over `and_intro` and its two halves rather than axioms, which is why the count is twenty-four and not forty-eight. Not one of the eighteen says a fact about +, * or <=. `peano::TRUSTED` names 18 of the 24 - the eighteen arithmetic axioms, the arrow's two directions, the disjunction's three, the conjunction's three, `false_elim`, and the existential lane's two - and is not the whole list; the `const _: () = assert!(TRUSTED.len() == 29);` beside `TRUSTED` pins the count at compile time, and the three lists are the module comment at the top of `kernel.rs`. Everything else is a theorem in `peano`, `order`, `divmod` and `z`, and `peano::report` rebuilds all of them on every call: 66 theorems in six sections, 27 of them closed and 39 carrying a free variable the caller binds through a `*_at` wrapper. A printed row says which of the two it is, in the row itself: `[n free]` after the statement, or nothing when the statement is closed. The report prints each section once and the number in a heading is the rows under it, which a test in `src/peano.rs` holds. The split and `le_total` are theorems in `src/total.rs`, so this lane adds no trusted rule and moves none of the three numbers.
- Definitions are notation and recursion is not supported. `defs::Defs` accepts `name | parameters | body`, refuses a body that mentions its own name or that closes a cycle, and unfolds every application before the kernel sees a term; `mk` refuses a theorem that still names one. A recursive definition would need a termination check and a rule that is not notation, so it is refused rather than accepted and unrolled.
- `subst` refuses a term that a binder would capture, and `induction` refuses a premise that depends on the induction variable. It refuses; it never renames.
- Binding to real code is by single-source generics over the `Arith` trait; it does not read arbitrary Rust. Compiler behaviour is assumed to match the u64 reading.
- The Pi layer (`src/pi.rs`) is the first typed thing in the crate, and it is a second layer and
  not part of the kernel: sorts (`Prop`, `Type n`) with `Sort n : Sort (n+1)` and `imax`,
  dependent function types with `lam` and application, one `infer` and one `check`, definitional
  equality as beta plus alpha-equivalence, and capture-avoiding substitution. That layer adds
  no rule and moves none of the three pinned numbers, and a theorem is still made only by a rule: the layer
  reads theorems through two atoms - `Term::proof` (a closed theorem is a proof of its
  conclusion) and `Term::all` (an `All` theorem inhabits `Pi (x : Nat). Prop(body)`) - and refuses
  a theorem that carries a hypothesis or an open conclusion. A declared inductive type is a
  type former (`Term::declared`), its constructors are terms (`Term::ctor`), and the eliminator
  is a term too (`Term::rec`: a motive, one case per constructor, the value), with iota in
  `normalize` so a case computes at a constructor. A case is given one hypothesis per recursive
  argument, the motive at that argument, and iota supplies the eliminator again there - so the
  The layer also has its own recursion on the built-in naturals (`Term::nat_rec`) and `+` and
  `*` on them, so a function like the factorial is a term that computes - `fact 3` reduces to
  `6` - and the kernel's trusted base does not grow to hold it: the two factorial axioms the
  kernel would need are not there, because the layer does not need them.
  The reduction is structural only because the declaration refused every other shape: strict
  positivity is checked where types are declared (`data::Signature::check`), and a type that
  occurs to the left of an arrow in its own constructor is refused there, before any term can
  name it. There is still no `let`, no global environment beyond the declared types and no
  `delta`, and the reduction budget is the same one `normalize` always had.
  Normalisation carries a step budget and refuses rather than runs, because a term that does not
  type-check can still be handed to `def_eq`. Its tests are unit tests in the module and not in
  `tests/`, because the matrix rule is that every test in `tests/` is a cell's evidence and a
  cell is a property of an arithmetic operation, which a Pi is not.
- A quantifier that carries its domain (`Prop::AllOf`, `src/quant.rs`) bridges to the Pi
  layer for a domain the layer can name: `Nat`, a declared inductive (`pi::Term::declared`,
  which `infer` reads as `Type 0` - `C3` bridges when the environment that declares it is
  passed to `prove::pi_statement_in`), and an arrow over those. `Z` is refused because it is
  not a type at all: `ZEq(a, b, c, d)` is a relation on pairs, so a quantifier over the
  integers is the quotients stage, which is not approved. The refusals and the bridges are
  tests in `prove.rs`, so the boundary is a fact and not an impression. `Declared` is a type
  former and nothing more: there is no constructor, no recursor and no iota for a declared
  name, so nothing recursive can be written in it.
- `src/quant.rs` holds the two statements the kernel could not write before: a quantifier that
  says which domain it ranges over, and a term that applies one to a bound variable. Both replay
  through the artifact - the integer one in nine steps, with `peano::add_zero`'s induction
  emitted rather than called, so the audit sees the chain and not a lemma it was never shown.
- Overflow model matches debug-mode panics; release wrapping is not modelled.
- Equality "result = 2x+1" is checked by differential test (10,006 values), not by a kernel theorem.
- Untrusted prover helper uses unchecked u128 arithmetic for huge bounds (cannot cause false acceptance).

## The witness measurement

Counted on `a1ab2d67` with `grep -rn 'exists_intro(' crates/burhan/src | grep -v 'pub fn'`:
**38 sites**, of which **zero** have a closed body. Every one sits inside a
universally quantified theorem - `pow_total` (`src/pow.rs:474`) is
`forall a b. exists c. Pow(a,b,c)`, and its base case `Pow(a, 0, 1)` still has `a`
free - so a decision rule over closed arithmetic facts would serve none of them.

The witnesses are built from the case's own terms, not searched for: a variable of
the case (`src/total.rs:47`), `zero()` (`src/total.rs:122`), `seven()`
(`src/tiff.rs:70`), a product (`src/eisenstein.rs:267`), a sum
(`src/bounds.rs:143`), the output of a division (`src/divmod.rs:249`). Two of the
38 are not witnesses at all: `src/recorder.rs:62` records the rule and
`src/artifact.rs:435` replays one.

Written down because the idea - a SAT solver proposing witnesses for `exists` -
was proposed from outside twice, and the count is what retires it. The loop itself
is `docs/witness-loop.md`.
