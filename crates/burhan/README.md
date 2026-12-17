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

The two properties after this one were proved against `machine`, a module the tree no
longer has: the narrowing write that is exact under its field's width, and the index
that is in range below a count that is below the length. They went with it, and this
file does not claim them.

## The calculator

`burhan-calc "<statement>"` answers one statement and prints the steps it proved it
with. It reads the statement with the same function the interpreter reads a `goal:`
line with, so a sentence the calculator accepts is a sentence a script accepts, and it
proves it through the kernel - the script it writes, then the tactic list if the script
is refused, with the derivation replayed before it is an answer. `engine:` says which
of the two answered. The prover that searched for a proof nobody wrote is gone; what is
left is the interpreter, the library, and the calculator that drives them.

## Layout
- src/kernel.rs  the rules (Thm has private fields; only a rule builds one). A rule is a
  place a `Thm` is built: a `conclude(env, "NAME", ..)` call, and `assume`, which builds
  its own. [docs/kernel.md](docs/kernel.md) lists them with the line each is on, rendered
  from the file by `cargo xtask kernel-doc`; no count is typed here, because a count in
  prose is where a number stops being true. `identity` proves an equation by normalising
  both sides in `add` and `mul`, and `induction_on` is the elimination principle of a
  declared inductive type
- src/data.rs    inductive types: a declared signature, the positivity check, functions by
  structural recursion with the termination check, and the delta/iota reduction `identity`
  certifies. It builds no theorem: the two rules that read it are in the kernel
- src/show.rs   the printer: `report` and `show`, the terms and propositions as the
  tree writes them. It builds no theorem - every proof is a script in
  `crates/burhan/library.proofs` - and the files that name it name it for the headings
  they print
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
- Naturals with +, *, <= only. No subtraction, division, signed types, loops or proof search. Proofs are written by hand. `forall` and induction exist; induction is on one named variable at a time, not a general induction schema. Integers exist as pairs of naturals in `z`: there is no subtraction operation, but two integer equalities compose (`z_trans`), which is what the arrow and cancellation were proved for - `(a + f) + d = (e + b) + d` gives `a + f = e + b` by the library's cancellation, and `+`'s own laws carry the two premises into that shape. The arrow itself is `Prop::Imp` with `imp_intro` and `imp_elim`. A disjunction exists too: `Prop::Or` with `or_intro_left`, `or_intro_right` and `or_elim`, so a case split can be stated and taken, and a disjunction goes under a binder and substitutes like any other `Prop`. A conjunction exists too: `Prop::And` with `and_intro`, `and_elim_left` and `and_elim_right`, so two facts can be held as one and taken apart again, and it goes under a binder and substitutes like any other `Prop`. Negation is that arrow to `Prop::False`, stated and used with the same two rules, and `False` is reachable: `succ_ne_zero` refutes `S(a) = 0`, so `not (S(x) = 0)` is a theorem about every term. `lit_ne` refutes `1 = 2` the same way: two different numerals are different, and the rule that says so is arithmetic rather than logic. An existential exists too: `Prop::Exists` with `exists_intro`, which takes the witness, and `exists_elim`, which opens one under a variable of the branch's own and refuses a name that escapes into the goal or into another hypothesis, so `exists k. a + k = b` can be stated and both directions used, which is what an inequality stated without a witness in hand needs. What is still closed: the logic is intuitionistic, so `p or not p` and `not (not p) -> p` are not provable and are not meant to be. A split on a natural is `case_split`, a rule the kernel trusts, and `docs/kernel.md` lists it.
- The kernel is reviewed only by its author, not formally verified. **The rules it trusts are
  the ones [docs/kernel.md](docs/kernel.md) lists**: a rule is a place a `Thm` is built,
  and that page is rendered from `kernel.rs` by `cargo xtask kernel-doc`, so the list and
  the line each rule is on come from the file. There is no second count in prose, and no
  compile-time constant to pin one: the constant that pinned it left with the theorems it
  named at 333e7b89.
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
  through the artifact - the integer one in nine steps, with `add_zero`'s induction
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
the case, `seven()`
(`src/tiff.rs:70`), a product (`src/eisenstein.rs:267`), a sum
(`src/bounds.rs:143`), the output of a division (`src/divmod.rs:249`). Two of the
38 are not witnesses at all: `src/recorder.rs:62` records the rule and
`src/artifact.rs:435` replays one.

Written down because the idea - a SAT solver proposing witnesses for `exists` -
was proposed from outside twice, and the count is what retires it. The loop itself
is `docs/witness-loop.md`.
