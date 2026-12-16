# The mirror: conjugation in `Z[omega]`, and what the tree carries of it

Written on `2e058887`. Every claim below carries one of five marks, and a claim without
a mark is a mistake in this page:

- **registered** - a theorem a `derived()` list names, with the `steps()`,
  `occurrences()` and `derivation_state` the index carries for it in
  `docs/burhan-library.md` and the pin `gates/catalogue.tsv`, both read at `2e058887`.
  None of these numbers was produced by running anything: there is no Rust toolchain on
  the machine this page was written on, so `cargo xtask catalogue` has not run here.
- **measured** - a fact read off the tree by the command printed beside it.
- **comment** - a claim that exists in the tree only as prose, in a comment or a doc
  page, with no theorem and no measurement behind it.
- **paper** - arithmetic done for this page. The tree states none of it and no kernel has
  checked it.
- **absent** - established not to be in the tree, by the command printed beside it.

Two rules about the numbers here, because the trees under them move. Every line number is read
at the tree named beside it, and the command to re-check one is
`git show <sha>:<file> | sed -n '<n>p'`, not `grep -n` on your own checkout. And a number
without a tree beside it is not a number, it is a remembered number.

Every `eisenstein.rs` line at 2408 or higher on this page is read at `2e058887`, except `2408`
itself, which is read at `5185eaa1` - the tree where `conjugate_coords` landed. The two spaces
disagree: `conjugate_product` is `eisenstein.rs:2414` at `2e058887` and `:2422` at `5185eaa1`,
and `norm_is_zero_at_zero` is `:2456` there and `:2459` here. Everything below 2408 holds on
both.

## 1. The mirror

The mirror in `Z[omega]` is the conjugate. With `w^2 = -1 - w`, the conjugate of
`a + b*w` is `a + b*w^2 = (a - b) - b*w`, and the norm does not move.

The project owner's reading of the same tree, in translation from the Arabic: "I don't think
anyone builds a mirror into their proofs. Our proof for Z was without a mirror or rotation -
just two parallel lines, multiplication and addition." The bullets below are the tree's
evidence for that sentence: the mirror is a description of the conjugate, and no proof in this
tree leans on it.

- **comment** the mirror is a value here, not a rule. The conjugate is built by hand in two
  places in `crates/burhan/src`, and in both out of the element's own coordinates:
  `conjugate_coords` (`eisenstein.rs:2408-2413`, `r1: z.r1 + z.i2`, `r2: z.r2 + z.i1`,
  `i1: z.i2`, `i2: z.i1`) and inline at `eisenstein_nt.rs:957-963` inside `unit_of_norm_one`,
  under the comment "The conjugate: `(a1 + b2, a2 + b1, b2, b1)`". In the derivation that uses
  it, everything after is ordinary - `distributed`, `same_terms`, `chain`, `add_congr`,
  `z_elim`, `z_intro`, `add_zero_at`, `add_comm_at`, `and_intro`. No rule in the kernel
  conjugates anything, and none is named for it.
- **measured** the proofs of `Z` are built without it. `z_add_assoc` (`z.rs:78`),
  `z_cancel_right` (`z.rs:127`) and `z_injective` (`z.rs:155`) use `peano::add_assoc_at`,
  `peano::add4_at`, `peano::add_zero_at`, `peano::add_cancel_at`, `add_congr`, `refl`, `sym`,
  `chain`, `z_intro`, `z_elim`, `assume`, `imp_intro` and `imp_elim`. Not one of those swaps a
  coordinate or negates one. `z_injective`'s own doc says as much: "No axiom and no
  induction."
- **absent** the index carries no count for any of the three, and the reason is structural:
  `catalogue::MODULES` is `[(&str, List); 23]` (`crates/burhan/src/catalogue.rs:79-103`) and
  `collect_entries` walks only those 23 `derived()` lists
  (`crates/xtask/src/catalogue.rs:556-560`), so a theorem no list names has no row in
  `--dump-rows` and is not one of the 278. All three are in the unregistered list at
  `docs/burhan-library.md:1406-1409`.
- **measured** the three figures, both counters, on `4db6ea04`: `z_add_assoc` 57 steps /
  161 occurrences, `z_cancel_right` 213 / 485, `z_injective` 20 / 20, all three `emittable`.
  The tree is named because it is not `origin`: `4db6ea04` is a local commit, so the run
  cannot be repeated from the repository as it stands, and a reader who runs `--dump-rows` on
  main will find no row for any of the three.
- **measured** what each takes, which is why the two counters agree for one and not the others:
  `z_add_assoc(&a..&f)` six variables (`z.rs:78`), `z_cancel_right(&a..&f)` six (`z.rs:127`),
  `z_injective(&a, &c)` two (`z.rs:155`). `steps()` counts a premise once and `occurrences()`
  once per use, so the two-variable proof reads the same number both ways and the
  six-variable ones do not.

- **paper** `N(a + b*w) = a*a - a*b + b*b`, so `N(conj(a + b*w)) = (a-b)^2 - (a-b)(-b) + b^2
  = a^2 - ab + b^2 = N(a + b*w)`. That is the whole of `N(z) = N(z-bar)`.
- **absent** no registered theorem states `N(z) = N(conj z)`.
  `git grep -n -E '"[a-z0-9_]*conj[a-z0-9_]*"' 4c36699b -- crates/burhan/src` prints nothing:
  no name in any `derived()` list contains `conj` or `conjugate`. `git grep -c '(x1 + x4)'
  4c36699b -- docs/burhan-library.md` exits `1` and prints nothing - that is the shape the
  conjugate takes in the pair encoding, and no statement in the index carries it.
- **registered** the nearest rows are about the norm and not about the mirror:
  `norm_is_zero_at_zero` (`eisenstein.rs:2456`, 74 steps / 204 occurrences, `emittable`),
  `norm_nat_swap` (`eisenstein.rs:2600`, 167 / 168, `emittable`), `element_norm_unique`
  (`eisenstein_nt.rs:911`, 133 / 171, `emittable`), `unit_of_norm_one`
  (`eisenstein_nt.rs:947`, 1,152 / 6,390, `emittable`).
- **comment** `element_norm_unique` is uniqueness of the norm's value - its own doc says
  "`N(x) = n -> N(x) = n' -> n = n'`: the norm has one value" - which is next door to the
  mirror and is not it.

## 2. Two conjugates on main

`unit_of_norm_one` builds the conjugate correctly, inline, as `(a1 + b2, a2 + b1, b2, b1)`:
real `a-b`, imaginary `-b`. Three other places build `(c1, c2, d2, d1)` instead: the real
pair untouched and the imaginary pair swapped, which is `c - d*w`. That is the conjugate
of `Z[i]`, where `i^2 = -1`, and not of `Z[omega]`.

- **measured** the right one: `crates/burhan/src/eisenstein_nt.rs:947`, the pair built at
  `:957-962`. `git grep -n 'the conjugate is' 4c36699b -- crates/burhan/src/eisenstein_nt.rs`
  prints line 939, whose text is `/// the conjugate is` followed by the pair `(a1 + b2, a2 + b1, b2, b1)`.
  It is registered at 1,152 steps / 6,390 occurrences, `emittable`.
- **measured** the wrong ones, all of the form `let bar/conj = Coords::new(..., i2, i1)`:
  `conjugate_product` at `eisenstein.rs:2414` with its local `bar` at `:2418`,
  `coordinate_division` at `:7079`, `coordinate_division_scripted` at `:7138`. None of the
  three is in a `derived()` list: `git grep -n '"coordinate_division"' 4c36699b -- crates/`
  prints nothing, and `git grep -n '"conjugate_product"' 4c36699b -- crates/` prints nothing
  either.
- **comment** `conjugate_product`'s doc at `eisenstein.rs:2409-2412` states the wrong rule
  in words: "The conjugate is that factor with its imaginary pair swapped, so both are the
  same theorem at `(c1, c2, d2, d1)`".
- **measured** the change: on `origin/lane/sharp-third-assembly`, `cae1674d` adds
  `conjugate_coords` (`r1: z.r1 + z.i2`, `r2: z.r2 + z.i1`, `i1: z.i2`, `i2: z.i1`) and
  replaces the local `bar` construction with `let bar = conjugate_coords(beta);`. Inside
  `conjugate_product` that is 6 lines out and 1 in, and the function goes from 34 lines to 29.
- **measured** and it is on main, as a cherry-pick and not a merge: `5185eaa1`
  (`burhan: conjugate omega to its inverse`) is on main's history, and
  `git merge-base --is-ancestor 5185eaa1 4c36699b` exits `0`. Its change to `eisenstein.rs` is
  identical to the patch cut for this page (`04656da2`), and it adds one row to
  `gates/matrix/helpers.tsv` - for `same_coords` (`eisenstein.rs`, `4111bf72183f2286`), and not
  for `conjugate_coords`, which is the conjugate itself (`eisenstein.rs:2408`) and gets no row
  there.
  `git merge-base --is-ancestor cae1674d 4c36699b` still exits non-zero. That command proves one
  thing: `cae1674d` is not an ancestor of `4c36699b`, which is to say the cherry-pick is not a
  merge. It does not prove the change is missing from the tree, because a cherry-pick leaves
  the original commit outside the history it lands in. Stated as the negative half alone, the
  command reads like a confirmation of the sentence above it, which is the mistake it should
  prevent.
- **measured** the three tests ran at the gate: `5185eaa1` carries a `Checked-by: the merge
  gate (cargo test -p burhan --lib ...)` line naming
  `conjugation_fixes_one_and_sends_omega_to_its_inverse`,
  `conjugation_is_an_involution_on_signed_pairs` and
  `an_element_times_its_conjugate_is_its_real_integer_norm`, and records that all three pass
  on that tree.

## 3. The theorem the mirror used to have

- **measured** `conj_is_multiplicative`, 39,467 kernel steps by `crates/burhan/README.md:387`,
  was registered in `eisenstein` and removed in `a19ab833` with `ring.rs`: the commit
  message lists it among the seventeen `eisenstein` names, and `docs/removed-theorems.md:21`
  carries the row `| conj_is_multiplicative | 385 | 39,467 | removed in a19ab833 |`.
- **comment** the README line about it still gives the right conjugate - "`conj(x)` is
  `(a - b, -b)`" at `crates/burhan/README.md:388` - which is the conjugate the code no
  longer builds in `conjugate_product`.
- **absent** no function by that name is in the tree:
  `git grep -n 'fn conj_is_multiplicative' 4c36699b -- crates/` prints nothing.

## 4. `preimage` was never code

- **measured** `git grep -n -i -E 'pre-?image' 4c36699b -- .` prints two lines, both comments:
  `crates/burhan/src/c3.rs:394` ("Defining the positive class as the preimage of `e` would
  make closure something to prove about one particular map") and
  `crates/burhan/src/eisenstein.rs:97` (the preimage of `alpha` modulo `beta` as "the `q`
  that minimises `|alpha - q*beta|`").
- **measured** `git log --all -S preimage --oneline` prints five commits, all of them
  comment edits in `eisenstein.rs`, `c3.rs` and `tensor.rs`. The word has never named a
  function, a theorem or a file.
- **absent** the two statements that doc describes are not in the tree:
  `git grep -n 'element_euclid\|element_to_region' 4c36699b -- crates/burhan/src` prints
  nothing.

## 5. The `A2` frame

- **paper** `N(a + b*w) = (x*x + y*y + z*z)/2` at `(x, y, z) = (a, -b, b - a)`, with
  `x + y + z = 0`, because `a^2 + b^2 + (b-a)^2 = 2*(a^2 - a*b + b^2)`.
- **paper** the conjugate is a signed permutation of the triple: `(x, y, z) -> (-z, -y, -x)`,
  that is `(a, -b, b-a) -> (a-b, b, -a)`. Applied twice it is the identity.
- **paper** the `Z[i]` conjugate is not in that group. `c - d*w` sits at `(c, d, -d-c)` in
  the same frame, and no signed permutation of `(x, y, z)` carries `(c, d, -d-c)` to the
  conjugate's triple unless `c = 0`. As a map on the triple, `a + b*w -> a - b*w` is
  `(x, y, z) -> (x, -y, y-x)`, which is not a signed permutation.
- **paper** the triple above is the conjugate and not its antipode: `(b-a, -b, a)` is `-1`
  times it, and as a map on the triple that is `(z, y, x)`. The norm cannot tell the two
  apart, because it reads squares; a point can.

## 6. The covering radius

- **paper** `3*N(r) <= N(beta)` is the covering radius of the hexagonal lattice at
  `N(beta) = 1`: `min_q N(alpha - q*beta) <= N(beta)/3` says the farthest a point can sit
  from `beta*Z[omega]` is `|beta|/sqrt(3)`, and the covering radius of the hexagonal
  lattice with minimal vector `1` is `1/sqrt(3)`.
- **paper** whose fact this is, since the number is not this tree's: the Euclidean
  algorithm in `Z[omega]` is Gauss's (`Theoria residuorum biquadraticorum II`, Werke
  II, 93-148) and Cauchy's (`Comptes rendus` 24, 1847); the constant `1/3` is
  Dirichlet's (`Recherches sur les formes quadratiques a coefficients et a
  indeterminees complexes`, J. Reine Angew. Math. 24, 1842, 291-371), which is
  Proposition 4.2 of Lemmermeyer's survey read at `m = 3`; and that no planar lattice
  does better than the hexagonal one is Kershner, "The Number of Circles Covering a
  Set", Amer. J. Math. 61 (1939). What is this tree's is the derivation, not the
  number.
- **paper** the parallelogram gives `4*N(r) <= 3*N(beta)`, that is `3/4` and not `1/3`.
  Reduce into the fundamental rhombus spanned by `1` and `w`; its long diagonal is
  `sqrt(3)`, so half of it is `sqrt(3)/2` and its square is `3/4`.
- **paper** the two numbers differ because the rhombus is not the Voronoi cell. The cell is
  the hexagon cut by the six units `+-1`, `+-w`, `+-w^2`, and its inradius is `1/sqrt(3)`,
  which is smaller than the rhombus's `sqrt(3)/2`.
- **registered** the corner is attained and not slack: `sharp_bound_attained`
  (`eisenstein.rs:5165`, 7 steps / 7 occurrences, `emittable`) proves
  `(3 * ((1 * 1) + (2 * 1))) = (3 * 3)`, which is `3*(1 + 2) = 3*3`.

## 7. `Z/7`

- **paper** `x^2 + x + 1 = (x - 2)*(x - 4)` mod 7, so `Z[w]/7` is `F7 x F7`: the two
  factors are the two roots of the polynomial `w` satisfies.
- **paper** conjugation swaps the two factors. `conj(w) = w^2 = -1 - w`, which at `w = 2`
  is `-3 = 4` and at `w = 4` is `-5 = 2`.
- **paper** `7 = (3 + w)*(2 - w)`, since `6 - 3w + 2w - w^2 = 6 - w + 1 + w`. Under
  `w -> 2` the two factors are `5` and `0`; under `w -> 4` they are `0` and `5`.
- **paper** one element is enough to catch the wrong conjugate: `w` itself. The right
  conjugate sends `w` to `-1 - w`; the `Z[i]` one sends it to `-w`. They differ at the
  first element anybody would try.
- **absent** the tree states nothing about this splitting. Its only `Z/7` material is a
  different question - `crates/burhan/src/c3.rs:215`, "a multiplicative sign to three
  values, on the units of `Z/7`" - and the theorem it ends in,
  `the_sign_cannot_be_closed` (`c3.rs:427`, 0 steps / 27 occurrences), is one of the
  twenty the index carries with a hole in its derivation.

## 8. What the workstream's first words came to

- **registered** Grassmann: five theorems, 1,993 occurrences. `gates/catalogue.tsv:40` is
  `grassmann 5 1993 0 462b77949a0a7dbe`.
- **comment** `gauss.rs` never held the reduction. Its own module doc, in its last version
  at `a19ab833^`, ends with "Not here either: the discriminant `b^2 - 4 a c`, the rotation
  `[a, b, c] |-> [c, -b, a]`, the centring choice of `q`, and the descent loop."
- **measured** nothing at `4c36699b` depends on what was removed:
  `git grep -n 'crate::gauss\|gauss::' 4c36699b -- crates/` prints one hit, a comment at
  `crates/burhan/examples/measure_shear_t2.rs:9`, and none of the seven deleted theorem
  names appears anywhere - `git grep -n -E 'shear_inverse_b|shear_one_pulls|disc_is_preserved'
  4c36699b -- .` prints nothing.
- **absent** the seven names are not in `gates/catalogue-retired.tsv` either:
  `git show 4c36699b:gates/catalogue-retired.tsv | grep -vc '^#'` prints `1`, and that row is
  `pow_add`. The
  ratchet in that file refuses a name that comes back; it does not record a module that
  left, which is why the seven survive only in the message of `a19ab833`.

## 9. Euclid

The sharp bound is not a result beside the division; it is the division.

- **paper** `3*N(r) <= N(beta)` with `N(beta) > 0` gives `N(r) <= N(beta)/3 < N(beta)`. That
  is the Euclidean step: for every `alpha` and every `beta != 0` there is a `q` with
  `N(alpha - q*beta) < N(beta)`. So a proof of the sharp bound is a proof of Euclidean
  division, and the constant `3` is the strength of the division rather than a remark about
  it.
- **registered** three region lemmas reach the same conclusion, `exists k. 3*n + k = N*N`:
  `region_sharp` (built at `eisenstein.rs:3599`, registered through `region_sharp_stated` at
  `:3725`; 4,302 steps / 35,022 occurrences, `emittable`), `region_mixed` (`:3898`, through
  `region_mixed_stated` at `:4018`; 4,422 / 35,570), `region_same` (`:4052`, through
  `region_same_stated` at `:4138`; 8,447 / 70,454).
- **registered** `sharp_bound_attained` (`eisenstein.rs:5165`, 7 steps / 7 occurrences,
  `emittable`) proves `(3 * ((1 * 1) + (2 * 1))) = (3 * 3)`: the corner of the region is
  reached, so the constant is not slack there.
- **measured** the last step exists and is not registered: `sharp_step`
  (`eisenstein.rs:4640`) carries `3n + j = N*N`, `(N*N)*Nr = M*n` and `N = S(p)` to
  `exists k. 3*Nr + k = M`. `git grep -n '"sharp_step"' 4c36699b -- crates/` prints nothing, and
  its only caller is the test at `eisenstein.rs:5995`.
- **measured** that test assumes the bridge rather than building it: `eisenstein.rs:6009` is
  `let hb = assume(bridge_hyp.clone()).expect("bridge");`, and the hypothesis it assumes is
  `(N*N)*Nr = M*n`. Nothing in the tree produces that equation.
- **absent** the bridge `N(alpha - q*beta) * N(beta) = N(rho)` at general elements. What is
  registered is a four-variable slice of the `Z[omega]` multiplicativity -
  `norm_mul_is_multiplicative` (`eisenstein.rs:6300`, 30,412 steps / 303,322 occurrences,
  `emittable`), whose statement fixes the two "negative half" coordinates at `0` - and the
  eight-variable multiplicativity on the other carrier, `norm_mul_z` (`eisenstein.rs:5353`,
  7,638 / 29,370, over `a*a + 3*b*b`). Neither is the bridge.
- **absent** `N(beta) = 0 -> beta = 0`. `norm_zero_only_at_zero` was registered and went with
  `ring.rs` in `a19ab833` (`docs/removed-theorems.md:30`, 209,581 steps by the README); the
  direction that survives is the other one, `norm_is_zero_at_zero` (`eisenstein.rs:2456`,
  74 / 204). Without it `beta != 0` does not give `N(beta) > 0`, and `N(beta) > 0` is the
  hypothesis the first line of this section needs.
- **measured** the piece between those two - a nonzero natural is a successor - is
  `succ_of_ne_zero` (`eisenstein.rs:4759`), and it is not registered either:
  `git grep -n '"succ_of_ne_zero"' 4c36699b -- crates/` prints nothing, and its only caller is
  the test at `eisenstein.rs:6030`.

**Euclid is not proved. It sits between something that exists and a bridge that is missing,
and the link between them is not in the tree.** The owner's words, kept: «الإقليدية مش
متبرهنة. هي محصورة بين حاجة موجودة وجسر ناقص، والوصلة بينهم مش في الشجرة.»

## 10. What the identity costs, and where the cost is

The identity the bridge needs has no content at all. Expand both sides over `Z[omega]` and
the difference is not small, it is zero.

- **paper** with `x = a + b*w` and `y = c + d*w`, the product is
  `x*y = (a*c - b*d) + (a*d + b*c - b*d)*w`, and `N(x*y)` and `N(x)*N(y)` each collect to
  **9 monomials** in `a, b, c, d`. The difference collects to **0 monomials**, and the
  largest absolute coefficient in it is **0**. Reproduced for this page with:

```
python3 - <<'EOF'
from collections import defaultdict
V = ['a','b','c','d']
def mono(**k): return tuple(k.get(v,0) for v in V)
def add(*ps):
    o = defaultdict(int)
    for p in ps:
        for m,c in p.items(): o[m] += c
    return {m:c for m,c in o.items() if c}
def mul(p,q):
    o = defaultdict(int)
    for m1,c1 in p.items():
        for m2,c2 in q.items(): o[tuple(x+y for x,y in zip(m1,m2))] += c1*c2
    return {m:c for m,c in o.items() if c}
def sc(p,k): return {m:c*k for m,c in p.items() if c*k}
def sub(p,q): return add(p, sc(q,-1))
A,B,C,D = {mono(a=1):1}, {mono(b=1):1}, {mono(c=1):1}, {mono(d=1):1}
def N(p,q): return add(mul(p,p), sc(mul(p,q),-1), mul(q,q))   # p^2 - p*q + q^2
p_xy = sub(mul(A,C), mul(B,D))                                 # (a+bw)(c+dw) = p_xy + q_xy*w
q_xy = sub(add(mul(A,D), mul(B,C)), mul(B,D))
lhs, rhs = N(p_xy, q_xy), mul(N(A,B), N(C,D))
d = sub(lhs, rhs)
print(len(lhs), len(rhs), len(d), max((abs(c) for c in d.values()), default=0))
EOF
```

  which prints `9 9 0 0`.
- **paper** four signed cases agree: `(1,2,3,4)`, `(-2,5,-3,0)`, `(0,0,1,1)` and
  `(6,-4,2,9)` give `N(xy) = N(x)N(y)` at `39`, `351`, `0` and `5092`. The second case was
  given with three numbers and is run with `d = 0`; the conclusion does not depend on the
  completion, because the identity is a polynomial identity and the expansion above is the
  general one.
- **measured** the slice that is registered: `norm_mul_is_multiplicative`
  (`eisenstein.rs:6300`, 30,412 steps / **303,322 occurrences**, `emittable`) proves the
  identity at four variables, on the slice whose second half of each coordinate is the
  literal `0` (`eisenstein.rs:6308-6309`).
- **measured** the general eight-variable statement was priced by an unregistered
  `#[cfg(test)]` probe on `8ce33113` - built, measured, and reverted before any commit:
  `derived()` was never touched, the catalogue never saw it, and it is in no tree and no
  commit, so `git grep` will not find it. It costs **373,071 steps / 1,857,353 occurrences**,
  `emittable`, no hypotheses, against 303,322 occurrences for the four-variable slice.
  Building it needs a 256 MB thread stack; at the default the stack overflows.
- **absent** the general eight-variable statement is not registered at `2e058887`, which is
  why the price above had to come from a probe. The nearest rows over eight coordinates are
  `norm_mul_real` (`eisenstein.rs:2117`, 401 steps / 8,425 occurrences) and `norm_mul_imag`
  (`:2129`, 683 / 20,551), and they are the two per-axis products inside such a proof, not
  the multiplicativity itself. `norm_mul_z` is the same statement on the other carrier.

The zero-monomial difference says what kind of statement this is: there is no content in it, so
a structural justification exists in principle. What the eight variables add is coordinates the
statement does not need - the same identity costs 303,322 occurrences at four and 1,857,353 at
eight - and that is where the 373,071 steps come from. The tree's proof is a normalisation at
both sizes, and the structural route is described below with half of it unbuilt.

- **paper** `N(x*y) = N(x)*N(y)` follows from a multiplicative conjugate plus commutativity and
  associativity of the element product. The conjugate lemma existed (`conj_is_multiplicative`,
  39,467, `absent` since `a19ab833`), and it was itself `collect_side`, so it is not a route
  around the normaliser. The associativity it needs exists on the real axis only
  (`mul_real_is_associative`, 131,253, `emittable`); the `w` axis is recorded as killed for
  memory at every limit tried. **The join was never built: at `a19ab833^` no `norm_mul` theorem
  of any kind exists.**
- **measured** the chain behind "it was itself `collect_side`", so that the sentence is not
  taken on trust: `prove::sum_equal` (`a19ab833^:crates/burhan/src/prove.rs:1000`) was three
  lines, `crate::ring::same_sum(left, right)`; `ring::same_sum` (`ring.rs:285`) was fifteen
  lines around `ring_nf`, which is `ring_nf_within` (`ring.rs:190`, ninety lines), and its body
  is `expand` on both sides and then `collect_side` on both (`ring.rs:228`, `:230`). So the
  39,467 is the price of the same normaliser, not of a cheaper one.
- **measured** and the degree line, which is a limit and not a bypass: `conj_is_multiplicative`
  was degree two in the eight coordinates, so it stayed under `prove::expand`'s monomial limit,
  where the degree-four multiplicativity identity does not. That is a limit it fits under, not
  a normalisation it skips. Its own doc at `a19ab833^` says so, and
  `crates/burhan/README.md:387-392` says it from the other end.
- **comment** the README's sentence - the multiplicativity "is built through this instead" -
  was a plan and not a record: at `a19ab833^`, `git grep -n 'fn .*norm.*mul' a19ab833^ --
  crates/burhan/src` prints nothing, so no `norm_mul` of any kind existed then. What the tree
  has now (`norm_mul_z`, `norm_mul_at`, `norm_mul_at_mirror`, `norm_mul_at_unconditional`) was
  added afterwards, by the normalisation route.

So the structural route is described here and half built, not known and cheap: its conjugate
lemma is gone, its associativity exists on one axis, and the join between them was never
written.

## 11. Branches

- **measured** ten branches were not merged into `main` when this was read, and their tips are
  as the table below has them. Read at `222f910f`: `git merge-base --is-ancestor <tip>
  origin/main` exited non-zero for every one of the ten, and the third column is
  `git rev-list --count <tip> ^origin/main`. Re-read every row before relying on it.

| branch | tip | commits ahead of `main` |
| --- | --- | --- |
| `lane/eisenstein-series` | `b67bf7f6f5442230a71a63250fdfd2cae17d4779` | 3 |
| `lane/metric-area-2` | `22fa358c98e972a79ca2d2f1ff15b34d3be6e482` | 2 |
| `lane/sharp-third-assembly` | `d741b0a73dcb2bf28bc86dfe0d8760ba66ba9c79` | 4 |
| `lane/t2-verified` | `21c2477b4e298700ebafa9bcc0df1049073a430f` | 2 |
| `lane/triangle` | `54b4a81bdeb149a3777a89b9e6440bc10c1041eb` | 5 |
| `wip/burhan-norm-positive` | `b25375388d9bad64589f883a07b95a7752619914` | 6 |
| `wip/burhan-triangulation` | `c392df34199aa8c4480558d4386df6e70c88d41a` | 2 |
| `wip/congr-at-wrapper` | `5dafcc10f926be39614088d5c1c3f9282a218277` | 4 |
| `wip/normmul2` | `dae2ed2ba6c072216a944865e65d566838ef754e` | 16 |
| `wip/one-mul-axiom-2` | `14258f02a493e18d492a9c263480a687bffd380c` | 2 |

- **measured** the pull requests, read on 15 December 2026: `#530` was open against `lane/triangle`
  (`https://github.com/sigha-app/Sigha/pull/530`) and `#493` was closed and not merged on
  `wip/normmul2` (`https://github.com/sigha-app/Sigha/pull/493`). The other eight branches have
  no pull request.
- **measured** the snapshot is already two commits old, which is the point of saying so: the
  tips above were read at `222f910f`, and `origin/main` has moved twice since this page was
  started - to `5185eaa1` (the conjugate commit, `burhan: conjugate omega to its inverse`) and
  then to `4c36699b` (`record: f6f2e68bb went to main without its trailers`). `git rev-parse
  origin/main` and `git rev-parse origin/<branch>` are the check, and a branch moves while this
  table does not.

**The rule that closes them.** Every branch is checked: is its work in `main` under the same
name? If it is, the branch goes and its tip is recorded. If it is not, it either lands by
cherry-pick or the reason it will not land is written down, and then it goes. No branch stays
without a reason on the record.

## What this page does not establish

Nothing in it was built or run on the machine it was written on. There was no Rust toolchain
there, so `cargo xtask catalogue` has not run and every counter above is the index's as
committed at `2e058887` - with two exceptions, both measured elsewhere: the eight-variable
cost in section 10, and the three figures in section 1, whose tree is named beside them. The
three tests the conjugate patch adds ran at the merge gate and passed; `5185eaa1` records it.

Those two exceptions are the lines here whose evidence is a run nobody else can inspect: the
probe was reverted before any commit, so no `git grep` will find it, and the three figures come
from a tree that is not on `origin`. They are marked **measured** because they were measured,
and the lines say where.

Every **paper** line is unchecked arithmetic. The `A2` frame, the covering radius, the
`Z/7` splitting, the sharp bound as the division step and the structural route to norm
multiplicativity are written down so that a kernel proof or a measurement can be set against
them later; until one is, they are the owner's
paper and not the tree's, and the marks are what keeps them apart from the lines above them
that are not.
