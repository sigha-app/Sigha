# One relation, and everything it forces

`w^2 + w + 1 = 0`. One equation, one number, and the Eisenstein thread of this library is what
it forces. Nothing here is a new claim: every line is marked with what it is.

**How to read the marks.** *Proved here* means a registered theorem of `crates/burhan`, with its
`Thm::steps` / `Thm::occurrences` and its place. *Arithmetic* means a one-line consequence
written out in full, not a theorem of this tree. *Checked* means a computation somebody ran, and
the file says which. *Not in the tree* means the absence was checked with a command, and the
command is beside it. *Judgment* means an argument, not a proof.

## 1. The relation

```
w^2 + w + 1 = 0
```

Four things follow from it, and they are the four the rest of the library is built on.

**Order 3.** `w^3 - 1 = (w - 1)(w^2 + w + 1) = 0`, and `w != 1` because `1 + 1 + 1 = 3 != 0`.
So `w^3 = 1` and `w` has order 3. *Arithmetic.* The tree carries the units this gives
(`unit_omega`, `unit_omega_squared`, `unit_minus_omega_squared`, `four_units_are_distinct`,
`six_units_are_distinct`) but no theorem named for `w^3 = 1` itself: `git grep -n 'omega_cubed'`
over `crates/burhan` finds nothing.

**Discriminant -3.** `x^2 + x + 1` has discriminant `1 - 4 = -3`, so the field is `Q(sqrt(-3))`
and the ring of integers is `Z[w]`. *Arithmetic.*

**The angle is 60 degrees.** `1 + w = 1/2 + i*sqrt(3)/2`: a unit of length 1 at 60 degrees from
the real axis, which is why the lattice is triangular and not square. This is what the two cosine
theorems state, in the integer-pair language the kernel can hold (section 2).

**The norm.** `N(a - b(1 + w)) = a^2 - a*b + b^2`. *Arithmetic*, and the form the whole
`eisenstein` module is written in: the tree states it through `ZEq` because the naturals have no
subtraction.

## 2. What is proved in this tree

Read at `8ce33113`, rebuilt through the kernel. The statements are `peano::show`'s, the counters
are the ones named in the headers.

| theorem | statement, as the kernel prints it | `Thm::steps` | `Thm::occurrences` | place |
| --- | --- | --- | --- | --- |
| `cosines_at_120` | `forall a. forall b. ((((a * a) + (a * b)) + (b * b)) - 0) = ((((a * a) + (b * b)) + (a * b)) - 0)` | 82 | 108 | `trig.rs:156` |
| `cosines_at_60` | `forall a. forall b. (((((a * a) + (b * b)) + (a * b)) + (b * b)) - (((a * b) + (b * a)) + (b * b))) = (((a * a) + (b * b)) - (a * b))` | 177 | 293 | `trig.rs:192` |
| `three_four_five_is_a_pythagorean_triple` | `(9 + 16) = (5 * 5)` | 4 | 4 | `trig.rs:236` |
| `three_is_one_plus_omega_times_one_minus_omega_squared` | `((3 - 0) = ...` - 1,385 characters in coordinates, printed in full in `docs/burhan-library.md` | 4,501 | 10,031 | `eisenstein_nt.rs:1284` |

The last one is the relation read backwards: the relation says `1 + w + w^2 = 0`, and this says
`3 = (1 + w)(1 - w^2)`. Its printed statement is a coordinate expansion 1,385 characters long,
and the `...` above is the only change made to it - it is abbreviated, not paraphrased. The `3`
is the discriminant's prime, and it appears again as the constant in the sharp bound below. The
two cosine theorems are the 60-degree angle: `cos 60` and `cos 120` are the two readings of the
same triangle.

## 3. The sharp bound, and what it is short of

The theorem the whole thread aims at is

```
3 * N(alpha - q*beta) <= N(beta)
```

and it is **not in the tree**: `git grep -n 'element_to_region' -- crates/burhan/src` at
`8ce33113` finds nothing. What is in the tree is every piece of it, and the constant attained:

| piece | statement or role | `Thm::steps` | `Thm::occurrences` | place |
| --- | --- | --- | --- | --- |
| `sharp_bound_attained` | `(3 * ((1 * 1) + (2 * 1))) = (3 * 3)` | 7 | 7 | `eisenstein.rs:5165` |
| `region_sharp` | the sharp region: `3n <= N*N` from `n = kd*kd + (q+kd)*q` | 4,302 | 35,022 | `eisenstein.rs:3725` |
| `region_mixed` | the mixed-sign corner | 4,422 | 35,570 | `eisenstein.rs:4018` |
| `region_same` | the same-sign corner | 8,447 | 70,454 | `eisenstein.rs:4138` |
| `selection` | which corner a point falls in | 2,426 | 6,100 | `eisenstein.rs:4305` |
| `distance_le_of_region` | from the region to the distance | 427 | 983 | `eisenstein.rs:3538` |

`sharp_bound_attained` is the equality case: `3 * 3 = 9 = 3 * 3`, at `N = 3`, which is exactly
the covering radius `1/sqrt(3)` squared times the constant (`checked`: exact at `(2 + w)/3`, and
a 200,000-point sample, in `docs/metric-in-z-omega.md`). So the constant 3 is tight, and it is
attained at a point the tree can write down.

**What is missing is the assembly, not the pieces.** The pieces are registered and measured; the
statement that joins them is not. That is the difference between "the bound is nearly there" and
"the bound is there", and this file does not blur it.

## 4. The wall at pi, as a judgment

**This section is a judgment, not a theorem.** `pi` is transcendental. No algebraic structure
produces it: every definition of it carries a limit - a series, a product, a sup - and the
algebra in this tree is exact identities with no limits anywhere in it. So the door that lets
`pi` in is not division. It is `R` as a *completion*: the step that turns a sequence into a
number. Division is a detail inside that, and a library that can divide still cannot reach `pi`
until it can complete.

## 5. `F4`: a claim with no source in either place

**Recorded as unverified, not as a result.** The claim is that this work was done in `F4` with a
minimum between 2 and 3. Two places were checked.

**The tree.** At `8ce33113`, over `crates/burhan` and `docs`:

| the command | what it found |
| --- | --- |
| `git grep -in 'GF('` | 0 |
| `git grep -in 'residue field'` | 0 |
| `git grep -in 'finite field'` | 0 |
| `git grep -in 'F_4'` | 0 |
| `git grep -nw 'F4'` | 0 (the case-insensitive hits are `let f4 = ...` in `kraft.rs`) |
| `git log --all -S 'GF(' -- crates/burhan` | no commit introduces one |

The only `GF(` in the whole repository is in `crates/sigha-net/src/crypto/aes.rs`, which is AES
and has nothing to do with this thread.

**The paper.** Checked in an earlier review of the 104-page OpenAI write-up: no occurrence of
`F4`, `GF(`, `Z[omega]` or `residue field`. That half is recorded from that review; the paper is
not in this environment now, so it is not re-run here, and this file says so rather than implying
a second reading.

**And the paper's own bound is not 3.** Its triangle bound is `3n/2 - o(n)`, which is 1.5, not 3.
The 3 in this library is the constant of the sharp bound above - a constant that is attained, not
a lower bound in a field.

So: **the claim is not wrong, it is unsourced.** It may be a plan rather than a result, and the
door stays open for it. What would close it is a citation or a measurement, not an argument.

## 6. The open question

`2` is inert in `Z[w]`: `x^2 + x + 1` is irreducible over `F2` (it has no root: `0 + 0 + 1 = 1`
and `1 + 1 + 1 = 1`), so the residue field at 2 is `F4`. `3` is ramified: the discriminant is
`-3`, and `3 = (1 + w)(1 - w^2)` is the theorem above. **Both are forced by the same relation**,
and they behave completely differently at their primes.

The question, written as a question because it is one:

> Is there a computational quantity at the inert prime - the one whose residue field is `F4` -
> that differs from the same quantity at the ramified prime?

And the line that keeps it a question: **`F4` is a field, so there is no division obstacle inside
it.** A "minimum between 2 and 3" therefore has to be *defined* before it can be measured, and
the definition is the work - not the details around it. Until that definition exists, this file
does not have a theorem to state, and it says so.

## Named and not there

A reader who sees only the index sees what exists. Two names are written in the tree as things
this work needs, and neither of them exists anywhere - and one of them carries the bound.

| name | where it is named | what it is | how the absence was checked |
| --- | --- | --- | --- |
| `element_norm_total` | `eisenstein_nt.rs:908`, in the comment on `element_norm_unique`: *"the other half is `element_norm_total`, which needs `4*N` to be a sum of two squares"* | `N(beta) = 0 -> beta = 0`: the statement the sharp bound's bridge stands on, because a norm that can vanish at a non-zero element is not a norm | `git grep -n 'fn element_norm_total' -- crates` finds nothing; the same search over 44 refs of origin finds nothing |
| `norm_mul_mixed` | `docs/sharp-third-assembly.md:121` and `:155`, in the bridge `N(r)*(N*N) = N(beta)*n` | the multiplicativity on the mixed-sign corner, used twice in that bridge | `git grep -n 'fn norm_mul_mixed' -- crates` finds nothing; the same search over 44 refs of origin finds nothing |

Both checked at `2e058887`. The index in `docs/burhan-library.md` lists what exists; without
this table it reads as if the tree were complete, and the bound above would look one step
closer than it is. `element_norm_total` is not a detail: the bridge that carries the remainder
from the coordinates of `alpha*conj(beta)` to the coordinates of `alpha - q*beta` needs the norm
to be zero only at zero, and the tree does not have that statement.

## Where the numbers came from

Every number above is `Thm::steps` or `Thm::occurrences` of a registered theorem, rebuilt through
the kernel at `8ce33113` (the two counters named in the table headers; the same values at
`f8b1a6bb`, checked row by row). The covering radius and the 200,000-point sample are from
`docs/metric-in-z-omega.md`, which names its own tree. The absence claims carry their commands
above. Nothing here is estimated.
