# One relation, and everything it forces

`w^2 + w + 1 = 0`. One equation, one number, and the Eisenstein thread of this library is what
it forces. Nothing here is a new claim: every line is marked with what it is and with the
command that shows it.

**How to read the marks.** Every classification is one of three, and each says where it stands:

- **Proved here** - a registered theorem of `crates/burhan`: a row of the index, with its
  `Thm::occurrences` at the tree named below.
- **Buildable now** - not a theorem yet, and the name of the thing that is missing is written
  beside it, with whether it is a missing *definition* or a missing *theorem*. Nothing in this
  class needs a new kind of number.
- **Needs `real`** - it is a statement about the reals, and `crates/burhan/src` has no `real`
  module: `ls crates/burhan/src | grep -i real` returns nothing at `20494a72`.

Every number below is `Thm::occurrences`, read from the tree at `20494a72`: **283 theorems in 23
modules**, printed one module at a time by `cargo xtask catalogue --module <m>` and summed here.
The counter is named in every table header because the other counter, `Thm::steps`, counts
something else and the two differ on a shared premise.

## 1. Which relation: the tree carries four, not one

"One relation" is a claim, and the tree does not support the singular. Four defining relations
are in it, each with theorems built on it, and they are not the same relation:

| relation | where the tree states it | theorems in the modules that carry it |
| --- | --- | --- |
| `w^2 + w + 1 = 0`, the Eisenstein relation | `eisenstein`, `eisenstein_nt`, `metric`, `trig` | **114** (`eisenstein` 84, `eisenstein_nt` 24, `metric` 3, `trig` 3) |
| the integer pair `(a, b) ~ (c, d)` when `a + d = c + b` | `z`, `zorder` | **20** (`z` 14, `zorder` 6) |
| `e^2 = 0`, the dual numbers on one generator | `dual` | **4** |
| `x_i x_j = -x_j x_i` and `x_i^2 = 0`, the exterior algebra | `grassmann` | **5** |

**This file is about the first one.** The other three are named here so that a reader does not
take the singular in the title for a survey: the Eisenstein thread is the largest of the four by
a factor of five, and it is the one the sharp bound, the regions and the Euclidean work are
built on. If the other three ever want a file of their own, the shape is this one.

The relation itself is arithmetic and is not a theorem of the tree: `w` is a root of
`x^2 + x + 1`, and the tree carries what that gives, in the integer-pair language the kernel
can hold.

## 2. What it forces, and what the tree has for each

| what follows | the arithmetic | the tree's form of it |
| --- | --- | --- |
| `w^3 = 1`: `w` has order 3 | `w^3 - 1 = (w - 1)(w^2 + w + 1) = 0`, and `w != 1` because `1 + 1 + 1 = 3 != 0` | **named**: `omega_cubed`, registered in `eisenstein_nt::derived()`, 703 `Thm::steps` and 1,073 `occurrences`, emittable. It was unnamed at `20494a72`, which is what this cell said before the theorem existed |
| the discriminant is `-3` | `x^2 + x + 1` has discriminant `1 - 4 = -3`, so the field is `Q(sqrt(-3))` | **arithmetic**, and the constant `3` is a theorem's subject: `three_is_one_plus_omega_times_one_minus_omega_squared` |
| the angle is 60 degrees | `1 + w = 1/2 + i*sqrt(3)/2`: a unit of length 1 at 60 degrees, which is why the lattice is triangular | **proved** in the integer-pair language: `cosines_at_60`, `cosines_at_120` |
| the norm is `a^2 - a*b + b^2` | `N(a - b(1 + w)) = a^2 - a*b + b^2` | **proved**, and it is the form the whole `eisenstein` module is written in; the naturals have no subtraction, so the tree states it through `ZEq` |

## 3. Proved here

Rows of the index at `20494a72`, with the counter named in the header. Read with
`cargo xtask catalogue --module <module>`; the module is in the second column so a reader can
re-run exactly that.

| claim | theorem | module | `Thm::occurrences` |
| --- | --- | --- | --- |
| `3 = (1 + w)(1 - w^2)`, the relation read backwards | `three_is_one_plus_omega_times_one_minus_omega_squared` | `eisenstein_nt` | 10,031 |
| `3` is a unit multiple of that product | `one_minus_omega_squared_divides_three` | `eisenstein_nt` | 9,624 |
| the units: `w`, `w^2`, `-w^2`, and their negatives | `unit_omega`, `unit_omega_squared`, `unit_minus_omega_squared`, `unit_minus_omega`, `unit_minus_one` | `eisenstein_nt` | 1,047 / 1,077 / 1,095 |
| the units are distinct | `four_units_are_distinct`, `six_units_are_distinct` | `eisenstein_nt` | 113 / 284 |
| multiplication on `Z[w]` is commutative | `mul_is_commutative` | `eisenstein_nt` | 5,259 |
| the norm is well defined at a point | `element_norm_unique` | `eisenstein_nt` | 171 |
| `cos 60` and `cos 120` | `cosines_at_60`, `cosines_at_120` | `trig` | 293 / 108 |
| `3-4-5` is a Pythagorean triple | `three_four_five_is_a_pythagorean_triple` | `trig` | 4 |
| the norm is multiplicative on the signed carrier | `norm_mul_z` | `eisenstein` | 29,370 |
| the norm is multiplicative, conditionally | `norm_mul_at` | `eisenstein` | 31,431 |
| the norm is a total function of the coordinates | `norm_nat_total` | `eisenstein` | 196 |
| the norm is symmetric in the coordinates | `norm_nat_swap` | `eisenstein` | 168 |
| the norm vanishes at zero | `norm_is_zero_at_zero` | `eisenstein` | 204 |
| the same-sign region | `region_same` | `eisenstein` | 70,454 |
| the mixed-sign region | `region_mixed` | `eisenstein` | 35,570 |
| the sharp region: `3n <= N*N` | `region_sharp` | `eisenstein` | 35,022 |
| which corner a point falls in | `selection` | `eisenstein` | 6,100 |
| from the region to the distance | `distance_le_of_region` | `eisenstein` | 983 |
| the constant `3` is attained, at `N = 3` | `sharp_bound_attained` | `eisenstein` | 7 |
| the sum of four squares, in the two forms the bridge uses | `four_sum_form`, `four_sum_square` | `eisenstein` | 7,182 / 14,776 |
| a square is zero only at zero, and the case split that uses it | `squares_zero`, `zero_or_succ` | `eisenstein` | 191 / 9 |
| division with remainder, uniquely | `divmod_unique` | `divmod` | 8,744 |
| division with remainder exists | `divmod_total` | `divmod` | 220 |
| the Euclidean step, on the coordinates | `euclidean_division` | `divmod` | 17,759 |

Two of those rows are the whole of the Euclidean work: `divmod_unique` and `divmod_total` are
the division, and `euclidean_division` is what a region proof can call. Everything below is
what is missing between them and the sharp bound.

## 4. Buildable now, and the name of what is missing

Four things stand between the rows above and the theorem the thread aims at. None of them needs
a new kind of number: each is a theorem or a definition over what is already in the tree.

| what is missing | is it a definition or a theorem | how the absence was checked at `20494a72` | what is already beside it |
| --- | --- | --- | --- |
| `element_norm_total`: `N(beta) = 0 -> beta = 0` | a **theorem**. The tree names it in a comment - `eisenstein_nt.rs:908`, on `element_norm_unique`: *"the other half is `element_norm_total`, which needs `4*N` to be a sum of two squares"* | `grep -rn 'fn element_norm_total' crates/burhan/src` returns nothing | `norm_nat_zero` proves the conditional form in coordinates: `((b + k) = a or (a + k) = b) and n = k*k + a*b -> (n = 0 -> (a = 0 and b = 0))`, 1,205 `Thm::occurrences`. `four_sum_square` is the other half the comment asks for |
| `norm_mul_mixed`: multiplicativity on the mixed-sign corner | a **theorem** | `grep -rn 'fn norm_mul_mixed' crates/burhan/src` returns nothing | `norm_mul_at`, `norm_mul_at_mirror`, `norm_mul_at_unconditional`, `norm_mul_real`, `norm_mul_imag` are rows; `norm_mul_z` is the unconditional one on the other carrier |
| `element_to_region(alpha, beta)`: `beta != 0 -> exists q, exists n, exists N. N(alpha - q*beta) = n and N(beta) = N and 3*n <= N*N` | a **theorem**: the assembly, not a definition. Every piece of it is a row above | `grep -rn 'fn element_to_region' crates/burhan/src` returns nothing, and the same over `origin/main` finds nothing | `region_same`, `region_mixed`, `region_sharp`, `selection`, `distance_le_of_region`, `sharp_bound_attained` |

`w^3 = 1` was in that table and is not any more: it is a theorem now, `omega_cubed` in `eisenstein_nt.rs`, 703 `Thm::steps` and 1,073 `occurrences`, registered in `derived()`. The absence the row recorded was checked at `20494a72` and was true there.

**One name that is present and unregistered, and it is not a gap of the same kind.**
`coordinate_division` is a function in the tree - `eisenstein.rs:7903`, with a scripted twin
`coordinate_division_scripted` at `:7963` - and no `derived()` list names it, so it has no row
and no counter. It divides the coordinates of `alpha * conj(beta)`; the region lemmas need the
coordinates of `alpha - q*beta`, and the two differ by the multiplication. So it is code that
exists and is measured by nothing, which is the opposite defect from the three above: those are
names the work needs and the tree does not have.

## 5. The three rows the bridge carries

One object, two statements. The object is the area of the lattice `x·Z[w]`; A and the composition
both read it, so neither is a second definition to reconcile.

| row | form | variables | hypotheses | reads through | `Thm::steps` |
| --- | --- | --- | --- | --- | --- |
| the area, as a pair | `forall xr xi. xr*xr + 0*0 + xi*xi - (xr*xi + 0*xi + xi*0) = xr*xr + xi*xi - xr*xi` | 2 | 0 | the matrix. Its four entries are the pairs `(xr,0)`, `(0,xi)`, `(xi,0)`, `(xr,xi)`; the left side is the determinant written out, `(xr,0)(xr,xi) - (0,xi)(xi,0)`, and the right side is the coordinate form | **3, expected**: two `all_intro` for the binders and one `identity`. Checked arithmetically in this exact form: 14,400 pairs, zero difference |
| A, the sharp inequality | `forall a b N. (exists k. (a+b) + k = N) -> (exists t. (a*a + a*b + b*b) + t = N*N)`, with `t` supplied as `a*b + k*((a+b)+k+(a+b))` | 3 | 1 | the area at `(a, -b)`, since its value there is `a*a + a*b + b*b` | **10, expected**: `all_intro` 3, `assume` 2, `imp_intro` 1, `exists_elim` 1, `exists_intro` 1, `subst_eq` 1, `identity` 1 |
| the norm composition | `forall a b c d. 4*((a*a+b*b)*(c*c+d*d) + a*b*c*d) - 4*((a*a+b*b)*c*d + a*b*(c*c+d*d)) = 3*(a*d)*(a*d) + 3*(b*c)*(b*c) + (2*a*c+2*b*d)*(2*a*c+2*b*d) + (a*d+b*c)*(a*d+b*c) - (6*a*b*c*d + 2*(2*a*c+2*b*d)*(a*d+b*c))` | 4 | 0 | the area twice. `N(a,b)` is the pair `(a*a+b*b, a*b)`; the left side is `4*N(a,b)*N(c,d)` as a difference of its two components, and the right side is `3*W*W + B'*B'` the same way | **5, expected**: four `all_intro` and one `identity`. Checked arithmetically in this exact form: 160,000 quadruples, zero difference, and both sides reproduce `4*N1*N2` and `3*W*W + B'*B'` |

All three are **buildable now** in this file's sense: each is a statement over `Nat` with no new kind
of number, no rule the kernel does not have, and no limit in it. None of them needs `real`.

Every count here is expected, not measured. The one measured count in this section is the 10 at
`a7f50fbb`, and that measurement belongs to a kernel that no longer exists: it had `convert`, and its
`subst_eq` was a different rule, so it is not evidence for this chain. Each count is derived from the
shape of its proof (`intros` takes one step per binder and closes it with `all_intro`,
`prove.rs:229-253`, `tactics.rs:1034`), and the arithmetic of every row is checked by exhaustion over
the range named in its cell.

The surface language has one place a `-` may be written: `a - b = c - d`, and it is lowered to the
equation `a + d = c + b` before the kernel sees it. The integer `a - b` is the pair `(a,b)`, so `Z`
is built out of `N` here rather than borrowed from it: no rule, no new symbol, and nothing in these
rows is a difference of naturals after lowering.

`x <= y` is the existential `exists k. x + k = y`. `(witness w)` supplies the term that introduces
it, which is why a witness belongs on the thing being proved and not on a hypothesis being assumed: a
hypothesis's witness cannot be named outside it, so a statement that needs the difference says
`obtain`.

The binders are written in the theorem's binder list, `(a b c d : Nat)`, and the surface language has
no `forall`: the rows above write them with `forall` to be read, not to be pasted.

A count that came through a tactic also has to say which path ran, because two of them are called
`rewrite` and they do not cost the same: `attempt`'s `rewrite` goes through `trans` and costs two
nodes, `subst_eq` plus `refl`, while a script's `rewrite` is `subst_eq` directly and costs one. A
number that says "rewrite, one step" without naming the path is not a number.

Every step count here is the count after unfolding, and the unfolding is not counted. `det` on
sixteen variables expands to 135,781, so these counts compare to each other and do not measure what a
definition costs.

The two rows that can be written as scripts, in the surface `kernel::run_script` takes - the one
entry the driver calls (`measure.rs:66`). Neither has been through it: the tree does not build, so
nothing here has run.

```
script 1
goal: forall xr. forall xi. xr*xr + 0*0 + xi*xi - (xr*xi + 0*xi + xi*0) = xr*xr + xi*xi - xr*xi
steps:
  intros
  identity
```

```
script 1
goal: forall a. forall b. forall N. (exists k. (a+b) + k = N) -> (exists t. (a*a + a*b + b*b) + t = N*N)
steps:
  intros
  obtain k
  exists a*b + k*((a+b)+k+(a+b))
  rewrite
  identity
```

One thing that bounds what they can report: `run_script` calls the kernel directly and records no
`Step`, so what comes back is `Thm::steps` and not `distinct_steps`. The distinct counter needs the
recorder wrappers, and they went with the trace, so the number this section can produce today is the
weaker of the two.

## 6. Needs `real`

| what | why it needs the reals | what the tree has instead |
| --- | --- | --- |
| `pi` | `pi` is transcendental, and every definition of it is a limit: a series, a product, a sup. The algebra in this tree is exact identities with no limits in it, so the door `pi` comes through is a *completion*, not a division | nothing, and no module to put it in: `ls crates/burhan/src \| grep -i real` returns nothing |
| the covering radius `1/sqrt(3)` | a real number, and `sqrt` is not in the tree | the integer form of the same fact: `sharp_bound_attained` is the equality case at `N = 3`, and `region_sharp` carries the constant as `3n <= N*N` |
| `cos 60 = 1/2` as a statement about angles | an angle in radians is a real | the integer identity the kernel can hold: `cosines_at_60` and `cosines_at_120`, over integer pairs |

The distinction that matters: the third column is not a weaker version of the first, it is the
same fact in the only language this kernel has. What is missing is the *translation*, and a
translation needs the reals.

## 7. Open questions, written as questions

These are questions and not results. Each is here because a reader of the index alone would not
know it is open.

**1. Is there a computational quantity at the inert prime that differs from the same quantity at
the ramified prime?** `2` is inert in `Z[w]`: `x^2 + x + 1` has no root mod 2, so the residue
field at 2 is `F4`. `3` is ramified: the discriminant is `-3`, and `3 = (1 + w)(1 - w^2)` is a
theorem above. Both are forced by the same relation and they behave differently at their primes.
**The question cannot be measured yet, because the quantity is not defined**, and the definition
is the work - `F4` is a field, so there is no division obstacle inside it.

**2. What would close `element_to_region`?** Three of the four rows in section 4 are its
premises. The open question is whether `element_norm_total` is really needed for the bridge, or
whether the conditional `norm_nat_zero` is enough at the coordinates the bridge uses. That is a
question about the proof, not about the tree, and this file does not answer it.

**3. Is `F4` in this work at all?** The claim that it is has no source in the tree: at
`20494a72`, `grep -in 'GF('`, `'residue field'`, `'finite field'` and `'F_4'` over
`crates/burhan` return nothing. The claim is not wrong, it is unsourced, and it stays a
question until a citation or a measurement arrives.

## 8. Where the numbers came from

- **283 theorems in 23 modules** at `20494a72`: `cargo xtask catalogue --module <m>` for each of
  the 23 modules, 283 `ROW` lines summed. The per-module counts in section 1 are the same lines
  grouped by their module field.
- **Every `Thm::occurrences` figure** is that column of the same output. A `-` in the table means
  the row is named but its figure was not read into this file, not that it is zero.
- **Every absence** carries its `grep` in the row it belongs to, run at `20494a72`.
- **The rows themselves** are in `docs/burhan-library.md`, which is rendered from the tree by
  `cargo xtask library --check`: that page carries the statement, the hypotheses, both counters
  and the place of every one of the 283. This file is the argument; that page is the index.
- **Nothing here is estimated.** A figure this file does not have is written as a `-` or as a
  question, never as a number.
