# The triangle route, measured: three cases against six regions

Its facts are carried in the one library page, `docs/burhan-library.md`, section *The routes, measured against each other*. The long form stays here.

The claim: for `alpha, beta` in `Z[omega]` with `beta != 0` there is a `q` with
`3*N(alpha - q*beta) <= N(beta)`. The route this document measures is the
geometric one - reduce into the fundamental triangle with vertices `0`, `beta`,
`beta*omega`, then take the nearest of the three vertices - against the route in
the tree, which splits the hexagonal cell into six regions.

Every number is a kernel step count printed by

    cargo test -p burhan --lib triangle --offline -- --nocapture

on `331d39a` + `lane/burhan-triangle-third`. The column named *occurrences* is
`Thm::occurrences()`, the same column `crates/burhan/src/catalogue.rs:133`
writes into `gates/catalogue.tsv`; the tree's 35,022, 35,570, 70,454 and 6,100
are that column, so the comparison below uses it. *Distinct* is `Thm::steps()`,
which counts a shared premise once, and is printed beside it because the two are
different measurements of the same derivation.

## 1. The identity

`4*N(x, y) = (2x - y)^2 + 3*y^2` is `four_norm` at `v = y`, `k = x - y`:
`four_norm` states `4*(k*k + (v+k)*v) = ((v+k)+v)*((v+k)+v) + 3*(k*k)`, and at
`x = v + k`, `y = k` the left side is `4*(y*y + x*(x - y))` - which is `4*N(x, y)`
because `y*y + x*(x-y) = x*x - x*y + y*y` - and the right side is `(2x-y)^2 + 3*y^2`
because `(v+k) + v = 2x - y`. Nothing is subtracted, no root appears, and the
identity is already in the tree; `four_norm_two_x_minus_y` is that call with its
two binders.

| what | occurrences | distinct |
|---|---|---|
| `four_norm` (catalogue row, at variables) | 6,084 | - |
| `four_norm_two_x_minus_y` (this file, `+2` for the binders) | 6,086 | 511 |

So the identity costs 6,084 and every region chain below pays it once. It is the
cheapest thing in the argument by a factor of six, which is worth saying plainly:
the reason the argument stays in the integers is not what makes it expensive.

## 2. The three cases

The triangle is `a + b <= N`; the point is `a + b*w`; `N` is the bound and `n` the
numerator of its norm over `N*N`. The three corners, and the chain each one lands
on:

| case | corner condition | the difference's form | chain | occurrences | distinct |
|---|---|---|---|---|---|
| nearest `0` | `2a <= b+N` and `2b <= a+N` | `kd*kd + a*b` (same sign) | `region_same` | 70,454 | 55,491 |
| nearest `beta` | `b+N <= 2a` | `d*d + d*b + b*b` at `d = N-a` (mixed) | `region_mixed` | 42,529 | 29,420 |
| nearest `beta*omega` | `a+N <= 2b` | `e*e + e*a + a*a` at `e = N-b` (mixed) | `region_mixed` | 42,441 | 29,414 |

`case_zero` is `region_same` verbatim - same hypotheses, same statement, same
70,454 - because the nearest-`0` corner of the triangle is the same-sign corner of
the square and `region_same` is already stated without an order on the pair.

The two mixed cases are `region_mixed` plus the two inequalities the triangle does
not hand over: `2d + b <= N` and `d + 2b <= N` (and the mirror). `2d + b <= N` is
the corner with `2d` added to both sides and the two `N`s cancelled; `d + 2b <= N`
is that plus `b <= d`, which the triangle gives as `a + b <= N` read against
`d + a = N`. Those cost 6,959 and 6,871 steps, and they are the whole difference
between `region_mixed`'s 35,570 and the 42,529 / 42,441 above.

## 3. The split

`triangle_split` is the two comparisons, each a use of the total order, each side
read as an inequality at the witness the existential names: `(2a <= b+N and
2b <= a+N) or (b+N <= 2a) or (a+N <= 2b)`. It costs **389 occurrences** (383
distinct). The first comparison decides `0` against `beta`; if the point is nearer
`0`, the second decides `0` against `beta*omega`; if it is nearer `beta`, the
second is never read. There is no empty leaf to close, because the split asks for
`2a >= b+N` before it asks anything else.

## 4. The total, and what it is compared against

| route | pieces | occurrences |
|---|---|---|
| triangle, three cases | 70,454 + 42,529 + 42,441 | 155,424 |
| triangle, with its split | + 389 | 155,813 |
| triangle, with the fold | + 1,915 | **157,728** |
| square, four corners, one chain each | 70,454 + 42,529 + 42,441 + 70,454 | 225,878 |
| square, with its selection | + 6,100 | 231,978 |
| six times `region_sharp` | 6 x 35,022 | 210,132 |

The baseline the route was proposed against, 6 x 35,022 = 210,132, is not what the
tree pays, but it is closer than it looks: 210,132 is a 1% underestimate of the
four-corner total 212,048 that the same three chains give when the mixed corner is
counted at 35,570 without its entry, and it is within 8% of the 225,878 above.
What the tree does not have is an assembled number: `docs/sharp-third-assembly.md`
marks the corner-to-region wiring as unwritten (⬜ ربط الركن بالـregion), so the
square's rows in this table are arithmetic over the tree's measured pieces, not a
measurement of one theorem, and the triangle's rows are measured. The two square
rows are the same chains the triangle uses, at the same costs, so the comparison
between them is like for like even though only one side is a single measurement.

## 5. Where the 68,150 goes

The triangle's three cases plus the fold are cheaper than the square's four corners
by **68,150 occurrences** (74,250 with `selection`), and the geometry is not the
reason. Three facts, in the
order they matter:

1. **The corner the triangle removes is a full same-sign chain.** The square's
   four corners are `0`, `beta`, `beta*omega` and `beta + beta*omega`. The last
   one is the point `(N, N)`, its difference is `(-(N-A), -(N-B))` - both signs
   the same - so its norm is `kd*kd + a*b` and it needs `region_same` at the
   reflected pair: 70,454, the most expensive piece in the route. `a + b <= N`
   is exactly the statement that this corner is not needed, and dropping it is
   the whole of the saving. The count is 4 corners to 3, not 6 regions to 3.
2. **The mixed corners cost the same in both routes.** `region_mixed` is stated
   at `(p, q)` with `(2p+q)+k = N` and `p+2q <= N`; a corner's conditions are in
   `(A, B)`, so both routes move from one to the other and both pay the
   cancellation through `d + a = N` - 6,959 in the measured `case_beta`, 6,871 in
   `case_omega`. `selection`'s 6,100 buys the four corners' *disjunctions*, not
   the change of variables, so it does not remove this cost for the square
   either. The two routes are 88 steps apart on the two mixed corners, which is
   the mirror.
3. **The nearest-`0` case is one case in neither route.** Its norm has a
   subtraction in it, so it is carried as `kd*kd + a*b` with a distance witness,
   and which coordinate is larger is a disjunction the chain splits:
   `region_same` is two `region_sharp` chains (70,044) plus 410. The geometry does
   not see this split and the triangle does not remove it. This is why the
   triangle's three cases cost 155,424 and not 3 x 35,022 = 105,066: the two
   mixed corners pay 7,000 each to enter, and the same-sign corner pays a second
   chain. Three geometric cases are four chains.

## 6. The reduction step: the fold, built

The three-case count leaves out the fold, so it was built rather than costed.
It takes the far corner of the
square - `x + a = N`, `y + b = N`, `N + kt = a + b`, `b + j = 2a`, `a + i = 2b` -
and proves the three hypotheses the nearest-`0` case needs at `(x, y) = (N-a, N-b)`:
`(x+y) + kt = N`, `2x + j = y + N`, and `2y + i = x + N`.

It costs **1,915 occurrences** (619 distinct). Three chains, each of them "add the
thing that makes both sides the same, then cancel":

- `(x+y) + kt = N` from `((x+y)+kt) + N = (x+a) + (y+b) = N + N`;
- `2x + j = y + N` from `(2x+j) + b = 2x + (j+b) = 2x + 2a = 2*(x+a) = N+N` and
  `(y+N) + b = y + (b+N) = (y+b) + N = N+N`;
- the mirror, from `a + i = 2b`.

**What this settles.** The fold is a lattice translation - moving the point by
`beta + beta*omega` - and nothing else. It changes `q`, so it does not change the
difference; the difference it produces is `(a-N, b-N) = -(x, y)`, and `x + y <= N`
follows from `N <= a+b`, which is the corner the point came from. So the far
corner's points land on the near same-sign corner of the triangle, and the *same*
`region_same` instance covers them. That is the difference between the two routes,
and it is 1,915 steps, not a unit action.

What the fold does **not** include, and should be said in the same breath: the norm
identity. `N(a-N, b-N) = x*x - x*y + y*y` is the sign flip, and it is a hypothesis
in every case function here, as the norm equation is in every region chain in the
tree. Stated on the signed pair of the norm it is 3,287 steps in the tree's own
test. So the fold as a whole is 1,915 + at most 3,287, and
the second number is one the route shares with any other way of writing the far
corner.

## 7. What is measured, and what is not

Measured here, on this branch, by the command at the top: the identity (6,086),
the three cases (70,454 / 42,529 / 42,441), the split (389), and the fold
(1,915). The five unit actions quoted in section 6 are the tree's own tests, not
this branch's.

Arithmetic over the tree's measured pieces, not measured as one theorem: the
square's four-corner total (225,878) and its total with `selection` (231,978).
The pieces are the same chains at the same costs, but no single theorem in the
tree has that cost, because the corner-to-region wiring is unwritten.

Not measured here: the assembled total of either route. Both pay the bridge from
`3*n <= N*N` to `3*N(r) <= N(beta)` and the `sharp_step` that turns it into
`exists k. 3*N(r) + k = N(beta)` - `sharp_step` is 8,563 in the assembly table -
and neither is included above, because it is common to both and adds nothing to
the comparison.

The three case functions are not registered in the catalogue: they are measured
on a lane branch and no `derived()` list carries them, so `gates/catalogue.tsv`
has no row for them. A number here is a number on this branch and on no other.

## 8. The bridge to the remainder's coordinates: measured, and dropped

The one piece section 7 leaves unmeasured is the bridge from `3*n <= N*N` to
`3*N(r) <= N(beta)`. It was written three ways on `c394e0e1` and measured:

| what | result |
|---|---|
| the whole statement: the two `DivMod` premises, the three region conditions, the bound | 15 steps / 9 aux |
| the same without the two `DivMod` premises | 13 steps / 9 aux |
| the same without the region conditions | refuses |

The two `DivMod` rows cost exactly two steps, one `imp_intro` each, and prove
nothing: `imp_intro` discharges a premise the proof never reads (`bad849c5`), so a
premise that moves no count is shape, not content. The region conditions are the
opposite. With them gone the run refuses, `corner_region` needing
`exists k. 2*r1 + k = r2 + N` as a premise no hypothesis states, and that is the
condition the corner actually consumes. So the sharp 1/3 bound rests on
`corner_region` alone, and the obstruction in this direction was ordering rather
than strength: the quotients `cx` and `cy` are not needed to state the bound, and
`A - N*cx` is not a term of this kernel.

Nothing is registered for the bridge, and no statement whose premises cost two
steps and prove nothing enters the tree. The honest bridge would write the
quotients as a shift and show the two rows doing work; until a run does that, this
paragraph is the reason not to start it.
