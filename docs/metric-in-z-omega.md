# The metric thread in `Z[omega]`: what the tree proves, and what it does not

Its facts are carried in the one library page, `docs/burhan-library.md`, section *The metric thread in `Z[omega]`*. The long form stays here.

One sentence holds the thread: `N(a + b*w) = a^2 - ab + b^2` is a quadratic form,
its polarisation is a bilinear form `B`, the determinant `W` sits beside it, and
`B^2 + 3*W^2 = 4*N(u)*N(v)` ties the three together. This records where each
piece stands in this tree: what is a theorem with a step count, what is arithmetic
checked outside the kernel, and what is not here at all. Every number carries its
kind - **measured** with the command that printed it, **checked** by enumeration
over the domain named beside it, or **recorded** where it already lives in the
tree.

Base `189d77c`. A number below is a number on that tree.

## 1. The form and its matrix

In the basis `{1, w}`, with `u = (a, b)`:

    N(u) = u^T G u,    G = [[1, -1/2], [-1/2, 1]]

`G` is the Gram matrix of `Re(x * conj(y))` read at the two basis vectors:
`<1,1> = 1` and `<w,w> = 1`, and `<1,w> = -1/2` follows from
`|1 - w|^2 = 3 = 1 - 2<1,w> + 1`. The `-1/2` is why `N` carries a subtraction, and
why `eisenstein.rs` writes the form as `(a - b)^2 + ab` over the naturals, where
there is no `-`.

**checked** `u^T G u = a^2 - ab + b^2` for every `a, b` in `[-8, 8]`: 289 pairs,
0 disagreements.

## 2. `B` and `W`

    B(u,v) = N(u+v) - N(u) - N(v) = 2ac - ad - bc + 2bd = 2 * u^T G v
    W(u,v) = ad - bc = det[u v]

**checked** the three forms of `B` agree with each other and with `2 u^T G v`, and
`W` is the determinant of the two columns, over `a, b, c, d` in `[-8, 8]`:
83,521 tuples, 0 disagreements.

`W` is the exterior square: for two vectors in the two-generator exterior algebra,
the `e_12` coordinate of their product is `x_1*y_2 - x_2*y_1`. That is the
product table's own arithmetic and not a theorem of this tree - see section 9.

## 3. The identity, and the two trigonometric readings

    B^2 + 3*W^2 = 4*N(u)*N(v)                        checked, 83,521 tuples

Divide by `4*N(u)*N(v)`, which is positive when both norms are:

    cos(t) = B / (2*sqrt(N(u)*N(v)))     sin(t) = sqrt(3)*|W| / (2*sqrt(N(u)*N(v)))

and the identity reads `cos^2 + sin^2 = 1` - **checked** on 20,000 random pairs
with both norms nonzero, `|cos^2 + sin^2 - 1| < 1e-12`.

The `3` is the unit cell. The parallelogram on `u` and `v` has area
`|W| * |det(1, w)|`, and `det(1, w) = sin 120 = sqrt(3)/2` - **checked** - so
`area = |W| * sqrt(3)/2` and `sin(t) = area / (|u||v|)`. The `sqrt(3)` is twice
the unit cell's area and `3` is its square.

## 4. What the tree has: Brahmagupta, one substitution away

The tree does not have `B^2 + 3*W^2 = 4*N(u)*N(v)`. What it has is the closed
Brahmagupta identity, `brahma`:

    (a^2 + 3b^2)(c^2 + 3d^2) + 6abcd = (ac)^2 + 9(bd)^2 + 3(ad + bc)^2

**measured** `cargo xtask catalogue --module eisenstein` on `189d77c`: `brahma`
21,074 kernel steps. Its two halves carry the two sides to one five-term form,
`brahma_left_norm` 6,709 and `brahma_right_norm` 11,687; together 18,396 of the
21,074, which is 87.3%, and the other 2,678 is the rest of the proof - the two
nests, the match, and the three `sym`s. So a reader who wants to know where the
cost sits should read those two numbers and not the total.

The route from `brahma` to the metric identity is arithmetic and short. `4*N` is
the `Z[sqrt(-3)]` norm at a shifted pair:

    4*N(a, b) = (2a - b)^2 + 3b^2                    checked, 289 pairs

so at `(A, B, C, D) = (2a - b, b, 2c - d, -d)` Brahmagupta's two factors are
`4*N(u)` and `4*N(v)`, and its right side is

    A*C - 3*B*D = 2*B(u,v)     A*D + B*C = -2*W(u,v)   checked, 83,521 tuples

so the product law reads `16*N(u)N(v) = 4*B^2 + 12*W^2`. The factor four is the
index-two relation `eisenstein.rs` already records: `Z[sqrt(-3)]` contains `Z[w]`
at index two, so the norm is multiplied by four and no change of basis removes it.

**Not in the tree:** that substitution and the statement it gives. Nothing here
states `B^2 + 3*W^2 = 4*N(u)*N(v)` as a theorem, and no module defines `B` or `W`.

## 5. Area and volume against perimeter

- area `= |W| * sqrt(3)/2`: `W` is a polynomial in the coordinates and
  `sqrt(3)/2` is a constant, so the comparison stays polynomial.
- volume, the determinant `W` in the two-dimensional case and the same number in
  general: a polynomial.
- the angle itself is not needed: `B^2 + 3*W^2` carries `cos^2 + sin^2` without
  naming either.
- perimeter `= sum of sqrt(N(e_i))`: a sum of square roots. Not a polynomial in
  the coordinates, and not a term this kernel has - a term is `0`, `+`, `*` over
  variables, and `trig.rs`'s header says the same of angles, sines and roots.

The rule that follows: the kernel takes anything polynomial in the coordinates. A
root or an arctan is not a harder statement of the same kind, it is a different
one, and its honest place is outside the kernel.

## 6. Pythagoras

    B(u,v) = 0  implies  N(u+v) = N(u) + N(v)          checked, 83,521 tuples

It is the polarisation with one term zero: `N(u+v) - N(u) - N(v) = B = 0`. It is
not a theorem in this tree; section 9.

## 7. Angles: two of them, and what adding means

The tree's angles are `w` at 120 degrees and `1 + w` at 60, and they are the only
two. **measured** `cargo xtask catalogue --module trig` on `189d77c`:
`cosines_at_120` 108 kernel steps, `cosines_at_60` 293. Both regroup a sum; neither
searches.

The six units `1, -1, w, -w, w^2, -w^2` sit at multiples of 60 degrees - **checked**,
each unit's angle is `k*60` degrees for one of `k = 0..5` - and all six have norm
1. Adding angles is multiplication, and its algebraic form is the multiplicativity
of the norm:

    N(u*v) = N(u) * N(v)                             checked, 83,521 tuples
    arg(u*v) = arg(u) + arg(v)                       checked, 5,000 random pairs

The general law of cosines is **not** in the tree. `trig.rs`'s header records what
it cost while it was: 189,834 kernel steps for one search, and it went with `ring`
on 13 December. That number is **recorded** there and is not re-measured here.

## 8. The two constants

`3/4`, from the nine cases. `|a|, |b| <= 1/2` gives `a^2 - ab + b^2 <= 1/4 + 1/4 + 1/4`:
**checked** over `(a, b)` in `{-1/2, 0, 1/2}`, nine cases, the values are `0`,
`1/4` and `3/4`, and the maximum is `3/4`.

In the tree, as naturals with no division:

    four_norm_le:          (v+v) <= N, (v+k)+(v+k) <= N   |-  4*(k*k + (v+k)*v) <= 3*(N*N)
    four_norm_lt_square:   4*n <= 3*(N*N), 1 <= N          |-  S(n) <= N*N

**measured** `cargo xtask catalogue --module eisenstein` on `189d77c`: 10,284 and
1,983 kernel steps for the two registered statements. The bodies are 10,282 and
1,981; the two `imp_intro`s that put the hypotheses in front cost one step each.

`1/3`, the acute one, from the covering radius. The hexagonal lattice's covering
radius is `1/sqrt(3)`, so the largest squared distance from a point of the plane to
the nearest lattice point is `1/3`, attained at `(2 + w)/3`:

    N(2/3, 1/3) = 4/9 - 2/9 + 1/9 = 1/3                checked, exactly
    checked, 200,000 random points: largest squared distance 0.33263, under 1/3

Whose number it is: Dirichlet (1842), as Proposition 4.2 of Lemmermeyer's survey reads
at `m = 3`; the Euclidean algorithm it belongs to is Gauss's and Cauchy's (1847), and
the fact that no planar lattice covers the plane more thinly is Kershner's (1939). The
`1/3` is textbook and the derivation of it is what this tree adds.

So the sharp constant in `N(r) <= c*N(beta)` is `1/3`, and `3/4` is what the nine
integer cases give - true, and not sharp. For the division, any `c < 1` is enough:
`N(r) <= c*N(beta) < N(beta)` whenever `N(beta) > 0`, which is the descent the
Euclidean algorithm needs. **Not in the tree:** the `1/3` statement, and the
division in `Z[w]` itself - `divmod.rs` is over the naturals, so a division here is
a new theorem over `zorder` and not a reuse.

One arithmetic coincidence worth writing down rather than leaving to be noticed:
`(sqrt(3)/2)^2 = 3/4`, so the constant the nine cases give is the square of the
unit cell's area.

## 9. What is not in the tree

- No module defines `B` or `W`. There is no polarisation, parallelogram, symmetry,
  antisymmetry or Pythagoras theorem.
- `B^2 + 3*W^2 = 4*N(u)*N(v)` is stated nowhere, in either basis.
- `top_coefficient_is_the_determinant`: `grassmann.rs`'s module doc names it
  (lines 17-25) and the module on this base registers five theorems, and this is
  not one of them. The `e_12` coordinate of a product of two vectors
  is the two-by-two determinant by the table's own arithmetic; the theorem that
  says so is not in the file on this tree.
- No root, no arctan, no perimeter, no `1/3`, no division in `Z[w]`.
- The general law of cosines: 189,834 steps by search, gone with `ring`.

## 10. The numbers

| number | what it is | kind | command or place |
|---|---|---|---|
| 21,074 | `brahma`, the closed Brahmagupta identity, at variables | measured | `cargo xtask catalogue --module eisenstein` |
| 6,709 | `brahma_left_norm` | measured | same |
| 11,687 | `brahma_right_norm` | measured | same |
| 87.3% | 18,396 of 21,074: the two sides carried on their own | measured | the three rows above, added |
| 10,284 | `four_norm_le`, the registered statement | measured | same |
| 1,983 | `four_norm_lt_square`, the registered statement | measured | same |
| 108 / 293 | `cosines_at_120` / `cosines_at_60` | measured | `cargo xtask catalogue --module trig` |
| 173 / 1,034,673 | theorems / kernel steps in the whole library | recorded | `gates/catalogue.tsv`, the `all` row |
| 189,834 | the general law of cosines, by search | recorded | `trig.rs`, module header |
| 3/4 | the bound the nine integer cases give | checked | enumeration, 9 cases |
| 1/3 | the covering radius squared of the hexagonal lattice | checked | exact at `(2 + w)/3`; 200,000-point sample |

Every equality in this document that is neither measured nor recorded is
arithmetic: it was checked over the domain named beside it and it is not a theorem
of this tree. A number without its kind is not a number.
