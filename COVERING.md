# The covering: state of the work, 19 December 2026

This file exists so the next person does not start from the beginning. It
records what is built, what is measured, what the statement actually is, and
the one piece that is not done.

The theorem this serves: for every `alpha` and every nonzero `beta` there is a
`q` with `3*N(alpha - q*beta) <= N(beta)`, in `Z[w]`, sharp at `1/3`.

## What is built, and what each piece costs

| entry | steps | what it is |
| --- | --- | --- |
| `corner_bound` | 211 | the pentagon `R`, from its three conditions, by four arms and three `le_total` calls |
| `corner_arm_a` / `b` / `c` / `d` | 244 / 722 / 244 / 674 | the four arms `corner_bound` cites |
| `edge_transfer` | 169 | the three region conditions moved to the rotated coordinates, once |
| `edge_branch_b` | 95 | one region: transfer then `corner_bound` |
| `edge_branch_d` | 97 | the far corner, same shape plus one hypothesis `x + q = y` |

`R = {2a <= b+N, 2b <= a+N, a+b <= N}`, a pentagon with vertices `(0,0)`,
`(N/2,0)`, `(2N/3,N/3)`, `(N/3,2N/3)`, `(0,N/2)`.

The covering of `R` itself is **done**: it is `corner_bound`, and the four arms
and the three `le_total` calls are inside its 211.

**Branch A costs nothing.** It is `corner_bound` cited directly, with the
region conditions already in hand.

**Branch C costs nothing.** Its goal is `edge_branch_b`'s statement
alpha-renamed: `forall x y N e a c. (x+e=N) -> (2y+a=x) -> (N+y+c=2x) -> ...`
is the same statement with `p` renamed `x` and `q` renamed `y`, so `all_elim`
at `(y,x)` instantiates it. This is the reason the branch statement was written
with bound variables and not with fixed names. A statement written in `x` and
`y` would have cost a second 95.

So the machinery is `169 + 95 + 97 = 361`, and it covers three of the four
regions, not four.

## The regions, and where each one sends a point

For a point `(x,y)` of the square `[0,N]^2`:

| region | conditions | the point it names |
| --- | --- | --- |
| A | `x+y <= N`, `2x <= y+N`, `2y <= x+N` | `(x, y)` |
| B | `2y <= x`, `N+y <= 2x` | `(N+y-x, N-x)` |
| C | `2x <= y`, `N+x <= 2y` | `(N+x-y, N-y)` |
| D | `x+y >= N`, `2x >= y`, `2y >= x` | `(N-x, N-y)` |

Checked by enumeration, `N` from 1 to 40, every integer point of `[0,N]^2`:

    points in no region:                              0
    points whose image is outside R:                  0
    images that violate corner_bound's conclusion:    0

That check is a check on the statement, never the reason it is true.

## The statement of the covering, and one that is wrong

Wrong, and it was written down and reported before it was checked:

    forall x y N. (x <= N) -> (y <= N) -> exists m. exists n. 3*(m*m+n*n) <= N*N + 3*(m*n)

It is vacuous. Take `m = n = 0`: `0 <= N*N` holds, so the statement is provable
without using `x` or `y` at all, and says nothing about the covering. Anything
built on it proves an empty thing and counts it as progress.

Right, with the witnesses bound to the point:

    forall x y N. (x <= N) -> (y <= N) ->
      exists m. exists n. <the equations that tie m and n to x, y, N>
        /\ 3*(m*m + n*n) <= N*N + 3*(m*n)

and the equations are exactly the witness relations in the table above: `m` and
`n` are `(x,y)` in region A, `(N+y-x, N-x)` in B, `(N+x-y, N-y)` in C and
`(N-x, N-y)` in D. Without them the statement has no content; with them the
regions are the proof.

`3*N(r) <= N*N` with `r = (x-N, y)` is **not** the goal. It is false on the
square: at `(0,N)` it reads `9 <= 1`. That is not a hole in the covering. The
covering does not hold the bound fixed at the point; it names a different
neighbour, and the bound holds there. The witness is the content.

## The rotation route, and where it stops

`rotation_norm` (3 steps) says the norm is preserved under `z -> w*z`. The
tempting conclusion is that regions B, C and D are `R` rotated and need no
transfer at all. The bound does transfer: `N(w^-1 r) = N(r)` and
`N(w^-1 alpha) = N(alpha)`.

What does not transfer is `q`. With `r = beta - q*alpha`, rotating the residue
alone gives `w^-1 r = w^-1 beta - w^-1 (q*alpha)`, which is a residue of the
same shape only if `alpha` rotates too, that is only if `q` moves with it. So
the rotation is a **WLOG on the whole problem** `(beta, alpha)`, not a step
inside the covering with `q` held fixed. That is still legitimate, because the
theorem quantifies over every `alpha`, and it is cheap. But it does not remove
the work: something still has to decide which sector the point is in, which is
a split on the signs and orders of its coordinates, and that decision is the
cost, not the rotation.

## What is not done

**The case split.** It is the one number nobody has measured. It is a split
over the four regions, decided by comparisons (`le_total`, entry 956), with
`corner_bound` cited in each branch and the branch's witnesses produced there.
The far corner needs its order decided too: `edge_branch_d` assumes
`x + q = y`, so when `x > y` it is the same statement with `x` and `y`
exchanged, which means region D is used twice.

The precedent for the split's cost is `corner_bound` itself: three `le_total`
calls and four arm citations come to 211, arms included.

Total to expect for the covering: `361` plus the split, with the pentagon's own
211 already inside `corner_bound` and not to be counted twice.

## Landed

`054e3e25` branch D, `a0cc6f6f` the CONTRIBUTING rule, both on `61282e3c`.
191 entries, 211 probe rows, 130 tests, `cargo xtask probes --check` agreeing.
