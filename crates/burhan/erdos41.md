# Erdős 41, the h = 3 case, as a statement in burhan

`erdos41.script` is the statement and nothing else. It is **not a proof**: the run ends with
the goal open, which is the check that the goal elaborates and type-checks in the kernel. A
proof would be a `library.proofs` entry; this is the problem written down where the tree can
see it.

## The statement

```
forall f. (forall n. exists w. Lt(f n, f(S n), w)) ->
  forall k. forall m0. exists m. exists w.
    Le(m0, m) /\ Lt(mul(mul(mul(m, m), m), mul(mul(k, k), k)), f(S(m)), w)
```

`f` enumerates the set: `f(m)` is its m-th element, strictly increasing. The counting
function is not written and is not needed. `c(N) >= m` is `f(m) <= N`, and the condition
`c(N)^3 * k^3 < N` becomes `m^3 * k^3 < f(m+1)`, which is why the statement quantifies over
`m` and asks for `f(m+1)` to be large rather than for a count to be small.

## Two things a reader needs before writing anything else

1. **`Lt(a, b, k)` takes three parameters, and the third is the witness** (`defs.rs:847`):
   it is the equation `S a + k = b`. A strict inequality is written with its proof, not with
   a symbol, so `f(m+1) > m^3 k^3` appears as `Lt(m^3 k^3, f(S m), w)` with `w` bound by an
   `exists`. `Le(a, b)` takes two.

2. **This is h = 3.** The round brief states that Erdős proved h = 2, that the even cases
   are known, and that Nash proved h = 4; **none of that is verified here** and it should be
   checked against a source before it is cited anywhere. What is verified here is that the
   statement above elaborates in this kernel with no extension to the language.

## What the language did and did not allow

- `forall f. ...` with `f` applied in a **term** position: allowed. `forall f. f(0) = f(0)`
  closes in 2 kernel steps.
- `forall P. P(0) -> P(0)`: refused, "`P(0)` is applied in a proposition position, and the
  only name that can be is a proposition-valued definition". A predicate cannot be a bound
  variable; a function can. That is why the statement is about the enumeration and not
  about the set.
- `induction` works on the goal's outermost `forall` and nowhere else: after `intro n`,
  `induction` refuses with "the goal is not a universal, so there is no variable to induct
  on". Inducting on a variable already in the frame takes a `have` of the general statement
  plus an `all_elim`, measured at five extra steps and 17 kernel steps for a one-hypothesis
  body.
