# Erdős 41, the h = 3 case, as a statement in burhan

`erdos41.script` is the statement and nothing else. It is **not a proof**: the run ends with
the goal open, which is the check that the goal elaborates and type-checks in the kernel. A
proof would be a `library.proofs` entry; this is the problem written down where the tree can
see it.

## The source

The problem, as published: <https://www.erdosproblems.com/41>, "$500, open":

> Let A ⊂ ℕ be an infinite set such that the triple sums a+b+c are all distinct for
> a, b, c ∈ A (aside from the trivial coincidences). Is it true that
> liminf |A ∩ {1,…,N}| / N^(1/3) = 0?

The statement below was written to match the Lean formulation in
<https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/41.lean>:

```
∀ (A : Set ℕ), Erdos41.NtupleCondition A 3 → A.Infinite →
  Filter.liminf (fun N => (A ∩ Set.Icc 1 N).ncard / N ^ (1/3)) Filter.atTop = 0
```

Three details came from that comparison and are in the script:

1. `Icc 1 N` starts at 1, so no element of the set is 0. The hypothesis
   `forall n. exists w. Lt(0, f(S(n)), w)` says every `f(m)` is at least 1.
2. The enumeration is 1-indexed, so `f(1)` is the least element and `c(N) >= m` is
   `f(m) <= N`.
3. "Aside from the trivial coincidences" is the multiset condition: the ordered triple
   `i <= j <= k` determines the multiset, which is the `NtupleCondition` of the Lean file.

## The statement

```
forall f. (forall n. exists w. Lt(0, f(S(n)), w)) ->        -- every element is at least 1
  (forall n. exists w. Lt(f(n), f(S(n)), w)) ->             -- f is strictly increasing
    forall k. forall m0. exists m. exists w.
      Le(m0, m) /\ Lt(mul(mul(mul(m, m), m), mul(mul(k, k), k)), f(S(m)), w)
```

`f` enumerates the set: `f(m)` is its m-th element. The counting function is never written
and is not needed. `c(N) >= m` is `f(m) <= N`, and `c(N)^3 k^3 < N` becomes
`m^3 k^3 < f(m+1)`, which is why the statement quantifies over `m` and asks for `f(m+1)` to
be large rather than for a count to be small. `liminf = 0` is the `forall k, forall m0,
exists m >= m0` form: however far out you go, another `m` satisfies the bound. It is not
`forall k. exists m. forall m' > m`, which would be the limit and a stronger statement than
the open problem.

## Two things a reader needs before writing anything else

1. **`Lt(a, b, k)` takes three parameters, and the third is the witness** (`defs.rs:847`):
   it is the equation `S a + k = b`. A strict inequality is written with its proof, not with
   a symbol, so `f(m+1) > m^3 k^3` appears as `Lt(m^3 k^3, f(S m), w)` with `w` bound by an
   `exists`. `Le(a, b)` takes two.

2. **This is h = 3.** The brief for this round says the even cases are known and the odd ones
   are not; no attribution for those cases is recorded here, because none was checked
   against a source. Check one before citing any name.

## What the language did and did not allow

- `forall f. ...` with `f` applied in a **term** position: allowed. `forall f. f(0) = f(0)`
  closes in 2 kernel steps.
- `forall P. P(0) -> P(0)`: refused, "`P(0)` is applied in a proposition position, and the
  only name that can be is a proposition-valued definition". A predicate cannot be a bound
  variable; a function can. That is why the statement is about the enumeration and not
  about the set.
- `induction` works on the goal's outermost `forall`. After `intro n` a bare `induction`
  refuses with "the goal is not a universal, so there is no variable to induct on", and that
  refusal is still the one this tree gives. A variable that is in the frame takes
  `induction on n`, which this tree gained in the same pull request that added this file;
  before that word existed the route was a `have` of the general statement plus an
  `all_elim`, and with one hypothesis in the frame that cost five extra steps and 17 kernel
  steps - and with a body that mentions the frame's variables the `have` re-generalises them
  and the induction no longer lands on the body.
