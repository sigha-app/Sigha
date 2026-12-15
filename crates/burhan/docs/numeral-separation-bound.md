# Distinguishing two numerals: a constant floor, and the gap never appears

Its facts are carried in the one library page, `docs/burhan-library.md`, section *The routes, measured against each other*. The long form stays here.

A theorem about our calculus, proved in the meta-language. It is **not** a
theorem in the calculus, it adds nothing to the catalogue, and it must not be
read as one.

**Said plainly: there is no interesting lower bound here.** The floor is a
constant, 3 rule applications, at every gap; the part that varies is the upper
bound. Nothing in this document bounds a derivation from below by the distance
between the numerals, and the earlier `|m - n|` claim is withdrawn.

## What this document replaces

The class I was asked to bound was: every derivation of `S^m(0) != S^n(0)` with
`m != n` has at least `|m - n|` rule applications. **That bound does not exist,
in either numeral encoding, and the measurements below show it failing.** What
does exist is a constant upper bound and a constant lower bound, and the gap
between the two numerals has nothing to do with either.

## The two encodings

The kernel writes a numeral two ways, and they cost differently:

- `Expr::Lit(m)` — the kernel's own numeral constant. `lit_ne` (`kernel.rs:864`)
  refutes `Lit m = Lit n` for any `m != n` in **one** rule application. Its own
  doc says it is arithmetic, not logic, and that it cannot refute `1 = 2` when
  the numerals are written `S(_)`.
- `Expr::Succ`-built — `S(S(...(0)))`. `lit_ne` does not match these. The rules
  that consume them are `succ_inj` (peels one `S` per side) and `succ_ne_zero`
  (refutes `S(a) = 0` **at any depth**, because it matches `Succ(_)` and does
  not look inside).

## The measurement

Both routes build `S^m(0) != S^n(0)` the same way — assume the equation, refute
it, discharge the assumption — and differ only in the refutation:

| gap `m-n` | `Lit` route, steps | `Succ` route, steps |
|---|---|---|
| 1 (1 vs 0) | 3 | 3 |
| 2 (2 vs 0) | 3 | 3 |
| 3 (3 vs 0) | 3 | 3 |
| 4 (4 vs 0) | 3 | 3 |
| 5 (5 vs 0) | 3 | 3 |
| 8 (8 vs 0) | 3 | 3 |
| 12 (12 vs 0) | 3 | 3 |
| 1 (2 vs 1) | 3 | 4 |
| 2 (5 vs 3) | 3 | 6 |
| 5 (9 vs 4) | 3 | 7 |

Counter: `Thm::steps()`, rule applications in one derivation. Measured by
running both constructions on `8724c9f2c8` (`cargo run -p burhan --example sep
--release`, an example file that is not in the tree); the numbers are the
kernel's own, not hand counts. The same run on `71d43c3792`, the earlier branch,
gives the same ten numbers.

Reading the table:

- **`Lit` numerals: 3 steps at every gap.** The bound `|m - n|` is false from
  gap 4 up, and the rule that breaks it is `lit_ne`.
- **`Succ` numerals: 3 steps whenever one side is `0`**, at any depth, because
  `succ_ne_zero` refutes `S^m(0) = 0` in one step without looking inside the
  numeral. The `|m - n|` bound is false here too, from gap 4 up.
- **`Succ` numerals, both sides nonzero: `3 + min(m, n)`.** The cost tracks the
  *smaller* numeral, because that is how many successors the peeling can strip
  before the smaller side reaches `0`. It does not track the gap at all: `9 vs 4`
  (gap 5) costs 7, and `40 vs 0` (gap 40) costs 3.

One line for why the gap never appears, and it is a fact about the kernel rather
than about numerals: `succ_ne_zero` matches `Succ(_) = Lit 0` without looking
inside the numeral, so depth is free at that rule, and `succ_inj` charges per
successor peeled from the *smaller* side, not per unit of distance.

## The statement that survives

For numerals `m != n`, in either encoding:

> every derivation of `S^m(0) != S^n(0)` has at least 3 rule applications, and
> one exists with at most `3 + min(m, n)` (and exactly 3 in the `Lit` encoding).

Lower bound, by hand, and the three applications are named because a reader
counting them should not have to infer one: `assume` the equation, apply the
refuting rule to it, and `imp_intro` to discharge the assumption. That is three.

Why there cannot be fewer: the conclusion is an implication `Eq -> False`, and
its only introduction is `imp_intro`, so one application is that rule; below it
there must be a derivation of `False`, and `False` is concluded only by a rule
that refutes an equation, so a second; and that rule needs an equation it did
not build from nothing, which at the bottom is the assumption, so a third. No
gap enters the argument.

Upper bound: the table, and the construction that produced it.

## What is machine-checked and what is not

- **Checked:** the table. Both constructions run against the kernel, and the
  numbers are `steps()` on the real derivations. A change to `lit_ne`,
  `succ_inj` or `succ_ne_zero` would move them.
- **Not checked:** the lower bound of 3. It is a hand argument over the rule
  set: it claims that `imp_intro` is the only way to a `Imp`, that `False` comes
  only from a refuting rule, and that a refuting rule needs an equation. The
  enumeration behind those three claims is below. When this argument was written
  the count of rules was unresolved — the README said 47, `kernel.rs` held 45
  `pub fn` returning `Result<Thm, Error>`, and three rules live in `divmod.rs` —
  and it is settled in the next bullet, which is the number this argument is
  made over. The enumeration also settles `induction_on`, which can conclude
  under a hypothesis and is exactly where a length bound stops being a bound.
- **The count of rules, settled by counting what the kernel exposes as a rule:**
  48, not 47. `kernel.rs` holds 45 `pub fn ... -> Result<Thm, Error>`, three more
  live in `divmod.rs` (`divmod_intro`, `divmod_eq`, `divmod_lt`), and the
  README's prose lists 24 + 20 + 1 + 2 = 47. The missing rule is `subst_eq`
  (`kernel.rs:871`): it ends in `conclude`, so it is one rule application, and
  the module comment at `kernel.rs:12` lists it among the logic rules, but the
  README's prose list omits it. A count short a rule is worse than no count, so
  the enumeration below is over 48.
- **The enumeration, for the two questions the induction needs.** Introduces an
  implication: `imp_intro` only (`kernel.rs:589`); `subst_eq` and `convert` can
  hand back an `Imp` but only one they were given. Concludes `False` from an
  equation: `succ_ne_zero` and `lit_ne` only; `false_elim` needs `False` already
  held. Consumes a `Succ`-built numeral: `succ_congr`, `succ_lit`, `succ_inj`,
  `succ_ne_zero`, `succ_mul_ax`, `succ_add_ax`, `pow_succ`, `pow_succ_inv`,
  `ceil_intro`, `induction`, `divmod_intro`.
- **Named, not classified away:** `induction_on` can conclude an `Imp` when its
  motive is one, but only through a base case that must itself introduce it, so
  it does not break the floor of 3. `convert` and `subst_eq` relay a shape
  rather than introduce one. If either claim is wrong the floor is wrong, and
  that is what the count above is for.
- So: a measured upper bound, and a lower bound that is a hand argument over a
  named 48-rule scope. Not a certified result.

## The limit, in the same breath as the result

This is a theorem about the calculus, in the meta-language, and it is not a
theorem in the calculus. It cannot be quoted as something the library proves.
Turning it into a theorem in the calculus needs derivations as first-class terms
(reflection), which the kernel does not have.
