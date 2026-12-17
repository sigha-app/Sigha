# The identity path, measured

`kernel::identity` is one rule that decides a proposition whose two sides are one
polynomial written two ways. It reads two shapes: `Eq(a, b)` and
`ZEq(a, b, c, d)` at the cross sums `a + d` and `c + b`. The normal form is a sum
of monomials, each a coefficient and a sorted list of factors, with like
monomials collected, so `2 * a` and `a + a` are one monomial and the kernel says
so in one step.

## The numbers (branch `lane/kernel-identity`, `crates/burhan/src/catalogue.rs`)

Measured over the 325 theorems the catalogue registers, by a scratch test that
strips the `All`/`Imp` wrappers of each statement, asks `identity` for the body,
and rebuilds the wrappers:

| | count |
|---|---|
| total theorems | 325 |
| closed by `identity` alone | **103** (102 direct, 1 after one premise) |
| steps for those 103 | **320** |
| left: the body is an equation | 63 |
| left: the body is not an equation | 159 |

The 63 equations that are not decided split by the shape of their terms:

| shape | count |
|---|---|
| only variables, numerals, `+`, `*` - the premises are needed | 32 |
| a `Sym` (a declared or recursive function) | 23 |
| a `Succ` | 4 |
| `Succ` and `Sym` | 4 |

## What is not measured yet

- **The premises, term-shaped.** A premise of the form `variable = term` can be
  substituted into the goal and `identity` then closes it:
  `eisenstein::norm_sum_of_two` closes in 18 steps that way. A premise of the
  form `term = term` (`(3 * (b * d)) + k = (a * c)`) needs `subst_eq` to rewrite a
  subterm, and the harness that does it does not compile yet. That is the bulk of
  the 32.
- **`convert` before `identity`.** `convert` needs a `data::Env`, and a catalogue
  entry carries only the statement, not the environment of its module. The 31
  theorems whose terms hold a `Sym` or a `Succ` cannot be measured until each
  module exposes the environment its theorems were built in.

## The rules this path does not use

Not yet measured, and therefore not yet deleted. The list of kernel rules that
become unused is the number that comes after the two rows above.
