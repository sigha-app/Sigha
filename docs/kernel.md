# The kernel

Rendered from `crates/burhan/docs/kernel-template.md` by `cargo xtask kernel-doc --write`.
The counts and the line numbers below are read from the tree, not typed: `cargo xtask
kernel-doc --check` refuses a page that has drifted, and `cargo xtask tables --check`
runs it.

This file records what the kernel is meant to be, and it marks every line with
its status. Two statuses, and no third:

- **decided** — the owner has decided it, and it is in force.
- **open** — not decided yet; nothing below is implied about it.

Where a decided item is not what the code carries today, the line says so
under **in the tree now**. A decided item that the tree does not implement yet
is still decided; it is not open, and it is not done.

## 1. The carrier — decided

The ring is `Z[w]`: the terms are built from `0`, `1`, and the relation
`w*w + w + 1 = 0`. This is the tree's convention, and it stays the tree's
convention: the sixth root of `-1` is `-w*w`, so the other presentation is the
same ring under another generator (`eisenstein.rs`, the doc on `Coords`).

`N` is the non-negative image on the real axis: `N(a + b*w) = a*a - a*b + b*b`,
which is `a*a + a*b + b*b` at `b -> -b` and `n*n` on the real axis. That the
value never goes negative is why its codomain is the naturals.

## 2. The rules — decided

The rules are:

- the logic: `assume`, `imp_intro`, `imp_elim`, `all_intro`, `all_elim`;
- congruence for the two operations: `add_congr`, `mul_congr`;
- `subst_eq`;
- strong induction.

Nothing else is a rule. Everything a reader would expect to find here and does
not is either a definition or a theorem.

**In the tree now:** one rule more than the list above, `nat_no_confusion`. It reads an equation
between two constructor terms: different heads give `False`, and the same head gives the
componentwise equalities of the arguments. It was approved as one eliminator rather than two facts,
and the list above has not been amended to name it, so a reader counting the rules from that list
counts one fewer than the tree carries. The amendment is not this page's to make.

## 3. The order — decided

`a` is smaller than `b` is a **definition**, not a rule:

    a < b   :=   exists k. S(a) + k = b

The definition has to come before the induction rule, because the statement of
induction mentions the order.

**In the tree now:** `le` is a definition in the environment, `le(a, b) :=
exists k. a + k = b`, and `<` is `le(S a, b)`. There is no `Prop::Le` and there
is no `le_intro`: a proof that wants `a < b` writes `Env::le(Succ(a), b)`, and
the induction rule reads the existential the definition expands to. The order
above is what the tree already carries.

## 4. Ordinary induction — decided

Ordinary induction is not derived from strong induction in this kernel: `nat_strong_ind` is one step at a
free variable and cannot bind on `0` and `S k`, so the case split that separates them is not a
corollary of the rule here.

**In the tree now:** the rule, and not the corollary. `nat_strong_ind` is one
rule: one uniform step, no base case, and nothing that branches on a
constructor. `kernel::induction` is not a rule in this tree and
`peano::strong_induction` is not a theorem in it; both left with the library at `333e7b89`. The
special case above does not follow from the rule here, and the reason is not that
the derivation is awkward: going from the uniform step to `p 0` and
`all n. p n -> p (S n)` needs a case split on whether a variable is `0` or a
successor, and nothing among the rules decides which constructor a variable is.
A reader looking for ordinary induction in this kernel is looking for a theorem
that cannot be written, and the gap is the case principle, not strong induction.
The decision this section records is the one above: the kernel keeps the rule it has, and the case
principle is not in it.
about it.

## 5. The counter — decided

The counter is a triple, in this order:

    (variables, claims, steps)

Any other measure sits outside that order. `occurrences` — rule applications,
counted once per use — is a diagnostic, not a verdict.

**In the tree now:** `Thm` reports `occurrences()` and `steps()`; there is no
`variables` and no `claims` count, and the triple is not what a theorem carries.

## 6. What comes out of the twenty-nine — decided

Out:

- all of the arithmetic: `zero_add`, `succ_add`, `zero_mul`, `succ_mul`;
- the identity in its derivational sense;
- `pow`: `pow_zero`, `pow_succ`, `pow_zero_inv`, `pow_succ_inv`, `pow_congr`.

And the three that stay in their place differently:

- `refl` is the check;
- `sym` and `trans` are theorems, derived from `subst_eq`.

**In the tree now:** the kernel has 19 rules, and 4 functions that are built out of
them (`sym`, `trans`, `succ_congr`, `add_congr`). The number is read from the checker - every place a
theorem is built, `conclude` and `assume` - and not from a list of names, because a list of names was
wrong about this for as long as anybody looked at it: it counted twenty, of which sixteen were rules,
four were consequences, and `identity` was missing. The four arithmetic axioms above and the `pow`
lane are decided and not in the tree; they left with the library at `333e7b89`. `refl` is a rule
(`kernel.rs:873`), and `sym` (`:1429`) and `trans` (`:1439`) are
functions of it.

## What the kernel lost

This section held three names - `succ_inj`, `succ_ne_zero` and `lit_ne` - each a rule in this
kernel before the proof library left at `333e7b89`, with nothing in the tree standing where it
stood.

None of them is lost now. The three are lemmas: each follows from `nat_no_confusion`, the one rule
that reads the two constructor heads of an equation, and each is a test in the tree that closes with
the number of steps it took. `S(a) = S(b)` gives `a = b` and `S(a) = 0` gives `False` in one
application; two numerals give `False` in one as well, because a numeral is a constructor with no
argument, and `S(2) = S(3)` takes two because the successors come off one at a time.

The section stays, and it still carries no count: the day it needs one is the day it has become a
table.

## 7. Still open

Three items, and none of them is decided:

- **`convert`.** It lives outside the twenty-nine and it is what unfolds
  definitions. Whether it stays outside the kernel, or becomes a rule with its
  own place in the counter, is not settled.
- **Division.** The carrier is a division, and the identity type together with
  induction does not express it. What carries it — a relation with a witness, a
  function with a proof of totality, or something else — is not settled.
- **The script.** The tree refuses it by design today. Whether that refusal is
  permanent, and what would replace it, is not settled.
_Generated from the tree at `b059b945`; every line above this one is compared by `cargo xtask kernel-doc --check`._
