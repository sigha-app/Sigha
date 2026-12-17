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

## 3. The order — decided

`a` is smaller than `b` is a **definition**, not a rule:

    a < b   :=   exists k. S(a) + k = b

The definition has to come before the induction rule, because the statement of
induction mentions the order.

**In the tree now:** the order is primitive. `Prop::Le(a, b, k)` is a
constructor with `le_intro` and `le_elim` as rules (`peano::TRUSTED`), and a
proof that wants `a < b` writes `Prop::Le(Succ(a), b, k)` by hand. Under this
decision `<=` is the existential and the two rules go away.

## 4. Ordinary induction — decided

Ordinary induction is a special case of strong induction, not a second rule.

**In the tree now:** neither. `kernel::induction` is not a rule in this tree and
`peano::strong_induction` is not a theorem in it; both left with the library at `333e7b89`. This
section is the decision, and it stands whether or not the code carries it.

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

**In the tree now:** the kernel has 17 rules, and 4 functions that are built out of
them (`sym`, `trans`, `succ_congr`, `add_congr`). The number is read from the checker - every place a
theorem is built, `conclude` and `assume` - and not from a list of names, because a list of names was
wrong about this for as long as anybody looked at it: it counted twenty, of which sixteen were rules,
four were consequences, and `identity` was missing. The four arithmetic axioms above and the `pow`
lane are decided and not in the tree; they left with the library at `333e7b89`. `refl` is a rule
(`kernel.rs:871`), and `sym` (`:1261`) and `trans` (`:1271`) are
functions of it.

## What the kernel lost

These were rules in this kernel before the proof library left at `333e7b89`, and nothing in the
tree stands where they stood. They are named so that a reader of the sections above knows a gap is a
gap, and not a page that forgot to mention it. No number appears here on purpose: the day this needs
a count is the day it has become a table.

- `succ_inj`: a successor is injective, so `S(a) = S(b)` gives `a = b`. No rule takes a successor
  apart, so two successors equal on the outside cannot be brought inside.
- `succ_ne_zero`: no successor is zero, so `S(a) = 0` is false. Nothing in the tree refuses that
  equation, which means the kernel cannot disprove it either.
- `lit_ne`: two numerals written differently are different numbers. Without it the kernel cannot
  tell two numerals apart by their spelling.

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
_Generated from the tree at `5d9b7ebc`; every line above this one is compared by `cargo xtask kernel-doc --check`._
