# The three states of a derivation

Its facts are carried in the one library page, `docs/burhan-library.md`, section *The three states of a derivation*. The long form stays here.

A theorem in this crate can be in one of three states, and `derivation_state()`
names which. The reason it has to be named is that the two counters,
`steps()` and `occurrences()`, answer the same question from two sides - records
in the derivation, uses in the tree - and one of the three states makes them
answer it twice with the same number.

| state | what it is | `emit` | counters |
| --- | --- | --- | --- |
| `emittable` | every rule application in the derivation has a record | writes the artifact | records and uses, which differ where a premise is shared |
| `hole` | the rule was recorded and a premise under it was not | refuses, naming the missing record | counts the hole at the number the premise carries |
| `no-derivation` | the theorem was built by a rule and nothing wrote it down | refuses: there is nothing to emit | `steps()` falls back to `occurrences()` |

The third row is the one that reads as a cost and is not. Measured on
`6a077782b1`:

- `order::le_antisym` - `emittable`, 197 steps / 199 occurrences, 18,503 bytes of
  artifact. Two uses of one record, so the two numbers differ.
- `zorder::z_le_trans` - `no-derivation`, 833 steps / 833 occurrences. That is
  not a proof of 833 steps measured twice; it is the kernel's own count reported
  under both names.
- `q` (`coordinate_division`, on the prover's tree) - 3,256 / 7,196 with the
  recorder that records every rule, and 7,196 / 7,196 on a tree whose recorder
  does not record `z_intro`, `z_elim`, `lit_ne`, `ceil_*` or `pow_*_inv`. The
  same proof, two different numbers, and the second one is the fallback.

## Equality of the two counters is not a failure

A derivation with no sharing has `steps() == occurrences()` and is whole: the
twelve-binder chain is 13/13 because one record is used once, twelve times over.
So a check that refuses equality refuses correct proofs, including that one.

What is a failure is a theorem that cannot be emitted while its numbers read as
if its derivation were complete. The state is the signal, and
`recorder::tests::the_three_states_of_a_derivation_are_named_and_only_one_emits`
pins all three shapes at once: what each state is called, what the counters read
in it, and that `emit` succeeds in exactly one of them.

## Why the fallback is silent

`steps()` reads the trace when there is one and the kernel's count when there is
not, and a trace that stops at an unrecorded rule keeps its premise count, so a
number that was measured on one tree can be compared with a number from the
other only if the tree is named with it. Every number quoted above is on
`6a077782b1` except the 7,196/7,196 pair, which is `08c1ce52`.
