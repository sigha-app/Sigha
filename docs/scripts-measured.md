# The measured scripts

One row per script that has to keep closing, with the command that runs it and the
exit code it returned when the row was last taken. The number is the row: a script
that closes with `exit 0` and a step count, or a refusal message that names the step
that refused.

The command is always the same binary:

```
cargo build -p burhan --offline --bin burhan-script
./target/debug/burhan-script <path>
```

`--show-goal` prints the goal each step is about to attack, so a refusal can be read
against the state that produced it.

A row is added when a case earns one: a script that names a gap the kernel had, and
that closes or refuses in a way worth remembering. This file is a record, not a gate.
Nothing in the build reads it, which is deliberate - a case kept alive by a person
who runs the row is the shape this tree already uses for work measured on this
machine, and a gate that ran these would have to earn its own cost.

## Rows

| script | goal | command | exit | result |
| --- | --- | --- | --- | --- |
| `crates/burhan/proofs/succ_one.script` | `forall p. p + 1 = 1 + p` | `./target/debug/burhan-script crates/burhan/proofs/succ_one.script` | 0 | `steps=2` |

### Why `succ_one` is a row

It refused until today with

```
step 2: Refused("identity: the two sides are not one polynomial.
  Left: 1*(s (app (name add) (var p) (lit 0))). Right: 1*(s (var p))")
```

and the reason was not `identity` and not `poly_of`. `add` was defined by recursion
on its first argument - `add(0,n) = n`, `add(S k,n) = S(add(k,n))`,
`add(m,S k) = S(add(m,k))` - so `p + 1` reduced to `S(add(p,0))` and stuck there,
while `1 + p` reduced to `S p`. The clause `add(m,0) = m`, the other of Peano's two
addition axioms, was absent, so a variable plus zero had no normal form. With the
clause in, the row closes in two steps.

`mul` had the same hole (`mul(m,0)` was stuck) and it was invisible because
`identity` reads products symbolically through `poly_of` instead of reducing them.
Both clauses landed together.

## The measured set that is not in this file

Eight more scripts were measured on 17 December 2026 and are not in git: `area`
(closes, `steps=3`), `norm` and `n3` (refuse at `identity`, both comparing
`N*k + a^2 + 2ab (+ ak + bk) + b^2` against `N^2`), `rw` and `n2` (refuse at
`rewrite`: the hypothesis does not occur in the goal), `n1` (ran out of steps with
the goal open), and `norm_final` and `norm_noN` (both close, `steps=4`). They live
in `/tmp` and will not survive the machine. Bringing them in is a decision, not a
chore: each one is a row, and a row is a claim about the kernel worth keeping.
