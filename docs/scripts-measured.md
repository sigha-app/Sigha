# The measured scripts

One row per script that has to keep closing, with the command that runs it and the
exit code it returned when the row was last taken. A row is the script file and the
number it produced: `exit 0` with a step count, or the refusal that names the step
that refused.

The command is always the same binary:

```
cargo build -p burhan --offline --bin burhan-script
./target/debug/burhan-script <path>
```

`--show-goal` prints the goal each step is about to attack, so a refusal can be read
against the state that produced it.

A row is added when a case earns one: a script that names a gap the kernel had, and
that closes or refuses in a way worth remembering. A row that refuses is a true row -
it records a statement the kernel cannot yet decide, which is the more useful half of
the corpus.

This file is a record, not a gate. Nothing in the build reads it, and no test runs
these files: a case kept alive by a person who runs the row is the shape this tree
already uses for work measured on this machine, and a gate that ran them would have
to earn its own cost first.

## Rows

Taken on `6639974e`.

| script | command | exit | result |
| --- | --- | --- | --- |
| `proofs/succ_one.script` | `./target/debug/burhan-script crates/burhan/proofs/succ_one.script` | 0 | `steps=2` |
| `proofs/area_identity.script` | `./target/debug/burhan-script crates/burhan/proofs/area_identity.script` | 0 | `steps=3` |
| `proofs/norm_identity.script` | `./target/debug/burhan-script crates/burhan/proofs/norm_identity.script` | 0 | `steps=4` |
| `proofs/norm_identity_extra_parens.script` | `./target/debug/burhan-script crates/burhan/proofs/norm_identity_extra_parens.script` | 0 | `steps=4` |
| `proofs/norm_witness.script` | `./target/debug/burhan-script crates/burhan/proofs/norm_witness.script` | 1 | `step 5` `identity` refuses |
| `proofs/norm_witness_collapsed.script` | `./target/debug/burhan-script crates/burhan/proofs/norm_witness_collapsed.script` | 1 | `step 4` `identity` refuses |
| `proofs/norm_witness_two_rewrites.script` | `./target/debug/burhan-script crates/burhan/proofs/norm_witness_two_rewrites.script` | 1 | `step 5` `rewrite`: the hypothesis does not occur in the goal |
| `proofs/norm_witness_short.script` | `./target/debug/burhan-script crates/burhan/proofs/norm_witness_short.script` | 1 | the script ran out of steps with the goal open |
| `proofs/assoc_rewrite.script` | `./target/debug/burhan-script crates/burhan/proofs/assoc_rewrite.script` | 1 | `step 2` `rewrite`: the hypothesis does not occur in the goal |

### What each row is for

**`succ_one`** - `forall p. p + 1 = 1 + p`. It refused until the definitions were
completed:

```
step 2: Refused("identity: the two sides are not one polynomial.
  Left: 1*(s (app (name add) (var p) (lit 0))). Right: 1*(s (var p))")
```

The reason was not `identity` and not `poly_of`. `add` recursed on its first
argument, so `add(0,n) = n` was the base case and `add(m,0) = m` - the other of
Peano's two addition axioms - had no clause. `p + 1` reduced to `S (add p 0)` and
stuck, `1 + p` reduced to `S p`, and no law with a variable on one side and a
numeral on the other could close. `mul` had the same hole (`mul(m,0)` stuck),
invisible because `identity` reads products symbolically instead of reducing them.
Both clauses landed in `6639974e`.

**`area_identity`** - the area of a Gaussian integer, `xr*xr + 0*0 + xi*xi - (xr*xi
+ 0*xi + xi*0) = xr*xr + xi*xi - xr*xi`. Closes by `identity` alone. It is the row
that shows subtraction and a zero product inside a polynomial.

**`norm_identity`** and **`norm_identity_extra_parens`** - the norm expansion
`a*a + a*b + b*b + (a*b + k*((a+b)+k+(a+b))) = ((a+b)+k)*((a+b)+k)` with `N` already
substituted. Both close in four steps; the second is the same statement written with
one more pair of brackets, and it is here because it closed identically, which is
what "the brackets are not the term" means for this parser.

**`norm_witness`** - the statement the bridge needs: if `(a+b) + k = N` then
`a*a + a*b + b*b` has a complement to `N*N`. It refuses at `identity` with

```
Left: 1*(var N)*(var k) + 1*(var a)*(var a) + 2*(var a)*(var b)
      + 1*(var a)*(var k) + 1*(var b)*(var b) + 1*(var b)*(var k)
Right: 1*(var N)*(var N)
```

which is the honest shape of the gap: the witness the script offers is right and the
step that has to spend the hypothesis rewrites only the left side of the equation.

**`norm_witness_collapsed`** - the same statement with the witness written as
`a*b + k*N` instead of `a*b + k*((a+b)+k+(a+b))`. It refuses one step earlier, at
`identity`, with `N*k + a^2 + 2ab + b^2` against `N^2`: writing the witness in terms
of `N` loses the `ak` and `bk` terms that the hypothesis would have supplied.

**`norm_witness_two_rewrites`** - the same statement with a second `rewrite` step. The
first rewrite bites the left side; the second has nothing left to bite and is refused
by name, which is the diagnostic that did not exist before `26a02b16`.

**`norm_witness_short`** - the same statement with the last two steps removed. It
records the message a script gets when it simply runs out: every step applied, goal
still open. See trap 17 in `docs/kernel-traps.md` for why that message cannot be read
as progress.

**`assoc_rewrite`** - `(a+b) + k = N -> a + (b + k) = N`. The hypothesis is
associativity, and the rewrite cannot use it, because the term it names is not a
subterm of the goal: `add(add(a,b),k)` does not occur inside `add(a,add(b,k))`, and
`identity` sees both as the same polynomial `a + b + k` only after the rewrite has
already been refused. It is the row that says what `rewrite` is: a syntactic step, not
a polynomial one.

## The successor probes

Four scripts written to find the case where `poly_of`'s `Succ` arm matters, and they are
here because they did not find it: all four close on both sides of `fe56815d`, the commit
that made a successor descend into the polynomial under it. That is the finding. The
definitions reduce `S x` and `x + 1` to the same term before `poly_of` sees a `Succ`, so
the atom fallback the commit replaced is only reachable in a shape none of these four
contains.

| script | command | exit | result |
| --- | --- | --- | --- |
| `proofs/succ_plus_one.script` | `./target/debug/burhan-script crates/burhan/proofs/succ_plus_one.script` | 0 | `steps=2` |
| `proofs/succ_in_sum.script` | `./target/debug/burhan-script crates/burhan/proofs/succ_in_sum.script` | 0 | `steps=3` |
| `proofs/succ_product.script` | `./target/debug/burhan-script crates/burhan/proofs/succ_product.script` | 0 | `steps=3` |
| `proofs/zero_times.script` | `./target/debug/burhan-script crates/burhan/proofs/zero_times.script` | 0 | `steps=2` |

`zero_times` is not a successor probe: it is `forall a. 0 * a = 0`, which the confluence
check found refused on `7811a3b0` and which closes after `5cf6c3b7`. It is the row that
records the defect that check paid for itself on.

## Not rows: the five scripts that do not parse

`proofs/le_refl.script`, `proofs/lit_le.script`, `proofs/z_le_refl.script`,
`proofs/z_refl.script` and `proofs/zero_le.script` name the tactics `le` and `zeq`,
which the interpreter no longer has:

```
crates/burhan/proofs/le_refl.script	Syntax { line: 5, message: "unknown tactic `le`" }
crates/burhan/proofs/z_refl.script	Syntax { line: 5, message: "unknown tactic `zeq`" }
```

The files stay because they are proof records for tactics the migration has not
rebuilt yet, not dead weight. `<=` came back into the grammar at `fef74c1d` as
`exists k. a + k = b`, so the goals in these five parse - it is the **tactic** `le`
that the interpreter does not have, and `zeq` beside it. They are waiting on the
modules that had those tactics. A row is added for each one if and when it parses.

Two tests in `script.rs` used to `include_str!` `z_le_refl.script` and compare the
script against a hand-built proof by `occurrences`, a count that is retired. They
could not compile, which is why nothing reported the break: a test that cannot
compile is worse than no test, because it looks like coverage. They were deleted, and
the files they read were kept.

## The five theorems the old corpus compared

Before the migration, a test in the script module held a corpus of five scripts, each
paired with the theorem the module built by hand, and asserted that the two stated the
same claim and cost the same records. The test could not compile after the proofs went
(`corpus()` no longer exists, `occurrences` is retired), so it was deleted. The five
pairs are the record it carried, recovered from its last version at `333e7b89^`:

| script | goal the script states | module theorem it was paired with |
| --- | --- | --- |
| `proofs/le_refl.script` | `forall x. x <= x (witness 0)` | `order::le_refl(x)` |
| `proofs/zero_le.script` | `forall n. 0 <= n (witness n)` | `order::zero_le(n)` |
| `proofs/lit_le.script` | `7 <= 9 (witness 2)` | `order::lit_le(7, 9)` |
| `proofs/z_refl.script` | `forall a. forall b. a - b = a - b` | `z::z_refl(a, b)` |
| `proofs/z_le_refl.script` | `forall a. forall b. a + b <= a + b (witness 0)` | `zorder::z_le_refl(a, b)` |

Both sides of the comparison are now gone on the module side - `order::le_refl`,
`order::zero_le` and `order::lit_le` are not in `order.rs`, and there is no `z::z_refl`
or `zorder::z_le_refl` - so the script files are the only survivor of each pair. That is
why they are kept: they are the statements, and the statements are what the modules
have to come back to.
