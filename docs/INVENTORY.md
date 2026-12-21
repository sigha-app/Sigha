# The definition table: what names what

`defs::table()` holds the definitions a statement may name. This page is the count of
who names them, so the next conversion starts from a number and not from a guess.

## How the numbers were taken

For each definition in `table()`, over `crates/burhan/library.proofs` at `946061e`:

- **occurrences** - how many times `Name(` appears;
- **entries** - how many of the 606 entries contain it at least once.

A Rust call site is not this count and was the reason this page exists: `neg`,
`divmod` and `le` are also names of kernel rules, so a `rg` over the tree counts
`kernel::neg` against `defs::neg` and reports a definition as popular when it is the
rule that is used. What a definition costs is the entries that name it, because those
are the proofs that break if its expansion changes.

## The table

| definition | entries | occurrences |
| --- | --- | --- |
| `Le` | 51 | 369 |
| `Dvd` | 28 | 283 |
| `DivMod` | 24 | 81 |
| `NormZ` | 18 | 37 |
| `PrimeNat` | 14 | 35 |
| `Composite` | 7 | 13 |
| `IsRho2` | 6 | 11 |
| `Sub` | 5 | 32 |
| `SumOf` | 4 | 8 |
| `DoubledArea` | 4 | 5 |
| `Gcd` | 3 | 19 |
| `Max2` | 3 | 4 |
| `Below` | 2 | 23 |
| `Det2` | 2 | 5 |
| `R1` | 2 | 3 |
| `In` | 1 | 9 |
| `Fact` | 1 | 6 |
| `ZeroOrSucc` | 1 | 4 |
| `Adj2` | 1 | 2 |
| `R2` | 1 | 1 |
| `ProdOf` | 1 | 1 |
| `Adj3` | 1 | 1 |
| `WedgeV` `Value` `Sq` `NormNat` `Neg` `Mul3` `Mul2` `Lt` `GcdEisDivZ` `GcdEisDiv` `GcdEis` `EisMulZ` `EisMul` `DvdEisZ` `DvdEis` `Det3` `Apart` | 0 | 0 |

39 definitions. **17 of them are named by no entry at all**, and that is the finding
worth keeping: a definition in the table is a name a statement *may* use, so a row
nothing names is a row that costs a reader attention and proves nothing about the
tree. `NormNat` is one of the seventeen and the only one checked by hand: no entry, no
test, no chain, no `probes` row, no script. It is dead in the sense that matters - the
table registers it and nothing ever says it.

Deleting one is the user's decision and not a conversion: a conversion keeps the
numbers, a deletion changes them.

## A conversion moves no counter

`Le`, `NormZ` and `Below` were written with `def!` (one row each, `Below`'s body with
no function behind it). Measured after each, on the tree they were written on
(`ec65d843`): `cargo xtask probes --check` 688 rows agree, `cargo xtask trust --check`
all six numbers held - `kernel_rules` 32, `named` 106, `unnamed` 548, `steps` 36982,
`aux_vars` 2878. The same proposition, the same steps, the same witnesses.

The same six on this tree (`946061e`) read differently, and the difference is not the
conversions: `probes --check` 693 rows agree (626 script, 17 refused, 32 consumer, 2
term, 8 goal, 6 differ, 2 search), `trust --check` all six hold - `kernel_rules` 33,
`named` 48, `unnamed` 212, `steps` 37212, `aux_vars` 2907. The rows and the entries that
moved them landed after the conversions, which is why the historical numbers are kept
with their tree rather than updated in place: a counter that is rewritten to match the
present stops being evidence of what the change did.

So a conversion is organization and not optimization. Its value is that one body is
written in one place and goes through the door a definition file goes through; a
report that presents a conversion as an improvement in the counter is measuring
nothing.

## Entries nobody cites

A proof that nothing spends is a proof nobody has needed, and the count of citations is
the only way to see it. Measured on `946061e` over `crates/burhan/library.proofs`, by
the names a `cite` or an `exact_law` step writes: **606 entries, 420 citation steps,
107 entries cited by at least one other entry, 499 entries cited by nothing.**

The 499 is not a defect and the page would be misleading if it read like one. Most of
the library is standalone identities - the `eisenstein_*`, `gf7_*`, `q_pos_*` and
`dimension_law_*` families are statements about a construction, each proved on its own
and cited by nothing because nothing else needs it. A citation count says where the
library is load-bearing; it does not say where the library is wrong.

Four rows worth writing down, because their numbers moved or because they were added
the same day:

- `mul_congr` (19 steps, 3 auxiliary variables) - **0 citations**. It is the
  multiplication congruence, and the telescoping proof reaches the same fact by
  regrouping the goal instead of citing it, which is why it stayed at zero.
- `fundamental_theorem` (54, 6) - **0 citations**. It spends `PowDiff` as the named
  premise of its statement, and a premise read through a definition is not a citation;
  the row is still one nothing has spent.
- `pow_diff_factors` (77, 9) - **1 citation**, and it is the `cite pow_diff_factors`
  inside `pow_diff_sum` (87, 4). This is the row this section was written for: it read
  0 until `pow_diff_sum` landed and reads 1 after it. A count taken once goes stale,
  and the sentence that matters is which side of that change the page is describing -
  this page describes the tree with `pow_diff_sum` in it.
- `pow_diff_sum` (87, 4) - **0 citations**, and `widening_split_bilinear` (5, 4) and
  `q4_dot_common_factor` (7, 6) - **0 each**, the last two added on 21 December 2026.

Zero is a fact and not a failure, but it is a fact that has to be written down: a patch
that adds an entry and says nothing about who spends it reads as though the entry were
in use. The question to ask of every new row is the one `Dot` was rejected on: who is
the consumer? A definition with no consumer was written, measured and withdrawn the
same day rather than merged, because a name in the table that no statement needs is
attention a reader pays for nothing.

## What cannot be a `def`: a limit, and the reason is in the kernel

A limit is not expressible as a `def` in this language, and the reason is not that a
limit is hard. It is that a definition whose parameter is a TERM CONTAINING THE BODY'S
OWN BINDER comes back with the binder renamed and the term's variable free.

Written the way a limit would be written - `Stabilizes(p, l) := exists N. forall n.
(N <= n) -> (p = l)`, where `p` is the sequence's term in `n` - a call at
`p = n*n, l = 0` expands to

    exists N. forall n'. (exists k. N + k = n') -> (n*n = 0)

The `n` in `n*n` is free: `avoid_capture_in_prop` (`crates/burhan/src/defs.rs:41`)
renamed the body's binder to `n'` because the argument mentioned `n`, which is the
right thing for a definition whose argument is a term and the wrong thing for one
whose argument is a term ABOUT the binder. A definition that says "the sequence
settles" and does not mention the sequence is worse than no definition, so there is
none.

The expansion above is measured on `946061e`: a temporary test defined the row and
called `Defs::expand_prop_name("Stabilizes", [n*n, 0])`, printed that proposition, and
was removed after the measurement. Nothing in the tree carries it, which is the point -
a probe for a definition that does not exist would be a test of a test.

This is a fact about the kernel and not about calculus. Anything that takes a term in
the body's own variable - a sequence, a limit, a function as an argument - meets the
same wall, and the two ways round it are a `FnDef` in the environment (the name reduces
by iota, so `f(n)` is a term the kernel computes) or one definition per instance.
Neither is taken here: no entry in the 606 needs a limit, and an entry nothing cites is
the thing this page exists to count.

What carries the calculus instead: `PowDiff` (the difference is a multiple of `x - a`,
which is the algebraic half of a limit) and `fundamental_theorem` (the increment of an
antiderivative equals the increment of that quotient). Both are polynomials in the
language the tree already has, and neither needs a process.

A SECOND ROUTE EXISTS AND IS CHEAPER, AND IT IS NOT IN THE LIBRARY. Dual numbers - the
pair `(u,v)` with `(u,v)*(c,d) = (u*c, u*d + v*c)` - reach the derivative without a
second point and without a new type: the first component is the power written in the
statement, the second is the induction's witness, and the product rule is the step
`v' = x*v + x^n`. Measured with `burhan-script` on `946061e`, as
scripts and not as entries: `forall n. forall x. exists v. x*v = n*x^n` closes at 71
kernel steps and 7 aux vars against `pow_diff_factors`' 77 and 9, and the two-degree
version `forall n. forall m. forall x. exists v. x*v = n*x^n + m*x^m` closes at 70 and 3
against `pow_diff_sum`' 87 and 4. Cheaper on both counters, and it does not replace
either: `PowDiff` states a fact about TWO points, which is what a difference quotient
is, and the dual statement has one. Two statements, two prices; the cheaper one is not
the substitute when it is not the same sentence.


## What the linter says, and what the gates measure

The clippy count for the workspace, as xtask measures it, is currently 117.

That is a count of sites, not of complaints: the tool groups them by lint. By crate the
warnings fall as 56 in `burhan`, 6 in `rutrix-formats`, 1 in `rutrix-compress` and 1 in
the `search` binary. The five largest kinds are `needless_range_loop`, then
`chunks_exact_to_as_chunks`, then `empty_line_after_doc_comments`, then `collapsible_if`,
then `needless_borrow`, with `too_many_arguments` behind them.

The gates do not fail on any of it, and that is by design rather than by accident:
`warnings` measures `rustc`, and `casts` runs the linter with `--cap-lints warn` because it
wants the cast lints, not a lint-free tree. Whether to fix these or to hold the tree to a
baseline is a decision nobody has made; `too_many_arguments` on a kernel is often
deliberate.

Measured on `946061e`.
