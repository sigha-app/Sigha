# The definition table: what names what

`defs::table()` holds the definitions a statement may name. This page is the count of
who names them, so the next conversion starts from a number and not from a guess.

## How the numbers were taken

For each definition in `table()`, over `crates/burhan/library.proofs` as it stands:

- **occurrences** - how many times `Name(` appears;
- **entries** - how many entries contain it at least once.

The block below the next heading is printed by `burhan-index --inventory` and compared with
this file by `cargo xtask tables --check`, so it is measured on every pull request rather
than at whichever commit it was last counted at.

A Rust call site is not this count and was the reason this page exists: `neg`,
`divmod` and `le` are also names of kernel rules, so a `rg` over the tree counts
`kernel::neg` against `defs::neg` and reports a definition as popular when it is the
rule that is used. What a definition costs is the entries that name it, because those
are the proofs that break if its expansion changes.

## The table

GENERATED, NOT COUNTED BY HAND. `burhan-index --inventory` prints this block and
`cargo xtask tables --check` compares it with the file, so a row that goes stale turns a
pull request red instead of waiting for a reader to notice. The hand-counted version of
this page said 606 entries and named 106 definitions while the tree had 628 and 32.

<!-- inventory:begin -->
| definition | entries | occurrences |
| --- | --- | --- |
| `Le` | 55 | 361 |
| `Dvd` | 28 | 265 |
| `DivMod` | 24 | 81 |
| `NormZ` | 18 | 37 |
| `PrimeNat` | 14 | 40 |
| `Composite` | 7 | 13 |
| `IsRho2` | 6 | 11 |
| `Sub` | 5 | 32 |
| `SumOf` | 4 | 8 |
| `DoubledArea` | 4 | 5 |
| `Below` | 3 | 24 |
| `Gcd` | 3 | 19 |
| `Max2` | 3 | 4 |
| `IsKcz` | 3 | 3 |
| `In` | 2 | 10 |
| `Det2` | 2 | 5 |
| `R1` | 2 | 3 |
| `PowDiff` | 2 | 2 |
| `Fact` | 1 | 6 |
| `ZeroOrSucc` | 1 | 4 |
| `Adj2` | 1 | 2 |
| `Antideriv` | 1 | 2 |
| `Adj3` | 1 | 1 |
| `ProdOf` | 1 | 1 |
| `R2` | 1 | 1 |
| `Apart` `Det3` `DualAdd` `DualMul` `DvdEis` `DvdEisZ` `EisMul` `EisMulZ` `GcdEis` `GcdEisDiv` `GcdEisDivZ` `Lt` `Mul2` `Mul3` `Neg` `NormNat` `Sq` `Value` `WedgeV` | 0 | 0 |

44 definitions. **19 of them are named by no entry at all.**
<!-- inventory:end -->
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
the only way to see it. Measured on `134f4f4` over `crates/burhan/library.proofs`, by
the names a `cite` or an `exact_law` step writes, with
`cargo xtask citations`: **628 entries, 425 citation steps, 110 entries cited by at
least one other entry, 518 entries cited by nothing.**

The command prints those four numbers and nothing else, which is why it exists: this
paragraph carried 606/420/107/499 measured by hand on `946061e`, and a number measured
once is a number that is wrong the next time an entry lands. A page that quotes these
four has to name the command, and the command has to be the one that counted them.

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
scripts and not as entries - the command is `burhan-script`, the tree is the one named in the
sentence above, and neither number is re-measured by a gate:
`forall n. forall x. exists v. x*v = n*x^n` closes at 71
kernel steps and 7 aux vars against `pow_diff_factors`' 77 and 9, and the two-degree
version `forall n. forall m. forall x. exists v. x*v = n*x^n + m*x^m` closes at 70 and 3
against `pow_diff_sum`' 87 and 4. Cheaper on both counters, and it does not replace
either: `PowDiff` states a fact about TWO points, which is what a difference quotient
is, and the dual statement has one. Two statements, two prices; the cheaper one is not
the substitute when it is not the same sentence.


## What the linter says, and what the gates measure

The clippy count for the workspace is not restated here. `cargo xtask clippy-pin-scan`
measures it and `gates/clippy-pin.tsv` pins it, and a sentence on this page holding a copy of
that number is a sentence that goes stale the next time a lint fires. The same rule applies to
every number on this page that is not in the generated block: it either says where and when it
was measured, or it is gone.

That is a count of sites, not of complaints: the tool groups them by lint. By crate, measured
at `946061e` - and this is the kind of sentence that stops being true when a crate moves, so
read the numbers as a snapshot of that tree and not as a claim about this one - the warnings
fall as 56 in `burhan`, 6 in `rutrix-formats`, 1 in `rutrix-compress` and 1 in the `search`
binary. The five largest kinds are `needless_range_loop`, then
`chunks_exact_to_as_chunks`, then `empty_line_after_doc_comments`, then `collapsible_if`,
then `needless_borrow`, with `too_many_arguments` behind them.

The gates do not fail on any of it, and that is by design rather than by accident:
`warnings` measures `rustc`, and `casts` runs the linter with `--cap-lints warn` because it
wants the cast lints, not a lint-free tree. Whether to fix these or to hold the tree to a
baseline is a decision nobody has made; `too_many_arguments` on a kernel is often
deliberate.

Measured on `946061e`.

## What is not a statement on ℕ: the rope rotation

The rotation RoPE applies to a pair is `(a, b) -> (a*c - b*s, a*s + b*c)`, and the
algebraic fact under it - that two rotations compose to the rotation by the doubled
angle - is true, and it is not a fact about the naturals as they are usually written.

THE SIGNED FORM IS CHEAPER AND IS NOT TAKEN. Measured with `burhan-script` on
`465bf83`, with the surface's `-` read as a sign, which is what the kernel's polynomial
checker does with it: the first component
`((a*c - b*s)*c - (a*s + b*c)*s) = a*(c*c - s*s) - b*(2*c*s)` closes in **5 kernel steps
and 4 aux vars**, the second in **5 and 4**, and the norm
`(a*c - b*s)*(a*c - b*s) + (a*s + b*c)*(a*s + b*c) = (a*a + b*b)*(c*c + s*s)` in **5 and
4**. With the unit hypothesis `c*c + s*s = 1` the norm comes back as `a*a + b*b`; that form
is stated here and not measured, because the search does not close it from the goal alone.
Those are identities on ℤ, and this tree's definitions are polynomial terms with no negatives.

WRITTEN WITH `Sub`, the truncated subtraction on the naturals, THE SAME STATEMENT IS
REFUSED AND IS FALSE. Refused: `Sub(Sub(a*c, b*s)*c, Sub(a*s, b*c)*s) =
Sub(a*Sub(c*c, s*s), b*(2*c*s))` is "the two sides are not one polynomial", because
`sub` is a function and not a sign. False: at `c = 1, s = 1, a = 1, b = 1` the first
rotation is total - `1*1 = 1*1 + p` gives `p = 0` and `1*1 + 1*1 = q` gives `q = 2` -
and the second asks for `0*1 = 2*1 + r`, which is `0 = 2 + r`, and no natural satisfies
it. The kernel refuses `forall r. 0 = 2 + r` and prints both sides: `Left: 0. Right: 2 +
1*(var r)`. The reason is one line: the relation `Rot(c, s, a, b, p, q) := a*c = b*s + p
/\ a*s + b*c = q` exists on the naturals only when `a*c >= b*s`, and the composition of
two total rotations need not be total, because the doubled angle's cosine can be
negative. So there is no `Rot` row: a definition with no statement is a name with no
consumer, which is the same reason the `Dot` row was written, measured and withdrawn on
21 December.

THE ROTATION ITSELF IS AN ENTRY, AND NOT IN THE SIGNED FORM. A number is a pair `(p, q)`
meaning `p - q`, so a difference is a pair and never truncates, and the four coordinates
of the composition are `rope_composition_{real,imag}_{first,second}` at 9 kernel steps
and 8 aux vars each. What stopped the relation is what the pair encoding answers: at
`c = 1, s = 1, a = 1, b = 1` the second rotation asks for `0 = 2 + r`, and the pair form
writes the answer as a pair. A reader who finds the four entries and wonders why the
relation is missing has the counterexample above.

THE TWO SIDES OF EACH ENTRY ARE DIFFERENT TEXTS, and that is a check and not a style.
An entry whose two sides print the same string is `P = P`, `identity` closes it, and the
step count is the same as a real identity's - four rows of exactly that shape were
written on 21 December and rejected by the gate. So each entry keeps the composition's
nesting on the left and the multiplied-out doubled angle on the right.

THE EISENSTEIN ENCODING WAS MEASURED AND IS DEARER. An element `a + b*w` has two
coordinates and they are signed, so on the naturals it takes four, and the same identity
then carries 16 variables instead of 8, at 17 kernel steps and 16 aux vars per
coordinate against 9 and 8. It is dearer because `w*w = -1 - w` multiplies each product
out into more monomials, 46 terms a side against 10, and the two extra coordinates are
where that shows up. The norm `a*a - a*b + b*b` is not a third coordinate: it is a
function of the other two, so carrying it adds a hypothesis to every statement and no
information.
