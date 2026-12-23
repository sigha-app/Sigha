# Decisions

One row per decision that changed this tree. A decision kept in a working tree, a
chat or a wake prompt is a decision the next agent re-makes, and the re-make is
where two answers to one question come from.

The **number** column is the point of the table. It is the measurement that made
the decision - the two values that were compared, or the count the tree now
carries - and it is not an adjective. A row with no number is a preference, and a
preference is what this table exists to replace.

The **evidence** column names where the number can be read again: a file in this
tree, an entry in `crates/burhan/library.proofs`, or a metric the gate reads for
itself. `cargo xtask decisions --check` refuses a row with no date, a row with no
number, and a row whose evidence names a file or an entry that is not here.

The **date** is the day the row was written, and where the evidence carries its
own date - `gates/trust.tsv` does, for the rule it added - that date is used. A
row is amended in place when its number moves; it is not deleted and rewritten,
because the decision is the same decision and only the measurement changed.

## The rule this file is governed by

**One method per thing.** When a cheaper method for a thing is found, the old one
is deleted, not kept alongside it. That is a rule and not a measurement, so it
stands here and not as a row: a row would need a number, and a rule has none. It
governs the rows below - the induction rule that went when the identity arrived,
and the module that went when nothing called it, are this rule being applied.

| date | decided | why | number | evidence |
|---|---|---|---|---|
| 2026-12-21 | `witness_intro` is a kernel rule, by the user's decision | it computes a covering witness and hands it to `identity`, so a wrong witness is an `Error` and not a theorem: the rule widens the surface and not the trust | kernel_rules 33, from 32, and it closes goals that were open | `gates/trust.tsv` `trust:kernel_rules` |
| 2026-12-21 | the tactic search is a tool for goals nobody has proved, not a replacement for the entries' scripts | two reports read the other way are both false: "the search closes the library" and "354 entries are unproved" | the search closes 252 of 606 goals, and the deepest any goal reached is 48 against a cap of 64 | `docs/SEARCH-GAPS.md` |
| 2026-12-21 | the document that says what this tree carries is corrected where it was wrong, and not deleted | a document that describes the tree is evidence; a file nothing opens is not | the engine crate's 45 sites (38 limits, 6 readers, 1 catchall arm) are counted, and the file now says so | `docs/LISTS.md` |
| 2026-12-21 | code nothing references is deleted, and a module nothing references goes whole rather than item by item | three modules with no caller at all are a reader for a format this tree does not carry, and deleting them item by item left a bit reader with no reads | 3 modules and 51 items, 733 lines deleted and 0 added | `crates/rutrix-base/src/lib.rs` |
| 2026-12-21 | the register in `rutrix-guardmax` is not code nothing calls, and it stays | each constant's name is in a parallel string list that describes a guard in another file, so deleting one empties a row of the register | 26 of the 33 guards are constants no file imports, and all 33 are rows of the register | `crates/rutrix-guardmax/src/lib.rs` |
| 2026-12-22 | the checker carries no induction rule and no goal stack; an equation whose sides meet closes by `identity` | a rule the checker accepts without proving it is a decision, and the identity closes the same goals without one | 164 of 618 entries have a `steps:` block that is exactly the two lines `intros` and `identity`, and those 164 spend 1121 steps between them | `crates/burhan/library.proofs` |
| 2026-12-22 | a proof that closes on `P = P` is thrown out, and the gate for it is `xtask tautology` | `probes`, `trust`, `tables` and `library-page` all measure that a proof closes and what it costs, and none of them measures whether the statement says anything | `h(g(f(i))) = h(g(f(i)))` passed every gate at 5 steps and 4 aux vars, and 8 rows read as tautologies on purpose | `gates/tautologies.tsv` `tautologies:rows` |
| 2026-12-22 | the third conjunct of a four-conjunct law is cited from the law and not re-derived | the two sides of a law are one statement, so a conjunct can be named and cited; re-deriving it is a second proof of the same thing | 1002 steps and 40 aux vars became 33 and 4 | `crates/burhan/library.proofs` `gaussian_prime_three_mod_four_is_not_two_squares` |
| 2026-12-22 | a proof that says nothing is not a syntactic property, and the shape cannot find one | `covering_bambah_octahedral_bound` carried a vacuous identity for as long as it did: `identity` closed it and `proved` counted it | it closed at 7 steps, the same 7 the real certificate costs, and the two rows that are literally `X = X` are kept on purpose | `crates/burhan/library.proofs` `covering_bambah_octahedral_bound` |
| 2026-12-22 | the calculator's open goals are recorded with the reason it gave, and the table shrinks as well as grows | a refusal nobody reads is a refusal that stopped being recorded, and a row for a goal the calculator now closes is an archive describing a tree that moved | 351 rows, one per goal the calculator leaves open. MOST OF THESE ARE IMPLICATIONS AND NOT HARD GOALS - 219 OF THE 344 - AND NOT BECAUSE THE HYPOTHESIS GOES UNSPENT: the calculator starts from an equation, so a goal whose head is `->` is refused before any hypothesis is read, which is why the three conjugation entries sit here even though their scripts spend their premise with a rewrite on `c2p + b = c2m`. It rose to 344 on 22 December with the six entries of the doubling map, each a conjunction of equations and so a shape the calculator cannot start on; the two butterfly entries are in the file as `unrecorded`, because the calculator refuses a goal with a subtraction in it in words the class list does not name, and a row of a new kind is written by hand and not counted. A row is a shape the calculator could not start on, not a theorem nobody can prove. | `gates/unclosed.tsv` `unclosed:rows` |
| 2026-12-22 | the trust ratchet prints its numbers together and pins every direction | one number alone can be gamed: add trivial entries, or drop a rule | proved 653, kernel_rules 33, named 42, unnamed 59 - proved rose by one on 22 December with `rope_is_a_rotation`, and named rose from 32 on 22 December, when the corpus port added two limits rows that carry their reason, then to 35 with the limits row `train/lm.rs` carries for the position assert `pos < ids.len()`, then to 36 with the SHA-256 padding boundary row, then to 42 with the six checked-arithmetic rows the counting model needs - three in the row sum and the row law, three in `Frac::add` - each of them `none` with the reason the overflow cannot happen in a table of that shape and refuses rather than wrapping if one day it can, and to 640 with the six doubling-map entries, which add no rule: `dbl7`, `dbl8` and `dbl9` are clause tables like `mod4`, and to 642 with the two butterfly entries, which add no table at all | `gates/trust.tsv` `trust:proved` `trust:kernel_rules` `trust:named` `trust:unnamed` |
| 2026-12-22 | `steps` and `aux_vars` are a downward ratchet, and `proved` only goes up | a count compared for equality makes any movement visible, but only a direction says which way is progress: a lane that removes steps is the point of the work, and a step added back is a regression that needs its reason written in the entry's note and the commit body. An addition is neither of those: a new proof brings its own cost, and a total that rose because the library grew is not a regression | steps 35600 and aux_vars 3077, from 36322 and 2982 - the drop to 34965 is the cleanup of 22 December: 320 blocks `poly_sweep --apply` took out, 2266 steps, and `circle_ring_one`'s header re-measured from 750 to 686, and `rope_is_a_rotation` in at 53 steps and 5 aux:  #46 removed 969 steps and 36 aux vars from one entry (1002 and 40 to 33 and 4), #49 removed 54 steps over four (corner_bound 211 to 199, covering_square 588 to 558, euclid_lemma 72 to 66, prime_divisor 135 to 129), #51 added 106 steps and 4 aux vars for one new proof (`least_of_three_norms_at_one`), #53 added 95 steps and 17 aux vars for three new dual entries (`dual3_product_rule` 9, `dual3_power_at_a_dual_base` 63, `dual3_chain_rule` 23, with 6, 8 and 3 aux vars), and #55 added 503 steps and 7 aux vars for `signed_coordinate_reduction`, and this change adds 15 steps and 0 aux vars for the three `IsKcz` entries (5 each), the six doubling-map entries add 76 steps and 0 aux vars (13, 17, 5, 11, 13 and 17), and the two butterfly entries add 10 (5 each) - nothing existing changed, so each increase is an addition and not a regression | `gates/trust.tsv` `trust:steps` `trust:aux_vars` |
| 2026-12-22 | a statement whose witness is degenerate at the origin says nothing either, and the shape that finds a tautology does not find one | the box `[0,1]^2` contains the origin, so `Le(0, x)` holds for every `x` by the witness `x`: "the least vector in the box" written without a non-degeneracy conjunct is true for a reason that has nothing to do with the box, and a statement proved that way says nothing about the vectors it names | the degenerate spelling closes at 23 steps and 2 aux vars with the witness `(0,0)` when the box is written with `In`, and at 17 steps and 2 aux vars when it is written as two `Le`s, against 106 steps and 4 aux vars for the entry itself - so the degenerate form costs a fifth of the real one and proves less; an earlier note said 25 steps and no script in the tree produces 25 | `crates/burhan/library.proofs` `least_of_three_norms_at_one` |
| 2026-12-22 | the dual-number work uses addition and multiplication only - no division, no subtraction, no limits | a power of a dual number carries a negative power in its textbook form, and this surface has neither a truncated subtraction nor a division, so each channel is multiplied up until the negative power is an extra factor of `x`; what is left is a coefficient comparison that Pascal's rule answers, and nilpotence is a term the table does not have rather than a quotient that vanishes | `dual3_power` closes at 242 steps and 6 aux vars with `dp1(a,b,c,n)*a = binom(n,1)*b*dp0(a,b,c,n)`, `dm1` and `dm2` are `a*e + b*d` and `a*f + b*e + c*d`, and `dm2` has no `b*f` term | `crates/burhan/library.proofs` `dual3_power` |

## What the gate checks, and what it does not

It refuses a row with no date, a row with no number, and a row whose evidence
names a file or a library entry that is not in the tree.

It also reads the number where it can. A row that names a metric in backticks -
`trust:proved`, `trust:kernel_rules`, `trust:named`, `trust:unnamed`,
`trust:steps`, `trust:aux_vars`, `unclosed:rows`, `tautologies:rows` - has that
number read out of the file its evidence names and compared with the row, and a
row that states a different number is refused. That is the failure this section
exists for: the first draft carried `proved 612` against a tree that read 617,
and 326 open goals against a file of 327, and both of them had a pointer that
resolved. A third number was wrong in a way no pointer could have caught: a
count of entries closed by the identity came from a keyword filter over the same
file, and re-run on this tree that filter reads 248 entries and 3230 steps, not
the 244 and 3215 the draft carried. That row now names its definition instead,
and the definition is one the file can be counted by. A fourth row carried a
count that no file in the tree carried at all; the number is now in
`docs/LISTS.md` and in the row.

What it still cannot do: read a number that is prose. `164 of 618`, `1002 steps
and 40 aux vars became 33 and 4`, `733 lines deleted` and `26 of the 33` are
checked by nobody but the reader, and a row whose pointer is right and whose
number is stale passes. A number in a row is a claim about a tree that was, and
the only guard against a stale one is the next reader opening the file the row
names.

Two more holes, named rather than left for someone to find. The metric is matched
against the whole number cell and not against the clause that names it, so a row
that names `trust:proved` and states `steps 617` passes: 617 is somewhere in the
cell. And a metric is read only when the row names it in backticks, so dropping
the token is enough to opt out of the check.

Five of the twelve rows carry a metric, and the gate reads nine numbers out of the
tree for them; the other seven are prose, and this gate would pass them stale. The
gate prints the count it read on every run, so a reader who doubts this sentence
can run it.
