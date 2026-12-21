# The search closes 252 of the library's 606 goals, and the rest are not gaps

The library's proofs close the same way they always did (`cargo xtask probes --check`: 693 rows
agree), and the depth counter added on 21 December says nothing in the library stops on the depth
cap. Neither of those says the tactic search finds a proof for every goal, and it does not: given
only the goal, it closes 252 of the 606 entries and leaves 354 open.

That is not a shortfall. All 606 entries are `state: closed` - each one closes by the steps
written in the entry itself, and those steps carry what a goal alone cannot: a citation to another
entry, a `have`, a premise discharged by `imp_intro`. The search is a tool for goals nobody has
proved yet; it is not a replacement for the entries' own scripts. Two wrong reports are possible
from this file and both are wrong in opposite directions: "the search closes the library" is
false, and "354 entries are unproved" is false too.

## How the numbers were taken

Every `goal:` line in `crates/burhan/library.proofs` was read with `calc::statement` into a `Goal`
and handed to `prove_with_depth(goal_tactics(), &goal, "none", 0)`. The sweep covers all 606
entries and no entry's `steps:` block: the question is what the search does from the goal, not
what the entry does with its script. Deepest depth reached was 48 against a cap of 64, and no goal
stopped on the cap - a cap hit is `Depth::stopped`, and it is false for every goal in the file
today. The same run is what the pull request that added `Depth` reports.

## Examples, not a list

These three are named because they sit at the top of the depth distribution, not because they are
the set. Each is `state: closed` and closes by its own steps:

| entry | where | its own state | what it states |
| --- | --- | --- | --- |
| `exterior_3gen_top_class_nonzero` | `crates/burhan/library.proofs:2939` | `state: closed steps=3 aux_vars=0` | the e123 coefficient of the top class of three generators is one, and one is not zero |
| `divides_sum_of_multiples` | `crates/burhan/library.proofs:4235` | `state: closed steps=124 aux_vars=20` | a divisor of two elements divides their sum, witnesses carried through a 20-variable frame |
| `adj3_pairs` | `crates/burhan/library.proofs:10245` | `state: closed steps=62 aux_vars=9` | the three-by-three adjugate exists as nine signed pairs, each a two-term minor with its cofactor sign |

Provenance: the entry names, their `state` lines and their line numbers were read from
`crates/burhan/library.proofs` at `ec9e2ad4`; the 252/354 split and the depth numbers come from
the sweep described above, run over the same tree.
