# What the tactic search closes, and why the goals it leaves open are not gaps

The library's proofs close the same way they always did (`cargo xtask probes --check`), and the
depth counter added on 21 December says nothing in the library stops on the depth cap. Neither of
those says the tactic search finds a proof for every goal, and it does not.

The block below is the measurement, printed by `cargo xtask search-gaps --print` on the tree it
runs in and compared by `cargo xtask search-gaps --check`. No number on this page is typed by
hand: a page that carries a total somebody typed goes stale the next time the library grows, and
this one did.

xtask: /tmp/cm-target/debug/xtask md5 f8181846bb234c7838eb8f4a03d3d887 tree f334253
<!-- search-gaps:begin -->
| what | number |
| --- | --- |
| goals read from `crates/burhan/library.proofs` | 666 |
| closed by the tactic search, from the goal alone | 290 |
| left open | 376 |
| goals that stopped on the depth cap | 0 |
| goals the parser refused | 0 |
<!-- search-gaps:end -->

The goals the search leaves open are not a shortfall. Every entry in the library is `state:
closed` - each one closes by the steps written in the entry itself, and those steps carry what a
goal alone cannot: a citation to another entry, a `have`, a premise discharged by `imp_intro`. The
search is a tool for goals nobody has proved yet; it is not a replacement for the entries' own
scripts. Two wrong reports are possible from this page and both are wrong in opposite directions:
"the search closes the library" is false, and "the goals it leaves open are unproved" is false
too.

## How the numbers are taken

Every `goal:` line in `crates/burhan/library.proofs` is read with `calc::statement` into a `Goal`
and handed to `prove_with_depth(goal_tactics(), &goal, "none", 0)`. The sweep covers every entry
and no entry's `steps:` block: the question is what the search does from the goal, not what the
entry does with its script. A goal the parser refuses is counted in the block rather than dropped,
because a sweep that skips what it cannot read reports a total it did not measure.

## Examples, not a list

These three are named because they sit at the top of the depth distribution, not because they are
the set. Each is `state: closed` and closes by its own steps, and each one's `state:` line is the
record of its size - the line numbers this page used to carry moved every time the file grew,
which is the defect the block above exists to stop:

| entry | its own state | what it states |
| --- | --- | --- |
| `exterior_3gen_top_class_nonzero` | `state: closed steps=3 aux_vars=0` | the e123 coefficient of the top class of three generators is one, and one is not zero |
| `divides_sum_of_multiples` | `state: closed steps=124 aux_vars=20` | a divisor of two elements divides their sum, witnesses carried through a 20-variable frame |
| `adj3_pairs` | `state: closed steps=62 aux_vars=9` | the three-by-three adjugate exists as nine signed pairs, each a two-term matrix minor with its cofactor sign |
