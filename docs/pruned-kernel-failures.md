# The pruned kernel, second criterion: what fell

Kept: the fourteen arithmetic definitions (`zero_add_ax`, `succ_add_ax`,
`zero_mul_ax`, `succ_mul_ax`, `succ_congr`, `succ_lit`, `succ_inj`,
`succ_ne_zero`, `lit_ne`, `pow_zero`, `pow_succ`, `pow_zero_inv`,
`pow_succ_inv`, `pow_congr`) and ten logic rules (`refl`, `assume`,
`identity`, `subst_eq`, `convert`, `all_intro`, `imp_intro`, `and_intro`,
`le_intro`, `le_elim`). Twenty-four rules.

Deleted: every rule whose work is to turn one equality into another -
`sym`, `trans`, `add_congr`, `mul_congr` - and with them `all_elim`,
`induction`, `imp_elim`, the disjunction, the conjunctions' eliminations,
`false_elim`, the existentials, `eval_lit`, `z_intro`/`z_elim`,
`induction_on` and the ceiling's three.

Measured by `cargo test -p burhan --lib`: **214 tests pass, 227 fail,
1 ignored**, in 0.30 s.

## The first missing rule, by count

| missing rule | theorems that hit it first |
|---|---|
| `trans` | 83 |
| `add_congr` | 40 |
| `mul_congr` | 24 |
| `sym` | 20 |
| `z_intro` | 9 |
| `subst` | 9 |
| `induction_on` | 8 |
| `eval_lit` | 7 |
| `and_elim_right` | 6 |
| `exists_intro` | 6 |
| `other` | 4 |
| `and_elim_left` | 4 |
| `or_intro_left` | 3 |
| `z_elim` | 2 |
| `all_elim` | 1 |
| `prop_convert` | 1 |

## By module

| module | failures |
|---|---|
| `eisenstein` | 42 |
| `kraft` | 25 |
| `prove` | 22 |
| `tactics` | 11 |
| `artifact` | 10 |
| `kernel` | 7 |
| `catalogue` | 6 |
| `lattice` | 6 |
| `pi` | 6 |
| `zorder` | 6 |
| `attempt` | 5 |
| `data` | 5 |
| `tensor` | 5 |
| `affine` | 4 |
| `calc` | 4 |
| `close` | 4 |
| `eisenstein_nt` | 4 |
| `fraction` | 4 |
| `peano` | 4 |
| `sum` | 4 |
| `t2` | 4 |
| `z` | 4 |
| `gauss` | 3 |
| `metric` | 3 |
| `order` | 3 |
| `recorder` | 3 |
| `script` | 3 |
| `c3` | 2 |
| `contracts` | 2 |
| `close_dag` | 2 |
| `triangle` | 2 |
| `trig` | 2 |
| `divmod` | 1 |
| `parity` | 1 |
| `pua_policy` | 1 |

## Every failure, counted and not named

The table that stood here was one row per theorem that fell, with the rule it needed
first. It is a list of theorems that no longer exist, so it is gone; the two counts
above are what it was for, and the reasons a rule was pruned are the two sections
below.

# The statements that were files, and are now nothing

Every `Prop`-returning item in `crates/burhan/src` that stated something and had no
proof behind it was deleted on the owner's instruction, together with every file left
holding nothing a proof imports. The instruction was one sentence: nothing unproven
stays in the tree, and no list of what it said stays either. What went is not
recoverable from the tree; the history is where it lives if anyone wants it back.

# The catalogue gate, retired

Retired at the commit that carries this section. It was one of the nine checks
`cargo xtask tables --check` runs, and it was the one that passed by finding
nothing: `xtask catalogue --check` measured **0 theorems in 0 modules, 0
occurrences** and called that a match.

Its subject went with the old kernel, and the statements it pinned were deleted on the
owner's instruction. The census walked a per-module registry of derived theorems, and
that registry does not exist in this crate any more, so the gate had
nothing to compare against - `gates/catalogue.tsv` holds a header and no
rows, `gates/statements.tsv` the same, and a check that compares two empty files
reports success. A gate that exits 0 while measuring nothing is worse than a red
one, because red gets fixed and green gets trusted.

Two things were kept from it rather than dropped with it:

- **A pin that cannot be read is a hard failure.** `catalogue --check` used to read
  an absent `gates/statements.tsv` as zero rows, which is how an empty ledger could
  stand in for a match. It refuses now, and says which file it could not read. The
  command still runs; what is retired is the gate that called its silence a pass.
- **The statement fingerprint is still a live idea, in a place with a subject.** The
  claims matrix compares each theorem's statement, its cell's evidence and the
  fingerprint of every helper a proof is built from (`gates/matrix/helpers.tsv`), over
  the theorems the crate actually has. That is the part of the census that still has
  something to read, and it is already a check.

What is not kept is the per-module count of registered theorems. There are no
registered theorems to count: the proofs are scripts in `crates/burhan/library.proofs`,
and `probes --check` runs every one of them and compares the numbers each entry states.
