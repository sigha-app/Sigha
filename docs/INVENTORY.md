# The definition table: what names what

`defs::table()` holds the definitions a statement may name. This page is the count of
who names them, so the next conversion starts from a number and not from a guess.

## How the numbers were taken

For each definition in `table()`, over `crates/burhan/library.proofs`:

- **occurrences** - how many times `Name(` appears;
- **entries** - how many of the 601 entries contain it at least once.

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
no function behind it). Measured after each: `cargo xtask probes --check` 688 rows
agree, `cargo xtask trust --check` all six numbers hold - `kernel_rules` 32, `named`
106, `unnamed` 548, `steps` 36982, `aux_vars` 2878. The same proposition, the same
steps, the same witnesses.

So a conversion is organization and not optimization. Its value is that one body is
written in one place and goes through the door a definition file goes through; a
report that presents a conversion as an improvement in the counter is measuring
nothing.

## The standard library audit, so nobody repeats it

One item of the `std` audit was worth taking: `Vec::with_capacity` on the multiplication
branch of `poly_of`, +1.2% measured on the heaviest 40 entries (11.97s -> 11.83s, three
repetitions). It is a one-line change and it is a PR of its own.

Everything else the audit found was rejected by measurement: a `HashMap` memo is 2.6%
slower; ordering the polynomial by a `format!` key breaks `dual3_power`, because the
order of a polynomial is behaviour and not performance; and checking the term on every
call is 0.0%. The order of a polynomial is not to be touched for speed.

## Entries nobody cites

A proof that nothing spends is a proof nobody has needed, and the count of citations is
the only way to see it. Measured over `library.proofs` by the names a `cite` or an
`exact_law` step writes:

- `mul_congr` (19 steps, 3 auxiliary variables) - 0 citations. It is the multiplication
  congruence, and the telescoping proof reaches the same fact by regrouping the goal
  instead of citing it, which is why it stayed at zero.
- `fundamental_theorem` (54 steps, 6) - 0 citations. It spends `PowDiff` as the named
  premise of its statement, and a premise read through a definition is not a citation;
  the row is still one nothing has spent.
- `pow_diff_factors` (77 steps, 9) had 0 until `pow_diff_sum` (87, 4) cited it once and spent it twice - one `cite` step, two instances.
  That is what a first consumer looks like: the entry was correct and unused for one
  change, and the change after it made it load-bearing.

Zero is a fact and not a failure, but it is a fact that has to be written down: a patch
that adds an entry and says nothing about who spends it reads as though the entry were
in use.
