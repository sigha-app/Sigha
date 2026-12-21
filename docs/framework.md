# The framework: three words

Everything in `crates/burhan` is written with three words: `def`, `theorem`,
`shape`. This page is the whole of it, for the agent writing one for the first time.

## The words

**`def!` — a definition: notation, not truth.** Two forms, and the separator is the
whole difference between them:

```rust
def!(defs, "twice", ["a"] = Term::add(Term::var("a"), Term::var("a")));
def!(defs, "even",  ["n"] := /* a Prop */);
```

`=` writes a term definition: `twice(a)` is the term `a + a`, and `Defs::expand`
rewrites every application to it. `:=` writes a proposition-valued one: `even(n)` is
a statement, written out by `expand_prop_name` before the prover is asked anything.

Neither is an axiom. The kernel has no rule for an application and `mk` refuses a
theorem that still mentions one, so a name cannot reach a proof. Both forms go
through the door a definition file goes through - `insert` and `insert_prop` - and
are refused the same four ways: a name that is not a name, a parameter repeated, a
body that reaches outside its parameters, a definition that mentions itself.

**`theorem!` — a theorem's row, with its shape inside it.** The name is an entry in
`crates/burhan/library.proofs`. The proof is that entry; the macro writes the row.

**`shape!` — one row of the table:** what it is (`kernel` or `theorem`), its name, how
many theorems it spends, the shape of its conclusion, and the arguments that are not
premises.

## `Kind` is required, and it is the point

Every row says `KernelRule` or `Theorem`. A kernel rule is assumed and there is
nothing to prove; a theorem is in the library and the kernel has to close it. A row
that could not say which would let a theorem be registered as a rule nobody has to
prove, so the field is not optional and the gate reads it.

## A complete example

Two pieces, two files. First the row, in `crates/burhan/src/shapes.rs`:

```rust
pub const THEOREMS: [RuleShape; 1] = [theorem!(
    "add_congruence",
    shape: shape!(theorem, "add_congruence", 2, Eq("x", "y"), &[])
)];
```

Then the proof, in `crates/burhan/library.proofs`:

```
=== add_congruence
source: the combination step the region bridge needs: two equations, added
state: closed steps=35 aux_vars=4
script 1
goal: forall a. forall b. forall c. forall d. a = b -> c = d -> a + c = b + d
steps:
  intros
  rewrite a = b
  rewrite c = d
  identity
```

The row and the entry are one thing in two places: the row says a search may try it
and what shape it answers, the entry says how it is proved and what it costs. A
definition (`def!`) is separate, and this is the constraint to know before converting
one: a library entry's goal is read without a definition table (`run_script` takes the
environment and the text and nothing else), so a definition is checked through a
chain's `defs:` section or a module's `def` declaration - never through an entry - and
an entry writes the expansion and not the name.

## When a row is registered

At first use, not at close. A row exists for the search and the calculator, so it is
written when one of them first needs the theorem, and the numbers it carries are the
entry's own `state:` line. `macro-check` says the same in one line: "the row is
generated at first use: run the scenario, then compare". A proof that closes and is
used by nothing has no row to write.

## The gate

The build does not run the kernel, so the two checks live in the suite that does, in
`shapes.rs`:

- `every_theorem_row_names_an_entry` - a row that names an entry the library does not
  have is a failure.
- `every_theorem_row_closes_at_the_numbers_its_entry_claims` - the kernel runs every
  row's entry, and a row that does not close, or closes at other steps or other
  auxiliary variables than the ones its entry claims, is a failure.

A row that agrees only with itself is the failure mode both exist for.

## What does not convert

The 32 kernel rules. They are the kernel: `RULES` in `shapes.rs`, checked against the
kernel's own three lists at compile time. Everything else - a definition, a theorem -
is written with the three words above and proved.
