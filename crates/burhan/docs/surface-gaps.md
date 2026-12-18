# What the surface cannot say, and how to tell which kind of gap it is

Three refusals tonight looked like the same thing and were three different things. The
distinction matters because one of them is a word, one was already a word, and one is
not a word at all.

**A word.** The kernel has the rule and the language has no spelling for it. `obtain`
opened only the last hypothesis, so a statement with two existential premises could not
be proved; `obtain <fresh> first` is the same `exists_elim` with a target, and
`le_trans` closes with it at 47 steps. Nothing in the kernel moved.

**Already a word.** `divmod/distinct` was recorded as needing and-elimination, and
`cases` already opens a conjunction hypothesis - its own documentation says so. The
cell was `owed` for a year of nobody reading the word list. Before adding a word, read
`crates/burhan/src/source.rs`'s tactic list and `docs/kernel.md`'s rules side by side.

**Not a word.** Normalising a hypothesis is the third kind, and it is written down here
so the next person does not try to add a tactic for it.

## Hypothesis normalisation: a frame change, not a word

`identity` decides a *goal* by reading both sides as polynomials (`poly_of`, then
`poly_to_term`). The hypothesis form would take a hypothesis `x + 0 = y + 0` and replace
it with `x = y`, which is what `add_cancel` needs at its base case: after `induction` on
`d` the goal is `forall x y. x + 0 = y + 0 -> x = y` and `assumption` refuses it because
no step normalises the hypothesis.

No kernel rule is missing. `identity` proves `x + 0 = x` as a goal and `subst_eq`
replaces a subterm inside a proposition, so the derivation exists as a chain of two
existing rules per side.

What is missing is a place to keep the result. The interpreter's frame holds
`hyps: Vec<Prop>` and re-assumes each one lazily inside the builders that assemble the
final theorem - `assume(env, &h)` is called at the point of use, not when the hypothesis
arrives. Replacing the `Prop` in that vector is unsound: the final theorem would assume
`x = y` where its statement has `x + 0 = y + 0`, and `imp_intro` refuses the premise
mismatch. So the step has to carry the derived hypothesis beside the assumed one.

The shape, if someone builds it:

- a `derived: Vec<Option<Thm>>` beside `hyps` in `Frame`, one slot per hypothesis;
- the step pushes two `identity` theorems and one `subst_eq` per side into `builds` and
  stores the result in `derived[i]`;
- every step that reads a hypothesis - `rewrite`, `assumption`, `trans`,
  `no_confusion` - reads `derived[i]` when it is there and `hyps[i]` otherwise;
- `assume(env, &hyps[i])` stays the premise of the final theorem, unchanged.

That is a change to the assembly, so it wants a calm run with nothing else in flight.
The cell that justifies it is `add/injective` (`add_cancel`, `forall x y d. x + d = y + d
-> x = y`), which is `owed` with that reason until the frame change lands.

## One product, and it is commutative

This is one gap with three faces, measured at `f3254561` with
`cargo run -q --bin burhan-script -- <file>`. All three faces are the same missing thing:
the surface has exactly one product (`*` on `Nat`, commutative - `06_comm_mul` is a library
entry), and every structure below needs a *second*, non-commutative product. A second
product is not a tactic and not a rule; it is a new sort of term, so no word opens it.

**Face 1 - Clifford: `v*v = Q(v)` collapses.** For `v = a + b*w` the product is
`(a*a - b*b) + (2*a*b - b*b)*w`, so `v*v = Q(v)` reads as the two equations
`a*a - b*b = a*a - a*b + b*b` and `2*a*b - b*b = 0`, and the second one is false at
`a = b = 1`. Commutativity is what forces the cross term to survive; a Clifford product
needs `e_i*e_j + e_j*e_i = 0` for `i != j`, which in a commutative ring is
`2*e_i*e_j = 0`. Writing the product of two signed pairs as a term is refused before that:
`Goal("a difference is one side of an integer equality: write `a - b = c - d`")`.
What does land is the quadratic-form content, and it is now the entry
`clifford_polarization`: `N(z+w) = N(z) + N(w) + D(z,w)`, 5 steps, aux 4.

**Face 2 - Grassmann: the wedge is not a name.** `wedge(x, y) = wedge(y, x)` gives
`step 2: Unknown("wedge")`: an application is not a term the kernel builds a theorem from,
so a wedge cannot be introduced by writing it. `x ^ y = 0 - (y ^ x)` gives
`Goal("unexpected content after the term")`, and `^` is power, so even the symbol is taken.
An antisymmetric product over the one commutative product would be the zero product, which
states nothing.

**Face 3 - antisymmetry: only the order's, restated.** The smallest statable antisymmetry is
the order's with the witnesses written out,
`forall a b k j. (a + k = b) -> (b + j = a) -> a = b`. It parses, introduces four binders,
and then refuses at `identity` (`identity: the two sides are not one polynomial. Left:
1*(var a). Right: 1*(var b)`) because the step it needs is cancellation, which is the second
gap below. `src/order.rs:147` records `le_antisym` as `none` for the same reason.

**The smallest change that would open it.** One definition, not a rule and not a tactic: a
term sort for a pair of integers (`Z x Z`, the thing `Prop::ZEq` is a *proposition* about),
with a product on it. Then `v*v` is a term, `N` is a function on it, and `v*v = Q(v)` is a
statement that can be refused or proved on its merits instead of failing to parse. Nothing
smaller works: with the norm only on `N x N`, every rotation, every conjugate and every
Clifford product has to be written out as its own polynomial identity, which is why the
four region entries exist and why `clifford_polarization` is the most Clifford the library
can get.

## Cancellation is a Rust theorem and not a script word

The section above, "Hypothesis normalisation: a frame change, not a word", says what is
missing for `add_cancel`. What is new here is the count of what depends on it.

No entry in `library.proofs` names it, and none can: a script's vocabulary is the tactic
list, and `add_cancel` is not on it. The theorems that need it are recorded as owed cells,
and they are three:

- `add/injective` - `src/show.rs:378`, `none("add_cancel")`, the cell the frame change in
  the section above is written for;
- `add/cancellation` - `src/show.rs:338`, `none("add_cancellation")`;
- `le_antisym` - `src/order.rs:147`, `none("le_antisym")`, whose note says the statement has
  to be restated before a script can state it, and which is withdrawn in
  `gates/matrix/withdrawn.tsv`.

`z::z_trans` is the fourth dependant and it is a Rust theorem built on `peano::add_cancel`,
not a library entry; `z_refl`, `z_add_comm` and `z_add_assoc` are the three `z_` entries that
are scripts, and none of them cancels anything.

The measured consequence: the witness form of antisymmetry above parses and refuses at
`identity`, so the only antisymmetry the surface can *prove* is the one it can state without
cancelling - the norm's own symmetry, `N(x,y) = N(y,x)`, 3 steps, aux 2. A theorem the
surface cannot name is a rule only the Rust code has, and that is what these three cells are.

The proportionality family is the same row again, measured: `a*d = b*c` gives `c*b = d*a` only
through `rewrite` (22 steps for a one-line move, because `assumption` cannot match the two
terms), and transitivity and scaling refuse at `identity` outright. Three statements, one gap.


## A binder's type: three places, one of them in the kernel

"Let a script's `forall` bind a declared inductive type" is not one bit, and the count is
what this row is for. `forall o : Bool. o = o` needs three places to agree:

- the reader, which today takes `forall <name>.` and nothing else, so the annotation has to
  be read (`crates/burhan/src/script.rs`, `parse_goal`; the annotation is read and checked
  as of the `Nat`-only commit, and any other name is refused there by name);
- an environment in `burhan` that declares the type, because the elaborator is handed
  `data::Env::new()` - an empty one - so no inductive is in scope for `o : Bool`. The type
  itself already exists in the artifact format: `inductive Bool` with `ctor Bool true`,
  `crates/burhan/src/artifact.rs:1244-1245`;
- the split, and this one is in the kernel: `T::Cases` and `T::CasesOn`
  (`crates/burhan/src/kernel.rs:3397` and `:3465`) both go through `constructor_split`
  (`kernel.rs:2389`), which splits zero/succ and nothing else. No binder carries a type
  anywhere - `Prop::All` holds a name and `Hyp::Var` holds a `String` - so `cases o` on a
  `Bool` binder would split it as a `Nat` and prove the wrong thing, silently.

So the change is the annotation, the environment's signature, and `constructor_split`
reading the variable's type from the environment instead of assuming `Nat`.

The environment cannot come from `burhan-parse`: `crates/burhan-parse` declares the AXML
reader's own five types (`Byte`, `Bytes`, `Nat`, `Res`, `State`) and six definitions, and it
has `burhan` as a **dev-dependency**, so `burhan` calling `burhan_parse::env()` would cycle
and would put a format model in the proof language. The environment has to be declared
inside `burhan`.


## The corner: four identities and a coverage check, no rotation

The corner's proof is the four identities and nothing else: `region_sharp_a`, `region_sharp_b`,
`region_sharp_c` and `region_sharp_d`, 4 steps and 3 aux vars each, 16 steps in total, plus
the coverage check that says those four regions are the whole domain - 8,085 of 8,085 region
points at `a, b, N <= 40` (A 2,282, B 1,981, C 2,241, D 1,581, none uncovered), with the
inequality itself holding over 26,161 points at `a, b, N <= 60` as a check and never as the
reason. The coverage is stated by parallelism, not by rotation: the Voronoi cell of Z[omega]
is the intersection of three pairs of half-planes, its six sides lie in three directions, and
each direction has one parallel side, so the four regions are read off those three pairs and
a point is in one of them by which side of each pair it falls on. The rotation is removed from
the corner's justification: at 27 steps (23 for the invariance, 4 for one sector) against 16
for the four, it explains the symmetry and pays for nothing, so it stays out of the library
and out of the proof, and where it is mentioned it is mentioned as an explanation and marked
as not used. The single statement that would join the four into one - a disjunction over the
regions, or the rotation that would replace them - is not a shape the script has, and it is
not needed: the corner is the four identities plus the coverage.
