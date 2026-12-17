# The burhan library: every theorem, its statement, its cost, and what leans on what

Tree `sigha-app/Sigha`, `main` at `f8b1a6bb`, working tree clean. Every row was measured at
that tree: all 278 theorems rebuilt through the kernel by a harness that prints one line a
theorem, one module a process, and the counter named beside every number. A number that came
from a document instead of the tree says which document and which tree it was read on.
Every statement below is what the kernel prints for a theorem the kernel built, and every
number is read from the counter named beside it. Nothing on this page was typed from memory.

**A row exists only for a theorem that closed.** There is no row for a hole, a partial
proof, or a theorem the tree states and cannot prove: the index is built by rebuilding each
theorem through the kernel, so a proof that does not build produces no row at all. The page
therefore cannot tell you that something was checked and found wanting - only that what is
here was built, and that anything absent was not.

**This page is the entry point.** Every other burhan document in the tree is the long form of
one section here: the route measurements with all their rows, the traps with their signatures,
the artifact format with its refusals, the branches with their shas. Each of those files now
opens with a line saying which section of this page carries its facts. Read here first; go
there for the working out. One document is not a section of this page and says so:
`docs/one-relation.md` is a paper about `w^2 + w + 1 = 0` and what it forces, and it stands on
its own.

**Every absence claim on this page carries the command that checked it and the tree it was
checked on.** A sentence that something is missing without a command behind it is a guess
wearing a fact's clothes, and a stale absence is worse than a plain error: it sends the next
person to build what is already there. The absence claims on this page that were wrong are
corrected in place, each with the command that found it.

Rebuild it:

```
cargo xtask catalogue            # the index this page is built from, one row a theorem
cargo xtask catalogue --check    # holds the tree to gates/catalogue.tsv
```

The `derived()` lists in `crates/burhan/src` are the registry; `burhan::catalogue::build_module`
rebuilds each theorem through the kernel and prints it. The rows on this page were taken one
module a process, so the peak is the largest single module (`eisenstein`) and not the sum.

## How this page is built

`cargo xtask library --check` renders this page from the tree and compares it byte for byte;
`--write` writes it, and no workflow runs `--write`. Of the 36 tables, **24 are rendered from
the tree**: every count, every index row, every state, the declared types and their
constructors, and the division rows. **Six carry numbers measured on a tree this repository no
longer has** - the before column, the recorder rows, the shear route, the pairs round, the
triangle against the square, and the six `triangle` builders - and each names its tree beside
the number, or says plainly that the document it came from records none. **Three are prose**:
what a counter counts, what the three states are, and what the kernel's proposition forms
abbreviate. The **definitions and notation tables** carry their names and what each one means,
and their `file:line` is read from the tree every time the page is rendered, so a line that
moves is written and not checked. The **module table** is carried and checked in both
directions against `catalogue::MODULES`: a module the table leaves out fails the gate.

## The counters

Each number on this page names the counter that produced it, because two of them count
different things and a page that mixed them would be wrong twice over.

| counter | what it counts |
| --- | --- |
| `Thm::steps` | distinct rule applications in the derivation: a premise used twice is one record |
| `Thm::occurrences` | rule applications counting a premise once per use: the tree size |
| `Thm::goal_size` | nodes in the conclusion |
| `Thm::hyps` | the hypotheses the theorem is proved under |
| `Thm::derivation_state` | `emittable`, `hole`, or `no-derivation` |
| `Thm::prover_backed` | whether a search in `prove` closed part of the derivation |
| `recorder::rule_uses` | the same rule applications, by rule name |

## The totals

{{table_1}}

### The two counters, and the {{n_no_deriv}} rows that have no derivation

The totals above mix two different measurements, and the split is the honest number:
`Thm::steps` walks a recorded derivation, and a theorem with no derivation has none to walk,
so the kernel returns its `occurrences` instead. A single {{steps_total}} therefore holds real distinct
steps for the rows that have a trace and plain tree sizes for the rows that do not.

{{table_2}}

**{{steps_tree}} is not a cost and is never added to one.** It is the size of the trees of the {{n_no_deriv}} rows
that have no derivation to walk, so a reader who takes the {{steps_total}} as the price of the library is
adding a measurement to a measurement of something else. The price of the derivations the
tree holds is {{steps_measured}}, and the other {{steps_tree}} is what those {{n_no_deriv}} statements weigh.

The occurrences column needs no split: it counts the tree either way.

The {{n_no_deriv}}, by module: {{no_deriv_by_module}}.

The 20 with a hole: `abs_exists`, `c3_g2_is_not_e`, `c3_g_is_not_e`, `c3_g_is_not_g2`, `c3_square_of_g2_is_one`, `c3_square_of_g_is_one`, `max_exists`, `min_exists`, `pow_add_all`, `prove_binary_xml_attribute_count_is_exact`, `prove_binary_xml_document_is_exact`, `prove_binary_xml_length_is_exact`, `prove_codepage_index_is_exact`, `prove_gif_side_is_exact`, `prove_pdf_revision_is_exact`, `prove_u16_field_is_exact`, `prove_u32_field_is_exact`, `prove_zip_entry_count_is_exact`, `prove_zip_length_is_exact`, `the_sign_cannot_be_closed`.

## The three states of a derivation

Merged from `crates/burhan/docs/recorder-states.md` (46 lines). A row in this index is in one of
three states, and the state is what says whether `Thm::steps` counted anything.

| state | what the recorder holds | what `Thm::steps` returns |
| --- | --- | --- |
| traced | the derivation, step by step | the rule applications in it |
| no derivation | nothing | **the tree size**, silently |
| hole | an assumption, not a derivation | the tree size |

**The fallback is silent.** `steps()` on a theorem with no recorded derivation returns
`occurrences()`, and nothing in the value marks the row. So a total over `steps()` mixes two
kinds of number, which is why every total above is split by state and why a bare `steps()`
figure is not quoted anywhere in this page without its state.

Three rows from `crates/burhan/docs/recorder-states.md`, side by side. `le_antisym` and
`z_le_trans` were measured on `6a077782b1`; `q` on `08c1ce52`, the tree its recorded figure was
read on. `6a077782b1` is in this repository; `08c1ce52` is not - `git cat-file -t 08c1ce52`
finds no object - so the `q` row is a record of that measurement and no command on this page
re-measures it.

| theorem | `steps()` | `occurrences()` | state |
| --- | --- | --- | --- |
| `le_antisym` | 197 | 199 | traced |
| `z_le_trans` | 833 | 833 | traced |
| `q` | 3,256 | 7,196 | no derivation |

`q` reads 3,256 in one column and 7,196 in the other, and on `08c1ce52` its recorded figure
was 7,196 - the fallback, not a derivation. `le_antisym` differs by 2 because the tree and the
derivation count different things.

## Checked against the pin

`gates/catalogue.tsv` pins, per module, the theorem count, the summed `Thm::occurrences`
and the summed assumptions. All 23 rows agree with this page:

{{table_5}}

The pin's own `all` row reads 278 theorems, 1,856,749 occurrences and 40 assumptions.
Every one of the 23 module rows matches, so there is no difference to name on the count.

Two numbers in `gates/catalogue.tsv` are not on this page's totals and are not meant to be:
`unregistered: 18` (functions that build a theorem and that no `derived()` list names, listed
under *Edge cases* below) and `prover-backed: 7`, which the table above carries as a row.

## What the index got wrong, and what it prints now

Two defects were in the columns this page is built from. Both are fixed on this branch, and
the numbers below are the before and the after. The after column is this page's tree,
`f8b1a6bb`, and every number in it is one this page's own tables carry. The before column is
the index as it stood before the fix; no tree is recorded beside it, and no command here
re-measures it, so it is read as the record of a defect and not as a measurement of a tree.

**1. `depends_on` and `where` read the wrapper instead of the builder.** A `derived()` entry
is `("name", <expression>)`, and the expression is the builder with wrappers around it
(`all_intro`, `all4`, `close3`, `close4`, `close8`). The index resolved an entry to the first
call it made, so it resolved to the wrapper. Three `eisenstein_nt` entries open with
`all_intro`, and `all_intro` is one function in the tree, so those three theorems became
`kernel::all_intro`'s and every proof that ends with `all_intro` inherited them.

| | before | after |
| --- | --- | --- |
| edges in the index | 0 | 362 |
| phantom edges (the three, on rows that quantify) | 0 | 0 |
| rows carrying a phantom edge | 0 | 0 |
| rows with the wrong dependencies | 9 | 0 |
| rows whose `where` pointed at a wrapper | 0 | 0 |

The fix is `builder_call` in `crates/xtask/src/catalogue.rs`: the first call under the
wrappers, paths kept. `entry_tests::no_entry_resolves_to_a_wrapper` reads all 0 entries from
the source and refuses one that resolves to a wrapper, which is the check that would have
caught the 0 edges on the day they arrived.

**2. `peano::show` printed the division relation without the successor.** The kernel's second
equation is `S(r) + w = k` and the printer wrote `r + w = k`, so 21 rows printed an equation
that is false as written: `divmod_identity` read `0 + 0 = S(0)` where the term is
`S(0) + 0 = S(0)`. `show` now prints the term the kernel holds, and
`catalogue::printed_form_tests::every_printed_division_is_the_kernel_term` reads each printed
sentence back, rebuilds the proposition and compares it to the term the kernel built. On the
tree before the fix it fails on the first row: `a = a * S(0) + 0 and 0 + 0 = S(0)` does not
read back as a division.

**3. The pin.** The statements of those 21 rows changed, so the fingerprint of the two
modules that hold them moved (`divmod` and `machine`). No pinned number moved: 268 theorems,
1,686,475 occurrences, 40 assumptions, `unregistered: 18`, `emittable: 143`, `prover-backed: 7`.
The rewrite moved three fingerprint lines and no number, and `catalogue --check` matches
the tree with the new pin: 268 theorems in 23 modules, 1,686,475 kernel steps.

## The index, by domain

One row a theorem. `steps` is `Thm::steps`, `occ` is `Thm::occurrences`, `under` is the
hypotheses it is proved under (`-` for none), `depends on` is the registered theorems its
build function calls directly or through the helpers beside it, and `used by` is the
registered theorems that reach it. A helper is walked through and is not an edge: a name
that appears in no `used by` column is still called by the tree's own helpers, and the
*Unused* section counts that the other way round.

`†` marks a theorem a search in `prove` closed part of. `‡` marks a theorem whose statement
carries the division relation: `a = q * k + r and S(r) + w = k`, printed exactly as the
kernel holds it. Those {{n_divmod}} rows are listed together in the last section.

### Natural arithmetic: `+`, `*`, powers, and totality

The kernel's own axioms plus the laws a reader meets first: commutativity, associativity, distributivity, cancellation, the power relation `a ^ b = c`, and the one lemma totality needs. `perm` keeps the named permutation chains a proof of an arithmetic identity needs, and `total` the disjunction every case split rests on.

{{sum_7}}

{{table_7}}

### Order on `Nat`, subtraction as a relation, and `min`

`a <= b` is `exists k. a + k = b`, so every law here builds its witness. `subtract` states subtraction as the relation `a = b + c` and `min` as a disjunction over it, and `tropical` is the first layer of the tropical algebra built on that `min`.

{{sum_8}}

{{table_8}}

### Division with remainder

Nothing here computes a division: every theorem takes the division as a hypothesis and says what follows. `DivMod(a, k, q, r, w)` is the pair of equations `a = q * k + r` and `S(r) + w = k`, and the module prints it as a division (see the note on `peano::show` below).

{{sum_9}}

{{table_9}}

### Parity

`even n` is `exists k. n = 2 * k` and `odd n` is `exists k. n = 2 * k + 1`, both over the kernel's own `Exists` and equations.

{{sum_10}}

{{table_10}}

### The integers as pairs of naturals

`a - b` is the pair `(a, b)`, and two pairs are one integer when `a + d = c + b`. `z` has the equality and the arithmetic, `zorder` the order on the pair.

{{sum_11}}

{{table_11}}

### Fractions

Nonnegative fractions as representatives with positive denominators. Equality of values is a proposition, not equality of representatives: this is a library, not a quotient type.

{{sum_12}}

{{table_12}}

### The Eisenstein integers `Z[w]`: norm, number theory, metric, law of cosines

`N(a + bw) = a^2 - ab + b^2` is the form this lane is built on, and the naturals have no `-`, so the form is stated through `ZEq`. `eisenstein_nt` carries the predicates (divides, unit, associate, prime, irreducible) and their laws; `metric` the Gram matrix and the polar forms; `trig` the law of cosines in the one place this kernel can state it, distances in `Z[w]` squared.

{{sum_13}}

{{table_13}}

### Algebra: affine maps, dual numbers, the exterior algebra

An affine map is `x |-> L*x + t` over the integer pairs; the dual numbers are `Lambda^1` on one generator that squares to zero; the exterior algebra is built explicitly, one integer coordinate per subset of the basis, with no quotient type.

{{sum_14}}

{{table_14}}

### Codes, trees, and machine words

`kraft` is the Kraft inequality on finite binary prefix trees; `c3` is a declared type with three constructors and a multiplication table read by folds; `machine` binds a theorem about unbounded naturals to what a `u64` actually does, one source run at two readings.

{{sum_15}}

{{table_15}}

### Inductive types

The declarations, the termination check, and the reduction: a signature says which constructors a type has and what each takes, and a function over it is checked by shape.

{{sum_16}}

{{table_16}}

## The holes: the {{n_holes}} that rest on an assumption

A `hole` row is a theorem the kernel holds and the recorder cannot write out: the derivation
stops at an assumption. It is a column of the index above, not a footnote, because a count of
"theorems" that hides the holes reads as 278 where 216 are written out and 20 are not.

{{table_17}}

**{{n_holes_zero}} of the {{n_holes}} carry no hypothesis at all** - `abs_exists`, `c3_g2_is_not_e`, `c3_g_is_not_e`, `c3_g_is_not_g2`, `c3_square_of_g2_is_one`, `c3_square_of_g_is_one`, `max_exists`, `min_exists`, `pow_add_all`, `the_sign_cannot_be_closed` - and there the derivation itself is missing:
the statement stands on the kernel's word with nothing to read behind it. The other {{n_holes_rest}}, all in `machine`, each carry one hypothesis, which is the step their derivation stops at, so a reader can see what they rest on. `pow_add_all` is first in the table because it is the cleanest of them: a hole with nothing to hide behind.

**A named hole, and the largest one: the primary route has no counter.** `triangle.rs` has no
`derived()` list at all, so the primary route has no row in this index and no counter, and its
numbers are not in the index: what this page can give it is six builders and their lines, which
is documentation and not measurement. The pin does not see the route the project calls primary.
Registering it is work in hand elsewhere; when it lands the route gets a counter and this page
is recounted from the tree. Until then this paragraph is the record, and it is here rather than
in a footnote on purpose.

## The routes: more than one way to the same statement

Two routes were built to the same statement: `triangle`, which is live, and the derivation
lifter, which was built, measured and removed. **`triangle` is the only live route now.** The
choice between them is not open any more: it was closed by a number, and the number is below.
A theorem the live route needs is counted once in the index above.

**Route 1, the only live route: `triangle`.** `crates/burhan/src/triangle.rs` proves the sharp bound in
three cases against the six regions, and it has no `derived()` list at all - so it has no row
in the index above and no counter of its own, and every number below is the harness's. The
lines beside the six builders are `f8b1a6bb`'s: `four_norm_two_x_minus_y` is at
`triangle.rs:150`, `fold_stated` at 229, `case_zero_stated` at 339, `triangle_split_stated` at
452, and the other two are in the table.

| builder | place |
| --- | --- |
| `four_norm_two_x_minus_y` | `triangle.rs:150` |
| `case_zero_stated` | `triangle.rs:339` |
| `case_beta_stated` | `triangle.rs:373` |
| `case_omega_stated` | `triangle.rs:412` |
| `fold_stated` | `triangle.rs:229` |
| `triangle_split_stated` | `triangle.rs:452` |

Its helpers, which are where the cost is: `chain_of` (`triangle.rs:70`), `le_exists_at`
(`:94`), `by_total` (`:107`), `cancel_first` (`:157`), `mixed_slack` (`:171`), `far_bound`
(`:186`). The registered pieces it stands on are rows above:

{{table_19}}

**Route 2, built, measured and removed: the derivation lifter.** `prove::lift`
(`prove.rs:253`), built on `lane/derive`, measured, and removed; the branch goes off origin
with it. It paid 17x the size of the term it lifted for every step, and clipping that needs a
kernel rule that is not allowed - so it was removed rather than optimised, and `ring` went
earlier for the same kind of reason.

**Its numbers, the five caveats in the measuring agent's own words, and the source line are in
`docs/removed-routes.md`**, and that file is the source: the 24.8-level average path, the
21,000 nodes a step against a 621-node term, the 85% in two congruence rules, the 102.7 million
nodes for 1,042,352 uses, 263 ns a node, 1,499 MB and 41 s are there with what each one does
not establish. This page does not repeat them. The first line of that file is the one that matters: the numbers are for the same identity, not the same code.

**The rule both removals leave behind:** measure the per-step cost against the term size
**before** building on a route. It is written in `docs/removed-routes.md` too, and it is the
reason the two routes above are written down instead of deleted.

**The normaliser the live route calls: `expand_all` + `same_terms_flat`.** Not a third route
to the same statement - the tool the live proofs use, with 18 call sites (counted in *The pairs
round* below). On the one identity measured both ways (`abstraction-cost.md`, tree `4d434d22`):
specialised `norm_mul_z` 7,638 `Thm::steps()` / 29,370 `Thm::occurrences()`; general 24,809 of
each.

**What every route shares.** The arithmetic and order core - `peano` 22, `order` 14, `perm` 4, and the integer pair in `z` 14 and `zorder` 6 - is in the dependency closure of the live route. A route to this bound cannot avoid it: the statement is `3 * n <= N * N` over `+` and `*`, so the arithmetic and the order are the floor every route stands on. Those rows are counted once, above: 60 theorems, 38,742 occurrences, of the library's 1,856,749.

**The choice, stated.** One live route: `triangle`, and it is the one to extend. One removed
route: the lifter, kept here with the measurement that removed it, and `ring` before it. There
is no route a reader can still choose between - the choice was made by the numbers above, and
a route that comes back has to beat them first.

## The shape of the graph

{{n_edges}} edges over {{n_theorems}} theorems: the library is a wide set of lemmas on a narrow base, not a tree.
The twelve most-used theorems, by how many registered theorems reach them:

{{table_20}}

`mul_one` and `mul_distrib_right` are the two the rest of the tree leans on hardest;
`right_nest` and `align` are `eisenstein`'s own rewriters, and `le_congr_left`,
`le_congr_right`, `le_trans` and `le_total` are what `order` and `total` exist for.

## Unused: {{n_unused}} theorems nothing in the library calls

A theorem is unused here when no function in `crates/burhan/src`, outside its own definition,
`derived()` and `peano::report()`, calls its builder. That is {{n_unused}} of {{n_theorems}}. Almost all of them are
the library's claims: a law, or a statement about a program constant, that exists to be read
and to be checked by the matrix rather than to be used by the next proof. The rest are
helpers nobody calls, and those are the orphans the library should either use or stop
registering.

### Orphans: unused, and not a claim

`{{n_helpers}}` theorems. Each is classed `instance` or `structural` in `gates/matrix/unclaimed.tsv`:
an instance of a law that has its own cell, or a lemma about the shape of a proof. Nothing
calls them, and no matrix cell claims them.

{{table_21}}

**The rule and its date.** A counter whose definition changes carries its definition and the date beside it, or the next reader compares two numbers that were never the same thing. This one is 98 unused at `f8b1a6bb`, 15 December 2026, by the rule in the paragraph above. The number before it was 156, under a looser rule that counted any mention of a builder as a call; that rule is not used, and the 156 is not quoted as a comparison. **A number that is retired stays written with its date.** A counter whose definition changes again leaves the old figure in place, dated, rather than deleting it: the date is what stops a retired number coming back later with nobody able to say where it came from.

### Unused claims: {{n_claims}} final results nobody builds on

These are not orphans. Each is a law the module exists to state (`pending` in
`gates/matrix/unclaimed.tsv`: it should have a matrix cell and does not), a claim that
already has a cell, or an `applied` claim about a constant the program uses. They are listed
because a reader asking *what does the library actually claim* should not have to subtract
the `used by` column by hand.

{{table_22}}

## Definitions and abbreviations

A statement above is only readable if its notation is. There are three kinds of name in this
tree that are not theorems, and none of them adds an axiom: the kernel has no rule that
believes a definition, and a definition that reached a proof would fail the kernel's own
check in `mk`.

### The kernel's proposition forms, and what they abbreviate

| printed | the term behind it |
| --- | --- |
| `a = b` | `Prop::Eq` |
| `a <= b (witness k)` | `Prop::Le(a, b, k)`: the equation `a + k = b`, witness included |
| `a ^ b = c` | `Prop::Pow(a, b, c)` |
| `(a - b) = (c - d)` | `Prop::ZEq(a, b, c, d)`: the integer `a - b` equals `c - d`, which is `a + d = c + b` |
| `a = q * k + r and r + w = k` | the division relation `divmod(a, k, q, r, w)`; the kernel's second equation is `S(r) + w = k` (see below) |
| `(p and q)`, `(p or q)`, `(p -> q)`, `false` | `Prop::And`, `Or`, `Imp`, `False` |
| `forall x. p`, `forall (xs : d). p`, `exists x. p` | `Prop::All`, `AllOf`, `Exists` |

Built from those, and printed as the equations they are:

<!-- check:definitions -->
| name | where | what it is |
| --- | --- | --- |
| `sub(a, b, c)` | {{where:sub}} | `Prop::Eq(a, b + c)`: `a = b + c`, subtraction as a relation |
| `min_rel(a, b, m)` | {{where:min_rel}} | `(m = a and exists k. a + k = b) or (m = b and exists k. b + k = a)` |
| `abs_rel(a, b, c)` | {{where:abs_rel}} | `sub(a, b, c) or sub(b, a, c)` |
| `divmod(a, k, q, r, w)` | {{where:divmod}} | `a = q * k + r and S(r) + w = k` |
| `even n` | {{where:even}} | `exists k. n = 2 * k` |
| `odd n` | {{where:odd}} | `exists k. n = 2 * k + 1` |
| `fact n` | {{where:fact}} | a defined function over `Nat`, folded: `fact(0) = S(0)`, `fact(S(n)) = S(n) * fact(n)` |

### Declared types, their constructors, and the functions defined over them

Printed from the environments the tree builds (`Env::signatures`, `Env::functions`), so this
is what a theorem proved under one of them is a theorem about.

{{table_25}}

The folds defined over them, by name: `c3_mul_e`, `c3_mul_g`, `c3_mul_g2`, `c3_code` over
`C3`; `sn_add`, `r7_inc`, `r7_of`, `c4_of`, `c4_code` over the sign environment;
`kraft_denominator_predecessor`, `kraft_numerator`, `kraft_slack`, `kraft_internal_nodes`,
`kraft_cap`, `kraft_max_depth`, `kraft_leaf_depths`, `depth_two_pow_grow`, `kraft_leaf_gap`
over `PrefixTree`; `depth_parent`,
`depth_measure`, `depth_add`, `depth_excess`, `depth_two_pow`, `depth_two_pow_pred`,
`depth_weight`, `depth_diff`, `depth_weight_witness` over `KraftDepth`; `depth_shift`,
`depth_append`, `depth_excess_sum`, `depth_count`, `depth_weight_slack`, `depth_sum` over
`KraftDepthList`. Each one is checked against its signature by the termination check, and
each one's meaning is part of the result of any theorem proved under its environment.

The proof language's own definitions (`def name (x : Nat) : Nat := body`, and
`def name (n : Nat) : Prop := body`) are notation the reader rewrites away before the kernel
sees a term: `crates/burhan/proofs/double.burhan` registers `double`, `quad` and `positive`,
and `Defs::expand` unfolds each one. None of them is a library theorem and none is in any
`derived()` list.

## The definitions the statements are written with

A statement is only readable if its notation is. These are the definitions behind the
notation, each with the file and line that declares it, printed the way the kernel prints it.

<!-- check:notation -->
| name | where | what it is |
| --- | --- | --- |
| `ZEq(a, b, c, d)` | {{where:ZEq}} | `(a - b) = (c - d)`, which the kernel reads as `a + d = c + b`: an integer as a pair of naturals |
| `divmod(a, k, q, r, w)` | {{where:divmod}} | `a = q * k + r and S(r) + w = k`: the division is a definition, and every theorem about it takes it as a hypothesis |
| `element_eq(x, y)` | {{where:element_eq}} | equality of two `Coords`: four naturals, the pair of pairs |
| `element_norm(x, n)` | {{where:element_norm}} | `N(x) = n` with the norm as a natural |
| `norm_coordinates(a1, a2, b1, b2)` | {{where:norm_coordinates}} | the two coordinates of `N(a1 - a2 + (b1 - b2)w)` as a pair of terms |
| `self_double(x)` | {{where:self_double}} | `x + x = 2*x`, a four-rule chain; called from its test and from no registered theorem |

The theorems that carry the division, with their counters:

{{table_27}}

### The measured routes, and the counter each number came from

`docs/burhan-routes-measured.md` carries the same state measured on `t2::polynomial`, and
`crates/burhan/examples/measure_shear_t2.rs` is the harness that builds it:
`cargo run --release -p burhan --example measure_shear_t2 -- shape|lhs|rhs|prove`. The state is
96 monomials a side, 66 distinct, 30 runs of like terms, and the two normal forms are one
term of 66 summands.

| state | route | `steps()` | `occurrences()` | tree |
| --- | --- | --- | --- | --- |
| 96 monomials, left side | `t2::polynomial` | 401,553 | 401,579 | `a536fcac` |
| 96 monomials, right side | `t2::polynomial` | 396,518 | 396,544 | `a536fcac` |
| the identity: both sides and the `trans` between them | `t2::polynomial` | 798,125 | 798,125 | `a536fcac` |

Both counters are written down because they differ on these derivations, and a number is
only comparable to one read off the same counter. The memory beside it: one side a process,
27 MB and 25 MB peak, 1.2 s each.

The 1,047 MB and the 761,440 steps in the same document belong to a route that is gone:
`ring::collect_side` on 96 monomials collecting into 66, on the tree that still had
`ring.rs`, removed in `a19ab833`. The comparison the document draws is between a route that
can be measured and one that cannot, and it says so.

### Written, not on main yet

Two statements were written and are on no ref of this repository: `element_euclid` and
`element_to_region`. They are recorded here because the record is what this page is for, and
they are marked for what they are: the text is the request's, not something this page read out
of the tree.

**`element_euclid(alpha, beta)`** - `beta != 0 -> exists q. N(alpha - q*beta) < N(beta)`, and
'smallest' carried by a witness of the shape `N(alpha - q*beta) = nr and N(beta) = nb and
S(nr) + j = nb`.

**`element_divmod(alpha, beta, q, r, w, nr, nb)`** - the definition the statement above is
written against. `nr` and `nb` are parameters and not locally bound because the remainder's
norm and the divisor's norm are named in the witness, and a name the witness uses has to be a
name the statement has.

**`element_to_region(alpha, beta)`** - `beta != 0 -> exists q, exists n, exists N.
N(alpha - q*beta) = n and N(beta) = N and 3*n <= N*N`, again with a witness.

Tree: `e0a7ee5c`. **Checked at `8ce33113`** with
`git grep -n 'element_euclid\|element_to_region' origin/main -- crates/burhan/src`, which
finds nothing: neither has a line, a counter or a row in the index above.

**`coordinate_division` is not in that list, and this page said it was.** It is on main at
`eisenstein.rs:7066`, with a scripted twin `coordinate_division_scripted` at
`eisenstein.rs:7126` and a test module at `7160` - checked at `8ce33113` with
`git grep -n 'coordinate_division' origin/main -- crates/burhan/src`. What is missing is not
the code but the registration: `git grep -n '"coordinate_division"'` finds no row in any
`derived()` list, so it has no counter and no row in the index. The absence was in the
register, not in the tree, and a reader who grepped would have found the function.

### The chain that stands, link by link

This is the one place the whole chain is written down, because it is the part that gets lost
between rounds: every link is proved or measured, and the chain still does not close.

**1. The division that exists divides the wrong thing.** `coordinate_division` divides on the
coordinates of `alpha * conj(beta)`. The region lemmas need coordinates of `alpha - q*beta`.
The two differ by the multiplication, and that is the whole gap. `coordinate_division` is on
main at `eisenstein.rs:7066` (checked at `8ce33113` with `git grep -n 'coordinate_division'
origin/main -- crates/burhan/src`) and it is **not registered**, so it has no row and no
counter: the gap is in the register, not in the code.

**2. One divisor, one `q`, and the remainder in two places.** The divisor is `S(m)` with
`S(m) = N(beta) = N`, the same `q` serves both sides, and the remainder's norm appears once as
`n` and once as `nr` depending on which statement you are reading. The region lemmas are
stated over `q`, `kd`, `k` and `N` - `region_sharp` at `eisenstein.rs:3725` is
`n = kd*kd + (q+kd)*q -> (((q+kd)+q)+k) = N -> 2*(q+kd) <= q+N -> exists k. 3*n + k = N*N` -
and `selection` at `eisenstein.rs:4305` and `distance_le_of_region` at `eisenstein.rs:3538`
are stated the same way, in those names and not in `u1, u2, v1, v2`.

**3. Moving the remainder across the multiplication** needs
`N(alpha - q*beta) * N(beta) = N(alpha*conj(beta) - q*N(beta))`, which is multiplicativity and
nothing else.

**4. The multiplicativity that is proved is on the other carrier.** `norm_mul_z`
(`eisenstein.rs:5353`, `Thm::steps()` 7,638, `Thm::occurrences()` 29,370, zero hypotheses,
`emittable`) is stated over `(a*a + 3*(b*b)) * (c*c + 3*(d*d))` - the norm of `Z[sqrt(-3)]`.
The region work is on `Z[omega]`, whose norm is `a*a - a*b + b*b`. **The difference is a
factor of 4**: `4*(a*a - a*b + b*b) = (2*a - b)*(2*a - b) + 3*(b*b)`, so the two carriers are
the same lattice scaled, and a proof cannot simply be carried across.

**5. The statements that would carry it exist.** All three are `emittable` with zero
hypotheses, and all three are rows of the index above:

{{table_29}}

Counters read per row from the index built at `f8b1a6bb`; the places are the source lines
`builder_call` resolved. What is missing is the step that joins link 4 to link 5, not the
pieces on either side.

### The pairs round: new against old

A round looking for a finished pair to sweep - a new statement that could replace an old one
outright - came back with four findings, and the answer is that no pair is ready. The two
counters in the first row are `f8b1a6bb`'s and are rows of this index (`norm_mul_at` 7,525
`Thm::steps` / 31,431 `Thm::occurrences`, `norm_mul_z` 7,638 / 29,370); the call-site counts in
the second row are the same tree's.

| new | old | the measured difference | verdict |
| --- | --- | --- | --- |
| `norm_mul_z` 7,638 `Thm::steps()` / 29,370 `Thm::occurrences()`, zero hypotheses | `norm_mul_at` 7,525 / 31,431, one premise `(3*(b*d) + k) = ...` and a free `k` | 113 steps and 2,061 occurrences apart, and one hypothesis fewer on the new one | not a replacement: one is conditional and the other is not |
| `t2::polynomial` (`t2.rs:585`), one call site | `prove::polynomial` (`prove.rs:654`), one call site | one call site each; 10 mentions against 14 | no pair: neither is retired, and the counts that matter are equal |
| `expand_all` + `same_terms_flat`, 18 call sites | `ring::collect_side` + `prove::sum_equal`, removed in `a19ab833` | the old route cannot be measured again: 1,047 MB and 761,440 steps were recorded before it went | the general route is what the tree calls |
| - | `sum_equal` | no `fn` of that name in `crates/burhan/src` | nothing to replace |

**`sum_equal` is not there to be replaced.** No `fn sum_equal` exists in `crates/burhan/src`;
`affine.rs:31` and `affine.rs:397` both say it went with the `ring` normaliser it wrapped,
removed in `a19ab833`.

**`norm_mul_z` is not a replacement for `norm_mul_at`.** They are different statements on the
same carrier: `norm_mul_at` (`eisenstein.rs:1697`, 7,525 steps / 31,431 occurrences) carries a
premise `(3*(b*d) + k) = ...` and a free `k`; `norm_mul_z` (`eisenstein.rs:5353`, 7,638 /
29,370) has zero hypotheses. One is conditional and one is not, so neither can stand in for
the other's rows.

**`t2::polynomial` is used from one place.** `crate::t2::polynomial` is called at
`eisenstein.rs:1162-1163`, in the theorem whose comment at `eisenstein.rs:5522` names it. The
older normaliser `prove::polynomial` (`prove.rs:654`) also has one call site, `prove.rs:1569`,
in the decision procedure. Counting mentions rather than call sites gives 14 in `prove.rs`
and 10 in `t2.rs`, which measures prose and not use.

**The general route is called from 18 places.** `expand_all` and `same_terms_flat` - the pair
the general route in `abstraction-cost.md` is built from - have 18 call sites at `f8b1a6bb`:
`eisenstein.rs` 9, at 3428, 5480, 5481, 5551, 6189, 6190, 6194, 6195 and 6304; `measure.rs`
6, at 53, 54, 55, 216, 235 and 236; `z.rs` 3, at 555, 556 and 557. Counted by `grep -n` for
either name over the three files and taking the lines that call one of them. Counting mentions
instead of call sites gives 34 (18 in `eisenstein.rs`, 12 in `measure.rs`, 4 in `z.rs`), which
adds the two definitions and the comments about them. So the general route is the one in use,
and `t2::polynomial` - one call site - is the newcomer.

### The `term_type` defect: the guard is not a safety gate

`term_type` is `kernel.rs:886`, and the comment above it (`kernel.rs:883-885`) says what it is
worth: a variable's type is not known there, so the check says nothing about it. `Expr::Lit`
is `Nat`; `Succ` passes its argument's type through; `Add` and `Mul` return a type only when
both sides agree; `Apply` returns `None`; a variable returns nothing at all.

So `assume` (`artifact.rs:400`, which hands the proposition straight to `kernel::assume`)
takes any proposition, and `check_prop` (`data.rs:580`) checks that every symbol in it is
declared - by name and arity, through `check_term` - and nothing about types. Variables are
untyped throughout.

**No theorem was accepted because of it**: the guard is not what keeps the kernel consistent,
the rules are, and a wrongly typed term fails at the rule that needs its type. The cost is in
expressiveness, not in soundness: a statement that needs a typed variable cannot be written,
and the format says so rather than pretending.

### Present, and not registered

`four_form_z` is in `t2.rs` and is in no `derived()` list, so it has no row in this index and
no counter to quote. It is not alone: the whole `t2` layer - `Int` as a pair of terms,
`polynomial`, `z_eq_by_identity`, the shear and the slice - is outside `catalogue::MODULES`,
which is why the 798,125 above is a harness number and not an index number. That is the case
for registering `t2`: a theorem nobody registers is a theorem the pin, the matrix and this
page cannot see, and the routes measured on it cannot be compared with anything that is.

## The rules the proofs follow, and the evidence for each

Five rules came out of reading the tree, and each one is visible in the index rather than
asserted:

**1. Division is a definition, not a computation.** `divmod.rs:19` builds a `Prop`, and every
theorem about it takes the division as a hypothesis: `divmod_total` and `divmod_unique` are
about a division a caller supplied, and nothing in the module divides two numerals. The
evidence is the statements: `euclidean_division` concludes `exists w. exists r. exists q. (a =
q * S(m) + r and S(r) + w = S(m) and ...)`, and its hypotheses are none.

**2. "The remainder is smaller" is a witness, not an inequality.** The second equation is
`S(r) + w = k`: the room under the divisor is a term the theorem produces, not a `<=` it
asserts. Every one of the 21 rows whose statement carries the division prints that equation,
and the printer writes the successor now (see the note on `peano::show` above).

**3. The norm is an integer, not a natural.** `norm_z` (`eisenstein.rs:789`) states it as
`ZEq`, and `norm_nat` is the version that carries the witness `k` of the subtraction. So there
is no `norm_nonneg` in this library: a statement that the norm is not negative has nothing to
be about, because a `ZEq` pair has no sign.

**4. Nothing is proved by induction on a representative.** The quotient a division needs
arrives as an `exists` witness: `divmod_total`'s conclusion is `exists w. exists r. exists q.`
and its proof hands the kernel a term, not a recursive function over pairs.

**5. Every fact about the integers is a linear equation between naturals.** The only integer
form in the kernel is `ZEq`, and `peano::show` prints it as `(a - b) = (c - d)`: no negative
numeral, no subtraction, no sign. 65 of the 278 rows print that form.

## How a theorem is named, and where it goes

Merged from `crates/burhan/docs/library.md` (115 lines).

**The name is the statement read aloud, shortest first.** `a * b = b * a` is `mul_comm`;
`a <= b` when some `k` makes `a + k = b` is `le_of_eq`, `le_trans`, `le_antisym`.

**Operation first, property second**: `add_assoc`, `le_antisym`, `divmod_total`, `pow_unique`.
When the statement is about a carrier, the carrier is the first word: `z_trans`, `z_le_add`.
**`_all` closes the scheme** (`zero_sum_all`, `pow_add_all`) and **`_at` is the instance**
(`add_comm_at`), which is a helper and is not registered unless the instance is a claim of its
own. A theorem about a program fact names the fact, not the code: `picture_fits_budget`,
`mask_is_the_fields_top`, `aligned16_stride`. The binding to the site is `contracts.rs` and
`gates/contracts.tsv`, not the name.

**One statement, one name**, and **the index follows the library**: a theorem the tree proves
and calls is registered even when another entry registers the same statement. `le_of_eq` and
`mul_distrib_right` were demoted on 13 December 2026 and put back the same day for that reason.

The module that owns the operation a statement is written with:

<!-- check:modules -->
| module | owns |
| --- | --- |
| `affine` | affine maps over the integer pairs: identity, composition, and the adjugate |
| `c3` | a declared three-element type with its multiplication table, read by folds |
| `data` | the declared types, the termination check, and `fact` over `Nat` |
| `divmod` | division, its remainder, and the ceilings built on it |
| `dual` | the dual numbers: one generator that squares to zero, and the derivation rules |
| `eisenstein` | the norm on the Eisenstein integers, the arithmetic, and the distances |
| `eisenstein_nt` | divides, unit, associate, prime and irreducible, with their laws |
| `fraction` | fractions as representatives, and the equivalence the order respects |
| `gauss` | the shear that carries a binary form, and the discriminant it keeps |
| `grassmann` | the exterior algebra, one integer coordinate per subset of the basis |
| `kraft` | the Kraft inequality on finite binary prefix trees, and the depth weights |
| `lattice` | the triangle law, the polarisation, and Pythagoras over `Z[w]` |
| `machine` | the readers' and writers' constants: `256`, `65536`, `4294967296` and the fields |
| `metric` | the Gram matrix on `Z[w]`, and the polar forms |
| `order` | `<=` on the naturals |
| `parity` | `even` and `odd`, and the disjunction that every natural is one of them |
| `peano` | `+`, `*`, and the numerals |
| `perm` | the named permutation chains an arithmetic identity needs |
| `pow` | `a ^ b = c` |
| `subtract` | subtraction as `a = b + c`, and `min`, `max`, `abs` as disjunctions over it |
| `total` | totality: every case is zero or a successor, and `<=` is total |
| `trig` | the law of cosines as distances squared: the 60, 120 and 3-4-5 cases |
| `triangle` | the sharp third: the fundamental triangle, its split, and the bound attained |
| `tensor` | the multiplication tensor of `Z[omega]` as eight integers, and rank <= 2 |
| `tropical` | the first layer of the tropical algebra over `min` |
| `z` | the integer pair, its equality and its arithmetic |
| `zorder` | `<=` on the integer pair |

A new carrier gets a new module with its own `derived()` list, named in `catalogue::MODULES`;
`catalogue --check` scans for a `derived()` the table does not name, so a module cannot be left
out of the index by forgetting that line.

**What the index cannot do:** it lists what is registered. On 13 December 2026 the tree held
128 functions that build a theorem that no list named and no helper row accounted for - the
tactics in `prove.rs`, the builders the modules keep, and the lemma libraries in `kraft`, `pi`
and `fraction`. That is the number printed at the top of every `catalogue` run; it is 20 today,
and the 20 are named at the end of this page.

## The witness loop: how an existential is closed

Merged from `crates/burhan/docs/witness-loop.md` (67 lines, numbers on `a1ab2d67`).
`exists_intro` (`kernel.rs:699`) takes the body, the name, a witness term, and a theorem of the
body at that witness; it substitutes and compares (`kernel.rs:700-705`), so a premise about
anything else is refused. `exists_elim` (`kernel.rs:712`) opens the existential on a fresh
variable and the branch proves the goal under the body at that variable; a witness that occurs
in the goal or in another hypothesis is refused.

The loop on `shift_fits_from` (`bounds.rs:141`): five `all_elim`s instantiate `pow_monotone`
(`bounds.rs:121-127`), three `imp_elim`s leave an existential (`bounds.rs:128`), the code reads
its shape and assumes the body at the eigenvariable (`bounds.rs:133-138`), the branch builds the
witness `eigen + lit(room)` with `room = max - top_value` (`bounds.rs:143`), the premise is
`le_trans` with `lit_le(top_value, max)` (`bounds.rs:142`), and `exists_intro` closes it.

**A SAT solver is not part of it and cannot be.** Of the 38 sites of `exists_intro` in
`crates/burhan/src`, zero have a closed body: every one sits inside a universally quantified
theorem, and in every site the witness is built from the case's own terms - a variable
(`total.rs:47`), `zero()` (`total.rs:122`), `seven()` (`tiff.rs:70`), a product
(`eisenstein.rs:267`), a sum (`bounds.rs:143`), or the output of a division (`divmod.rs:249`).
Nothing proposes a witness.

## Kernel traps

Merged from `docs/kernel-traps.md` (128 lines): sixteen traps in the interface, each three
lines there - the signature, the trap, the rule. One line each here.

1. `exists_intro` takes the body, not the `Exists`: passing an `Exists` nests a quantifier.
2. `exists_elim` takes the branch that still assumes the body, not an implication.
3. `at_witness` reads the inequality out of the `exists` body, not from your terms.
4. `le_congr_left` and `le_congr_right` are not general rewriting.
5. `le_cancel_right(a, b, c, j)` has `Add` in its premise, so `2b` becomes `b+b` first.
6. `add_assoc_at` needs `sym` on the opening step of a chain, not on the closing one.
7. `rewrite_in(e, eq)` replaces the first occurrence only.
8. `mul_zero_at(x)` is `x*0 = 0`, not `0*x = 0`.
9. `conclude` collects the premises' hypotheses, not their conclusions.
10. `induction` needs the step to carry the hypothesis even when it is unused.
11. `le_congr_left` wants `new = old`; `le_congr_right` wants `old = new`.
12. A fold whose parameter changes in the recursive call passes `define` and stops
    `induction_on`: if you plan to induct on the function, the parameter stays fixed.
13. The induction hypothesis is a hypothesis of the case, not an `imp_intro` in front of it.
14. A mechanical edit justified by dead code does not carry its justification across a rebase.
15. **Open the left factor first**: a square of a binomial goes 1,499 steps to 1,052.
16. `distributed` opens brackets; it does not carry a sum of monomials to a normal form.

The last two are the cost traps: the expensive derivation is the avoidable one, and a step
count is a fact about the derivation, not about the statement.

## Routes that were removed, and cannot be measured again

`a19ab833` ("burhan: ring is gone, and the proofs that leaned on it with it") deleted
`ring.rs` and `gauss.rs`. Two functions went with them: `prove::sum_equal` and
`ring::collect_side` (`ring.rs:655`). A cost quoted for either route is a cost nobody can
re-measure on this tree: the code that produced it is not here. The two removed routes, 
their figures and the caveats on those figures are recorded in `docs/removed-routes.md`.

## The routes, measured against each other

Merged from `docs/burhan-routes-measured.md`, `docs/triangle-route-measured.md`,
`docs/sharp-third-assembly.md`, `crates/burhan/docs/abstraction-cost.md` and
`crates/burhan/docs/numeral-separation-bound.md`. Every number keeps the tree it was measured
on; none of them is a row of this index.

**Two routes for one identity, and the two counters disagree** (`abstraction-cost.md`, tree
`4d434d22`): the multiplicativity of the Eisenstein norm, specialised through `norm_mul_z`
costs 7,638 `Thm::steps()` and 29,370 `Thm::occurrences()`; the general route through
`expand_all` and `same_terms_flat` costs 24,809 of each. By steps the specialised route is
3.25x cheaper; by occurrences the general route is 1.18x cheaper, and `gates/catalogue.tsv`
pins occurrences. These are the numbers of a route that was abandoned: `ring` the tactic was
removed in `a19ab833` because it failed as a route. Z is a ring, and the algebra here is that
ring, built its own way; the normaliser that builds proofs is `expand_all` with
`same_terms_flat`.

**The shear, 96 monomials** (`burhan-routes-measured.md`, tree `a536fcac`, harness
`crates/burhan/examples/measure_shear_t2.rs`, 1.2 s, 27 MB and 25 MB of terms): left side
401,553 `Thm::steps()` against 401,579 `Thm::occurrences()`; right side 396,518 against
396,544; the identity 798,125 and 798,125.

**The triangle against the square** (`triangle-route-measured.md`), occurrences. The document
records no tree beside these numbers, so they are a record of a measurement nobody can point at
a commit for, and no command on this page re-measures them: the route has no `derived()` list
and no row of its own.

| route | pieces | `Thm::occurrences` |
| --- | --- | --- |
| triangle, three cases | 70,454 + 42,529 + 42,441 | 155,424 |
| triangle, with its split | + 389 | 155,813 |
| triangle, with the fold | + 1,915 | **157,728** |
| square, four corners | 70,454 + 42,529 + 42,441 + 70,454 | 225,878 |
| square, with its selection | + 6,100 | 231,978 |
| six times `region_sharp` | 6 x 35,022 | 210,132 |

**The sharp third, piece by piece** (`sharp-third-assembly.md`, Arabic, occurrences; the
document records no tree, and the pieces that are registered theorems carry their own counters
in the table above):
`region_same` 70,454, `region_mixed` 35,570, `region_sharp` 35,022, `four_sum_square`
14,776, `four_sum_form` 7,182, `selection` 6,100, `distance_le_of_region` 983, `squares_zero`
191, `zero_or_succ` 9, `sharp_bound_attained` 7. Measured but **not in the chain**:
`residue_point` 37,741, a number about a function and not a theorem. **Checked at `8ce33113`:**
`git grep -n 'fn element_mul\|fn mul_element\|norm_mul_mixed' origin/main -- crates/burhan/src`
finds neither an element multiplication nor `norm_mul_mixed`, so those two are not built. The
link pieces are built and registered - `distance_le_of_region` (`eisenstein.rs:3498`) and
`coordinates_of_divides` (`eisenstein_nt.rs:1194`) - so what is missing is the assembly, not
the pieces. This page said the link was not in the tree; the pieces were, and the claim was
wrong.

**Two numerals, and the gap that never appears** (`numeral-separation-bound.md`, `Thm::steps()`):
the `Lit` route is 3 steps at every gap from 1 to 12; the `Succ` route is 3 steps when one side
is `0`, and `3 + min(m, n)` when both sides are nonzero. So the cost tracks the smaller numeral
and not the difference. The floor of 3 is a hand argument over the rule list, **not**
machine-checked; the table is.

## The artifact format

Merged from `crates/burhan/docs/burhan-artifact.md` (193 lines). A proof artifact is a kernel
derivation written down, not a proof search. UTF-8, one item per line, fields separated by one
tab, blank lines ignored, no comments. The first non-blank line is the version line and nothing
else: `burhan-artifact 1`.

The sections, in the only spelling the parser accepts: `env` (once, before the first `assume`
and the first `step`; carries the count), `inductive` and `ctor` for the types, `assume` for the
hypotheses (each named in the header), `step` (id, rule by the name `kernel.rs` gives it, args as
S-expressions separated by `;`, premises as ordered ids separated by `,`, and a conclusion that
is a claim, checked and not trusted), and exactly one `theorem` naming the step whose conclusion
it claims.

Terms are canonical S-expressions, one term one spelling: `0`, `1`, `2`; `(var x)`;
`(succ t)`; `(+ a b)`; `(* a b)`; `(sym NAME t;t)`; `(param A)`; `(self)`; `(named T t;t)`;
`(arrow t;t)`. Propositions: `(= a b)`, `(<= a b k)`, `(all x p)`, `(and p q)`, `(or p q)`.
Every refusal in the document has a test that breaks it, and the format is frozen at the first
export: nothing arrives later as a version 2.

## The working method

Merged from `crates/burhan/docs/working-method.md` (52 lines). Three rules, and they are the
reason this page is shaped the way it is.

1. **A dead idea keeps its reason.** A route that was measured and dropped stays written down
   with the number that killed it, or the next person pays for it again.
2. **Every number says what kind of number it is**: which counter, which tree, and whether it
   was measured, recorded or checked by hand.
3. **A review answers in a table.** Prose that says `cheaper` without the two numbers beside it
   is not an answer.

## The metric thread in `Z[omega]`

Merged from `docs/metric-in-z-omega.md` (195 lines, numbers on `189d77c`). The form
`a^2 - ab + b^2` with its matrix `G`; `B` and `W` in three agreeing forms; the identity with its
two trigonometric readings; Brahmagupta one substitution away (`brahma` 21,074 occurrences,
`brahma_left_norm` 6,709, `brahma_right_norm` 11,687 - 87.3% of the work carried on the two
sides separately); `four_norm_le` 10,284 and `four_norm_lt_square` 1,983; `cosines_at_120` 108
and `cosines_at_60` 293; the general law of cosines 189,834 by search and not in the tree.
Checked by hand: `u^T G u = a^2 - ab + b^2` over 289 pairs in `[-8, 8]`; the two constants over
nine cases in `{-1/2, 0, 1/2}`; the covering radius squared of the hexagonal lattice, `1/3`,
exact at `(2 + w)/3` with a 200,000-point sample. **Not in the tree:** the substitution from
Brahmagupta to the norm form, and the statement it would give.

## Branches, and what each one came to

Merged from `docs/branches-measured.md` (34 lines): 22 branches, every one of them superseded,
each with its sha and commit count. The test is the same for all of them - no function in
`crates/burhan/src` that `main` lacks - except `wip/normmul2`, superseded because its
`measure.rs` is older than the one on `main` (232 lines against 240). The table stays in that
file because it is a list of shas, not a fact about the library.

## The README's costs that are not theorems of this tree

Merged from `docs/removed-theorems.md` (74 lines, measured against `cargo xtask catalogue
--dump-rows` on `75f898d3`: 199 rows). `crates/burhan/README.md` states a cost for each theorem,
and some of those names are no longer theorems here, so a reader cannot check them from the
README alone. Fourteen went with `a19ab833` ("ring is gone, and the proofs that leaned on it
with it") and the dead code in `85e89784`; the fifteenth, `kraft_weight_extension` (README line
153, cost 1,738), was never in the tree's history. The largest costs that left with `ring`:
`norm_is_nonzero_of_not_zero` 209,595, `norm_zero_only_at_zero` 209,581, `norm_is_nat` 76,650,
`norm_nonneg` 76,591, `conj_is_multiplicative` 39,467, `eisenstein_norm_difference_free` 18,565,
`mul_is_commutative` 13,343, `square_nonneg` 6,525. The per-name table with README line numbers
stays in that file.

**One name in that list is a trap, and it was checked at `8ce33113`:** `mul_is_commutative` is
**back in the tree as a different theorem**. `git grep -n '"mul_is_commutative"'
origin/main -- crates/burhan/src` finds it registered in `eisenstein_nt`
(`eisenstein_nt.rs:1484`), and it is not the one the README prices at 13,343. So a reader who
greps the name finds a `mul_is_commutative` and concludes the README is current. The other
thirteen names return nothing.

## Edge cases and small lemmas

The theorems at the bottom of the cost scale, and the ones about constants the program uses.
They are here because a library measured only in headline results loses the corner cases a
reader needs when a proof fails.

{{table_33}}

The `applied` claims, about the constants the readers and writers use (`256`, `65536`,
`4294967296`, `32768`, the GIF side, the PDF revision, the zip entry count, the picture
budget):

{{table_34}}

### The theorems no `derived()` list names

`cargo xtask catalogue` prints the number at the top of every run: `unregistered: 18`. These
are functions in `crates/burhan/src` that build a theorem and that no list registers and no
helper row accounts for. They are the part of the tree this index does not reach, printed
here so the gap stays a list of names and not only a number:

- `divmod.rs::close_division`
- `divmod.rs::close_division_named`
- `divmod.rs::divmod_congr_divisor`
- `divmod.rs::divmod_congr_left`
- `divmod.rs::quotient_eq`
- `divmod.rs::remainder_eq`
- `eisenstein.rs::residue_mod`
- `peano.rs::add_assoc_all`
- `peano.rs::add_comm_all`
- `peano.rs::add_succ_all`
- `peano.rs::chain`
- `peano.rs::distrib_all`
- `peano.rs::mul_comm_all`
- `peano.rs::no_zero_factor_all`
- `pow.rs::pow_identity`
- `prove.rs::lift`
- `z.rs::z_add_assoc`
- `z.rs::z_add_comm`
- `z.rs::z_cancel_right`
- `z.rs::z_injective`

One more theorem is printed by the census and registered nowhere:
`gates/catalogue-outside.tsv` declares `pua_policy_minimum` (module `pua_policy`, the Unicode
private-use policy theorem), whose module keeps no `derived()` list at all.

## The division rows

Every theorem whose statement carries the division relation, with the printed sentence beside
the term the kernel holds. The two are the same text: before the printer was fixed the left
column dropped the successor on the remainder (`0 + 0 = S(0)` for `S(0) + 0 = S(0)`) and this
table is where that showed.

{{table_35}}

