# burhan-artifact 1

A proof artifact is a kernel derivation written down. It is not a proof search and
not a source file: it is the derivation itself, one line per kernel step, in
dependency order. The checker replays every line through the kernel's own rule
function and compares the conclusion the kernel produced with the one the file
claims. Nothing in this format decides whether a step is allowed; the kernel does.

**The first exported artifact freezes v1.** Before then, every change and its
reason go under "Changing the format". A checker that does not know a version
refuses it instead of guessing.

## Lines

An artifact is UTF-8 text, one item per line, fields separated by a single tab.
Blank lines are ignored. There is no comment syntax and no trailing whitespace
convention: a line either is one of the sections below or is refused.

The first non-blank line is the version line and nothing else:

```text
burhan-artifact 1
```

The sections the parser reads, in the only spelling it accepts:

<!-- sections:begin -->
env
inductive
ctor
assume
step
theorem
<!-- sections:end -->

## `env` - the inductive environment

```text
env<TAB>count
```

Mandatory, exactly once, before the first `assume` and the first `step`. `count`
is the number of inductive types declared below, and the checker refuses a count
that disagrees with what the file declares. An artifact that carries no
environment cannot state a step for a rule that reads the environment, and the
checker says so rather than pretending the rule is not there.

## `inductive` and `ctor` - the types

```text
inductive<TAB>name<TAB>param;param
ctor<TAB>type<TAB>name<TAB>arg;arg
```

`param` and `arg` are types, in the type encoding below. Constructors come
immediately after the inductive they belong to; any other line closes the
inductive that was open. Three things are refused beyond a malformed line: a
constructor whose `type` is not the open inductive, a constructor that appears
with no inductive open, and - at the environment level - a constructor declared
twice, a constructor declared and missing from the type's map, and a constructor
in the map that was never declared.

## `assume` - the assumptions

```text
assume<TAB>name<TAB>statement
```

Every assumption the derivation rests on is named in the header with its
statement. A step that uses an assumption the header does not declare is refused,
and so is a declared assumption no step uses. "Valid" and "valid if you accept
these" are different sentences and only the second one is true.

## `step` - one kernel step

```text
step<TAB>id<TAB>rule<TAB>args<TAB>premises<TAB>conclusion
```

- `id` is the step's name, used by later steps and by `theorem`.
- `rule` is a rule of the kernel, by the name `kernel.rs` gives it. The table of
  rules and their arities is derived from the kernel's own lists, not written
  down here, because a number written in two places is a number that disagrees
  with itself.
- `args` are the rule's arguments, separated by `;`, each an S-expression; empty
  when the rule takes none.
- `premises` are the ordered ids of earlier steps, separated by `,`; empty when
  the rule takes none. An id may appear in more than one premise position.
- `conclusion` is what the step claims. It is a claim and not an input: the
  kernel produces the real one and the two have to be the same.

## `theorem` - the statement

```text
theorem<TAB>id<TAB>statement
```

Exactly one, and it names the step whose conclusion it claims. The checker
refuses a theorem whose statement is not that step's conclusion.

## Terms, types and propositions

S-expressions, prefix, canonical: one term has one spelling and a term printed by
the printer parses back to the same term.

| node | spelling |
| --- | --- |
| literal | `0`, `1`, `2`, ... |
| variable | `(var x)` |
| successor | `(succ t)` |
| addition | `(+ a b)` |
| multiplication | `(* a b)` |
| constructor | `(sym NAME t;t)` |
| type parameter | `(param A)` |
| the inductive itself | `(self)` |
| named type | `(named T t;t)` |
| function type | `(arrow t;t)` |

Propositions: `(= a b)`, `(<= a b k)`, `(all x p)`, `(and p q)`, `(or p q)`,
`(imp p q)`, `(not p)`, `(false)`, `(exists x p)`, `(pow a b c)`.

## What is refused

Every refusal below has a test that breaks it, so a checker that refuses nothing
and a checker that refuses everything both fail:

1. a first line that is not the version line;
2. a section name that is not one of the sections above;
3. a rule name the kernel does not have;
4. the wrong number of arguments or premises for the rule;
5. a conclusion the kernel did not produce;
6. a premise that names no earlier step (missing, forward, or the step itself);
7. a step nothing uses;
8. a theorem whose statement is not the conclusion it names;
9. an assumption a step uses but the header does not declare, and a declared
    assumption no step uses;
10. an environment line missing, repeated, after content, or carrying a count
    that disagrees with the declarations.

## Not in this format, and why

Decided before the first export so that none of these arrives later as a
surprise:

- **no theorem name.** The `theorem` line carries the statement. A name is
  metadata the checker cannot verify, and the caller already knows what it asked
  for.
- **no source, author or timestamp.** Provenance is not checkable, and a field
  that is never checked is a field that is wrong silently.
- **no kernel version or rule count written in the file.** The rule table is
  derived from the kernel at build time. A number written into an artifact goes
  stale the moment a rule is added, and a stale number in a proof file is a claim
  about the kernel that is no longer true.
- **no fingerprint or hash inside the file.** A file cannot carry its own hash and
  be checkable by it. A caller that wants content addressing hashes the bytes.
- **no comments.** A comment syntax is a second grammar to keep in sync, and this
  file exists to be the one grammar.
- **no local hypotheses.** The only hypotheses a derivation may carry are the
  header assumptions. A case hypothesis - what an induction's `cons` case needs
  for its recursive argument - cannot be written down yet, so a derivation that
  needs one cannot be an artifact. This is a named limit, not an oversight: it is
  why the kernel-level induction derivation in the tests is a `#[test]` and not an
  artifact file.

## Emitting: the recorder is the only route

An artifact is not reconstructed after the fact. A `Thm` does not carry its own
derivation, so a step is written down at the moment the kernel makes it, by
`artifact::Recorder`, which takes the theorem the kernel returned and writes the
rule, the arguments and the premises, and reads the conclusion off that theorem.
The recorder is a witness, not a second calculation: it returns the same `Thm`
the kernel returned, so a proof with an artifact and a proof without one are the
same proof.

**The recorder has to be the only route, not an extra one.** A witness on some
calls means some proofs have artifacts and some do not, and "we emit artifacts"
would be half true, silently. The 77 direct `kernel::` calls in `prove.rs` and the
builders in `peano.rs` are exactly where a recorder gets walked past. So the item
is not done until a gate fails on a direct call to a kernel rule from outside the
recorder - a `use`-scan as the stopgap, a crate boundary as the real fix, the same
shape as the independence limit above.

## Changing the format

Before the first export, changes to v1 are recorded here with their reasons.
After that export, a change to the format needs `burhan-artifact 2` and a reason
that explains why the difference is worth a new version. A v1-only checker
refuses v2, and a v2-aware checker reads v1 under the v1 grammar.

- Before first export: allow an earlier step id in more than one premise
  position. `trans(s1, s1)` is valid when `s1` is reflexive, and congruence can
  likewise use the same proof on both sides. The old refusal rejected these
  proofs and forced emitters to duplicate steps. Order and arity still matter.

Tests compare the spec and parser section lists in both directions.
