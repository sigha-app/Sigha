# burhan-artifact 1

Its facts are carried in the one library page, `docs/burhan-library.md`, section *The artifact format*. The long form stays here.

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
that disagrees with what the file declares.

The header is not the only place a type can be declared. A step whose rule
reads the environment - `convert`, `subst_eq`, and `induction_on` - ends its
arguments with an `(env ...)` argument carrying the declarations it reads in, and the file's declarations are
the header's together with every step's. That is why a file can prove something
about a fold without an `inductive` line at all: the step that unfolds the fold
says what the fold is. A step that writes `(env)` with nothing in it reads the
header's environment, and a step that names a constructor no declaration in the
file has is refused, with the constructor named in the refusal.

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

Every hypothesis introduced by an `assume` step is named in the header with
its statement. The checker refuses undeclared uses and declarations no step
uses. A declaration used by a step still counts as used if a later rule
discharges it. The checker reports the number of declarations separately from
the actual hypotheses of the final theorem.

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
  the rule takes none. An id may appear in more than one premise position. A
  premise may be labelled `ctor(b1;b2)=id`, which is how `induction_on` says
  which case a premise is and what its arguments are called. The parentheses are
  part of the label even when there are no binders - `nil()` - so a label has one
  grammar and not a special case.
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
| literal | `(lit 0)`, `(lit 1)`, ... |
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
- **no separate syntax for local hypotheses.** An induction hypothesis is
  declared in the header and used by an `assume` step. It does not remain a
  hypothesis of the theorem if the kernel discharges it. The `List` and
  `length` example also needs function definitions, which v1 does not encode.

## Emitting: the recorder is the only route

`Proof::artifact` serializes the derivation of the theorem returned by `auto`.
The recorder calls each kernel rule once and retains its arguments, ordered
premises, and actual conclusion. It emits only steps reachable from the final
proof, not steps from search branches that were discarded. Replay independently
runs the kernel rules and reports the final proposition, remaining hypotheses,
and kernel application count. Record count and application count can differ
when a premise is shared.

The `prove`, `peano`, and `total` modules route their kernel rules through the
recorder. A source test guards that path against direct kernel calls, kernel
rule imports and the old rule macros. This is a stopgap, not a crate boundary:
re-exports and new macros could evade it. Emission also refuses any unrecorded
premise reachable from the final theorem. Kernel callers outside this path are
not promised artifacts.

## Changing the format

Before the first export, changes to v1 are recorded here with their reasons.
After that export, a change to the format needs `burhan-artifact 2` and a reason
that explains why the difference is worth a new version. A v1-only checker
refuses v2, and a v2-aware checker reads v1 under the v1 grammar.

- Before first export: a step that reduces carries the environment it reduces
  in. `convert` and `subst_eq` end their arguments with `(env ...)`, so a file
  proves a theorem about a fold by saying what the fold is instead of relying on
  the header, and a step that names a constructor no declaration in the file has
  is refused.

  What this fixed: the check read the header's declarations only, so the eight
  `emittable` theorems of `c3` - every one of them unfolds a fold or rewrites a
  term under one - were refused with "no inductive the artifact declares has it"
  even though the tree they came from declares that inductive. The header is one
  place a type can be declared, not the only one, and a theorem's file has to
  carry what the theorem reads.

  The alternative - a header environment that every module fills in before it can
  emit - pushes the same table through every caller and still lets a step be read
  against a declaration it never named.
- Before first export: a premise carries the binders of the case it is.
  `induction_on`'s premise label is `ctor(b1;b2)=id`. Before this, the replay
  built one binder named after the constructor, which the kernel reads as a case
  at the wrong names and, for any constructor that does not take exactly one
  argument, as a case at the wrong arity. That is why the theorems of `data` and
  `kraft` that induct could not be written down at all: 42 theorems in the tree
  answer `no-derivation`, and the induction is one of the reasons. A label
  without the parentheses is refused, and a case whose binders are not the names
  its statement uses is refused by the kernel.
- Before first export: allow an earlier step id in more than one premise
  position. `trans(s1, s1)` is valid when `s1` is reflexive, and congruence can
  likewise use the same proof on both sides. The old refusal rejected these
  proofs and forced emitters to duplicate steps. Order and arity still matter.

Tests compare the spec and parser section lists in both directions.
