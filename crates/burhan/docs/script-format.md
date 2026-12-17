# The script format

A proof in this tree is data: a file states a goal and the steps that prove it,
and one interpreter walks the steps over the goal with the tactic functions that
already exist. This page is the format, the contract the interpreter keeps, and
the decisions the format made.

`crates/burhan/src/script.rs` is the code. `crates/burhan/proofs/*.script` are
the scripts this build proves.

## The shape

A script is a goal and a list of steps. A step is a tactic name and its
arguments. Nothing else is in it: no state, no names for intermediate goals, no
place to write a term the step does not use.

```text
script 1
goal: forall a. forall b. a + b <= a + b (witness 0)
steps:
  intros
  le
  exact_law add_zero
```

The same script in JSON:

```json
{"goal": "forall a. forall b. a + b <= a + b (witness 0)",
 "steps": [{"t": "intros"}, {"t": "le"}, {"t": "exact_law", "a": ["add_zero"]}]}
```

`t` is the tactic name, `a` is the list of its arguments as strings, and the
array is the `steps` field of an object that also carries the goal. A step list
without a goal is half a script, so the object is the whole document.

## The text form

```
script 1              the format version, first, on its own line
goal: <goal>          the statement, one line
steps:                the heading
  <step>              one step per line, in order
  <step>
```

- Blank lines are ignored. Nothing else is: a line that is not where it belongs
  is an error with its number.
- The steps are read by `source::parse_steps`, the reader a `:= by` block
  already uses, so a step here means what the same words mean in a module.
- Indentation is free. The reader reads one step per line and does not care
  about the columns.

## The goal

```
goal: forall x. forall y. <term>
```

`forall` binds a `Nat` name and closes over everything after the `.`. The body is
a term in the module grammar, lowered by the module's elaborator, so `a + b`,
`a - b = c - d`, `p /\ q`, `a <= b (witness k)` and `p -> q` mean here what they
mean in a theorem's statement.

The binders are written in the goal because a module takes them from its
declaration header and a script has no header. `intros` is the step that takes
them apart, outermost first.

## The steps

The vocabulary is `source::Tactic`, the surface a `:= by` block writes:

| step | what it does |
| --- | --- |
| `intro x` | takes the binder `x`. A name that is not the goal's binder is refused |
| `intros` | takes every binder and antecedent in reach |
| `rfl` | closes `t = t` |
| `left`, `right` | picks a side of a disjunction |
| `assumption` | closes the goal with a hypothesis in scope |
| `identity` | closes a goal whose two sides are one polynomial in `+` and `*`. It reads a goal and never a hypothesis |
| `exists <witness>` | an `Exists` goal, proved by its body at that term |
| `obtain <fresh>` | opens the last hypothesis, which is an existential, at a fresh name |
| `obtain <fresh> first` | the same, on the first hypothesis that is an existential |
| `exact_law <name>` | closes the goal by citing a library entry at the arguments the goal fixes |
| `no_confusion` | closes a `False` goal from a hypothesis that equates two different constructors, reducing both sides first |
| `trans` | closes an equation goal by chaining two hypotheses, in either orientation |
| `rewrite <a> = <b>`, `rewrite left`, `rewrite right` | rewrites one side of the goal with the hypothesis stating that equation. The step tries both orientations, and a hypothesis whose side is a power is refused |
| `false_elim` | closes the goal from a hypothesis that is `False` |
| `imp_elim` | closes the goal from a hypothesis that is an arrow into it and one that states the arrow's premise |
| `and_intro` | a conjunction goal becomes two goals, left first |
| `or_elim` | proves the goal once from each side of a disjunction hypothesis |
| `carry` | keeps the first hypothesis in the proof without using it |
| `cases` | splits a universal goal into its two constructors. On a hypothesis it opens a conjunction into two hypotheses or a disjunction into two branches |
| `cases <name>` | the same split with the variable written down, for a goal that has taken its binder apart |
| `induction` | proves a universal goal by strong induction on its variable, with the hypothesis at every smaller number in the frame |

That is the whole vocabulary: `source::parse_steps` accepts these words and
refuses anything else as `unknown tactic`. There is no `apply`, no `le`, no
`zeq`, no `eval` and no `constructor`, and a script that writes one is a syntax
error at that line rather than a step that silently does nothing. Two shapes are
worth knowing because the goal's own grammar decides them: a power is only legal
as one side of an equation, so `(3 ^ 2) = 8` is a goal and `(2 ^ 3) = (3 ^ 2)` is
not; and a difference is only legal inside an integer equality, so `a - b = c - d`
is a goal and `(a - b) <= (c - d)` is not.

## The interpreter

```rust
pub fn run(goal: &Prop, steps: &[Tactic]) -> Result<Thm, ScriptError>
```

`run` is one call into `prove::run_script` - the same walker a `:= by` block uses
- and one check afterwards. There is no second walker: a second one would be a
second meaning for the word "step", and then the two would drift.

What the walker guarantees, and what `run` adds:

1. **No hidden state.** A step takes the goal in hand and returns the next goal or
   closes it. The goal is the only thing carried between steps.
2. **No guessing.** Every term a step uses is written in the step. The one tactic
   that would search for a term, `apply`, is refused by name.
3. **No backtracking.** The first step that fails ends the script. The error
   carries the number of the step and what refused it, in the interpreter's own
   words: `step 2 (rfl) does not apply to this goal: ...`.
4. **The kernel checks the result.** Every step is a rule call the kernel makes;
   `run` then checks that the theorem concludes the goal the script stated, and
   that no hypothesis is left undischarged.
5. **A short script is a defect.** Steps that run out with the goal open are
   `ScriptError::Open`, not an unsolved goal: the file claims to be a proof.

A step that would need a rule the kernel does not have is added to the kernel as
a rule, not to the interpreter as a case. `le` was added this way: the tactic
already existed (`tactics::Le`), the surface did not name it, and the step is the
tactic.

## Decisions, and why

- **A version line.** `script 1` first, for the reason `burhan 1` is first in a
  module: a format that can change says which one it is before anything reads it.
- **The goal carries its binders.** See above: `forall x.` is the script's own
  binder syntax, and the term after the last `.` is the module grammar unchanged.
- **The JSON form is lowered to the text form.** Each step object becomes its
  text line and the whole list goes through the same parser, so the two forms
  cannot disagree about what a step is. The JSON reader takes strings, arrays and
  objects and nothing else - a general reader would accept documents this format
  has no meaning for.
- **Unknown fields are refused.** A field somebody wrote and the reader ignored is
  a step that did not happen.
- **`intro x` checks the name.** The engine takes the binder's name from the goal;
  a step that writes a different name would say one thing and do another, so it is
  refused rather than read as a bare `intro`.

## The migration

One theorem is proved by a file: `zorder::derived()` registers `z_le_refl` from
`proofs/z_le_refl.script`, and `zorder::z_le_refl` stays as the hand-built route
the script is measured against.

| | records | uses |
| --- | --- | --- |
| hand-built `zorder::z_le_refl` | 10 | 10 |
| `proofs/z_le_refl.script` | 10 | 10 |

`script::tests::the_migrated_theorem_costs_what_the_hand_built_proof_costs` holds
the two equal, so a change to either route says so. The other four scripts this
build runs are not migrations - they are the coverage the interpreter claims:

| script | module theorem | script records/uses | module records/uses |
| --- | --- | --- | --- |
| `le_refl.script` | `order::le_refl` | 9 / 9 | 8 / 8 |

Where the two disagree the script is the longer one, and the reason is the same
in each row: the module states a scheme (`le_refl(x)`, with `x` free) and the
script states the closed theorem (`forall x. x <= x`), so the script's `intros`
is one `all_intro` per binder that the module never writes. `le_refl` also costs
one record more than that accounts for: the module closes `x + 0 = x` with
`all_elim` of the quantified law, and the script's `exact_law add_zero` builds the
instance directly.

## What `exact_law` matches, and the refusal that reads like a defect

`exact_law <name>` matches the entry's **conclusion** against the goal and the entry's
**premises** against the frame, one hypothesis each. So a goal that is the whole arrow -
`p -> q -> r`, with nothing introduced yet - refuses, while the same statement with
`intros` in front of the step is accepted.

The refusal prints the entry's statement and the goal, and when the goal is the whole
arrow the two strings are identical: the step is comparing the entry's conclusion to an
arrow, not to a statement that differs in wording. It reads like a defect and is not
one - introduce the premises first. A citation of a law whose premises nothing in the
frame states refuses with the premise it wanted and the frame it looked in, which is the
message that says what to do.

## The one counter this moved, and why

`gates/catalogue.tsv` counts the functions in `crates/burhan/src` that return a
theorem and that no `derived()` list names. The migration itself did not move it:
`zorder::derived()` still names `z_le_refl`, and the hand-built function is still
there as the route the script is measured against. What moved it is
`script::run`, the interpreter: it returns `Result<Thm, ScriptError>`, the
signature scan reads that as a theorem builder, and no list can name it because
it is not a theorem - it builds whatever the steps build, at run time, for a goal
the caller states.

So the pin went from 6 to 7 (the builders pile 5 to 6, and `script.rs::run` added
to the list under it). It is raised deliberately and not silenced: the number is
what makes somebody answer for a new function in that pile, and the answer is
that an interpreter is not a theorem the index is missing.
