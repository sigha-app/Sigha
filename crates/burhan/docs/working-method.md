# Working method

Its facts are carried in the one library page, `docs/burhan-library.md`, section *The working method*. The long form stays here.

Three rules that this tree already runs on, written down in one place because two
of them exist only as machinery and the third does not exist at all.

## 1. A dead idea keeps its reason

A list of what was tried and refused is worth more than a list of what works,
because the next person's first idea is usually one of the dead ones.

**Where it already exists.** `gates/laws/*` is this rule for source sites: a site
with no declaration is a decision nobody wrote down, and a declaration with no
site is a record that stopped being true, and both directions fail. `gates/wiring.tsv`
with its `declared unwired` rows is the same rule for commands: a `--check` that no
workflow runs says why, and `cargo xtask checks-wired --check` refuses a check that
is neither reached nor explained.

**Where it does not exist.** A lemma or a proof strategy that was tried and
abandoned leaves no trace. The place for it is `crates/burhan/ROADMAP.md`: one line
per idea, the idea, and what killed it. A line that says "induction on the
exponent, died: the step needs commutativity at a successor, which the library has
only at a literal" is a decision; the same idea re-tried in March is a week.

## 2. Every number says what kind of number it is

Measured, estimated, or from a paper. One of the three, on the number itself.

This tree has measured numbers everywhere and no way to tell them from the ones
that were guessed: a commit message says "1,645 casts" (measured, and the command
is in the trailer) next to "3-5 days" (an estimate) in the same voice. The reader
cannot tell which is which without re-running the first one.

The rule is a word, not a process: `[measured]` with the command, `[estimate]`
with what it rests on, `[paper]` with the citation. It applies to commit
messages, to `ROADMAP.md`, and to anything handed to a person who will make a
decision from it. It does not need a gate: a gate would have to parse prose, and
the point is the author knowing which one they are writing.

## 3. A review answers in a table

An external review arrives as a list of claims about the code. The reply is one
row per item: the id, the verdict, and whether it is fixed. Three verdicts, and
no fourth: confirmed and fixed, confirmed and not fixed (with why), or not
verified in this pass (with what would verify it).

The failure this prevents is a review answered in prose, where "addressed the
feedback" can mean anything from "fixed eleven items" to "read it and disagreed".
`gates/` is the same idea for the tree: a check prints its own verdict and its own
exit code, and a red one names itself.

A verdict that is not verified is written as not verified. It is not a softer way
of saying fixed.
