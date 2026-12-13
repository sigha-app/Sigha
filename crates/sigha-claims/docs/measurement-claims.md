# Measurement claims: `claim!` past the casts

A design page, not an implementation. `claim!` (`src/lib.rs`) was built for one
kind of claim: a narrowing cast has a ceiling, the ceiling fits the field, and a
test at the falsifying value pins it. This page is what it takes to use the same
macro for the other thing this tree argues about — what a conversion produces.

## What would be measured

The macro's shape is: a **site**, a **claim** in one sentence, a **ceiling** with
the number that would falsify it, and the field the number has to fit. For a
conversion the site is a function that writes the output, and the claim is a
property of what it writes. Three properties are worth having first, because each
is arithmetic and none needs a second implementation of the codec:

- **A dimension.** A decoded image's width times its height, checked against the
  buffer length the writer allocated.
- **A length.** A document's text run, checked against the byte count the format
  header states.
- **A count.** The number of pages, glyphs or channels, checked against the
  limit the format itself fixes.

Each of those has a falsifier: the value one past the ceiling. That is the same
shape the casts use, which is why the macro fits.

## How `claim!` would verify it

The macro already does three things at compile time and test time
(`src/lib.rs`): the ceiling must fit the field or the crate does not build; the
generated test pins the falsifier (ceiling + 1); and the row the gate reads is the
sentence the test is about. For a measurement the same three apply, with one
addition the casts did not need: the **witness**. A cast claim says "this value
cannot exceed the field"; a measurement claim says "this conversion produces this
number", and a number with no artefact behind it is a sentence.

So the row carries the fixture — the input file and the output digest — and the
test recomputes the number from the fixture rather than reading it from the row.

## The pilot: ten rows

Before the 1,815 rows that say `legacy: not examined` in `gates/laws/casts.txt`,
ten rows on one format, chosen because the number is already stated in its header:
a PNG's width and height against the IHDR, a BMP's against its info header, a
TIFF's against its tags. Ten rows is enough to answer the three questions that
decide the rest:

1. Does the macro's generated test carry a fixture, or does it need a second
   shape?
2. Does `cargo xtask claims` read a measurement row, or does the row need its own
   class?
3. Does the row cost less than the review it replaces? If a row takes an hour to
   write, ten rows is a day, and 1,815 is not a plan.

If the answer to the third is no, the pilot's result is the finding, and the
1,815 stay where they are with a reason instead of a rewrite.

## What this does not do

It does not make a conversion correct. It makes ten numbers about one conversion
checkable, and it makes the shape of the other 1,805 visible. A row that says
`pending:` with what is missing is the honest end state for most of them, which is
what the solver's 84 cast rows already do.
