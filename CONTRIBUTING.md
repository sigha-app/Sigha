# Contributing

## Nothing has to pass before a push

There is no gate. Until 11 December 2026 `cargo xtask gates` ran a list of steps
on the tree that was about to land, printed one line per step, and refused the
push over the first red one. It is gone. CI's required checks are the only
automatic barrier, and they run on the pushed commit rather than before it: a
commit that has not been through any check below still reaches main, and a red
check does not stop it. `cargo xtask gates` now prints that, and the commands
below, and exits 2.

Every check the gate ran is still here, one command each, reporting its own
verdict and its own exit code. Nothing runs them for you, so a claim about a
check names the command and the tree it ran on.

| what it checks | the command |
| --- | --- |
| the six checks that read the tree against a committed list: the source-shape laws under `gates/laws/`, the claims matrix and the evidence each cell names, every declared format's fixture, every `--check` and the workflow that runs it, the generated lane page, and the files that are a function of the tree | `cargo xtask tables --check` |
| the clippy sites, counted and not pinned, the proven narrowing casts in `gates/laws/casts.txt`, and the documents that must not restate the count | `cargo xtask clippy --check` |
| the mutation run: five deliberate changes, and the mutants the suite missed (nightly on `main`, and on a pull request that carries the `mutate` label) | `cargo xtask mutate --check` |
| every reader fed files that lie, and every crash ever found replayed | `cargo xtask fuzz` |
| the harness binaries, which are programs and not `#[test]` cases | `cargo xtask harness-checks` |
| distinct warnings across every target, against `WARNING_PIN` | `cargo xtask warnings` |
| the trailers on the commits ahead of main | `cargo xtask git-identity --trailers` |
| the edge list parses, and `MEMORY.md` matches it | `cargo xtask memory-graph --check` |
| the numbers `data/new/build.json` states, found as literals or in a name under `crates/rutrix/tests/`, each site with its reason in `gates/laws/owned-numbers.txt` | `cargo xtask owned-numbers --check` |
| every file under `gates/` has a writer, derived from the tree: the module named after it that writes, or a person's row with the reason, in `gates/writers.tsv` | `cargo xtask writers --check` |
| the real corpus through the real pipeline | `cargo xtask ra-real --fail-on-errors` |

### What a machine can and cannot run, said once

A gate list with a quiet hole in it is the same failure as a number that measured
the wrong target, so the holes are written here instead of being discovered in a
report.

- **clippy runs on this machine, and its count is a floor.** The tool prints its own
  name and `0.1.100`, and `cargo xtask` runs the check: it exits 1 because the tool
  itself exited 101 on this tree: the site count it prints under that line is not a
  burndown. "clippy is not installed" was true when it was written and stopped being
  true; a report that repeats it is measuring nothing. What 101 means here: the run
  passes `--cap-lints warn`, so no lint can fail it, and the failure is a target that
  does not build - `cargo clippy --workspace --all-targets` stops at the first one
  (`burhan`'s `mul_assoc` test, four errors) and never lints the targets after it. So
  the number is what the run reached and not what the tree has, and the gate says so
  itself in its own output: `clippy
  exited 101 - the count below is from a failed run and is not the burndown`.
- **`mutate --check` cannot run here.** `rustup toolchain list` carries
  `1.100-x86_64-unknown-linux-gnu` and no nightly, and the mutation run needs one.
- **`perf --check`, `pdf-digest --check` and `prepush --check` are declared unwired**
  by the wiring check inside `cargo xtask tables --check`, each with its reason: the
  baselines are per-machine, the PDF folder is on the owner's machine, and `prepush`
  is a step `cargo xtask push` runs rather than a workflow.

### A check that cannot fail is not a check

`search` walks a fixed alphabet of words, so a statement whose proof needs a word
outside it reports `closed=0` at every depth. A `kind = search` row read that as "no
short sequence closes this", and the gate accepted it: `forall a. exists q. a + q =
a + a` closes in three words, `intros; exists a; identity`, and the row recorded a
zero because `exists a` was not one of the eighteen words. The number was true and
the claim was false, which is the whole failure mode of this repository in one row.

Two things changed. The witness is an argument (`--witness a` adds `obtain a` and
`exists a`), and a row that claims a shortest proof is two searches on the same
statement: at the depth it was measured at it must find the proof, and one step
shorter it must find none. An alphabet that cannot reach the witness fails the first
search loudly instead of recording a zero.

`search_self_check` does not catch this and never could: its two inputs are a closing
statement and an open one, so it proves the instrument can tell those apart, and both
of its inputs are witness-free - an instrument blind to witnesses answers both
correctly. The pair inside the row is what closes that hole.

### An ancestry check is not a gate on a shallow clone

`git merge-base --is-ancestor <sha> main` answers "no" both when the commit is not an
ancestor and when the object is simply not in the clone. A shallow clone makes the
second answer look like the first, so a commit that has been on main for hours reads
as unlanded and the report that follows is confidently wrong in the direction of "it
never landed".

The right way: run the ancestry check on a complete clone or after
`git fetch --deepen`, and when the claim matters run the thing itself - build the
binary and run it - which cannot answer a question it did not ask.

### Two commands, six checks

Six of the checks above are the same shape - walk the tree, compare what it
found with a file in git, refuse a disagreement in either direction - and they
cost the same order of time. Measured on one core on 12 December 2026 on
`27bf695`: laws 18.0 s, fixtures 2.3 s, checks-wired 0.9 s, lanes 0.9 s,
generated 0.8 s; `probes` joined them after that measurement. They are one
command, `cargo xtask tables --check`, and they were already paying that time one
after another inside one workflow step.

Three more read clippy. `clippy-sites` counts the sites and pins nothing,
`casts` checks the proven narrowings against `gates/laws/casts.txt`, and
`clippy-pin-scan` reads the documents. A row of `gates/laws/casts.txt` is keyed by the
expression and not by the place: the same code in a new function is the same claim, and it
carries the reason it already had. A reason names functions and guards and not line numbers: the key is the expression, the
line moves, and a number in free text is the thing that goes stale. When two functions write
the same expression, the row says so and names the guard in each - a row that merges two
reasons into one has to carry both, or the list stops saying one of them is safe.
The key normalises spacing - runs of whitespace are one
space - and nothing else, so a renamed variable or a different constant is a new row that
needs a new reason. That is the failure worth having: the row stops matching and the gate
asks, instead of an old reason inheriting a different expression. `casts` needs
`-W clippy::cast_possible_truncation` and a run without it finds none of them, so
the two compiles were two full passes over the same workspace. They are one pass
now: `cargo xtask clippy --check` removes that lint's rows before comparing the
count with the pin, which is the same set the default run produces - measured on
`27bf695`, the stream with the cast rows removed is the pin, site for site.

What is not merged: nothing that costs minutes. `mutate` (181 s), `fuzz`,
`harness-checks` and `warnings` stay commands of their own. Each check still prints its own lines under its own name and still
exits with its own code; both commands write one verdict line per check to
`$GITHUB_STEP_SUMMARY`, so a red one names itself in the run's summary the way a
red step used to. `cargo xtask checks-wired --check` reads the calls between
these commands, so a check that only another command runs still counts as
reached rather than as a sentence.

### The laws

`castwrite` is a narrowing cast written straight into an output buffer. `catchall`
is a catch-all match arm that answers `Ok` or `None` for a shape it does not
handle; `lzw` is a call into the one LZW decoder; `halfmb` is a write to the
macroblock being parsed that lands after a helper which reads it; `kinds` is a
defect the kind table is known for. Each law prints the number of sites it
checked and how the tree disagrees with its record, and both directions fail: a
site with no declaration is a decision nobody wrote down, and a declaration with
no site is a record that stopped being true, so deleting the code cannot shrink
the law.

Four of them are declared where the site is, and their lists are gone with the
rows they held - `catchall.txt` 120, `lzw.txt` 3, `halfmb.txt` 1, `kinds.txt` 1:

    _ => { rutrix_base::law!(catchall); Ok(None) }            // at the arm
    rutrix_base::law!(lzw);                                  // in the calling function
    rutrix_base::law!(halfmb, "the write is loop-carried and comes after the call");
    rutrix_base::law!(kinds, "kinds: Matroska is named as Matroska audio by its own probe");

`halfmb` and `kinds` carry the sentence the gate computes at the site, so a
declaration whose sentence no site computes is refused, and a reason cannot drift
away from the code it is about. `lzw` is declared by position: the functions that
call the decoder are what that law is.

A `catchall` declaration goes on the arm that answers for shapes it does not name,
and it has to be that arm's first statement. The check strips the declaration and
asks whether the rest of the body is the answer, so a declaration written after
something else is a declaration the gate cannot see. A declaration on a named arm
is a `stray` even when that arm answers `None`, because a named arm answers for the
shape it names and not for the shapes it does not know.

The failure text is where this is easy to get wrong. On `burhan/at-close`, 15
December 2026, `prop` was declared on `Hyp::Var(_) => None` and the gate printed

    catchall: 168 sites checked, 1 with an arm that carries no declaration, 1 declarations where no such arm is
    no law crates/burhan/src/tactics.rs:486: crates/burhan/src/tactics.rs::prop | match self {
    stray  crates/burhan/src/tactics.rs: 1 declaration(s) and 0 arm(s) that answer for a shape they do not know

The fix it suggests, moving the declaration onto the `_` arm, was already the fix;
what it printed was `_ => false` while the arm answers `None`, and taking that
literally moved the reported site from 483 to 486 and left `stray` at 1. Declaring
inside the `_` arm that answers `None` cleared both numbers in one edit. So read the
arm's answer before reading the suggestion.

Why a row could not do this job, measured on 12 December 2026. On the tree at
`5cfd1a5`, inserting one comment line above a `match` that carries a catch-all
arm - changing no decision - printed

    xtask laws: catchall: 120 sites checked, 2 not in the list, 2 dead entries

and exited 1, because the two rows were keyed to the lines the comment moved and
both arms were still there. The same insertion on a tree where the arms carry
`law!(catchall)` prints

    xtask laws: catchall: 120 sites checked, 0 with an arm that carries no declaration, 0 declarations where no such arm is

and exits 0.

The rest are still lists in `gates/laws/` - `limits`, `readers`, `limits-shared` -
and `cargo xtask laws --list limits` prints one. `limits.txt` is 606 keys and
nothing else: the class of a limit is written in `limits-classes.txt` and nowhere
else, because a site with two columns in two files is a site with two answers. `casts.txt` is a list too, for the
reason written in it: it is generated, and 1,466 of its 1,561 rows are unexamined.

A row's key comes from the walk, not from a person. `limits.txt` takes its keys
from `cargo xtask laws --list limits`, and `laws --check` is what makes the file
and the walk agree: a key edited by hand to make that green is a pin that stops
being a pin. The other lists are rewritten in place with
`cargo xtask laws --rewrite-keys --write`, which skips and names a list the tree
no longer carries and still rewrites the rest.

`limits-classes` is read as well, and it is the one list whose rows are not a
whitelist: each row names a site the limits walk prints and the class that decides
what that guard still needs - for all 606 sites the limits list names, not only
the readers - `certified`, `provable`, `chain`, `witness`,
`not-a-limit`, `saturation`, and `certificate hypothesis` for a site that is
provable once the bound it assumes is written down. `provable` is not `proven`, and
`provable with the bridge` is not either; that difference is why the file exists.

A limit's class is moving to the site, one crate at a time. `law!(limits, witness,
"the witness must name the input")` above the statement the limit is in is the same
row the file held, written where the code is; `law!(limits, unclassified)` says the
site has been found and not yet read. While the move is under way a site has one
record and not two - a row in the file or a declaration beside the code - and a site
that has both is refused, because two records of one decision is the thing this is
removing. `rutrix-formats` is converted: every site it carries has one record and not two.

The counts as they stand on 12 December, for a reader and not for the gate: 111
rows, 109 of them keyed to a site the walk finds, 20 `untestable`, 23
`not-a-limit`, and 494 of the 606 sites with no class at all. Only the last is a
pin. The two class counts are written here rather than pinned because a site moving
from `untestable` to `witness` is a reclassification and not a regression, and a pin
per word would demand a rebaseline for the change that is the work.

A row whose guard the walk cannot see says `off-walk` and is counted against a pin
that only goes down. Two rows are there today: `pdf.rs`'s object map, whose limit
is compared inside `ObjectMap::write` where the walk sees a call rather than a
comparison, and `crates/rutrix-formats/src/pdf.rs`'s page count, whose guard is a `let` with a saturating add. The
walk does not read a `let`-bound guard yet; that is work still to do, not a thing
this file can fix.

### Real files: recorded, not committed

**The repository is code.** A file a test needs from the outside world is not
code, so its bytes are not in git - not a sample, not a copy, not a small one.
What git carries is `gates/fixtures/sources.tsv`: one line per sample with its
sha256, its length, where it came from and what it is.

`cargo xtask fixtures --fetch` downloads every recorded sample into `fixtures/`
(git ignores that directory) and deletes anything whose bytes are not the
recorded bytes. `cargo xtask fixtures` with no argument prints the state: the
bytes of fixture git carries - the rule is zero, and that line is the
measurement - how many samples the record holds, how many are on this machine
with the recorded digest, and which declared formats have no recorded sample at
all.

Nothing in CI opens a real file. The suite is unit tests over inputs built in
code, so a green run says something about the code and nothing about a file
nobody in that run had. Real files are measured by a person on a machine: fetch
them, run the program on them, and put the numbers where the work is reported.
A test that needs a sample and skips itself when it is missing is a green light
wired to nothing. **"0 failed" has to mean "everything that ran actually ran."** A
test that cannot run declares itself where the runner can see it - `#[ignore = "<what
it needs and how to get it>"]` - and the guard inside it fails with that sentence
instead of returning. `cargo test -- --ignored` is then the deliberate run on a
machine that has the file. Measured on 21 December: five tests in
`crates/rutrix/tests/model.rs` and one in `crates/rutrix/tests/train.rs` printed
"skipping" and returned, and the suite reported 0 failed for comparisons that never
happened.

One exception, and it is a capability and not a file: a test that needs a CPU
capability reports on stderr and returns, because `#[ignore]` would remove the coverage
from the machines that have it. Three tests in `crates/rutrix/tests/kernels.rs` are that case -
`blocked_avx2_matches_f64_reference`, `avx2_matches_blocked_scalar` and
`q4_dot_avx2_matches_scalar` - because a machine without avx2+fma cannot run the
comparison and a machine that has it must keep running it. Each one says so on stderr
before it returns; a capability skip that returns silently is the green light wired to
nothing that the paragraph above is about. The exception covers a capability and nothing else:
a test that needs a file, a model, a network or a tool is still `#[ignore = "<what it
needs and how to get it>"]`, and reaching for this exception to skip a missing file is
exactly the failure the rule above exists to stop.

The mesh cases are the shape to copy: they were seven `.obj` files in git, and they
are now generated into a scratch directory at run time and read back from it, so the
tree carries no foreign bytes.

### Pushing: the gates run in the command, not in a hook

`cargo xtask push [git push arguments]` runs `laws --check`, `probes --check`,
`test-errors`, `tables --check`, `checks-wired --check`, `warnings` and `casts`,
refuses on any failure, and pushes only when they pass. On success it prints the
line a `Gates:` trailer cites:

    Gates: laws,probes,test-errors,tables,checks-wired,warnings,casts

`tables` was added on 13 December after nine commits named it in a `Gates:`
trailer that the push never ran, and the file it read then went red in CI three
times on trees whose pushes had run the six gates that were here. `git-identity`
now reads the trailer in both directions: a gate the push runs and the trailer
leaves out is refused, and so is a name the push does not run.

**A hook in this repository does not run for an agent.** `.githooks/pre-push`
holds four of the same gates and is tracked, so every clone has the file; git is
pointed at it with `core.hooksPath`, which `cargo xtask hooks install` sets (it
used to copy the hook into `.git/hooks`, which no clone shares). The environment
the agents run in sets `GIT_CONFIG_PARAMETERS` with `core.hookspath=/dev/null`,
which overrides anything written into the repository, so git never calls it
there. Measured on 11 December: a push that should have been gated went through
in 1.8 seconds with no hook output.

`cargo xtask hooks --check` is the check, and it runs in `verify.yml`. It prints
the value git will actually use together with its origin - `command line` means
something outside the repository is overriding it - and it fails only when the
hook is missing from the tree or is not executable. An override is a warning, not
a failure: a check that went red on the sandbox's own setting would teach people
to skip it. The hook is worth installing on a machine that runs it; it is not the
protection. The protection is the command.

**A direct `git push` with the token skips every gate above.** Nothing refuses it and
nothing records it, so the gates are only as good as the path taken. It is not
forbidden - a sandbox that cannot run the gates is a reason to push past them - but
it is declared: if you pushed without `cargo xtask push`, say so in the pull request
and say why. Measured on 11 December: a `git push` with the token in the URL landed
on a lane branch while `cargo xtask push` refused the same tree, and nothing in the
repository shows which of the two happened.

**The gates and the push go in one line joined by `&&`, or in a script that opens
with `set -e`.** A `;` between them runs the push whatever the gate said, so a
refusal prevents nothing and the log reads as though it did. Measured on 11
December: `cargo xtask push --gates-only; git push` refused at `laws` and pushed
the same tree a moment later, with `exit 0` from the second command.

**A run that ends `exit 0` without doing the work it was asked to do is a report,
not a nuisance.** The exit code is the one claim a caller can read without parsing
output, so a command that returns success from a run that trained nothing, tested
nothing or measured nothing has told its caller the opposite of what happened.
Measured on 22 December: `train lm` with `RESUME` set and no step count ended `exit 0`
after zero steps and printed the default 200 as though it had run them, and the same
invocation on another checkpoint ran 197 steps nobody asked for. Both now refuse and
say where the checkpoint stands. A report that a run did this is the finding, and
closing it as noise is how the second one ships.

Every commit needs a `Gates:` trailer unless it was written before the rule
landed: the rule starts at the commit that added it (`RULE_LANDED` in
`crates/xtask/src/git_identity.rs`), and a commit that does not descend from that
one predates it. A commit rebased onto `main` becomes a descendant, so the rule
reaches it. The list of commits this used to be - 91 shas of the pull requests that
were open that night, in `gates/gates-trailer-legacy.txt` - was a copy of what git
already holds, and it only shrank as those shas stopped matching.

**Every lane commit names the main it was built on.** `Base: <sha>` is the tip of
main at the moment the commit was written, and `cargo xtask push` refuses a commit
whose `Base:` is not the tip main has now, before it runs a gate:

    prepush: 9621cba says `Base: cbd5d29...` and main is <sha> now - rebase onto
    <sha>, write that sha in the trailer, and the run is spent on the tree that lands

The queue only finds a moved base at apply time, which is after the pull request's
CI run has been paid for: on 12 December that was #271, #274 and #156, at about
four minutes of a run each. The rule is `crates/xtask/src/prepush.rs`, and
`cargo xtask prepush --check` is the same check on its own, with nothing compiled.

A commit that carries `Lane:` or `Checked-by:` and no `Gates:` is refused by the
same command. That is the `git-identity --trailers` rule, moved to the point where
refusing it saves the run instead of reporting it after the run has been spent.

Both are grandfathered by the tree and not by a sha. `RULE_LANDED` can name the
commit that added the `Gates:` rule because that commit already existed when it was
written; the boundary for this one is the commit that adds it, and a commit cannot
name its own sha. So a commit whose tree does not have
`crates/xtask/src/prepush.rs` was written before the rule existed and is passed,
and every run prints how many it passed, so a rule that stopped judging says so
instead of passing quietly. A commit rebased onto a main that has the file is this
rule's business: its base really did change.

**A rebase that reports a conflict may have landed anyway.** `git rebase` prints
`CONFLICT` and "could not apply" for a commit it has already replayed, so that
line is not the state of `main`. Measured on 11 December: a lane rebased, read
the conflict line as a refusal, and the change was on `main` under a new sha
before the second attempt. Check `git log origin/main` for the change before
redoing it - a second replay of work that already landed is a duplicate the
reviewer has to catch.

### The one string that reads like a theorem and is not

A comment can read like a theorem and be a note about a buffer. "3n+1 entries indexed
at an offset of n" is array geometry, not the Collatz map, and the arithmetic it describes
is not in this repository by the owner's decision. A search for `collatz`, `syracuse` or
`3n+1` in this tree is expected to find nothing; if it finds something, read the line
before believing it.

The original sighting was in the project this repository was split from, and it is not
here. The lesson is: a number that looks like a statement about the world may be a
statement about a buffer.

They are left as written: renaming them would hide what the array does to avoid a
string that matches by accident. This paragraph is here so the next person who runs
that search finds the answer instead of a violation.

### The mutation run

`cargo xtask mutate --check` makes one deliberate change at a time in five named
files: a limit constant moves by one, a comparison against a limit moves its
boundary by one, a guard call standing alone becomes `()`, and one row is deleted
from each law list. The tests that are supposed to notice are run between the
change and the restore. A mutant the suite does not notice is a survivor, and
`gates/mutants.txt` holds the ones this tree has, checked in both directions: a
new survivor is a limit a test stopped driving, and a row whose mutant now dies
is a list that stopped being true. It rewrites source files, so it refuses a
dirty tree.

It is the one check in the list that is not paid per merge: 181 s of the 279 s
`the checks` step took in run 48925390422, and its verdict cannot differ between
a pull request and the push that follows it, because the tree is the same tree.
It runs nightly at 02:17 UTC in `.github/workflows/mutate.yml`, and on a pull
request that carries the `mutate` label - the decision there is
`.github/scripts/label-gated.sh`, which runs the check whenever it cannot read
the event or the label list, so the failure mode is a check that runs when it did
not have to rather than a check that did not run. A mutant therefore lives at
most until the next nightly, and a pull request that touches a limit asks for the
verdict now instead of waiting for it.

### The harness binaries

The harness binaries are programs, not test cases, so `cargo test` never runs
them. `cargo xtask harness-checks` requires every harness binary to be named in exactly one
of the two lists in `crates/xtask/src/gates.rs`, the ones to run and the ones that
cannot be run, each with its reason, and then runs the first list. A harness nobody listed is a harness that quietly stops checking
anything.

### The clippy sites

`cargo clippy` over the workspace with `--cap-lints warn`, counted by `cargo
xtask clippy-sites` and printed. There is no pin, and the count is not a gate: it
is a number a reader sees in the run's summary.

It was a pin of 189 until 14 December, when twelve branches were stopped by it -
a branch that added one site could not land, however right the rest of it was -
and the owner removed it. A site that matters is a lint the workspace denies, and
denying it fails on its own, on the line that carries it.

`cargo xtask clippy-pin-scan` still reads the documents: a document that states a
count of its own has to state the one this run measured.

### What these checks do not cover

They run on this machine, on Linux. CI runs the suite on Windows and macOS,
type-checks the Darwin paths, and runs the capture settles; none of that is here,
and a green `cargo xtask laws --check` is not a claim about it. When a fix is
platform-specific, the way to check it is to synthesise that platform's input so
the witness goes red on Linux, not to wait for the other platform's runner.

### A green test on one platform is not a test

A test that touches the filesystem, the clock or the order its cases run in is
decided by the platform that runs them differently, not by the one that happened
to pass. Measured on 11 December: two `stream_scan` tests shared one pid-named
`sample.rs` and ran on threads of one process; on Linux the order came out right
and the tests were green for dozens of runs while one test read the other's
source, and the first Windows run named both by name. The Windows failure was
not flakiness and the CI step says so in its own words - "that is the platform
break, not a flaky run" - so nobody could file it under "flaky" and move on.

The rule: when a test builds a path, waits, or depends on which case ran first,
the other platform is the judge, and a green run on one platform is not the
evidence.

### A redirect is a command

`git rebase origin/main >/tmp/rb/$b.out` fails before `git rebase` runs when the
directory `/tmp/rb` does not exist. The shell opens the file first, the open
fails, and the command is never executed. Measured on 12 December in a loop over
five branches: every branch printed a line, the loop exited 0, and not one branch
was rebased. The exit code belonged to the last command in the loop, not to the
rebase, so the loop reported work it had not done.

The rule: a command that redirects into a directory is only as reliable as the
directory, and `$?` after a loop says nothing about the commands inside it. Make
the directory, and check each command's exit code where it runs. A branch is
rebased when `git rev-list --count <branch>..origin/main` says 0, not when the
loop said it was finished.

### A check that did not run is not a check that passed

A pull request with conflicts has no `refs/pull/N/merge` for GitHub to build, so
no `pull_request` run is created for it at all. Measured on 12 December: five
branches were pushed at 21:01Z, `verify` created no run on any of them, and the
only runs recorded for those shas were the `landing` push runs. The absence read
exactly like a quiet queue, and a merge would have been decided on it.

The rule: count the runs before reading a result. A workflow that never started
is not a measurement, and "no failures" is not a result until a run exists for
that sha. The state of the pull request is the first thing to read, because
`CONFLICTING` is the whole answer to "why is there no run".

### A marker that lags is not a verdict

`mergeable` and `mergeStateStatus` on a pull request are computed lazily.
Measured on 12 December: forty seconds after all nine checks on #346 reported
success, both fields still said `UNKNOWN`, and the merge call succeeded on the
first attempt. Read as a refusal, `UNKNOWN` holds back a pull request that is
green; read as approval, it merges one that was never measured.

The rule: a marker says when to ask, not what the answer is. Ask the thing that
decides - the merge call, the run, the check - and let its response be the
verdict.

### A goal's shape decides whether `identity` can use the frame

`identity` closes a goal when the two sides are one polynomial, and it uses the equations
in the frame to get there - but only when **one side of a frame equation appears as a
subterm of the goal**. That is a fact about the goal's spelling, not about the language,
and it decides whether a proof is writable at all:

* `forall x y c s u. (y*s + u = x*c) -> (u*u + 2*(x*c)*(y*s) = (x*c)*(x*c) + (y*s)*(y*s))`
  closes, because `x*c` is visible inside `(x*c)*(x*c)`.
* The same claim written with the pair expanded - `u*u + (x*s + y*c)*(x*s + y*c) =
  (x*x + y*y)*(c*c + s*s)` - does not, because the normaliser turns the right side into
  monomials and `x*c` stops being a subterm of anything.

The rule that follows: **write the goal so the frame's side is a subterm**, and reach the
shape a person would write from it by `rewrite`, not by hoping `identity` sees through the
regrouping.

Order matters for the same reason. In `rope_is_a_rotation` the two `have`s are written
`h1` then `h3`, and swapping them fails: `h1` expands the squared sum so that
`2*(x*c)*(y*s)` becomes a contiguous part of the goal's sum, and that is where `h3`'s left
side lands. A `have` that opens the way for the frame has to be written before the one
that uses it.

Both rules were measured, not argued: the working script is the `rope_is_a_rotation`
entry in `crates/burhan/library.proofs`, and the failing shapes are in the report that
preceded it.

### A conflict in the library: the newest note, the number measured on the merge

`crates/burhan/library.proofs` is one file that two kinds of work both edit, and the
conflict is the same one every time: one branch rewrote an entry's `source:` note, the
other changed the entry's `state:` line because its script got shorter. The resolution
is not a choice between the two sides:

* **the `source:` note from the side that wrote it last** - it describes the surface, and
  a note is the newest description of what the kernel does;
* **the `state:` line measured on the merged tree** - neither side's number, because
  neither side measured the tree that is about to land. `cargo xtask library-page
  --check` prints the entry and both numbers, and its number is the one that goes in.

Measured on 22 December: the gate resolved exactly this conflict, took the note from
main and the count from the branch, and the count was right - 1559 - only because the
branch's number happened to be the same on the merged tree. The rule is written here so
the next one is checked instead of assumed.

### Editing the library invalidates seven things, not three

`crates/burhan/library.proofs` is the input to more than the library. Removing 320 blocks
from it on 22 December turned five checks red, and three of them were the ones anybody
would think of:

1. **`probes`** - `gates/probes.tsv` carries a step count per entry, and every entry whose
   steps moved is a stale row. `cargo run -p burhan --bin step -- --write-probes`
   rewrites the rows a `step!` declaration states and leaves every other row alone; the
   ones nothing generates are marked `hand:` in their reason column. For those,
   `cargo xtask probes --check` prints the new number on the line it fails:
   `probes: NAME: closes at steps=NEW and the row says OLD`.
2. **The entry's own header** - the `state:` line inside `library.proofs`. Nothing writes
   it for an entry that is not a `step!` declaration, so it has to be set from
   `cargo xtask library-page --check`, which names the entry and both numbers.
3. **`docs/INVENTORY.md`** - the definition table between its markers is written by
   `cargo run -p burhan --bin index -- --inventory --write`, and the citation counts in
   "Entries nobody cites" come from `cargo xtask citations`. The `--write` is what makes
   this one a step rather than a paste: it says so when the page already states the
   table, and it refuses a page with no markers instead of writing one.
4. **The corpus pin** - `crates/rutrix/data/new/build.json` states `proof_tokens`, which
   is the library's own token count. `cargo xtask corpus --render crates/rutrix/data/new`
   rewrites it, and the reason row in `gates/corpus.tsv` quotes the number and the sha.
5. **`docs/DECISIONS.md`** - the row that pins `trust:steps` states the number the library
   costs, and a library edit moves it.
6. **`docs/SEARCH-GAPS.md`** - the block counts the goals read from the library and how
   many the tactic search closes, so one new entry moves both numbers.
   `cargo xtask search-gaps --print` prints the block the tree produces; the page carries
   it between its markers and `search-gaps --check` compares.
7. **`gates/unclosed.tsv`** - the row per goal the calculator leaves open, so a new entry
   that the calculator cannot start on adds a row. `cargo xtask unclosed --write` writes
   the file and leaves the reasons it cannot state alone; `cargo xtask unclosed --check`
   refuses a closed goal that still has a row. Written by hand it would be a row with a
   reason nobody derived, and the gate checks that a row exists and not that its reason is
   true, so a wrong one would sit there for good.

The sixth one was found the same day as the fifth, by a pull request that added one entry,
and the seventh was found by the next one - `rope_is_a_rotation` went in, every gate was
read, and CI was red on `unclosed` because nobody had counted that file:
an entry moves a count on a page nobody had thought of, and the tests in
`crates/burhan/src/bin/recall.rs` carried three more of the same shape - 584, 526 and 582
typed into assertions and into a test's own name. Those are properties now: a split
partitions, the halves add up to the library, and the ordering the test is about holds.
A number that has to be typed again on every entry is not a measurement, it is a guess
with a date.

The rule: after touching `library.proofs`, run `cargo xtask tables --check`, `cargo xtask
corpus --check`, `cargo xtask decisions --check`, `cargo xtask unclosed --check` and `cargo
xtask trust`, and read every one of them before the push. A library edit that only ran the library's own tests looks
green and lands red.

### A patch lands with a witness

A behaviour fix arrives with a test that fails before it and passes after, and
the commit body says what the test printed when it was red. Where a witness
genuinely cannot exist - a dedupe, a delete, a rename - the commit body says so
in one line and says what was checked instead.

One patch changes one thing. If a commit body needs the word "also", it is two
commits. Every commit body states what it fixes and what it does not.

## The rules a patch meets

The rules below, each one written because it was broken at least once. Every rule
says what following it looks like and what skipping it looks like, so a reader
can check the patch instead of agreeing with the person who wrote it. The gate
above is the floor; these are the rest.

## 1. Every claim carries the command that produces it

A claim is a command and its output, or it is not in the patch.

- Followed: "`cargo test -p rutrix-formats odt` prints 12 passed, 0 failed."
- Skipped: "the ODT writer is fine now."

A number is a claim too, and a timing is a claim about a build rather than about
the code: see rule 8.

## 2. A test that has never been red proves nothing

"A patch lands with a witness" above is the rule. This is the same rule stated as
something a reader can check on a patch that claims a fix.

- Followed: the commit quotes the failing run before the change, with the test
  name and the line that failed; or, for behaviour that is new, it says so and
  names the property the test would fail on.
- Skipped: a test added beside a fix that has only ever passed, with nothing
  saying what it would have caught.

### A negative test runs a binary that was built for it

"Ran it and it refused" is a claim about a binary, and the binary can be older
than the change it is supposed to test. On 11 December a validator was changed,
a four-gate trailer was pushed through it, and the run said the trailer was
fine - because `./target/debug/xtask` predated the edit. The test passed and
proved nothing.

- Followed: the run is preceded by a build, and the first line of its output
  names the binary and its digest (`xtask: <path> md5 <digest>`).
- Skipped: a result quoted from a binary nobody built in that step.

`xtask` refuses to answer at all when its own sources are newer than the binary,
so this is enforced rather than remembered - but the digest in the output is what
makes two runs comparable after the fact.

## 3. The writer is not the judge

Every patch names a checker that is not its author, and the command that checker
ran, as a trailer:

```
Checked-by: formats lane (cargo xtask laws --check, green on tree 0efbae6)
```

Three more trailers are read where the commit is read: `Lane:` names the lane,
`Files:` names every path the commit touches, and `Lane-note:` is the optional
sentence the generated page prints beside the row (rule 5).

The trailer is the mechanism, not the prose: a sentence in the body is a claim
nobody can grep. Every commit is authored as the same identity, the owner's, so
the author line no longer distinguishes lanes and the trailer is the only record
of which one did the work. What makes it worth having is that a false trailer is checkable against the
named lane's own log. It applies from the next patch and is not retrofitted
across history.

- Followed: `git log -1 --format=%B | grep -c '^Checked-by: '` prints 1, and the
  lane it names is not the lane that wrote the patch.
- Skipped: no trailer, or a trailer naming the author's own lane.

**An amend is a new commit, so run the checker again after it.** `git commit
--amend` changes the tree without changing the message, which is exactly the
case the trailer cannot see: `Files:` still names what the commit touched the
first time. The rule is one line and it was paid for twice in one morning on
13 December, both times by a green local check that was run before the amend
rather than after it:

- `7cdf756` regenerated the code map and folded it in with `--amend` without
  adding the path to `Files:`, and the gate refused the pull request because the
  message did not name the path the amend added.
- `ea281eb` is the same commit after the `Files:` line was corrected, which is
  what a re-run of `cargo xtask git-identity --trailers --range <base>..HEAD`
  would have said before the push.

- Followed: `cargo xtask git-identity --trailers --range origin/main..HEAD` is
  the last command before the push, and the last thing that touched the commit
  was the amend it is checking.
- Skipped: a check that ran, then the commit was amended, then the push.

## 4. A commit message describes the patch, not the plan

The message has to still be true when it is read beside `git show --stat`.

Saying what a patch leaves out is good practice; describing the plan as the
change is not.

- Followed: the first line names the change, and the body describes what the
  diff does. A sentence about work outside the diff says so - "Not in this
  patch: ..." names what is missing instead of promising it.
- Skipped: "step 2 of the plan", "next we will", or a paragraph that reads as
  though work the diff does not contain has already happened.

## 5. One owner per path

Rule 5 says a path has one owner at a time, and the owner is the lane the commit
names. It used to be written down twice: once in the commit's `Lane:` trailer and
once by hand in `.github/LANES.md`, and every pull request edited that one file.
Measured on 11 December: 47 of the 59 open pull requests conflicted on it, and
every merge made the next conflict worse, so the queue spent its time on an
administrative file rather than on code.

The page is generated, and it is not in git. `cargo xtask lanes --write` writes
one row per commit from its `Lane:` trailer and the paths that commit touched, into
`target/lanes/LANES.md`; the rows written by hand before that command existed are in
git history. The workflow
that runs `cargo xtask lanes --check` publishes the page with the run that made it,
and no pull request touches it, so none can conflict on it. It stayed committed for
a night after that paragraph was written and the conflicts did not stop: measured on
12 December, 47 of the 50 open pull requests conflicted on it, and taking it and the
two generated matrix files out of git took the clean rebases from 1 to 14.

The hand-written rows were kept in a page of their own for a night, and that page
is gone: a file that copies what git already holds is a file to maintain for
nothing, and the history it held is in the history. `cargo xtask generated
--check` fails if it comes back, along with the other files that are a function of
the tree, so the copy cannot quietly return. What those rows carried that the
generated page did not is the prose in the parentheses - why the lane exists, what
it decided - and that has a home in the commit: an optional `Lane-note:` trailer,
printed in the row it belongs to.

```
Lane: burhan-tiff-claims
Lane-note: the arithmetic a TIFF strip is sized by, from divmod_eq and divmod_lt; no rule added
```

The note is one line, because the table is one line per row, and it cannot hold a
`|`. A commit with no note prints its row without one, which is what every commit
before this trailer does.

The matrix's cells are not a file: each one is a `cell!` declaration in
`crates/burhan/src`, beside the theorem it is about, so a pull request that proves
something edits the file it already edits and the 66 cells no longer meet in one
tsv. Measured on 12 December, every merge conflict across the 34 open pull requests
was in a shared data file - the matrix tsv, `gates/laws/*.txt`, the lane page - and
none was in code. The command that read those declarations and wrote the matrix
page is gone with the table it wrote.

The trailer is what a person needs, and it is checked: every commit a lane hands
over carries `Lane:` and `Checked-by:`. What the checker no longer does is compare
a commit's paths against a row, because that comparison could not fail in a way
that meant anything: 91 of the 273 paths the page named belonged to more than one
lane, and the row was a file the same pull request edited, so the commit and the
thing judging it moved together.

## 6. Every patch names its base and its hash

A patch without a base is a patch nobody can apply.

- Followed: "base 8a22a49, sha256 f502a4a7..." in the handover, and `git am`
  takes it clean.
- Skipped: "patch attached" with no base, and the queue guessing where it goes.

## 7. Prevent the class, not the instance

A correction comes with the check that would have caught it.

- Followed: the same commit adds the test, gate step or lint that fails on the
  old state.
- Skipped: a document corrected by hand, and the next reader free to write the
  same wrong sentence.

## 8. A number names the profile it was measured in

`cargo test` builds the test profile: unoptimised, debuginfo on. It answers what
a test asserts and it cannot time anything. A lane profiled the drawing backend
through `cargo test` and came back with a tidy set of numbers - a solid rectangle
at 255 ns a pixel, a ratio between three paths that held so neatly that none of
them looked wrong - and every one of them came from the test profile, twenty to
thirty-five times slower than the build that ships. The giveaway was the line
nobody read: ``Finished `test` profile [unoptimized + debuginfo]``.

- Followed: "`cargo build --release`, then the demo: 1.2 GB/s", or a number from
  a debug build with "unoptimised, so this compares shapes and not speeds"
  beside it.
- Skipped: a throughput or a per-pixel time with no profile named, or two
  implementations compared when one was measured under `cargo test` and the
  other in a release build.

Nothing checks this one: the profile is in the build's own last line, printed for
free, and reading it is the whole of the rule.

## 9. A number is predicted before it is measured

Write it as though solving an equation, so the result is known before it comes out:
derive the number, then write the code, then run it and confirm.

A patch whose body reports a number carries both lines:

```
Predicted: one frame per slice, from the shift moving out of the inner loop
Measured: every digest moved, and none of them matched
```

If they differ, the body says which was wrong, the derivation or the code, before
the patch lands. A patch that reports a measured number nobody predicted is
refused.

The rule is about the number being predicted, not about the prediction being
right. A derivation that comes out 1.6x wide and is corrected on the second line
is the rule working; a measurement with no prediction beside it is the rule not
applied at all. Read it as "never be wrong" and the predictions stop, which is the
failure it exists to prevent.

Why two lines are worth it: a lane moved a shift in the HEVC path, predicted it
would fix the frame, ran it, and every digest moved without matching. That cost a
minute and settled a question three arguments had not. The same lane had spent
hours adjusting level arithmetic with no predicted value in hand, and a decoder
reading a quarter of its input looked plausible the whole time.

- Followed: both lines in the body, and, when they differ, the sentence that says
  which one was wrong.
- Skipped: "the decoder reads the whole frame now, tests pass" with nothing
  predicted, or a prediction quietly replaced by the measured value after the run.

`git log -1 --format=%B | grep -c '^Predicted: '` shows whether the line is
there. Nothing can tell whether it was written before the run, so the order is
what a reader takes on trust, and rule 3 is what puts a second person on it.

## 10. A pin is a number measured on the tree that lands

`CLAIM_PIN` met three numbers in one conflict on 12 December: main said 4599, the
branch said 4538, and after the series was replayed on the new main the file said
4542. None of the three was measured on the tree that would land. `cargo xtask
claims --check` on the resolved tree said 4535 and named the pin stale; two of the
three would have left the gate red on a clean tree, and the third would have left
seven functions counted by nobody.

- Followed: the number the tool prints on the final tree, and the commit body
  saying which command produced it.
- Skipped: picking a side in the conflict, or the number the branch carried before
  it was rebased.

**A sha in the text is not that measurement.** On 22 December `docs/MODEL-NOTES.md`
gave a library entry's step count and cited the commit it was read on. The count was
right about that commit and wrong about the tree: `dual3_power_at_a_dual_base` was 63
steps at `8c279c9e` and 60 on the tree that would land, because a later cleanup took
three steps out and nothing re-read the page. A citation makes a number honest about the
past and hides that it moved, which is worse than no citation, because it reads as
checked. The tree is the thing that lands, so a number of the first kind is measured on
the tree; the sha says where it was measured, not what it is.

**One pin per pull request.** Two pull requests that both move the same pin conflict
in a way neither can resolve, because the second one has to recompute from a number
that does not exist yet. `CLAIM_PIN` moves in one pull request at a time, and the
other one recomputes from the number that landed.

## 11. A pin comes down with the rows that lowered it

A pin that is lowered later is a pin that was wrong in the commit that lowered the
count. On 12 December `cargo xtask casts --write` dropped one dead row - a cast that
had become a checked conversion - and the legacy count fell from 1467 to 1466, so
`LEGACY_PIN` went 1467 to 1466 in the same commit. The rule holds in both
directions: a pin that has to move up is a change somebody decided to make, in a
commit that says so.

## 12. A gate has no quiet mode

`cargo xtask git-identity --check` reads the configured identity; `--trailers` reads
the commits. They are two different checks, and the first exits 0 on a commit the
second refuses - measured on 12 December, where a commit with no `Lane:` passed
`--check` and failed the trailers check in CI.

The rule: a local check is a gate only when it is the same command with the same
flags as the one CI runs. Anything else is a reassurance. When one wrapper is wanted
for a push, it is a new flag that calls both, and the checks that already exist are
not changed to make the wrapper read better.

## 13. A number from a build has no value unless the unit was built

The lint run on a warm target reports nothing, because it compiled nothing, and the
build it skipped ends in a hundredth of a second. Measured on 12 December: a run
returned no diagnostics for a file that carried lint sites of three kinds, and the
line that told the two apart was `Checking xtask` - present in the run that
measured, absent in the run that did not.

The rule: before reading a count, find the unit's name in `Checking` or
`Compiling`. A count from a run that built nothing is the absence of a measurement,
and it looks exactly like a clean tree.

## 14. `#[allow]` belongs in a test module, with a reason

The PDF font fixture needed `#[allow(clippy::indexing_slicing, clippy::expect_used)]`,
which is six sites in a workspace whose pin may only fall. The allow went on the test
module with the reason written beside it, and the pin did not move: a fixture that
indexes a table it was built from is the fixture, not a bug.

- Followed: an allow inside `#[cfg(test)]` with a sentence saying why the lint is
  wrong there.
- Skipped: an allow in code that ships. Production code needs a written reason and a
  registration, because an allow in code that ships is the lint switched off where
  it was doing work.

**A count of allows moves with the size of the tree, not with the quality of it.**
`a19ab833` deleted `ring.rs` and the fifty-five theorems that leaned on it, and the
`too_many_arguments` allow on `z_le_trans` went with the function it sat on; the
three proofs that came back in #462 brought that allow back with them, unchanged and
on the same function. A fall that arrives because code left is not a lint somebody
fixed, and a rise that arrives because the code came back is not a lint somebody
introduced. Read this count beside the diff that moved it, or not at all: a number
read alone says the opposite of what happened.

## Landing

One lane pushes, and it pushes through the queue:

```sh
cargo xtask queue --order FILE [--batch N] [--dry-run] [--base SHA]
```

The queue applies each patch and refuses when the head is not a descendant of the
main it fetched. A commit that is already on main is never rewritten. It does not
run the checks: there is no gate, and a lane that says what it ran is the record
of what ran.

### A branch is updated by rebase, not by a merge commit

`git-identity` reads every commit a lane hands over: each one has to name its lane,
its checker and the files it carries. A merge commit - the one `git merge main`
writes, and the one GitHub writes when a PR is merged - carries none of that, so a
branch that pulls main in by merging arrives with a commit the check has to fail.
Teaching the check to skip merges would be a gate with a hole cut in it for the
convenience of the branch; the branch is what changes.

`git rebase origin/main` replays the lane's own commits, trailers and all, on top of
the new main, and the conflict is resolved in the commit that caused it rather than
in a merge that belongs to nobody. Measured on 19 December: a branch updated by
merging went red on `git-identity` with `proved` 256 and every other number correct,
and the same two commits rebased onto the same main were green.

### The library header states one count, and four numbers check it

Every merge that added entries used to append its own `# N entries.` line instead of
replacing the last one, so the header of `crates/burhan/library.proofs` carried
`245`, `218` and `212` at once - three true statements about three different trees,
and a reader that took the wrong one read a number that file never had.

`cargo xtask tables --check` reads that line now: exactly one is allowed, and its
number has to be the number of `===` headers, the number of `state:` lines and
`proved` in `gates/trust.tsv`. Four numbers that are one number, checked in one
place rather than trusted from four.

The check carries its own control in both directions, which is the only thing that
makes it a check: with a second count line added it prints
`2 count lines (lines 4, 5)` and goes red, and with the line taken out it is green
at `256 entries, one header, one state line and one count line each`.

## No tests at the root

*The paths in this section are from the project this repository was split from; they are
not in this tree. It is history, kept because the reasoning still holds.*

The root package had seventy-one test binaries, merged into one (`tests/main.rs`)
with eight that stayed their own, and `autotests = false` in `Cargo.toml` to stop
cargo discovering the rest. On 12 December 2026 they all left with the tests no
cell names (`6bf224d`: 1941 tests to 33), and `tests/` now holds only what
outlived them - `tests/common/`, `tests/fixtures/`, `tests/fuzz/`, and
`tests/harness/`, which is a crate of its own.

`autotests = false` went with them. With no `[[test]]` block left to name, it
would have made a file added to `tests/` **dead in silence** - compiling nowhere
and reported by no shard - so cargo's default is back, and a file added there is
discovered and built the way cargo does it.


## Every number says what kind of number it is

A measured number carries its command. An estimate carries what it rests on. A
number from a paper carries the citation. One of the three, on the number itself,
in commit messages, in `ROADMAP.md`, and in anything a person will decide from.

The tree is full of both kinds and they read the same: a commit says "1,645 casts"
(measured, and the command is in its trailer) in the same voice as "3-5 days" (an
estimate). Nothing in the sentence tells the reader which one to re-run and which
one to argue with. The word is the whole rule; a gate would have to parse prose,
and the point is the author knowing which one they are writing.

## What the surface can and cannot say

Three things a script writer learns the hard way, each measured rather than
remembered.

**`rewrite` spends the newest hypothesis, in the direction it is written.** A
bare `rewrite` reads the last hypothesis and rewrites one occurrence; the named
form `rewrite a = b` finds any matching hypothesis and will spend it more than
once. A proof that needs two substitutions, one after the other, therefore needs
a `have` between them: the first `rewrite` changes the goal, and the second needs
a hypothesis whose sides still match what the goal now says.

**`subst` replaces every occurrence in one step; `rewrite` does not.** `rewrite`
reaches one occurrence per side per step, and its polynomial fallback tries the
reverse orientation first, so two consecutive steps can undo each other.
Measured on the parallelogram bound,
`b + j = a -> 3*(a*a + b*b) <= 3*(a*a) + 3*(a*b)`: five `rewrite` steps and
`identity` refuse, and the two sides end one term apart
(`2a²+ab+aj+3b²+3bj` against `2a²+3ab+b²+2bj+j²`); `subst a = b + j` closes the
same statement in ten kernel steps. The equation is read from the frame in
either orientation, because a premise opens as `b + j = a` from `b <= a`, and the
substitution itself only ever runs one way: `a` becomes `b + j` and never back. A
substitution that would be captured by a binder refuses, and so does an equation
that does not occur in the goal.

**The side that has to be in the goal is the left one.** `subst a = b` replaces
`a` with `b`, so it is `a` that must occur; an equation written the other way
round refuses even when both sides are true of the frame, because the frame is
read for the orientation and the goal is searched for the left side. Measured on
the third bridge of the covering, whose frame carries `2*u + k = N + v` and whose
goal mentions `N` and not `2*u + k`: `subst N + v = 2*u + k` bites, and
`subst 2*u + k = N + v` refuses with "the equation does not occur in the goal".
The same rule read the other way is what makes a regrouping necessary at all:
`v + b` is never a subterm of `(2*v) + (b+c)`, so the premise `v + b = 2*u` cannot
bite until a `have` by `identity` has rewritten the goal into `v + (v+b) + c`.

**A substitution inside a hypothesis goes through `rewrite_in`, and it needs an
equation.** `imp_elim` closes the goal and never puts a result in the frame, so an
implication hypothesis cannot be spent into the frame at all. `rewrite_in`
rewrites a hypothesis that is an equation, one occurrence, from an equation in
the frame. The route for a bound whose witness mentions the term being replaced:
state the bound as an equation with the witness spelled out - its `identity`
closes without the premise - then `rewrite_in b + j = a` substitutes into that
equation, and `assumption` finishes. Measured: 14 kernel steps with the equation,
17 when the same statement is written as `<=` and has to be opened with `obtain`
first, and 10 with `subst` when the goal itself can carry the substitution
(`intros; subst a = b + j; exists (3*(b*j)); identity`).

**No tactic searches for a witness.** `cases` and `obtain` are elimination, not
search: they take a variable or a hypothesis apart and hand you the pieces.
`euclidean_division` does not look for a quotient - it cases the dividend and
carries the quotient it found through the induction. A proof that needs a
witness writes it down, and the cost of writing it down is the cost of the
proof.

**`induction` substitutes into the statement; `cases` eliminates.** `induction`
on a statement with another variable still quantified refuses with "captured by
a binder", because the induction hypothesis has to be about the same statement.
`cases` on a variable eliminates it and gives the strong hypothesis quantified
over the rest. For a statement with two variables, `cases` on one of them is the
step that works, and `induction` is the step that refuses.

**`identity` proves every polynomial identity, so an entry that states one is
documentation.** `region_sharp_a` states
`3*((2b+q)*(2b+q) + b*b) + ((3b+q)*q + 2*r*(3b+2*q) + r*r) =
(3b+2q+r)*(3b+2q+r) + 3*((2b+q)*b)`, and `identity` closes that in four steps
with nothing else in the frame. That is a true statement about a true identity
and a weak one about the library: the entry records a fact the kernel already
knows. Measured on the corner: the region-A arm reaches the bound in 204 steps
with no citation, and 219 with `cite region_sharp_a` added, so the citation
costs 15 steps and buys nothing - the arms do not cite the region entries, and
a source line should not say the bound rests on them. What the arms do spend is
substitution: 660 of `corner_arm_b`'s 722 steps are `rewrite`. Take
`region_sharp_*` for the region written down, and take the substitution for the
reason.

**A citation costs three steps, whatever the entry cost.** Measured on
`61415d35` with `./target/debug/burhan-script`: `corner_bound` is 211 steps as an
entry, and citing it once costs 34, twice 37, four times 43; `corner_region` is
46, and citing it once costs 34, twice 37, three times 40; `region_sharp_a` is 4,
and citing it once costs 19, six times 31. The increment is three kernel steps
per `cite` in all three rows, so the cited script is not re-run - an entry's own
price is paid once, when it is proved, and every later use pays three steps for
the theorem. Two consequences a reader should carry. Splitting a proof into
entries is nearly free at the point of reuse, so a block that a second script
needs should be an entry rather than a copy. And the three steps are the citation
alone: the plumbing around it - one `all_elim` per binder, one `have` per inner
arrow because `imp_elim` does not chain, one `imp_elim` per premise - is what a
use costs on top, and a three-premise use of `corner_bound` cost 34 in total.

### An existential with no link is a true sentence with no content

The covering statement was written, reported, and measured before anyone checked
what it said:

    forall x y N. (x <= N) -> (y <= N) -> exists m. exists n. 3*(m*m+n*n) <= N*N + 3*(m*n)

It is vacuous. `m = n = 0` satisfies `0 <= N*N` for every `N`, so the sentence is
provable without using `x` or `y` at all and says nothing about a covering. A
script built on it would have closed, and the number it produced would have
counted as progress.

The witness has to be tied to the point, or the sentence has no subject:

    exists m. exists n. <the equations that tie m and n to x, y, N> /\
      3*(m*m + n*n) <= N*N + 3*(m*n)

and the equations are what names the candidate - `m + x = N + y` and `n + x = N`
for the translate by `N`, and so on. Without them there is nothing to cover.

The second half of the same lesson: `3*N(r) <= N*N` with `r = (x-N, y)` is not
the covering either, and it is false on the square - at `(0,N)` it reads
`9 <= 1`. A bound that holds at one candidate does not hold at the point, and a
statement that fixes the bound to the point is a different theorem.

### Two cases collapsed into one equation generate a subtraction

The reduction of a signed coordinate into `[0,N)` is two cases, not one. Written as
one equation it has to pick a direction, and the direction that does not fit is the
one that needs a subtraction this surface has not got:

    exists q r. (a1 + q*N = b1 + r) /\ (r < N)

is false, and not on a corner: of 4,375 triples with `a1, b1 < 25` and `N < 8` it
fails at 1,631 of them. At `a1 = 5`, `b1 = 1`, `N = 2` the equation reads
`5 + 2*q = 1 + r`, so `r` is at least 4 and the bound `r < 2` cannot hold. Keeping
the two cases apart keeps the subtraction out: each case's relation is `X + q = Y`
with `Y >= X` already known, so `q` is a witness and not a difference.

And the check that nearly let the wrong repair through: a union of two directions,

    (a1 + q*N = b1 + r) \/ (b1 + q*N = a1 + r)

is true at every one of the 4,375 triples and is still wrong. It produces SOME
`r < N`, not the remainder: at `(4, 0, 3)` the remainder is 1 and it produces 2, and
it does that at 315 of 2,400 points. The right disjunction is

    (a1 + q*N = b1 + r) \/ (b1 + q*N + r = a1)

which gives the right residue at every point. A check that asks whether a witness
exists does not say the witness is the right one; the check has to name the value the
witness must have and compare.

### An equation spent inside a product has to be doubled

`rewrite` matches a subterm and `identity` compares two polynomials, so an
equation about a sum has nowhere to land in a goal that carries the same relation
only under a product.

The measured case: a region condition gives `c + e = q + a`, and the branch's
goal, once `norm` has expanded it, carries `c*e` and `e*e` and no `c + e`. The
equation has no occurrence to rewrite, and `identity` refuses with two different
polynomials whose difference is exactly the relation, unspent.

The fix is a statement shape, not a tactic: multiply the equation by the factors
it has to reach, and each product is an equality between sums again.

    (c + e)*e = (q + a)*e
    (c + e)*q = (q + a)*q

Expanded, `c*e + e*e = q*e + a*e` matches a sub-polynomial of the goal, so
`rewrite left` spends it. Measured on the branch's polynomial: with the two
doubled equations as premises it closes in 44 steps; with the undoubled equation
alone it does not close at all.

What this does not say: doubling fixes the identity, not the branch. The
undoubled equation still has to be derived from the region condition, and that
derivation needs a cancellation - `171_cancel_common_summand`, one `have` per
hypothesis that has to be re-ordered and one `rewrite_in` per substitution -
which cost 163 steps in the same branch. The whole branch came to 396, against 95
in the older tree, so the branch was not added. The rule is about where an
equation can be spent; the price of a branch is the cancellation.


### A probe that must be refused is the only one that catches a vacuous statement

A `script` row in `gates/probes.tsv` says a proof closes and what it cost. A sentence
that is vacuous closes too, and it costs steps, and every column of the row agrees:
the unlinked covering was proved, measured, and reported before anyone checked what it
said. A row that closed is a success, so a `script` row cannot express the one thing
worth knowing about it.

The `refused` kind exists for that. The row carries the script itself - newlines
written `\n`, because the repo carries code and not fixture files, and a `.script` on
disk is a path that can stop existing while the row keeps claiming what it checked -
along with the step and the reason the kernel gives. A row that closes fails: `the
script CLOSED and the row says it must be refused`. The reason is matched as a
fragment and not in full, because the kernel prints the terms it refused and those
move when a statement is respelled; the sentence that says why does not.

`covering_square_no_premise` is the first row of the kind: the covering's sentence
with `u <= N` removed must refuse at step 6 with `no hypothesis states the arrow's
premise`. It is the probe that says the premise is load-bearing rather than decorative.

### A `le` an entry produces must bind `k`

Every `a <= b` in this surface elaborates to `exists k. a + k = b`, so the binder
is `k` in a goal, in a premise, and in a hypothesis. An entry whose conclusion
binds the witness under another name produces a proposition nothing can use: the
`exists t. ...` it hands back is not the `exists k. ...` a `<=` written at the use
site elaborates to, and `imp_elim` refuses with a goal and an arrow that print the
same inequality. Measured on `le_congr_left`, whose conclusion was written
`exists t. b + t = c`: it could not discharge the premise of any entry that takes
a `<=`. `le_congr_left` and `le_congr_right` now bind `k`, at the same step counts,
25 and 27.

The `(witness name)` annotation on a `<=` is display and does not rename the
binder - measured: a goal written `(q + p <= N (witness t))` prints as
`Exists("k", ...)`. So there is no way to write a `<=` whose binder is anything
but `k`, and no way to consume one that is.

### Two refusals that charge for spelling, measured 19 December 2026

Both are refusals about the shape a term was written in rather than about the
mathematics, and both cost a proof that has to work around them.

**`assumption` is syntactic.** It matches a hypothesis only when the goal is the
same tree. `(a+b)+c` against `a+(b+c)`, and `a+b` against `b+a`, both refuse with
`no hypothesis states the goal` while the frame holds exactly the same equation.
The workaround that works is `have` the reordering by `identity` and then
`rewrite_in` it, and it costs 13 steps: 13 steps for an associativity, on a
surface whose `identity` closes that same equation in three when it is the goal.
A proof that needs four reorderings pays 52 for nothing.

**`imp_elim` names the goal and not the difference.** When it refuses it prints
`no hypothesis is an arrow into the goal, and none is an arrow whose consequent
has the goal as an instance`, and the frame printed beside that message can hold
the arrow whose consequent differs from the goal only in the spelling of the
existential's binder or in `2*q` against `q+q`. Five attempts in one night went
into guessing which of the two spellings the rule wanted. The message that would
have ended it names the arrow's consequent and the goal side by side.

**A citation of an `n`-premise theorem arrives as one arrow whose consequent is
another arrow.** `cite` puts the statement in the frame, so a three-premise entry
after its `all_elim`s is `P1 -> (P2 -> (P3 -> G))`, and `imp_elim` will not chain:
it wants a consequent that is the goal. The citation is opened with `n-1` `have`s
of the tail arrows - `corner_bound` cited from outside closes in 34 steps that
way, and refuses on the first bare `imp_elim`.

### What `cases` does with the frame, measured 19 December 2026

Three facts that read as a dropped hypothesis and are not one. A statement of the
same shape with a bare successor as the divisor (`3*(S(p)*R) + h = S(p)*S(p)` and
`S(p) + k = 3*R` giving `exists w. 3*R + w = S(p)`) stalls on all three and closes
at 232 kernel steps once they are handled, against 234 for its compound-divisor
sibling.

**The successor branch starts with an empty frame.** `cases k` on a variable that
is free in the goal makes the property the frame's own - every hypothesis, then the
goal - so the step branch's goal is `property -> property[S k]`. Its hypotheses are
the premises of that goal and are not in the frame until `intros` puts them there.
`have h : <hypothesis>; assumption` as the first step of the branch refuses with
`no hypothesis states the goal` because the frame is empty, not because the step
dropped anything.

**The zero branch substitutes the hypotheses at zero.** The same `have` refuses
there too, for the other reason: the equation in the frame is `S(p) + 0 = 3*R`, not
`S(p) + k = 3*R`.

**A binder name that collides refuses every term containing it.**
`171_cancel_common_summand` is `forall a. forall x. forall b. (a + x = a + b) ->
(x = b)`, so `all_elim` on a term containing `a`, `x` or `b` refuses with
`subst: the term would be captured by a binder, and this refuses rather than
renames`. Renaming the statement's `b` to `p` is what closes it; renaming it to `x`
does not, because `x` is a binder there too.

The general form: a term is a tree here, and every rule that compares two terms
compares trees, so a proof pays for the tree it wrote rather than for the
statement it meant. `rewrite` matching a sub-polynomial is the exception, and it
is the reason a named `rewrite` reaches where the bare one does not.

## A measurement record: the Z[ω] rounding lemma

The library entry this was written for is not in the patch. The measurement is,
because it is what the entry will rest on.

The statement, unified pair form:

    forall a. forall s. forall b. exists qp. exists qm. exists wp. exists wm. exists k.
      ((a + wm + qm*S(b) = qp*S(b) + wp + s) /\ (wp*wm = 0) /\ (2*(wp + wm) + k = S(b)))

Three of its four cases close:

  zero (a = s)                  12 kernel steps, 2 auxiliary variables
  positive under half (a = s+d) 24 kernel steps, 3 auxiliary variables
  negative under half (s = a+e) 24 kernel steps, 3 auxiliary variables

The over-half case reduces to cancelling a common term: from
`S(r) + k2 = S(b)` and `S(b) + j = 2*r`, conclude `(1 + k2) + j = r`. Written in
the general form that cancellation is

    forall a. forall x. forall b. (a + x = a + b) -> (x = b)

and its base case closes in four steps:

    intros; cases a; norm; assumption

`norm` normalises every equation hypothesis in the frame, in place, pushing a
reduced copy - `crates/burhan/src/kernel.rs:4037-4079` - so `0 + x = 0 + b`
becomes `x = b` and the goal is already there. When the goal comes out with its
sides the other way round, `symmetry` closes it: the base case of
`forall r. forall x. (r + x = r + r) -> (x = r)` is `x = 0` against a hypothesis
`0 = x`, and `norm; symmetry` closes it where `norm; assumption` does not,
because `assumption` wants the equation the same way round.

The successor case is the one still open. `cases a` gives the strong hypothesis
`forall a. (a + x = a + b) -> (x = b)`; `norm` brings the successor hypothesis
to `S(a + x) = S(a + b)`; `no_confusion` reads that as `a + x = a + b` and puts
it in the frame. What remains is applying the strong hypothesis to that equation
- `all_elim` at `a`, then `imp_elim` - and the script for that is not written
yet. The step is not missing from the kernel: the rule that strips the successor
is rule 23, `nat_no_confusion`, and the `no_confusion` tactic reaches both of its
halves.

Two things this record is not. It is not a claim that the rounding lemma is
proved. And it is not a claim that the surface cannot unfold a clause in a
hypothesis: an earlier draft of this section said that, on the strength of a test
whose goal did not follow from its hypothesis, and the test proved nothing about
the hypotheses at all. `norm` has normalised the frame since it was written.

## Three ways the grammar will not say what you wrote

All three were found by measuring, all three are in `crates/burhan/src/source.rs:911-963`, and each of them produces a statement that is not the one written.

**A binder's body is an `or`-level expression.** The chain is `parse_arrow` (916), `parse_and` (927), `parse_or` (939), `parse_eq` (954), and the body of `exists` is parsed by `parse_or` at line 963. A conjunction sits one level above `or`, so it is not part of the body:

    exists p. exists q. (p = q) /\ (p = p)
      parsed: (and (exists p (exists q (= (var p) (var q)))) (= (var p) (var p)))

The second conjunct's `p` is bound by nothing, the statement is open, and the parser does not say so. Parenthesising the whole conjunction after the last binder is the fix:

    exists p. (exists q. ((p = q) /\ (p = p)))
      parsed: (exists p (exists q (and (= (var p) (var q)) (= (var p) (var p)))))

**`\/` binds tighter than `/\`.** That is the reverse of the usual convention, so `A \/ B /\ C` is `(A \/ B) /\ C` and not `A \/ (B /\ C)`:

    (a = a) \/ (b = b) /\ (c = c)
      parsed: (and (or (= (var a) (var a)) (= (var b) (var b))) (= (var c) (var c)))

`/\` does bind tighter than `->`, and `->` is right-associative, so `A /\ B -> C` is `(A /\ B) -> C` and `A -> B -> C` is `A -> (B -> C)`, both as expected.

**A parenthesised `forall` does not parse.** The parenthesis is read as the start of a typed binder group, so the group has to be a proposition and a `forall` inside it is refused:

    forall a. (forall b. a = b)              -> Goal("missing `)`")
    forall a. (exists b. a = b)              -> parses
    forall a. forall b. a = b                -> parses

A flat chain of `forall` is fine, and a parenthesised `exists` is fine; a parenthesised `forall` is not, so a nested universal is written flat or not at all.

**And one thing a script has to do that reads as redundant.** `identity` compares the two sides of the goal as polynomials and cannot spend a hypothesis, so a goal that is an identity only after substituting a hypothesis needs the substitution written first:

    and_intro
    rewrite a = s + d      <- without this, identity refuses with
    identity                  "the two sides are not one polynomial.
                               Left: 1*(var a). Right: 1*(var d) + 1*(var s)"
    ...
    norm                   <- and without this, assumption cannot see
    assumption                `2*d + k = S(b)` behind `2*(d + 0) + k = S(b)`

**Two words that look interchangeable and are not.** `cases` puts the strong hypothesis in the frame as an ARROW, so `imp_elim` applies it and `all_elim` refuses with "no hypothesis is a universal". And `rewrite_in` needs the equation in the frame in the direction it is written: to rewrite `b` into `r + k2` the frame needs `b = r + k2`, which from `r + k2 = b` takes a `have` whose body is `symmetry; assumption`.

**`mul_cancel` does not exist.** Extracting a common factor is not a step: `(4*(D*R) + D*k = 3*(D*D)) -> (4*R + k = 3*D)` does not close, and nothing in the kernel cancels a positive factor on both sides of an equation. This is unlike `succ_inj`, which turned out to be covered by `nat_no_confusion`; this one is measured absent.

**`imp_elim` does not chain premises.** A theorem with two premises instantiates to `P -> (Q -> R)`, and `imp_elim` refuses it even when `R` is the goal and both `P` and `Q` are in the frame: it wants an arrow whose consequent is the goal, or an arrow whose consequent is a universal with the goal as an instance. Nothing spends a chain of premises. The way through is a `have` of the inner arrow, which is what `176_rounding_two_sided` does twice - once per branch:

    cite 173_under_half_with_zero
    all_elim a
    ... all_elim k
    have hin : (2*d + k = S(b)) -> (exists qp. ...)
      imp_elim
    imp_elim

This is the same absence as `trans`'s, from the other side: `trans` chains two equations and no more, and `imp_elim` spends one arrow and no more. A step that spends a chain - of equations or of premises - would close both, and it is not in the surface.

`corner_bound` is the second example and the heavier one: three branches have two premises and one has three, so it carries four `have`s of inner arrows in 211 steps. Writing those `have` statements out also measures something the display hides - `(witness t)` in a goal is a label on the `le` and does not rename the existential's binder, which stays `k`. An inner arrow written `exists t. ...` therefore does not match the arrow the cited entry produced, and `imp_elim` refuses it as "no hypothesis is an arrow into the goal". Write the inner arrow with `exists k. ...`, or with the same `(witness t)` the entry's goal uses, and it matches.

And the inner arrow has to name the entry's own binder. `imp_elim` compares the
goal against each arrow's consequent and refuses with "no hypothesis is an arrow
into the goal, and none is an arrow whose consequent has the goal as an instance"
- and it prints the arrow, not the difference. A `have` written
`exists v. A + v = B` against a cited conclusion whose existential binds `k` is
exactly that refusal, because the two propositions differ by a bound-variable
name and nothing in the message says so. It cost five attempts in one night.
Write the inner arrow with the binder the entry produced (`exists k. A + k = B`);
`(witness t)` on a goal does not rename that binder, it is a label on the `le`.

**`obtain` takes the last hypothesis, and opening one blocks the next.** `obtain x` (`kernel.rs:4205`) pops the last hypothesis, requires it to be an existential, and puts the body back where it was - so the body is now the last hypothesis, and a second bare `obtain` refuses with "the last hypothesis is not an existential". A statement with three existential premises therefore needs the other end of the frame: `obtain x first` (`source.rs:1224-1244`, `kernel.rs:4182`) removes the FIRST hypothesis instead and pushes the body at the end, so three calls with `first` open all three in order. `corner_bound` needs exactly that - `2*m <= n + N`, `2*n <= m + N` and `m + n <= N` are three existentials, and the bare form opens the last one and then stops. The library had the word already (`le_trans`, `obtain kk first`); what it did not have was the reason written down.

**A difference is one side of an integer equality.** Subtraction is carried as a
pair of naturals - `a - b` is the integer the pair stands for, and a pair is that
integer up to a common shift (`sub_shift`) - and the grammar lets a `-` appear in
exactly one place: as a whole side of an equation, `a - b = c - d`, read as
`a + d = c + b`. Measured, four attempts:

    (x*x + N*N) - (2*(x*N)) = (N*N + x*x) - (2*(N*x))     3 steps, closes
    (x + N) - N = (x - 0)                                 3 steps, closes
    2*(x-N)                                               refuses: "a difference
        is one side of an integer equality: write `a - b = c - d`"
    a difference inside a larger term                     same message

So `(x-N)*(x-N)` is not a term, `2*(x-N)` is not a term, and `3*N(x-N, y)` is
not a term. A bound on a signed remainder cannot be written `3*(...) <= N*N`; it
has to be cross-multiplied, with the difference on one side and the products on
the other. `sharp_bound_crossed` is named for the shape for that reason, and its
source line says the shape is the surface's word and not a choice of style.

## The shape of the goal decides whether the proof is possible

Four times in one night a proof looked blocked and was not. The surface was
complete each time; the statement was written in a shape it cannot carry. The
pattern is the same, and the repair is always to restate the goal, never to add a
rule:

- `mul_cancel` is missing, so the bound was stated multiplied -
  `4*(N(r)*N) + k = 3*(N*N)` - instead of in a cancelled form.
- `trans` chains two equations and no more, so the middle term was written where
  the goal already had it rather than reached through a third.
- A wrapper for the rotated sectors looked like a lemma. The rotated norm and the
  unrotated one are the same polynomial, so the wrapper would have been a lemma
  about a change of spelling, and it does not exist (`rotation_norm`).
- A difference is one side of an integer equality, so a bound on a signed
  remainder is cross-multiplied rather than written as an inequality.

Read the list as one rule: a blocked proof is a question about the statement
first and about the kernel second. Before reaching for a new entry, check whether
the goal can be written in a shape the surface carries.

## Naming and shape rules, measured 19 December 2026

Five things that refuse with a message that reads like a mathematical failure
but is not one. Each was measured; each cost an attempt.

1. `b` is not a safe variable name in a proof that cites `171_cancel_common_summand`.
   That theorem's third binder is `b`, and `all_elim` on a term containing `b`
   refuses: `subst: the term would be captured by a binder, and this refuses
   rather than renames`. The name is fine in a proof that never cites 171.

2. When a sheet is cited, its binders must be matched by name. `174`'s fifth
   binder is `k2`; a goal that names it `k` will not instantiate, because
   alpha-renaming does not stretch across the citation.

3. A conjunction inside a conjunction needs two `cases`. `(A /\ (B /\ C))`
   splits into `A` and `(B /\ C)` on the first, and the inner one stays whole,
   so `wp*wm = 0` is not in the frame yet and the next `identity` refuses.

4. The witness name in a hypothesis must differ from the one in the goal, or
   `obtain` refuses: `exists_elim: the fresh variable escapes into the goal`.
   This bites any statement with `<=` twice under the same name.

5. `/\` is right-associative, so `((A /\ B) /\ C)` and `(A /\ (B /\ C))` are
   different terms. `imp_elim` refuses with `no hypothesis states the arrow's
   premise` while the frame holds exactly the same facts in a different tree.
   Match the sheet's own tree, not its facts.
## Two rules the covering cost, measured 19 December 2026

The covering of the pentagon is four regions, each reaching one statement -
`corner_bound` - through a change of coordinates. Building it taught two rules
that the entries do not state on their own.

**1. An operation that repeats with the same equations in every branch is a
lemma, paid once and not once per branch.** Moving one region condition from
`(x,y)` to the rotated coordinates costs 45 steps and 5 aux vars: `exists a`,
`rewrite right p + n = N`, `rewrite right 2*q + a = p`, `identity`. Grinding
that in place is 3 conditions times 45, times 4 branches: 540. Lifted to
`edge_transfer` (169 steps) it is paid once, and each branch that cites it is
95 or 97 steps total, algebra included. The same lift then cost nothing twice
more: branch C's goal is branch B's statement alpha-renamed, so `all_elim` at
`(y,x)` covers it and no entry is written, and branch A is `corner_bound`
itself with no transfer at all. Four regions, three proofs, because the second
one was already the general statement.

**2. A negative coefficient in the difference says the extra variable is not
extra.** The alternative was to expand the norm in `(x,y,N)` and stay in three
variables: for the branch, `3*N(r) <= N*N` becomes

    3*(x*x) + 3*(N*N) + 3*(N*y) + 3*(y*y) <= (N*N) + 6*(x*N) + 3*(x*y)

and it is true - at the sharp point `(2/3, 1/3)` with `N = 1` both sides are
`17/3`. It is also not provable from the region conditions by a rewrite and an
`identity`, because the difference of the two sides, in the branch's own
parameters, is

    -2*q*q + 2*p*q + p*p + 3*y*q + 3*p*y

with a negative leading coefficient. The slack cannot come out of that
numerator as written; it needs the substitution `q' = y + p - q`, and that
substitution is `x <= N`, the region condition itself. So the second pair of
coordinates is not a convenience added to the statement - it is the shape in
which the region is readable. A negative coefficient in the difference is the
signal: the variable that looks extra is the one the hypothesis is stated in.

WHAT THESE RULES DO NOT SAY: they are read off one covering, in one library,
with the numbers above. They do not say every repeated operation is cheaper as
a lemma - a two-step operation repeated twice is a wash - and they do not say a
negative coefficient always means a substitution exists; here it did, and the
substitution was already one of the hypotheses.

## The witness is a sum of products, and the parametrization is the cost, measured 19 December 2026

Two rules, both read off the same four entries, `corner_arm_a` to `corner_arm_d`, which
were re-stated on 19 December 2026 and cost 64, 94, 64 and 130 steps where they had cost
244, 722, 244 and 674. The statements did not change; only the way the region is written
and the way the witness is spelled.

**1. A witness is a sum of products in the free variables, never a difference.**

`exists <witness>` has to hand the kernel a term, and the kernel will not accept a
difference as a term. A witness written as `A - B` therefore forces a sign condition the
surface cannot state, and the step refuses. Written as a sum of products of naturals -
`u*u + k*k + 3*(u*s) + 4*(u*k) + 6*(s*k)` is the one `corner_arm_b` uses - the `exists`
goes through with nothing assumed, and the `identity` after it closes the polynomial.

The arithmetic that produces such a witness is not the point; the shape is. Take the
difference the goal wants, `N*N + 3*(m*n) - 3*(m*m) - 3*(n*n)`, substitute the
parametrization in, and collect: the answer is either already a sum of products of the
free variables, or it has a negative coefficient, and a negative coefficient means the
parametrization is wrong rather than the arithmetic (see the rule at the end of the
previous section).

**2. The parametrization is the whole cost of an arm.**

An arm's body is the elimination of the region's slacks, and there are two ways to pay
for it. The old bodies paid nine `rewrite`s at about 17 kernel steps each, which is
where 244 steps went. The new ones state the region so that the slacks are the free
variables and every quantity the witness needs is a **sum** of them - `m = u + 2*s`,
`n = u + s`, `N = 2*u + 3*s + k` - derive those three equations from the arm's own
hypotheses with one `rewrite_in` and one cancellation, and then `subst` each one, which
replaces every occurrence at once and costs about three rules. Nine rewrites at 17 steps
against three substitutions at 3: that is the whole 1884 to 352, and it is a property of
the spelling, not of the mathematics.

**The replacement is free to the callers, and that is measured too.** `corner_bound`
cites all four arms and costs 211 steps before the re-statement and 211 after, because a
citation costs one rule and the entry keeps its own number where it lives. `covering_square`
is 836 either way. So the saving is the library's own total and the cost of any proof that
has to inline an arm - it is not a saving in the covering, and a lane that re-states an
arm to make a chain cheaper has measured the wrong number.

WHAT THESE RULES DO NOT SAY: they do not say every region can be written this way. A
region whose cone has four facets and three dimensions has one slack that is dependent,
and in every choice of free variables that slack's square enters the witness with a
coefficient of `-2`, so no witness in the free variables exists and the arm needs a
further split. The four arms here are simplicial, which is why they took the treatment;
the two regions of a triangle that are not the corner are not, and the measurement that
says so is in the same record as the numbers above.

## Why the constant is 1/3 and not a property of the five pieces, measured 19 December 2026

The covering's constant is not an artifact of how the cell was cut. It is the cell's own
vertex set, and the reason is one line of arithmetic in the diagonal frame.

**The identity.** With `u = 2*a - b` and `v = b`, `4*N(a + b*w) = u*u + 3*v*v`
(`four_norm_matrix`, 17 steps). The form with a cross term becomes the diagonal form
`diag(1,3)`, and the lattice becomes the index-two sublattice `{(u,v) : u = v mod 2}` of
the square lattice, generated by `(2,0)` and `(1,1)`, `det = 2`. The surface has no
subtraction in terms, so the entry states the multiplied-out equation plus `u + b = 2*a`
and spends it with `subst`; the direct spelling with `(2*a - b)` is refused.

**The hexagon's vertices ARE the covering points.** The cell is the hexagon with vertices
`(1, 1/3)`, `(0, 2/3)`, `(-1, 1/3)`, `(-1, -1/3)`, `(0, -2/3)`, `(1, -1/3)`, and all six
sit on `u*u + 3*v*v = 4/3` exactly - the covering radius squared, which is the sharp `1/3`
after dividing by four. That is why `1/3` is exact and not an estimate: the hexagon is
what the ellipses of radius `4/3` look like when they are pushed together, and its corners
are where three of them meet. A decomposition into pieces that are not the hexagon's own
regions has to cover those six points with pieces whose corners are somewhere else, and
every such piece pays for it.

**Any axis-parallel rectangular decomposition loses, and the reason is one vertex.** Take
the top vertex `p = (0, 2/3)`. It is the topmost point of the ellipse, so a box inside the
ellipse with `p` on its top edge has zero width; a box with `p` in its interior straddles
the horizontal tangent there and is outside; and the two neighbour ellipses through `p`
have tangent slopes `-1` and `+1`, so a box inside either one and containing `p` lies in
`v >= 2/3` and covers no other cell point. Every box that covers a cell point just below
`p` therefore has its top edge strictly below `2/3`, and there is such a point at every
height - so the boxes accumulate at `p` and there are **infinitely many**. Measured: one
box `[-1,1] x [-2/3,2/3]` gives `N <= 7/12 = 0.5833`, 1.75 times the sharp constant
(`[-1,1] x [-1,1]` gives `N <= 1`, three times); horizontal slabs give 0.5835 at 3 boxes,
0.4180 at 5, 0.3720 at 7, 0.3523 at 9, 0.3427 at 11, 0.3377 at 13, 0.3350 at 17. The sharp
constant is a limit and not a value. `rectangular_cover_needs_infinitely_many` carries the
numeral; the argument is this paragraph.

WHAT THIS DOES NOT SAY: it does not say a covering is impossible without a case split -
`covering_square` is that covering, and the split is what makes the six points coverable
by five disjuncts. It says the constant belongs to the hexagon, so a frame change cannot
buy it more cheaply than the hexagon does.

**The dispatch pays in substitutions, not in rewrites.** The same lesson as the four arms,
one level up, and it was worth 210 steps: `covering_square` went from 836 to 588 on 19
December 2026 with no statement changed. Each of D's two cases needed two equations, and
each was a chain of `have ... identity` plus `rewrite left` at about five rules per
rewrite. Written as substitutions they are three lines: `2*dq + a3 = v` is `subst v = u + dq`,
`subst u = dq + a3`, `identity`; the witness link `(f3+dq) + u = N` is `subst N = v + f3`,
`subst v = u + dq`, `subst u = dq + a3`, `identity`. `identity` fell from 98 rules to 28,
`subst_eq` from 148 to 60, and the two reassociations that named an intermediate equality
only to rewrite it back are gone: `rewrite left N + d3 = u + v` reaches the sum inside
`N + dq + d3` directly, which is 38 steps over the two D cases. A substitution spends every occurrence at once and needs no
intermediate equation; the only chain it can spend that way is the one whose variable is
bare, which is why `subst v = u + dq` works and `subst u + dq = v` is refused ("the equation
does not occur in the goal") - the bare variable is the whole requirement.

## The covolume sees the discriminant and r2 and nothing else, on paper, 20 December 2026

A route is closed here so that the next reader does not walk it again. Nothing below is
an entry: the objects are real numbers and class groups, and this tree has naturals.
Every statement is exact arithmetic or a named theorem, and each one says which it is.

**The covolume is a function of the discriminant and `r2`.** For an order `O_f = Z +
f*omega*Z` in an imaginary quadratic field `K`, the Minkowski embedding of `O_f` is a
lattice in the plane whose covolume is `V = sqrt(|disc O_f|)/2^r2 = f*sqrt(|disc K|)/2`,
since `r2 = 1`. So `V` sees the pair `(|disc O_f|, r2)` and nothing else: two orders
with the same discriminant and the same `r2` have the same covolume. It does not see
`(e_p, f_p)` at a prime, only the exponent `d_p = v_p(disc O_f)`, and the exponent is
coarser than the pair: at `p = 2` the pair `(e, f) = (2, 1)` carries `d = 2` in `Q(i)`,
whose discriminant is `-4`, and `d = 3` in `Q(sqrt 2)`, whose is `8`, so one pair
carries two exponents. The pair is not recoverable from the exponent either: in degree 4
at `p = 2` the exponent 3 comes from one ramified prime with `(e, f) = (2, 1)` carrying
`d = 3` and everything else unramified, because `(4, 1)` and `(2, 2)` are both wild at
`p = 2` and a wild extension has `d >= e`, which forces `v >= 4` (the different
exponent's inequality; Serre, *Local Fields*). By Dedekind's theorem on the
discriminant, `p` ramifies exactly when `p` divides it, and no exponent says how an
unramified `p` splits.

**What the covolume cannot see is exactly `hR/w`.** Dirichlet's analytic class number
formula is an identity and not an approximation:

    Res_{s=1} zeta_K = 2^r1 (2*pi)^r2 * h R / (w * sqrt(|disc K|)) = 2^r1 * pi^r2 * h R / (w * V)

The covolume sits alone in the denominator, and everything the covolume cannot see -
`h`, `R`, `w`, and the splitting of every unramified prime - is what the formula
carries. A reader who hopes the lattice already knows the primes is hoping the
right-hand side is a function of `V`, and the identity says that it is not.

**So a fourth input would have to live in `h`, `R`, `w` or the unramified Frobenius.**
The last is Chebotarev's density theorem, which is the bridge this tree already names,
and `h` is the obstruction a splitting statement has to carry: `Q(sqrt -5)` at `p = 3`
is the case - 3 splits, `h = 2`, and 3 is not `x*x + 5*y*y` (it is `2*x*x + 2*x*y +
3*y*y` at `(0, 1)`), so "splits" does not give "represented by the principal form"
without `h = 1`. Nothing else is on that shelf: `h`, `R` and `w` are the objects the
identity above relates, not a new source of information about a prime.

**A covering constant cannot predict a prime.** The covering density of a lattice is one
real number, and it depends on the shape alone - `tau` in `H/PSL2(Z)`, a two-dimensional
moduli space - so a curve of orders with different discriminants carries one value.
Inside a one-parameter family (fixed `K`, varying `f`) the value may determine `f`, and
that is the parameterisation speaking: `f` is what was varied.

**The extremum does not move with the field.** For `K = Q(sqrt -3)` the order `f = 1` is
the hexagonal lattice, and Fejes Toth's theorem (1950) says the hexagonal lattice is the
thinnest covering of the plane, at `2*pi/(3*sqrt 3) = 1.20920`, so every `f > 1` has a
larger density than `f = 1` does. For `K = Q(i)` the density of `Z + f*i*Z` is `pi*(f*f
+ 1)/(4*f)`, strictly increasing in `f`. In both fields the extremum sits at `f = 1`,
and it is a minimum of the density, which is a maximum of its reciprocal. An extremum
that does not move with the field cannot carry information about the field.

**The worked number, and the convention it forces.** For `f = 5` and `K = Q(sqrt -3)`:
`V = 5*sqrt 3/2 = 4.33013`, `R = 19/sqrt 75 = 19*sqrt 3/15 = 2.19393`, and `Theta =
pi*R*R/V = 722*pi/(375*sqrt 3) = 3.49217`, against `Theta(Z[omega]) = 2*pi/(3*sqrt 3) =
1.20920`. The ratio is exactly `361/125`. `R` is exact and not a scan: the deep hole is
the circumcentre of the lattice triangle at `(8.5, -12.99038)`, `(9.5, -12.99038)` and
`(9, -8.66025)`, which is `(9, -10.85417)`, and its distance to those three points is
`19/sqrt 75` because `(-94/(5*sqrt 3) + 5*sqrt 3)^2 = 361/75`, and no lattice point is
nearer to it (an empty-circle enumeration over the lattice). For odd `f` the density
grows and does not decay: `3.49217` at `f = 5`, `4.82622` at `f = 7`, `6.17206` at `f =
9`, `7.52320` at `f = 11`, `8.87719` at `f = 13`, against the asymptote `3*pi*f/(8*sqrt
3)` at `3.40087`, `4.76122`, `6.12157`, `7.48192` and `8.84227`. So a sentence that says
the constant "diverges from the primes" has to name its convention: `k := Theta` grows
with `f` and `k := 1/Theta` decays, and a reader who takes the other one reads the
opposite claim.

WHAT THIS RECORD DOES NOT SAY: it says nothing about a field of degree above two beyond
the covolume formula itself, and the "every field" of the extremum is computed in two
fields and argued in none. It does not say that no function of the covolume is ever
useful - it says the covolume is a function of `(|disc|, r2)`, and the class number
formula is what carries the rest. And it is not a theorem in this tree: no entry states
it, no script closes it, and the numbers above were computed outside the kernel, so a
reader who wants them checked has this paragraph and not a row.

## No function of the lattice metric recovers the class group, on paper, 20 December 2026

Two claims were proposed, both died, and they are recorded here so that neither is retried.
Both put one lattice on each ideal class, and both die at the same discriminant.

**The two claims.** First: `nu(a) = mu(a)^2/det(a)` - the covering radius squared over the
covolume, dimensionless because scaling an ideal multiplies both by the same `|alpha|^2` - is
injective on ideal classes, so counting its distinct values gives `h(d)`. Second: the pair
`(nu, gamma)` with `gamma = lambda_1^2/det` is injective, on the argument that `nu` reads the
deep hole and `gamma` the shortest vector, so either can be blind where the other separates.

**The exact form, and it says the first claim was not a new object.** For a reduced form
`[a, b, c]` of discriminant `D`, the ideal lattice `a*Z + ((b + sqrt D)/2)*Z` has
`det = a*sqrt(|D|)/2` and `mu^2 = a*a*c*(a + c - |b|)/|D|`, so

    nu = 2*a*c*(a + c - |b|)/|D|^(3/2)

and `nu = 1/sqrt(k)` exactly, where the shape constant `k = det^2/mu^4 = pi^2/Theta^2` reads
`27/4` at `Z[omega]`, `421875/521284 = 0.80930` at `Z[5*omega]`, and `3` at the rectangular
`Z[sqrt -3]`, which is the index-two sublattice and not the hexagonal one, so the label is
read off the lattice and not off the field. The first claim was `k` under another name: one
real number on the same two-parameter shape space.

**Where it dies.** `D = -23`, `h = 3`: `[1, 1, 6]` gives `nu = 72/(23*sqrt 23) = 0.652741`,
while `[2, 1, 3]` and `[2, -1, 3]` both give `nu = 48/(23*sqrt 23) = 0.435161` - two values
for three classes. The pair dies at the same point: `gamma = 2*a/sqrt(|D|)` reads the minimal
norm only, both colliding classes have `a = 2`, and both pairs are `(0.435161, 0.834058)`.
`d = 5` passes the first claim because `h = 2`, which is the one case where a collision has
nowhere to sit.

**The structural reason, which is the part worth keeping.** `L(conj a)` is the mirror of
`L(a)`, and a reflection is an isometry, so every functional of the lattice metric -
`lambda_1`, `mu`, `det`, the spectrum, the covering density - is constant on `{a, a^-1}`. The
ceiling for any function of the Gram matrix is therefore `(h + t)/2`, with `t` the number of
ambiguous classes, which at `D = -23` is `1` against `h = 3` - `[1, 1, 6]` is its own mirror and `[2, 1, 3]` is not, so `(3 + 1)/2 = 2` and the two values above are the ceiling reached. A second and a third shape
functional do not repair it: the defect is the reflection, not the choice of function.

**It collides away from inversion too, so it is not even a function of `Cl/{+-1}`.**
`D = -479`, `h = 25`, one ambiguous class, so the ceiling is `13`: the reduced forms carry
`12` distinct values, and the collision is concrete - `5040/479^(3/2) = 0.480759` is carried
by `[7, 5, 18]` and by `[10, 1, 12]`, two classes that are not each other's mirror.
`D = -1391`, `h = 44`, two ambiguous classes, ceiling `23`: `22` distinct values, the shared
one again a quadruple, with `[12, 7, 30]` and `[14, 3, 25]` carrying one value and their
mirrors the same one.

**What survives, and it is not ours.** The metric shape determines the class up to inversion,
which is Gauss's classical bijection between proper classes of primitive positive definite
forms of discriminant `D` and `Cl(K)`. The best case of this direction is that bijection
restated, and a restatement is not a relation.

WHAT THIS RECORD DOES NOT SAY: it does not say that nothing about an ideal class can be read
from geometry - it says that no function of the Gram matrix separates more than the orbits of
inversion, so what is left to try carries a sign, a chosen generator or a conjugation class
rather than a shape. The `(h + t)/2` ceiling is exact for a functional the isometry makes
constant on `{a, a^-1}`, and is not claimed for anything else. And it is not a theorem in this
tree either: the counts at `-479` and `-1391` are an enumeration of reduced forms, the
covering radii come from the empty-circle computation described above, and no entry states
any of it.

## Two ideas in the decode attention row, measured and dropped, 22 December 2026

Both were proposed as ways to cut the per-key work of a decode step, and both were
measured against the shape the tree has: one call per key, a 32-element dot with an
8-lane accumulator and a shuffle reduction. The profile is an EPYC 9755 with 32 MiB
of L3 and one visible core, at ctx 256, d 128, 4 layers, 4 heads, hd 32. The
instrument is `crates/rutrix/examples/gemvbench.rs`; a number from it transfers as an
instruction-count ratio and not as a time on a machine with a different cache.

| idea | what it bought | why it stays dropped |
| --- | --- | --- |
| four keys behind one `hadd` reduction instead of four reductions | **1.05x** (184.1 to 174.7 us/token) | the arithmetic is not the cost; 5% does not pay for a rewrite of the row |
| all heads of a layer in one pass, one decode per key row | **1.05x** (167.7 us/token, against 191.6 with the decode fixed and one head at a time) | same 5%, same reason |

**The call is not the cost, and that was measured rather than assumed**: the same
arithmetic written inline by hand came out **slower** than the call (322.2 us against
184.1), so the compiler was already inlining it. An argument that a rewrite will save
the call overhead is an argument that has been tried.

**What the row actually spends**, after the f16 decode became eight values per
instruction: 169 us/token for 8,192 iterations of 32 MACs, which is 44 cycles an
iteration where the arithmetic needs twelve. The softmax is 13.65 us of that (8%,
4,096 exps at 3.3 ns). The rest is the body around the arithmetic, and the next patch
to the row has to say which part of that body it removes and measure the removal.

## Where a decode step's time goes, 22 December 2026

Measured on the shipped path, not a replica of it: `RUTRIX_STAGES=1` on `forward_opt`,
Qwen2.5-0.5B Q4_0, ctx 256, one thread, 84 tokens. Machine: EPYC 9755, 32 MiB of L3,
**one visible core** (the box the numbers come from, not the machine the build targets).

| stage | bytes read | ms/token | GB/s | share of time | share of bytes |
| --- | --- | --- | --- | --- | --- |
| qkv matvec | 13.9 MB | 0.779 | 17.8 | 4.1% | 3.9% |
| o proj | 10.8 MB | 0.549 | 19.7 | 2.9% | 3.0% |
| mlp | 198.5 MB | 8.661 | 22.9 | 45.6% | 56.0% |
| head (Q8) | 144.6 MB | 8.765 | 16.5 | 46.2% | 40.8% |
| kv store + attn row | - | 0.200 | - | 1.1% | - |
| norm, embed, rope | - | 0.022 | - | 0.1% | - |

The stage report times its own step and sums to **19.0 ms**, a fifth above the 16-token
greedy decode (**15.1 to 16.4 ms** across runs, 346.1 MB, so **21.1 to 22.9 GB/s**). Use
the stage report for shares and the greedy decode for the per-token figure; do not add
the two. **The attention row is 1.1% of the step**, so it is not a place where a rewrite
can pay, which is the same conclusion the section above reached from the other end.

**The one tensor that was off the rate was the output projection**: 144.6 MB at 13.9 GB/s
against 16-23 for the rest, because `q8_dot_xq8_avx2` ran a serial horizontal reduction on
every 32-weight block, 28 chains a row over 151,936 rows. Deferring the reduction to one
per row (`q8_dot_xq8_v2`) gives **10.08 -> 8.52-8.77 ms** on the stage (1.15-1.18x), which
is the whole of the step's gain (17.1 -> 15.1-16.4 ms), with the perplexity **unchanged:
29.12 before and after, the same mean NLL 3.3713**. Converting the activation to i16 once
per matvec on top of that measures **1.00x**, so the block loop is not instruction-bound;
what is left of the head's gap to the Q4 stages is the sign-extend Q8 needs per 32 weights
and Q4's nibble kernel does not. `crates/rutrix/examples/q8bench.rs` is the instrument.

**The lever that does move it, and what it costs**: the same projection as Q4_0 is 76.6 MB
and 3.37 ms, which takes the step to 9.4 ms (1.82x) and costs **+8.55% perplexity** (29.12
to 31.61, mean NLL 3.3713 to 3.4534). **Measured and rejected**: the bar for a change that
alters the model's answers was 2% and this is four times it, so it is not in the tree.

**Threads do not help on this box**: 15.1-16.4 / 16.6-17.3 / 18.6-19.2 ms per token at
1 / 2 / 4 threads. That is one vCPU, so 2 and 4 threads only add contention. Nothing here
measures how the engine scales on a machine with real cores, and a claim about a user's
machine should not be read out of it.

**A correction to this report, kept because the wrong version was quoted**: until this
patch the mlp row was the whole layer stack. `stages[6]` was incremented outside the
per-layer loop, so it read the `ts` from before the stack and charged 24 layers of qkv,
attention and o to the mlp, which then overlapped stages 1-5 and inflated the sum to
19.5 ms against a 15.1 ms step. The row above is the per-layer accumulator, fixed in the
same patch as the numbers.
