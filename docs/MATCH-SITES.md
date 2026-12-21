# The sites where the surface matches the tree, not the meaning

Five measured facts, each with its own bound and its own way round. There is no single
thesis here, and that is deliberate: every time these five were summarised into one, the
summary was wrong and the facts were right. A tidy thesis sends the next reader looking
for a pattern that is not there, and the search for it costs a day.

**What the facts are about.** The tactics do not compare a statement's meaning. They
compare its shape as a tree, and where a proof needs a rearrangement, the rearrangement
is written by hand. Each section below is one place that happens, the bound it puts on a
proof, and the move that got past it.

**Where the numbers come from.** Every step count here was measured on 20 December 2026,
before `crates/burhan` was copied into this repository, and none of them was re-measured
here. They are labelled `measured before the move` for that reason. The words a step
refuses with are quoted from the tree as it stands now: `crates/burhan/src/source.rs`
for what a word does, and `gates/probes.tsv` for the refusals the tree has recorded.

## 1. `identity` takes at most two relations from the frame

- one relation: closes, 15 steps.
- two relations: closes, 23 steps.
- three relations: refused.
- four relations: refused.

Within that, the shape of the relation does not matter: it rewrites inside a product
(`a*b = c` gives `a*b*d = c*d`, 14 steps in the recorded example), and two compound
relations chain. What it will not take is a relation with a single variable on one side,
because that is `subst`'s job: `(a = b + c) -> (c = d + e) -> (a = b + (d + e))` refuses
with `the two sides are not one polynomial. Left: 1*(var a). Right: 1*(var b) + 1*(var
d) + 1*(var e)`.

**The bound.** A proof that needs k relations needs at least ceil(k/2) `identity` steps,
joined by `have` and `trans`.

**The way round it, measured.** Two relations per step is a ceiling and not a target, and
the two ways of joining steps are not the same price. The same bridge written as `have`
plus `trans` cost 30 steps and 6 auxiliary variables; written in the tree's own idiom,
`rewrite_in` + `cite cancel_common_summand_right` + `assumption`, it cost 41 steps and 6.
The tree's idiom was dearer here, so the idiom is not the answer by default.

## 2. `rewrite` needs one side of the equation to be a sub-polynomial of the normalised goal

- `(a + b = c) -> ((d + a) + b = d + c)`: closes, 18 steps, the matcher finding `a + b`
  inside a reordered sum.
- `(a + b = c) -> ((a + b) + d = c + d)`: closes, 20 steps.

It refuses when both sides of the equation are compound sums, which is the shape most
lemmas about sums have. From a real attempt: `neither side of the normalised hypothesis
add(a1p, add(P1m, r1m)) = add(add(P1p, r1p), a1m) is a sub-polynomial of the normalised
goal`.

**The way round it.** Regroup first so that one side of the equation is a sub-polynomial
of the goal after normalisation, then rewrite. `subst` is the other word, and it is not
the same step: it substitutes every occurrence at once and never tries the reverse
orientation, so it cannot undo itself.

## 3. `trans` joins one link, and it takes the newest textual match

`trans` closes an equation goal by chaining two hypotheses at a middle term that neither
of them mentions in the goal. One step is one link. A chain of five links is five `have`s
ordered for it, and five `trans` links written without those `have`s are refused.

**The way round it, measured.** One hypothesis that carries the common sum visibly, spent
with `cancel_common_sum`, closed in 67 steps, against five `trans` links refused. That is
not a better spelling of the chain. It is no chain at all, and it is the one that worked.

## 4. `imp_elim` spends one arrow, the newest one

`imp_elim` closes the goal from a hypothesis that is an arrow into it and a hypothesis
that states the arrow's premise. The arrow is the newest one whose consequent is the goal,
and `imp_elim (<statement>)` spends the one that is that statement, because the frame is
positional and carries no names. Its refusal, in the tree's recorded words
(`gates/probes.tsv`, row `parallelogram_no_premise`): `no hypothesis is an arrow into the
goal`.

**The way round it.** `elim`, which peels a `forall x. A x -> B x` hypothesis down to the
goal in one step: every binder instantiated, every premise taken from the frame, the
result compared to the goal, and the hypothesis chosen by the goal rather than by
position.

## 5. `obtain`, `and_left` and `and_right` take the newest hypothesis

`obtain` opens the last hypothesis, which is where `intros` leaves the premise it opened,
and `and_left`/`and_right` open the newest conjunction. A statement with two existential
premises leaves the first one behind the second, and the word alone cannot reach it.

**The way round it.** Each of them takes a handle. `obtain <fresh> first` opens the first
existential instead of the last, and `and_left (<statement>)` and `and_right
(<statement>)` open the newest conjunction that is that statement.

## What this page is not

It is not a claim that the surface is broken. Every row above is a bound the words have,
measured, with the move that gets past it written beside it. A proof that hits one of
these has not found a bug; it has found the bound, and the way round it is the paragraph
under the number.
