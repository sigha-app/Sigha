# Routes that were removed, and what removed them

Two routes to the same statement were built, measured and removed. Both branches are gone from
origin, so this file is the record: if it goes, the next person rebuilds the same thing and pays
for it again.

Nothing here is a row of the library index (`docs/burhan-library.md`). Every number is a
measurement on the tree named beside it, and the caveats at the end are part of the numbers, not
a footnote to them.

**The numbers below are for the same identity, not the same code.** The measured statement is
the one the library proves; the code that produced it in the harness is not the library's code
path, and one function in the chain is not on origin at all. If that sentence is dropped, the
24.8 and the 21,000 become numbers about something that is not there - so it is here, first,
and again in the first caveat in the measuring agent's own words.

## 1. `ring`

`ring::collect_side` with `prove::sum_equal`: a normaliser that carried both sides of an identity
to a normal form and compared them.

Removed in `a19ab833` ("ring is gone, and the proofs that leaned on it with it") and the dead
code that followed in `85e89784`. **It was removed by the project owner's decision, not replaced
by a better route:** there is no live alternative to pick, and nothing in the tree calls it or
stands in for it. Recorded before it went: **1,047 MB of terms** and **761,440 steps** on the
identity it was measured on. It cannot be measured again: the code is not in the tree and not in
any branch. The fourteen theorems that went with it are named in `docs/removed-theorems.md`, with
the cost the README still states for each.

## 2. The derivation lifter

`prove::lift` (`prove.rs:253`): a route that lifted a proof through a term path, swapping at each
level of the path. Built on the branch `lane/derive`, measured, and removed; the branch goes off
origin with it.

| what was measured | the number |
| --- | --- |
| what a step pays | O(term size x path length) |
| the average path | 24.8 levels |
| nodes each step builds | about 21,000 |
| the average term it lifts | 621 nodes |
| the ratio | 17x the size of the term |
| `add_congr` + `mul_congr` | 85% of `lift`'s time |
| `refl` | 3% |
| the whole route, on the measured identity | 102.7 million nodes for 1,042,352 uses |
| the cost of a node | 263 ns |
| peak memory | 1,499 MB |
| wall clock | 41 s |

**Why it was removed.** Clipping that cost needs a new kernel rule: a swap at a path instead of a
swap at each level, and a new kernel rule is not allowed. So the cost is structural and not a bad
implementation, and the route was removed rather than optimised.

## The caveats, in the words of the measurement

Five things the measurement does not establish. They are quoted as written, and a number without
them would be a stronger claim than the one that was made.

> الأرقام دي لنفس الهوية (6 أعداد، 96 مونوميال)، مش لنفس الكود.
> `shear_transports_representation` نفسها مش على origin؛ الـharness بيبنيها بـbuilder من
> `measure_shear_t2.rs` ويديها لـ`derive_terms`.

> مش مقيس: علاقة الزمن بحجم كل نداء على حدة (قست الإجمالي بس)، فـ«تربيعي» استنتاج من الإجمالي
> مش من ربط نداء بنداء. ومش مقيس: هل `recorder::*_congr` بيعمل نسخ كاملة ولا شغل تاني بالنسبة
> للعقدة.

> الصندوق 2 جيجا RAM و1 نواة. درجتا 4 و6 جيجا **مش مقيستين هنا** (مش مستحيلتين). اللي اتقاس:
> 2 جيجا (`ulimit -v`، بالـsnapshots مات OOM، من غيرها خلص بذروة 1,499MB).

> `instantiations()`: grep على كل `crates/*.rs`: لا نداء ليها خارج تعريفها (`derive.rs` سطر 179)
> ولا في أي اختبار في `derive.rs`. بتقرأ `before`/`after` عن طريق `Step::instantiation()`
> (سطر 145-146) فقط. على الشجرة اللي عندي مش مستخدمة.

> مرجع النهائي: `steps()`=459,022، `occurrences()`=1,042,352 على ثبات (DAG مشارك).

The last one is the one to read twice: **1,042,352 is `Thm::occurrences()` of the theorem, not a
count taken from `lift`.** It is the size of the theorem's tree, which is what the route had to
lift, and the 459,022 `Thm::steps()` beside it is the same theorem's distinct records.

A number without its caveats becomes an argument; a number with its caveats stays a measurement.

## Source

- The lifter: branch `lane/derive` at the commit "derive: entry_at reads the last entry where it is, not insid", measured there, and the branch was deleted from
  origin. This file is the record.
- `ring`: removed in `a19ab833`; its recorded figures are also in
  `docs/burhan-routes-measured.md`.
- The counters are named per row above. None of these is a row of the library index, and none of
  them is pinned by `gates/catalogue.tsv`.

## The rule these two leave behind

**Measure the per-step cost against the term size before building on a route.** A step that pays
for the path it walks is 17x the term it lifts before it has proved anything, and that
measurement is what would have stopped this work at the start rather than at the end.
