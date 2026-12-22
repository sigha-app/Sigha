# What the algebra does and does not give the model

Status: documentation of record, kept next to the model, not in the library.
Purpose: so that nobody later starts from zero believing the algebra generates the model.

WHERE THE NUMBERS COME FROM, in two kinds. The library entry names and their step counts are
measured on the tree and can be re-measured with `cargo xtask trust --check` and
`burhan-index`; every such number below names its entry. The training measurements - the loss
values, the parameter counts, the seed counts - come from the model lane's own runs and **no
gate in this tree re-measures them**; they are recorded here as what that lane reported, with
the run's own caveats in section 5. A number of the first kind that stops matching the tree is a
bug in this page. A number of the second kind is a claim about a run, and the honest thing to do
with it is to run again rather than to copy it forward.

The rule that decides which numbers this page may keep is the one `docs/INVENTORY.md` states:
a number either comes from something that measures it, or says where and when it was measured,
or it is not here.

Related: `docs/GEOMETRIC-GAINS.md` is the rule about what a geometric gain is worth before it
is designed around - compute (1 - the ratio) times the size of the term it multiplies, and
compare that with the seed spread. Section 5 of this page is that rule applied to one result.

---

## 1. The unified covering law

For a lattice with covering radius `rho`, and a Delaunay triangle of the covering with
squared side lengths `(a, c, z)`, the covering constant `k` satisfies

```
k * c * z = 4*a*c - (a + c - z)^2
```

Domain: `a`, `c`, `z` are naturals, the squared side lengths of one Delaunay triangle of the
covering. `k` is the lattice's covering constant, and the content of the law is that this
ratio is the same for every Delaunay triangle of the covering of a given lattice.

The three spellings of `z`, one per sign of the mixed Gram entry `b` of the triangle:

| case | spelling of `z` |
| --- | --- |
| `b > 0` | `z = a + c - b` |
| `b = 0` | `z = a + c`, and this case must still state four facets |
| `b < 0` | `z = a + c + b` |

Two things are load-bearing and must not be smoothed over:

1. The `b < 0` case cannot be written in coordinate form in the library's fragment, because
   naturals have no negatives. The `(a, c, z)` form is the only writable one, and it is one
   identity with a different name for the third side. In the hexagonal lattice's own basis
   `b = -1`; using the wrong sign there gives `k = 1` where the truth is `3`.
2. The `b = 0` case still states four facets. That is the one thing that does not unify. Do
   not try to fold it in.

Exact arithmetic checks, by hand, no library needed:

- hexagonal lattice, equilateral triangles `a = c = z`: RHS `= 3a^2`, LHS `= k*a^2`, so `k = 3`.
- square lattice, right isosceles `a = c`, `z = 2a`: RHS `= 4a^2`, LHS `= 2k*a^2`, so `k = 2`.

Library entries that state it:

- the three case statements, under the names they actually carry in the library:
  `dimension_law_kcz_at_square`, `dimension_law_kcz_at_hex` and
  `dimension_law_kcz_at_scaled_square`, **5 steps and 0 aux vars each**, measured on
  `8c279c9e`. They state the law as `IsKcz(k, a, c, z)` with the domain as a conjunct, which
  is what lets the `b = -1` case be written at all.
- the two power entries named in section 2: `dual3_power`, 242 steps and 6 aux vars;
  `dual3_power_at_a_dual_base`, **60 steps** and 8 aux vars. This one was 63 steps at
  `8c279c9e`, the commit it used to cite: the number was right about that commit and
  wrong about the tree, because a later cleanup took three steps out and nothing
  re-read this page. The sha is where a number was measured, not what it is.

## 2. The dichotomy: the power law survives exactly only where depth has no content

Setting: a block whose linear map is multiplication by `beta = p + q*u` in `Z[u]`, `u = 1 + w`,
`u^2 = u - 1`, `N(p + q*u) = p^2 + p*q + q^2`. In the natural basis `(1, 1 + w)` the matrix is
`[[p, -q], [q, p + q]]`, so every entry is a natural or a single difference, and the statement
writes in the fragment without a general negation.

The entry that belongs in the library, and its cost: `M_beta * M_gamma = M_(beta*gamma)` is a
polynomial identity in four variables and four entries, closed by `identity`, one or two steps.
`M_beta^n = M_(beta^n)` is then one instantiation of the general-base power law, one step, if
that law is stated over a general commutative ring. If it is stated only for `dual3`, `Z[w]`
needs its own instance, which is a re-proof rather than a citation, and that is the real cost.
Total: three to six steps, and no new existential variable.

### (a) Rounding to a sublattice

`pi_m` = nearest point of `m*R`. Measured on 1500 random points per case:

- `pi_m . M_beta = M_beta . pi_m` holds exactly when `beta` is a unit: 0 of 1500 mismatches for
  `beta = u` (order 6) and `beta = w`, at `m = 1, 2, 3, 5`.
- it fails for every non-unit: 1002, 1112, 1010, 1263 of 1500 for `beta = 1 + u`, `2`, `1 + 2u`,
  `2 + u`.

For a unit, `f = pi . M_beta` gives `f^n = pi . M_(beta^n)` exactly, and since `beta` is a
rotation the depth is periodic with period `ord(beta)`; for `u` that is 6, so `f^6 = pi` and
depth past 6 adds nothing.

### (b) Reduction mod `p`

`R -> R/pR` is a ring homomorphism, so it commutes with `M_beta` for any `beta`, and
`f^n = M_(beta^n)` exactly, with no hypothesis on `beta`. The state space is finite (`p^2`), and
when `beta` is invertible the depth is periodic with period `ord(beta) mod p`:

| `beta` | norm | p=7 | 13 | 19 | 31 | 37 | 43 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `1 + u` | 3 | 6 | 12 | 18 | 30 | 18 | 42 |
| `2 + u` | 7 | not invertible | 12 | 18 | 15 | 36 | 42 |

At `p = 31` the depth turns over every 30 layers, at `p = 43` every 42. `2 + u` is not
invertible at `p = 7` because its norm is 7.

### (c) Channel mixing

`C` in `GL_d(Z[w])` is `Z[w]`-linear, hence commutes with `M_beta`, because multiplication is
central. So `f^n = C^n . M_(beta^n)`, both computable by repeated squaring in `O(log n)`, and the
capacity lives in `d`, not in `n`. Depth still adds nothing.

### Conclusion

Every nonlinearity that keeps the power law exact makes the depth periodic or constant. Every
nonlinearity that makes depth add capacity breaks the power law. There is no third case in this
framework. The pure ring block is linear, with four integers of capacity; the mod-`p` block has
at most `p^2` states. Neither is a language model, and neither is compared against the baseline.

## 3. What the model is NOT claimed to do

- It is not a model built on the algebra. See section 4.
- It is not division-free as a whole. Dropping softmax removes the normalisation in attention;
  a cross-entropy output keeps one softmax, and with it one division.
- It does not output a probability distribution if the output layer is not softmax.
- `rho^2` (covering) does not explain position encoding. The tree has no Eisenstein position
  table; the losing arm was a learned absolute table of 128 rows, and the position problem is
  injectivity and packing, not covering.
- No claim of a cheaper transformer beyond the single measured signal in section 5.

## 4. The honest naming

What moved in the measurement was dropping the softmax normalisation in attention. That is a
known abbreviation in the attention literature; it does not come from the algebra. The algebra
enters the model only as an explanation of position encoding, and the measurement that was
supposed to test that explanation was made on a different object (a learned absolute table), so
it tested nothing about the algebra. The algebra explains and does not generate. The condition
that would change this: a quantity in the model that the algebra fixes and that training cannot
choose, together with a prediction that the fixed value beats the tuned one. Until such a
quantity exists, the honest name for the line is "a cheaper transformer, with one ablation still
to confirm".

## 5. The one measured signal, and its caveats

`2.9100 -> 2.7968`, at 100 steps, from removing the softmax normalisation.

Caveats, all of them:

- 100 steps only.
- The arm was raw attention (unnormalised scaled scores), not top-k selection. It is therefore
  evidence for a different mechanism than the selection-plus-`1/k` design.
- One seed. It is not yet separated from the seed spread.
- It is not the algebra at work.

## 6. Corrections of record

Three numbers produced earlier in this line were wrong and must not reappear:

- a predicted validation loss of 2.14: impossible, since with 256 classes the floor is
  `ln(1 + 255*e^-1) = 4.5519` for squared error pinning logits into `[0, 1]`, and the baseline's
  2.1935 needs a logit gap of 3.466 where squared error caps the gap at 1;
- 918k parameters: the model is 426k;
- the claim that `rho^2` blindness was diagnosed by a measurement: no such measurement exists in
  the tree.

Two structural defects of the original design, recorded so they are not rebuilt: top-k with a
straight-through estimator gives `W_q` and `W_k` exactly zero gradient, so the selection is
never learned; and a power-of-two rescale has derivative zero almost everywhere, so it
normalises forward and not backward.

## 7. Open measurements

- seed spread at the baseline, three seeds: needed before any margin claim.
- correct-versus-rest logit margin and top-1 accuracy of the existing checkpoint; the prediction
  is a margin delta below 0.13, which is the measured 0.1132 loss gap converted at the operating
  point (`dCE/dmargin = 0.888`).
- whether the general-base power law is generic over a commutative ring, or specific to `dual3`.

## 8. A gated delta rule, evaluated and not adopted

A gated-delta (Mamba2 + delta rule) block was measured against this model's numbers and comes
out **negative at this scale**. What is settled is the shape of the trade; the arithmetic below
was computed at one width, one head count and one context, and is not a claim that holds
everywhere.

### What the algebra would have to say, and what it can say here

The identity a delta rule rests on is

```
det(I - beta * k k^T) = 1 - beta * sum_i k_i^2
```

It is writable in burhan **without a norm**, because the square of the length appears in it and
not the length itself. It can be stated at `n = 2`, `3` and `4`; general `n` needs induction
over a sequence, and the library has no sequences, so the general statement is not in reach of
this fragment today.

**The bounded quantity is the transition operator, not the state.** The state is a sum of outer
products and its determinant can be anything; the operator `I - beta k k^T` is what the
identity bounds. A note that says "the state's determinant" is saying something the identity
does not, and that distinction belongs in any entry written from this.

### The bandwidth arithmetic, at this model

| | state | KV cache at context 256 | weights |
| --- | --- | --- | --- |
| bytes | 32 KB | 512 KB | 1.6 MB |

The state is 16x smaller than the cache at that context, but the weights are 1.6 MB and the
cache is 512 KB, so the **per-token gain is 1.29x** - the state is not the term that dominates.
KV equals the weights at **context 800**, and the gain reaches **3.5x at 2048**.

THE VARIABLE IS CONTEXT LENGTH, NOT WIDTH. A wider model makes the state *less* useful: the
weights grow as `d^2` while the cache is linear in `d`, so widening moves the crossover further
out rather than closer in.

### Why it is worse for us than for the paper's models

Our attention is near-argmax: a 32-dimensional state holds 32 directions against 256 keys, and
when the attention distribution is close to a selection, the directions it would have to carry
are not 32 - they are the number of keys the head actually uses. The paper's models sit further
from argmax, which is where a compressed state has something to compress.

### What this section does not claim

The bytes above are one width, one head count and one context. They are not a benchmark, and
they do not say a gated-delta block could not win at another point; they say that at this point
the term that would pay for it is smaller than the term it replaces.

## The runs, and the freeze on the trainer

One entry per run, with the commit that produced the stream and the commit that produced the
trainer. A number without those two is not a number.

### v8 - stopped at step 750

- Stream `bf51a3b8`, 29,521,946 tokens, vocabulary 2,727, built from library commit `6f61d02`
  by `corpus --render` then `train tokenize` then `corpus --mix` (repeat 12, block 2048,
  seed 20261222).
- LR 3e-4, cosine, warmup 100, ctx 256, 4 blocks, d 128, batch 8, seed 1.
- Stopped on purpose, not on a result. **It trained on the old batch order**: the order was a
  rotation by one rather than a shuffle, so consecutive steps walked the corpus in order and
  the seed decided nothing. At 28,000 steps the run would have seen 57.3M tokens over a
  29.5M-token stream - nearly two passes over the same sequence in the same order. Its curve
  is not comparable with anything trained after `257700b`.

### v9 - from step 0

- Same stream (`bf51a3b8`), same settings, trainer built from `257700b`. The only difference
  from v8 is the batch order. Compare the two at the same step: if v9 is better, the order
  was worth the restart, and that is a number to keep.

### Freeze

From `257700b`, nothing in `crates/rutrix/src/train/` lands while a run is in progress. The
trainer is pinned to a commit for the length of a run; a fix that changes the training path
starts a new run, not a patch to the old one.

### v9 - stopped at step 1000, the stream it trained on is not reproducible

v9 ran from step 0 to **step 1000** of 28,000 on `mixed.ids` (`bf51a3b8`, 29,521,946 tokens,
vocab 2,727). The checkpoint is kept as `lm-v9-unreproducible-s1.bin`.

It stopped because **half of its stream cannot be produced by any command in this tree**. The
books half came from a text file built by a script that no longer exists: 54,663,573 bytes,
`fc9ae3c8`. The books directory in the tree concatenates to 55,247,424 bytes - a difference of
583,851 bytes that matches no single book, so the input itself was different, not just its
order. Re-tokenizing the tree's `corpus-big.txt` does not reproduce it either.

The stream that replaces it, `mixed-big.ids` (`1e59b323`, 29,799,508 tokens), is built end to
end from commands: `download.sh` -> `corpus-big.txt` (`c71bc04d`), `corpus --render` ->
`proofs.txt` (`4f3f5bd6`) and `names.txt` (`0aba447d`, 701 entries), `train tokenize` with
`mixture.hex` -> `books-big.ids` (`2e72a9c7`, 27,575,212 tokens) and `proofs.ids` (`ef947225`),
then `corpus --mix ... 12 2048 ... 20261222`. Two runs of the mix produced the same sha, byte
for byte.

**The hold-out is at block level here (727 blocks, 5.00%), not at book level.** v9 held out 8
whole books. The two streams are different designs; their numbers are not the same experiment
and must not be compared as if they were.

**Two names tables existed in the tree and they are not interchangeable.** `names.txt` from
`--render` (701 entries, vocab 2,727) is the one that reproduces `ef947225`;
`data/new/names.txt` (677 entries, vocab 2,703) produces 185,623 tokens and a different sha.
That is the whole of the 504-token difference between 27,575,212 and 27,575,716. The render
table is the canonical one. **Cleanup owed: `data/new/names.txt` should be deleted or
regenerated from `--render`, so the tree stops carrying two versions of the same table.**

### v10 - the evaluator has to be told the same shape the run was told

v10 runs from step 0 on `mixed-big.ids` (`1e59b323`) at `a8512c7`.

`train lm-eval` must be given `POS=rope`, exactly as the training run was:

    POS=rope VOCAB=2727 CTX=256 BLOCKS=4 D=128 HEADS=4 BATCH=8 \
      rutrix train lm-eval ckpt/lm-v10-s1.bin ckpt/mixed-big.ids 128

Without `POS`, the evaluator works out the parameter count for learned positions, expects a
file larger than the one on disk, and says

    error: cannot load ckpt/lm-v10-s1.bin: checkpoint is short

**The checkpoint is not short.** The message blames the file when the command is wrong. The
first time it appeared, it was read as a save truncated by a kill: a valid step-250 checkpoint
was deleted and the run restarted from zero. Check the command before deleting the file, not
after.

**The run's only measure is currently outside the tree.** `train lm-eval` is not in the
repository, so v10's numbers come from a tool that cannot be reproduced from a commit. #114
moves the periodic evaluation into the log (`val-pos`, `val-mixed`) and is the fix; until it
lands, every v10 number carries that caveat.

## The numbers, and whether they can be rebuilt

Every number this document states, with the session it was measured in, the command that
produces it, and whether the tree can produce it again. **A number marked `unreproducible` is
worth more than a number that is quietly not:** the first sends the next reader elsewhere, the
second sends them round the same loop this document already went round.

A session is part of the number, not a footnote. The same code on the same box measured 43.3
GB/s in `membwbench` at 17:40 and 29.4 at 18:10 on 22 December; nothing in the tree changed
between those two runs. Absolute rates are therefore marked with the session they belong to and
are not carried between sessions; a ratio is carried only when both arms ran interleaved in one
session.

### The comparison rule, and the hole in the one it replaced

The rule this document used until 22 December was **a difference smaller than the spread is
zero**. It was written for one comparison and applied to rounds of ten. Ten ideas at three runs
each is thirty runs, and the round that exposed this measured the chance that at least one of ten
differences clears its own spread by luck at about 92% - 22% for a single comparison. The spread
itself is the second half of the hole: the range of three runs averages 1.69 standard deviations,
so it is a multiple of sigma and not the standard error of a mean, which is sigma over the square
root of three. Four rules replace it, and they hold for every number measured from here on:

1. **A/B is paired.** Same seed, same data order in both arms, and the comparison is the
   **paired differences**, not the two means. It costs no extra run and it removes the session's
   drift, which is the largest term in every rate in this file.
2. **A win is not one comparison among ten.** Either the round tests fewer ideas, or the
   p-values are corrected (Holm). A number that comes out of ten uncorrected comparisons is
   recorded as **unadjusted**, not as a win.
3. **The run order is randomised, not A,B,A,B.** Regular alternation entangles the arms with any
   interference whose period is two.
4. **A rate is not a spread.** The 95% upper bound of 0 out of 12 is 22%, so a proportion is
   written with its interval and never as a point.

The range's 1.69 sigma is not a substitute for correcting the round: the two move in opposite
directions, the range making one comparison harder to pass and the round of ten making it far
easier. Fixing one does not fix the other, and the round of ten is the larger hole of the two.

A performance test is built on the paired form from the start. Retrofitting pairing onto a test
that measures one arm and compares it to a stored baseline is the same mistake with an extra
step.

| number | session | how it is produced | rebuildable? |
|---|---|---|---|
| v8/v9 stream `bf51a3b8`, 29,521,946 tokens | v8 session, library `6f61d02` | `corpus --render`, `train tokenize`, `corpus --mix 12 2048 20261222` | **unreproducible**: the books half came from a 54,663,573-byte file (`fc9ae3c8`) that no command in this tree produces; re-tokenizing `corpus-big.txt` does not give it |
| v8 stop at step 750 | trainer `257700b` | `train lm` on that stream | **unreproducible**, for the stream's reason - the input is the number |
| v9 stop at step 1000, `lm-v9-unreproducible-s1.bin` | trainer `257700b` | same | **unreproducible**, same reason; the checkpoint name says so |
| `corpus-big.txt` `c71bc04d`, 54,893,549 bytes | 22 Dec, review box | `crates/rutrix/download.sh` (87 books pinned in `data/books.sha256`) | yes |
| `proofs.txt` `4f3f5bd6` | 22 Dec, review box | `corpus --render` | yes |
| `names.txt` `0aba447d`, 701 entries, vocab 2,727 | 22 Dec, review box | `corpus --render` | yes |
| `books-big.ids` `2e72a9c7`, 27,575,212 tokens | 22 Dec, review box | `train tokenize` with `mixture.hex` | yes |
| `proofs.ids` `ef947225` | 22 Dec, review box | `train tokenize` | yes |
| `mixed-big.ids` `1e59b323`, 29,799,508 tokens | 22 Dec, review box | `corpus --mix ... 12 2048 ... 20261222` | yes: two runs produced the same sha, byte for byte |
| hold-out 727 blocks, 5.00% | 22 Dec, review box | a property of the mix, not a measurement | yes |
| the 504-token gap (27,575,716 against 27,575,212) | 22 Dec, review box | the two names tables: `--render` (701 entries, vocab 2,727) against `data/new/names.txt` (677, vocab 2,703) | yes |
| `ppl 29.1165`, mean_nll 3.3713, scored 508, windows 4, tokens 1027 (Q4_0 0.5B) | 22 Dec, review box | `cargo run --release --example pplbench -- models/qwen2.5-0.5b-instruct-q4_0.gguf` on the file `models.sha256` pins | yes on the pinned file; the session's rates are not carried |
| `ppl 27.6871`, mean_nll 3.3210, same scored/windows/tokens (Q4_K_M 0.5B) | 22 Dec, review box | the same command on `qwen2.5-0.5b-instruct-q4_k_m.gguf` (491,400,032 bytes, sha256 `74a4da8c...`) | yes on the pinned file |
| Q4_0 decode 1.19x, Q4_K_M decode 1.14x (round 8) | 22 Dec, review box, interleaved A/B/A/B in one session | the pre-round-8 `pplbench` built against two trees, binaries checked different by sha256 before the first run | the **ratio** is rebuildable in one session; the absolute ms/token are not |
| head 17.9-18.0 GB/s to 25.9-26.6 GB/s (the same change) | same session | `head_bench` inside `pplbench` (144.6 MB of real Q8 weights) | same: the ratio travels, the rate does not |
| Q4_0 repacked dot 32.15 GB/s, loads only 56.04 | review box, 22 Dec session | `q4bench`, median of 3, one thread | yes as a command; the same command read 10.24 and 15.25 on a loaded box later that day |
| Q5_0 13.90 shipped, 15.97 without the unpack, 42.98 loads only | review box, 22 Dec session | `q5bench`, median of 5, one thread | yes as a command; same session caveat |

**Two rows above were measured under the rule this section replaces.** `Q4_0 decode 1.19x,
Q4_K_M decode 1.14x (round 8)` and `head 17.9-18.0 GB/s to 25.9-26.6 GB/s` each compared one arm
against a baseline in a single session, which is the shape rule 1 replaces. They are kept as the
record of what was measured and marked **unadjusted**: no paired rerun has been done, so they are
a direction and not a measured ratio.

**What this table is for.** Three of the rows above are the reason it exists: `bf51a3b8` and
the two runs that trained on it cannot be rebuilt by anyone, including us. The v9 entry says so
in prose; this says it in the one place a reader checks before spending a day on it.

### Reads that hold the whole file

`models::fetch` read a model file into a `Vec` to hash it, which passed on the 428 MB `Q4_0`
file and was killed on the 1.07 GB `Q4_0` 1.5B one, on a box with 1,992 MB of memory. It now
hashes in 1 MiB pieces (`rutrix_hash::sha2::Sha256`). The other whole-file reads are listed here
rather than fixed, because each of them reads something whose size is known and bounded:

| site | largest file it takes | why it is not streamed |
|---|---|---|
| `train/data.rs` (corpus) | `corpus-big.txt`, 54,893,549 bytes | the corpus is held whole to place windows over it; a corpus larger than memory is the change, not the read |
| `train/data.rs` (token stream) | `mixed-big.ids`, 29.8M `u32`s, 119 MB | same |
| `train/cli.rs` (`tokenize`, `bpemerge`, `lm-eval`) | `corpus-big.txt`, 54.9 MB | same |
| `train/lm.rs` (checkpoint load, two sites) | a `d=128, 4 blocks` LM checkpoint, a few MB | the whole checkpoint is the thing being loaded |
| `train/mnist.rs` (two sites) | 47 MB of MNIST images | `./fetch_data.sh` once, fixed size |
| `vlimg.rs` (page image) | a page PPM, tens of MB | one page at a time, and the tower reads it whole |
| `examples/q8cold.rs` | the 1.07 GB 1.5B gguf | **on purpose**: the measurement is of a kernel with the file resident, so streaming would measure something else. On a 1.9 GB box this example is killed rather than slow |
| `rutrix-fuzz`, `xtask/corpus.rs`, `xtask/perf.rs` | fuzz corpora, corpora, command output | kilobytes to tens of MB |
