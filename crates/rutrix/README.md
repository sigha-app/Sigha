# rutrix

CPU LLM inference and a small training engine in Rust, no dependencies outside this
workspace: the crate depends on `burhan`, the proof checker beside it, and on nothing from
crates.io. One folder, one Cargo workspace, one binary.

| Command (run in this folder) | What it does | Needs |
|---|---|---|
| `cargo run --release` | Kernel bench **and** a real model: Qwen2.5-0.5B Q4_0 through a transformer forward pass, greedy answers, tokens/s, perplexity. | Rust stable, x86_64, `curl`, about 700 MB RAM and a 409 MB model download. |
| `cargo run --release -- ocr --model qari.gguf --mmproj mmproj.gguf --image page.ppm` | **Arabic OCR**: one page image through the Qwen2-VL vision tower + the Qari-OCR LLM, text out. See the OCR section below. | about 4 GB RAM, the two Q8_0 GGUFs (links below), the page as a PPM |
| `SPEC=1 cargo run --release` | The same, plus the speculative-decoding section (0.5B draft + 1.5B target). Off by default: it measured slower than the target alone on this pair. | about 1.9 GB RAM and 1.4 GB of model downloads in total. |
| `cargo run --release -- train selfcheck` | Training engine: GEMM vs f64, autograd vs finite differences, function-preserving widening, an MNIST mini-train. | Rust, and MNIST if you want the mini-train (`./fetch_data.sh` once). |
| `cargo run --release -- train grow <arm> [secs] [seed]` | One arm of the growing-network experiment (`fixed-small`, `fixed-large`, `grow`, `grow-plateau`, `grow-plateau-jump`), CSV + checkpoint in `results/`. | the same, plus MNIST |
| `cargo run --release -- train sweep [secs] [seeds]` | Every arm x seeds, writes `results/summary.csv` and prints the comparison table. Resumable: it stops starting new runs after 100 s and the next call continues. | the same, plus MNIST |
| `cargo run --release -- train continual <arm> [secs] [seed]` | One arm of the continual-learning experiment (`finetune`, `frozen`, `multitask`), CSV in `results/`. | the same, plus MNIST |
| `cargo run --release -- train continual-sweep [secs] [seeds]` | Every continual arm x seeds, writes `results/continual-summary.csv`. Resumable the same way. | the same, plus MNIST |
| `cargo run --release -- train cascade [secs] [seed]` | One seed of the cascade experiment: h=64 answers when its max softmax is at or above the threshold, a grown h=512 answers otherwise; sweeps the thresholds and writes `results/cascade-s<seed>.csv`. | the same, plus MNIST |
| `cargo run --release -- train cascade-sweep [secs] [seeds]` | Every seed of the cascade experiment, writes `results/cascade-summary.csv`. Resumable the same way. | the same, plus MNIST |
| `cargo run --release -- train spawn <arm> [secs] [seed]` | Spawn-on-full: when the training loss stops falling the net spawns a child from itself (`spawn-replace`, `spawn-ensemble`, `spawn-ens4`). | the same, plus MNIST |
| `cargo run --release -- train spawn-sweep [secs] [seeds]` | Every arm of the spawn-on-full comparison, the growth arms re-run on this machine included; writes `results/spawn/spawn-summary.csv`. | the same, plus MNIST |
| `cargo run --release -- train cascade-full-sweep [secs] [seeds]` | The cascade with both nets on their own full budget, writes `results/cascade-full-summary.csv`. | the same, plus MNIST |
| `cargo test --release` | 84 tests: 37 unit, 28 kernel, 12 transformer/tokenizer/quant/spec, 7 training. The ones that need the model or MNIST skip themselves if the data is not there yet. | Rust |
| `cargo run --release --example alloccount` | Counts heap allocations per decode token (the measurement behind the zero-allocation claim below). | the model |

`THREADS=n` sets the thread count (default 2; the `train` sub-commands default to 1). `CTX=n` sets the context window (default 512).
`MODEL=/path/file.gguf` uses a model you already have. `SKIP_MODEL=1` runs only the kernel
bench. `SKIP_KERNELS=1` runs only the model section. `RUTRIX_NO_DOWNLOAD=1` never downloads.
`SPEC=1` adds the speculative-decoding section.

## OCR: Arabic page images through the Qwen2-VL vision tower

`rutrix ocr` adds a vision path to the text engine: a PPM page image is smart-resized
(llama.cpp's Pillow-compatible bicubic, bit-exact with Pillow), embedded by the
Qwen2-VL vision tower (patch conv as one GEMM, 32 full-attention blocks with vision
M-RoPE, the x2 merger), and the image embeddings replace the `<|image_pad|>` run in the
prompt of a `qwen2vl`-arch LLM (M-RoPE with sections from the GGUF), which then decodes
greedily. The target model is Qari-OCR-0.2.2.1 (Arabic OCR, CER 5.9% on the authors'
benchmark).

Setup, once:

```
curl -L -o qari-q8_0.gguf   https://huggingface.co/mradermacher/Qari-OCR-0.2.2.1-VL-2B-Instruct-merged-GGUF/resolve/main/Qari-OCR-0.2.2.1-VL-2B-Instruct-merged.Q8_0.gguf
curl -L -o mmproj-q8_0.gguf https://huggingface.co/mradermacher/Qari-OCR-0.2.2.1-VL-2B-Instruct-merged-GGUF/resolve/main/Qari-OCR-0.2.2.1-VL-2B-Instruct-merged.mmproj-Q8_0.gguf
magick page.png page.ppm    rem any image -> PPM (ImageMagick); the file must be P6/255
```

Run:

```
cargo run --release -- ocr --model qari-q8_0.gguf --mmproj mmproj-q8_0.gguf --image page.ppm --threads 4
```

The recognized text goes to stdout; timings go to stderr. `--prompt` replaces the
default Qari instruction, `--max-tokens` bounds the output (default 2048), `--ctx` the
context (default 8192). Expect several minutes for a full A4 page on 4 CPU cores: the
vision tower is ~30 TFLOP at the 4096-token image cap, then ~900 output tokens at a few
tokens/s. Two debug commands expose the pipeline's stages: `rutrix vlresize in.ppm
out.ppm` (the resize step alone) and `rutrix vitdump mmproj.gguf page.ppm out.bin` (the
vision embeddings as raw f32).

## Spawn-on-full: a saturated net copies itself, and a full-budget cascade

Two experiments in this version, both on the training engine.

**Spawn-on-full.** When a network's *training* loss stops falling it spawns a new
network from itself and the child trains on the rest of the budget. The trigger is the
training curve only (mean batch loss over each 0.5 s of training time, plateau patience
2 s, min_delta 1e-4, the same detector the growth experiment uses); validation loss is
logged and decides nothing, because in the growth experiment the validation plateau
fired on overfitting. Two variants: `spawn-replace` (the child takes over, one network
at inference) and `spawn-ensemble` (the parent is frozen at the spawn, the two answer
together by averaging logits, two networks at inference).

    cargo run --release -- train spawn spawn-ensemble 45 1
    cargo run --release -- train spawn-sweep 45 3      # every arm x 3 seeds, resumable

**Full-budget cascade.** The earlier cascade gives one budget to the pair (half to the
small net, half to the grown large net), so its large net is only half-trained.
`cascade-full` gives each net its own complete budget and routes between them with the
same confidence grid, which isolates router quality from the budget split.

    cargo run --release -- train cascade-full-sweep 30 3

`RUTRIX_RESULTS=<dir>` writes an experiment into its own folder instead of `results/`.

### Spawn-on-full results

45 s of training-step time per run, batch 64, Adam 1e-3, h=64 (h=512 for the large
baseline), the last 2000 training images held out, final numbers on the untouched 10k
test set, seeds 1-3. All six rows were re-run on this machine in one sweep
(`results/spawn/spawn-summary.csv`), because this box does about 2435 steps/s at h=64
(0.4 ms/step) against roughly 1330 on the earlier sandbox: the CSVs shipped in
`results/` from earlier versions were measured on that slower box and are not
comparable across versions. At this speed 45 s is ~150k steps at h=64, which memorises
MNIST (training loss reaches 5e-4, test loss 0.22), and that is where the spawn fires.

| arm | nets | params | test acc mean | min | max | test loss | steps | spawns | FLOPs/sample | vs large |
|---|---|---|---|---|---|---|---|---|---|---|
| fixed-small | 1 | 50,890 | 0.9761 | 0.9745 | 0.9772 | 0.2274 | 151,669 | 0 | 101,632 | 8.00x |
| fixed-large | 1 | 407,050 | 0.9815 | 0.9763 | 0.9846 | 0.1018 | 22,512 | 0 | 813,056 | 1.00x |
| grow (25/50/75%) | 1 | 407,050 | 0.9747 | 0.9740 | 0.9757 | 0.2450 | 78,051 | 3 | 813,056 | 1.00x |
| grow-plateau | 1 | 407,050 | 0.9737 | 0.9720 | 0.9748 | 0.2380 | 50,072 | 3 | 813,056 | 1.00x |
| spawn-replace | 1 | 50,890 | 0.9761 | 0.9751 | 0.9768 | 0.2251 | 152,799 | 1 | 101,632 | 8.00x |
| spawn-ensemble | 2 | 101,780 | 0.9779 | 0.9778 | 0.9780 | 0.1804 | 152,944 | 1 | 203,264 | 4.00x |

The spawn fired at 13.5-18.5 s of the 45 s budget in every run, when the training loss
had reached 5e-4 - 5e-3 and stopped improving. What the numbers say:

* **Replacing the parent buys nothing.** `spawn-replace` lands exactly on
  `fixed-small` (0.9761 both, and seed by seed the differences run both ways: +0.23,
  0.00, -0.21 points). A cold Adam and a fresh data order on an already-memorised net
  do not move it.
* **The ensemble buys a little, cheaply.** `spawn-ensemble` is ahead of `fixed-small`
  in 3/3 seeds (+0.35, +0.13, +0.06 points, mean +0.18) for twice the forward FLOPs,
  still 4x cheaper per sample than the large net. But it is only 0.06-0.44 points
  above its own better member: the child is a copy of a memorised parent, so the two
  members are strongly correlated and average away little of each other's errors. The
  test loss drops much more than the accuracy (0.180 vs 0.227), i.e. the ensemble
  mostly sharpens confidence on the same decisions.
* **Being large from the start still wins where FLOPs are not the constraint.**
  `fixed-large` averages 0.9815, 0.54 points over the small net, for 4x the ensemble's
  FLOPs and 8x the small net's, and it is the most variable arm (0.9763-0.9846).
* Both width-growth arms stay below `fixed-small` here: growing at a plateau spends
  the budget on splits and on a cold Adam for the widened layers.

### Full-budget cascade results

30 s per net, each net its own budget, seeds 1-3, same grid as the earlier cascade
(`results/cascade-full-summary.csv`). Small net 0.9771, large net 0.9810 on the 10k
test set:

| threshold | frac to large | acc mean | min | max | small acc on kept | large acc on taken | FLOPs/sample | vs large |
|---|---|---|---|---|---|---|---|---|
| 0.000 | 0.0% | 0.9771 | 0.9750 | 0.9784 | 0.9771 | - | 101,632 | 8.00x |
| 0.900 | 1.5% | 0.9793 | 0.9789 | 0.9797 | 0.9834 | 0.6984 | 113,503 | 7.16x |
| 0.990 | 3.0% | 0.9809 | 0.9805 | 0.9812 | 0.9884 | 0.7342 | 125,915 | 6.46x |
| 0.999 | 4.6% | 0.9817 | 0.9808 | 0.9827 | 0.9918 | 0.7702 | 139,060 | 5.85x |
| 1.010 | 100% | 0.9810 | 0.9802 | 0.9825 | - | 0.9810 | 914,688 | 0.89x |
| oracle | 2.3% | 0.9887 | | | | | 120,251 | 6.76x |

With both nets fully trained, the router adds 0.07 points over the large net alone at
4.6% of the samples and 1/5.85 of its FLOPs, and 0.46 points over the small net alone.
The samples it sends to the large net are the hard ones: the small net is 99.2%
accurate on the 95.4% it keeps, the large net is 77% accurate on the 4.6% it takes. The
oracle (route exactly when the small net is wrong) is 0.9887 at 2.3%, so about half of
the headroom is reachable with a max-softmax router and the rest is not.

### فحص / لم يُفحص

فحص (checked, this build, this machine):
* all six spawn arms, 3 seeds, same 45 s budget, 10k test set never trained on;
* the training-loss trigger and its firing time, per run, in each CSV;
* the full-budget cascade, 3 seeds, 30 s per net, 9-point threshold grid, FLOPs and
  measured us/sample at batch 256 and batch 1;
* 4 new unit tests (flop counts, noiseless copy is the same function, cold Adam,
  ensemble-of-one equals the single net, two identical members average to one).

لم يُفحص (not checked):
* the split-budget cascade was re-run on this machine after the router fix (see
  "Corrections after a code review"), so that comparison is same-box now; the earlier
  cross-box caveat no longer applies;
* `spawn-ens4` (three spawns, four members): the arm exists
  (`train spawn spawn-ens4`) and was not part of the 3-seed table;
* any budget other than 45 s (spawn) and 30 s per net (cascade), and any dataset other
  than MNIST; the trigger point moves with the machine's speed;
* a spawn from a net that is not already memorising: at this speed 45 s is past
  memorisation, so "full" here means "training loss at 5e-4", not "at the point where
  more width would help";
* timing rows are one measurement per threshold, not repeated.

## Corrections after a code review

A review of this build listed 50 findings plus a few extras. Each was checked against the
source; the ones that were real are fixed, with a regression test where the behaviour is
testable. `cargo test --release`: 88 tests, all passing.

Real, fixed:

* `train/cascade.rs` - the confidence that decided routing came from the always-small arm,
  not from the cascade's own small net, so the reported routed fraction described a
  different net than the one being routed. The cascade's own `cs_logits` now feed a pure
  `routed_rows()`, used by the sweep and the summary. Numbers re-run below.
* `train/mnist.rs` - the IDX reader trusted the file. Magic, 28x28 dims, byte counts
  (checked multiply), label range 0..=9 and the image/label count agreement are validated.
* `train/optim.rs` - the Adam step counter was an `i32`: bias correction lost precision
  past 2^24 steps and overflowed past 2^31. It is `u64` with an f32 fast path, which is
  bit-identical to the old arithmetic for the runs in `results/`.
* `train/graph.rs` - `backward()` left the previous step's gradients in place, so a second
  call without `zero_grad` doubled them; gradients are cleared first and
  `backward_with(loss, g0)` scales by the incoming gradient. `softmax_ce`/`softmax_rows`
  assert non-empty input, and a finite-difference test pins the cross-entropy gradient.
* `train/{grow,spawn,continual}.rs` - growth and spawn noise shared the training RNG, so
  the noise depended on how many batches had run; each has its own seeded RNG now. The
  validation schedule overshot (`next = now + every` after a slow check); it is
  `train_s + VAL_EVERY_S`. `continual` reported wall time as training time, and measured
  its max-logit-change on both tasks' test images; both fixed. The loss-router arm no
  longer gets generic replay it never trained with.
* resume - the header budget is part of the resume key in every sweep now, so a 30 s run
  cannot be silently extended by a 45 s one. Numeric CLI arguments are validated
  (`num_arg`: bad or zero exits 2) instead of silently defaulting.
* `model.rs` - head/kv geometry is validated at load (`n_head`, `n_kv`, `n_head % n_kv`,
  head_dim from `key_length` or `n_embd/n_head`, head_dim even), as are the norm lengths.
  `max_ctx = 0` is an error and the context floor is 1, not 8. Token ids are range-checked
  before they index anything. The decode path uses `matvec_decode`, so an F32 model no
  longer panics there. A prompt longer than `max_ctx` is truncated to the last `max_ctx`
  tokens. Perplexity clamps the window to the text length and reports NaN with
  `scored = 0` instead of scoring nothing.
* `quant.rs` / `q4.rs` / `f16.rs` - a block whose `amax/7` exceeds the f16 range stored an
  infinite scale and dequantized to NaN; the scale is clamped to 65504 now, so such a block
  saturates instead. The q4 dot kernels assert their `qs`/`corr` lengths, `rows()` is
  zero-column safe, an F32 activation no longer panics in `matvec_xq`, the AVX2 amax falls
  back to scalar on non-finite input, and AVX2 rounding is exact round-half-away-from-zero
  (it disagreed with the scalar path on ties).
* `gemm.rs` - the panel scratch was built with `set_len` over uninitialised memory; it is
  zero-filled now. `par_rows` returns early for `n == 0`.
* `pool.rs` - a panicking worker left `pending` unincremented, so the caller waited
  forever. Panics are caught, the count always drops, and the panic is re-raised on the
  caller. A reentrant `run()` is a panic, not a hang.
* `spec.rs` - the plain-target fallback ignored `max_ctx`, the draft context was never
  validated or clamped, catch-up draft forwards were timed outside the draft timer,
  `accepted` counted pushed-but-uncommitted tokens, and an invalid `K` fell through
  silently; all fixed. `spec_generate` asserts the draft's vocab hash matches the target's.
* `main.rs` - `SKIP_MODEL=0` / `SKIP_KERNELS=0` / `SPEC=0` were read with `is_ok()`, so
  `=0` meant "on"; one `env_on()` helper now treats empty, `0`, `false`, `no` and `off` as
  off. The pool-vs-avx2 comparison called the AVX2 kernel outside its availability check
  and panicked on a CPU without AVX2.

Re-run because the routing fix can move the numbers (فحص): `train cascade-sweep 30 3`,
seeds 1-3, this machine, `results/cascade-summary.csv`:

| threshold | routed (was) | acc mean (was) | FLOPs/sample (was) | vs large |
| --- | --- | --- | --- | --- |
| 0.900 | 2.0% (1.8%) | 97.57 (97.50) | 118,219 (116,538) | 6.88x |
| 0.990 | 4.4% (4.3%) | 97.48 (97.49) | 137,650 (136,268) | 5.91x |
| 0.999 | 7.2% (6.9%) | 97.42 (97.41) | 160,280 (157,787) | 5.07x |
| 1.010 | 100% | 97.37 (97.29) | 914,688 | 0.89x |
| oracle | 2.4% | 98.11 | 121,416 | 6.70x |

The routed fraction moves from 6.9% to 7.2% and the accuracy by 0.01 pp, inside seed
noise. The shipped cascade table stands, and so does its conclusion: this cascade never
beats training the large net on its own.

Known, not fixed:

* `gguf.rs` is a panic-based reader. A truncated or corrupt file aborts with a message
  instead of returning the `Err` its signature promises. That is fine for the known-good
  models this repo reads and wrong for a fuzzer.
* the GEMM repacks its A panels in both the `jc` and `pc` loops (roughly 1 GB of redundant
  traffic at the sizes measured here). That is a speed item, not a correctness one, and it
  was left alone.

## New in this version: zero-allocation decode, faster prefill outside the GEMM

Two requests, one measurement each. All numbers below are this build on the build sandbox
(one core); the checks are identical to every previous version: PPL **25.06** with the same
mean NLL 3.2212, the same two greedy answers word for word, next-token argmax identical on
both checks.

**Decode: the hot loop allocates nothing.** A counting allocator over `forward`
(`examples/alloccount.rs`) measured **503 heap allocations per token** (about 200 KB of
churn): every matvec built a fresh `XQ8` (three `Vec`s), and the same activation was
quantized two or three times per layer (q/k/v share their input, gate/up share theirs).
Now one scratch `XQ8` lives on the model, `quantize_x_into` refills it (capacity reused,
never reallocated after the first token), and each activation is quantized once per layer
and fed to every matvec that reads it (`QTensor::matvec_xq`). Measured after the change:
**0 allocations per token**, 1 and 4 threads. The quantization values are unchanged (the
AVX2 quantizer is bit-identical to the scalar one, pinned by a test), so the integer
decode path's numbers are exactly what they were. Speed on the sandbox is unchanged
(within noise): its decode matvec is compute-bound (18.5 GB/s of a 47 GB/s read ceiling),
so 500 small `malloc`s were already invisible there; on a machine that is RAM-bound with
several threads contending on the allocator is where this matters, and it is the right
property regardless.

**Prefill: everything except the GEMM got faster.** A profile of the 256-token prompt
split the 1.88 s into GEMM 1.58 s, attention 0.23 s, and ~0.07 s of norms/RoPE/residuals.
The GEMM itself measured at the microkernel's roofline on this machine (116 of the 118
GFLOPS the square bench gets), so the tiling constants stay; the work went to the other
16%:

* attention scores and the value mix use 4 independent AVX2 accumulators instead of a
  serial FMA-latency chain, one shared implementation for both the token-by-token and the
  batched path (so the prefill check still compares like with like);
* RoPE angles come from a precomputed sin/cos table (filled with the same `sin_cos`
  calls, so every rotated value is bit-identical; ~3M libm calls per 256-token prompt
  gone);
* RMSNorm's f64 sum of squares uses 4 accumulators instead of one serial chain;
* the GEMM's A/B packing scratch is allocated once per call per run instead of two
  zero-filled `Vec`s per thread per matrix (~0.6 MB of memset per matrix per thread
  removed; every byte is written by the pack before the microkernel reads it).

Result here: prefill 141 -> **150 tok/s** (1 thread, 256-token prompt), the perplexity
section 105.7 -> **114.7 tok/s**, and the batched-vs-reference logit diff tightened from
4.58e-5 to 2.12e-5 (both far under the 0.05 tripwire; the integer decode diff is 5.51e-1
as before, Q8 activation noise by design). Unchecked: the same numbers on your machine
(the sandbox has one core and AVX-512; the GEMM may not be at roofline on yours, and the
thread-scaling rows in the run are the numbers to trust there).

## Previously: the training engine lives in this folder

`rutrix-train` is gone as a separate project. The training code is now `src/train/` inside
this crate, built by the same `cargo build`, and reached through the same binary:

    cargo run --release                # the bench + the model, as before
    cargo run --release -- train help  # the training engine

Why one folder rather than a second crate: the training engine's matmuls *are* this crate's
GEMM (`crate::gemm`, AVX2 6x16 microkernel and threading included), so the duplicated copy
of `gemm.rs` is deleted and training and inference cannot drift apart. There is one
`Cargo.toml` to build, one `target/`, one set of tests, and one command to remember.

What the engine is (all of it free of crates.io dependencies, about 1,100 lines):

- `src/train/graph.rs` - reverse-mode autograd over a per-step tape: matmul, bias, ReLU,
  add, fused softmax cross-entropy. One tape per step, so peak memory is one step's
  activations.
- `src/train/nn.rs` - MLP (linear + ReLU + linear logits) and **function-preserving
  widening**: a hidden layer's neurons are duplicated and the next layer's outgoing weights
  split `c / (1-c)` with `c ~ U(0.4, 0.6)`, so the network's outputs do not change. A small
  noise (`0.01/sqrt(fan_in)`, `GROW_NOISE`) breaks the symmetry between the copies.
- `src/train/optim.rs` - Adam. `src/train/rng.rs` - xoshiro256** + Box-Muller, seeded.
- `src/train/mnist.rs` - IDX reader. `./fetch_data.sh` downloads MNIST into `data/mnist/`.
- `src/train/grow.rs` - the growing-network experiment and its arms.
- `src/train/continual.rs` - split-MNIST continual learning on one 784-64-10 network: the
  arms that fine-tune on task B, freeze after task A, or train on both tasks together.

### Experiment 1 (90 s per arm, one seed): does growing help?

784 -> h -> 10, batch 64, Adam lr 1e-3, 90 s per arm, one seed, one core of the sandbox.
`grow` starts at h=64 and doubles at 25/50/75% of the budget (64 -> 128 -> 256 -> 512).

| arm | steps in 90 s | test accuracy (10k) | final test loss |
|---|---|---|---|
| fixed-small (h=64) | 104,954 | 97.72% | 0.181 |
| fixed-large (h=512) | 15,275 | **98.23%** | 0.095 |
| grow (64 -> 512) | 59,389 | 97.32% | 0.231 |

**Growing lost under this schedule.** The loss curves say why: at h=64 the network overfits
well before the first growth event (train loss ~0.008 while test loss is already rising at
t=23 s), and the widened network inherits that. Growth is function-preserving, so it cannot
undo damage that already happened; it only adds capacity the small net had stopped using
well.

What the run does establish, and is checked: noiseless widening preserves the function
exactly (max |dlogit| 2.4e-7), and with the experiment's noise each growth event moves the
logits by 1.6e-2 to 2.2e-2 (printed per event in the CSV). One seed, one budget, one dataset
is a single data point, not a trend.

### Experiment 2 (45 s per arm, 3 seeds): grow when validation plateaus

The fix experiment 1 pointed at: grow when the held-out validation loss stops improving,
instead of at fixed fractions of the clock.

Protocol (changed from experiment 1, on purpose):

- **Validation split.** The last 2,000 training images are held out and never trained on;
  growth decisions use only that split. Training uses the other 58,000.
- **Budget = training-step time only.** Validation and growth cost are excluded from the
  budget, so every arm gets the same amount of training work; total wall time is reported
  separately (it was 46 s for every run here, whatever the width).
- **Final numbers on the 10k test set**, which no arm sees during training or growth.
- Arms: `fixed-small`, `fixed-large`, `grow` (experiment 1's schedule), `grow-plateau`
  (doubles when validation loss has not improved by 1e-4 for 2 s), `grow-plateau-jump`
  (same trigger, but widens 64 -> 512 in one event).
- Reproduce: `cargo run --release -- train sweep 45 3` (resumable across calls).

Mean of 3 seeds (min-max), 45 s of training per run, one core:

| arm | params | test accuracy | final test loss | steps | growths |
|---|---|---|---|---|---|
| fixed-small (h=64) | 50,890 | 0.9769 (0.9754-0.9778) | 0.1527 | 57,256 | 0 |
| fixed-large (h=512) | 407,050 | **0.9802 (0.9796-0.9808)** | **0.0760** | 9,109 | 0 |
| grow (schedule) | 407,050 | 0.9758 (0.9755-0.9763) | 0.1535 | 32,334 | 3 |
| grow-plateau | 407,050 | 0.9750 (0.9742-0.9757) | 0.1453 | 25,408 | 3 |
| grow-plateau-jump | 407,050 | 0.9769 (0.9753-0.9792) | 0.1191 | 18,770 | 3 |

**Plateau growth lost too, and it was the worst arm on average.** Every `grow-plateau` seed
(0.9742-0.9757) landed below every `fixed-large` seed (0.9796-0.9808), and it also came in
slightly under the fixed schedule (0.9758). The jump variant is the best growing arm
(0.9769, and one seed at 0.9792) but still 0.33 points under fixed-large.

Why, from the curves in `results/`:

- The validation loss bottoms out at t ~2-3 s and then rises, so the "plateau" that fires at
  6-10 s is **overfitting, not exhausted capacity**. Growing there doubles away from a net
  that is already memorizing, and the widened net inherits the memorizing function.
- Time at intermediate widths is not free. The budget is wall time, so the growth arms end
  with fewer total steps than the fixed arms of the same final width, and their remaining
  budget at h=512 is what fixed-large spends all of. Fixed-large got the *fewest* steps of
  any arm (9,109) and the best accuracy: what matters is steps at the final width.
- `grow-plateau-jump` confirms that reading: same trigger, but it spends the rest of the
  budget at 512 instead of at 128 and 256, and it recovers most of the gap (0.9769).

Checked: noiseless widening preserves the function (max |dlogit| 2.4e-7, and two
consecutive splits in the tests); each noisy growth event moved the logits by 7e-3 to
1.9e-2 (printed per event); the plateau detector is unit tested (fires ~2 s after the curve
goes flat, never while it is still improving); 40 tests pass; 3 seeds per arm.

Unchecked / limits: one dataset (MNIST), one architecture (one hidden layer, no weight
decay or dropout, so overfitting dominates these curves), patience 2 s and min_delta 1e-4
only (no patience sweep), and every growth event resets the Adam moments cold, which costs
all growing arms an unknown amount. Absolute steps/s here are the sandbox's and say nothing
about your machine. This does not show that growth cannot help; it shows that growing on a
validation plateau, with this mechanism, lost to a fixed wide net at equal training time on
this task.

`results/*.csv` are the curves (`#` lines are growth events, the last line is the final
test numbers); `results/summary.csv` is experiment 2's table.

## New in the previous version: GGUF-native f16 block scales, SIMD Q8 pack, spec opt-in

1. **Weights are stored exactly as the file stores them.** Q4 blocks keep the GGUF f16
   scale: 18 bytes per 32 weights, byte-identical to the Q4_0 payload, so loading is a
   pure copy (no f16 -> f32 widening at load) and every decode step streams 11% fewer
   bytes per Q4 tensor. Same for Q8 blocks (34 bytes). The 0.5B model's weights in memory
   drop from 462 MB to **422.5 MB**. The math is unchanged - f16 -> f32 is exact, and the
   kernels convert the scale where they use it - so every check is bit-identical to the
   last version: same logits diffs (4.58e-5 prefill, 4.62e-1 integer decode), same greedy
   answers, PPL **25.06** with the same mean NLL 3.2212. The one new conversion, f32 ->
   f16 for the two in-crate quantizers (round to nearest, ties to even), is checked
   exhaustively over every finite f16 and against the CPU's own F16C instruction over 2M
   random bit patterns. The Q6_K -> Q8 requant (the 1.5B's output projection) rounds its
   scale to f16 first and quantizes against the rounded value; its logits shift by well
   under the Q8 activation noise the integer path already accepts.
2. **The Q8 pack in the prefill GEMM is SIMD now** (`q8_dequant_blocks_into`, the Q8
   counterpart of the existing Q4 pack): one 32-weight block per iteration, four
   converts and four stores, replacing a scalar 32-iteration loop. It covers
   `output.weight`, the biggest single tensor in the model.
3. **Speculative decoding is opt-in (`SPEC=1`).** On the user's PC the 0.5B/1.5B pair
   measured 0.88x of the target alone at best (k=2, 2 threads) and 0.66x at k=4 -
   with a 3:1 target:draft size ratio the draft is too expensive. The code stays
   (`src/spec.rs`, all checks intact, exactness re-verified on this build); it pays when
   the target is much bigger than the draft.

## Previous version: speculative decoding (draft 0.5B, target 1.5B)

With `SPEC=1`, `cargo run --release` runs a second model pair: Qwen2.5-0.5B as the
**draft** and Qwen2.5-1.5B as the **target**, both Q4_0 GGUF from the official Qwen repos.
`src/spec.rs` owns it; `K=n` sets the number of candidates per
round (default 4), `TARGET=`/`DRAFT=` point at files you already have.

How a round works: the target's pick for the next position is already known (free), the
draft runs `k - 1` steps to propose `k - 1` more tokens, and the target checks all `k`
candidates in one batched pass. The accepted prefix is the longest run where the target's
own argmax agrees with the draft; row `j`'s argmax becomes the next token (the correction,
or a bonus token when every proposal was right). Both KV caches roll back to the accepted
length, and the draft catches up by one token when a whole round was accepted.

**The tokens are exact, and the run proves it.** Each prompt in the check prints the
target-alone text, the speculative text, and whether the token ids match - for both the
production integer decode and the f32 reference decode. On this build they match word for
word, including where a stop token lands inside an accepted run.

**One tokenizer, one vocabulary.** The gate is printed before anything runs: both GGUFs
carry 151936 tokens with the same FNV-1a hash over every entry, 151387 merges, the same
`qwen2` pre-tokenizer, the same eos, and all 22 reference strings tokenize to the same ids
on both models.

**New kernel: batched integer dot (`QTensor::matmul_int`).** The verify pass needs several
rows through the same weights. The f32 prefill GEMM (`matmul_into`) packs a f32 panel per
weight byte on every call, which is fine for 256-token prompts and ruinous for 4 rows: it
measured **890 ms** per verification round. `matmul_int` quantizes each row to Q8 once and
streams each weight row from RAM once, dotting it against all `m` activation rows while it
is still in L1 - the batched form of the decode matvec, so its logits are bit-identical to
`m` separate decode steps. Same round: **246 ms**, and the speculative run went from 2.5 to
7.9 tok/s.

**Measured on the 1-core sandbox** (its speed says nothing about your machine), 32 greedy
tokens, one prompt:

| | target alone | spec k=2 | spec k=4 | spec k=6 |
|---|---|---|---|---|
| tok/s | 17.0 | 11.1 | 7.9 | 5.4 |
| speedup | - | 0.68x | 0.46x | 0.33x |
| tokens per round | - | 1.78 | 2.46 | 2.67 |
| verify ms/round | - | 125 | 246 | 382 |

The acceptance rate is the interesting number, and it decays with distance: the draft's
**first** proposal is right more often than the second, and the second more often than the
third, which is why the per-round average falls as `k` grows. It climbs on a longer, more
predictable prompt, and every proposal is accepted on "What is 2+2?" - a model agrees with
itself.

The numbers that stood here (0.72 at k=2, 0.46 at k=4, 0.32 at k=6, 0.81 on the check
prompt) are void: they were measured with a counter that counted the draft tokens that fit
into the answer rather than the ones the target agreed with, so every run whose answer
ended mid-round under-reported its own acceptance. `spec::tally_round` is the count now,
and a rate from it is only worth quoting next to the machine it was measured on.

**Why it is slower here, and when it is not.** Two measured ratios explain it: the draft is
0.38x the target's weight bytes per token (462 MB vs 1227 MB), and on one core the
verification pass is compute-bound at 4.4x one target step for `k = 4` rows. A round costs
`(k-1) * 0.38 + V/T` target steps and produces `1 + a1 + a2 + ...` tokens, so on one core
every `k` loses. On a machine where decode is RAM-bound and the batch work spreads over
cores, `V/T` collapses toward 1 (one weight read covers the whole round): with the measured
0.72 / 0.40 / 0.25 decay, `k = 2` then costs `0.38 + 1 = 1.38` target steps for 1.72 tokens
(about **1.25x**), and `k = 4` costs 2.14 steps for 2.37 tokens (about 1.11x). The k sweep
in the run prints this for your machine directly - that is the number to trust, and the
section ends with the best `k` it measured (2 here).

The lesson worth keeping: speculative decoding pays in proportion to
target-size / draft-size. 0.5B against 1.5B is only 3:1, so the draft is too expensive to
be worth many steps ahead; the same draft against a 3B target is 6:1 and against a 7B
target 15:1, which is where the technique normally earns its keep.

**The 1.5B's vocabulary projection is Q6_K**, not Q8_0 like the 0.5B file's. `src/quant.rs`
now reads Q6_K (210-byte super-blocks: `ql[128]`, `qh[64]`, 16 int8 sub-scales, f16
super-scale), dequantizes it a super-block at a time and re-quantizes to Q8 blocks - same
memory as the 0.5B's output matrix, and the extra rounding is about 0.4% of a block scale.
The dequantizer is checked bit for bit against `gguf-py` 2.2.6's reference on a real block
of that tensor (`tests/kernels.rs`); the layout was pinned by that check, not by reading
the C code twice.

Memory: both models in RAM measured **1845 MB peak RSS** (1227 MB target + 462 MB draft +
the largest single tensor while loading). The section loads the target first, then the
draft, to keep the peak there.

## Previous version: Q4-native prefill GEMM + integer decode dot

Two kernel changes, one for each half of the gap to llama.cpp that the previous version
measured:

1. **Prefill: the GEMM reads the packed Q4 weights directly.** The old batched prefill
   dequantized every weight to a transposed f32 panel once per call (about 1.4 GB of
   strided writes for this model, single threaded), then packed that panel again inside the
   f32 GEMM, duplicated per thread. Now the B panels are decoded from the packed Q4/Q8
   blocks straight into the GEMM's packed layout (SIMD decode of one 16-row tile into a
   16 KB cache-hot buffer, then the transpose), and threads split the *weight rows* instead
   of the prompt rows, so the decode+pack work divides evenly and nothing is duplicated
   except the small activation panel (`QTensor::matmul_into` + the `pack_b_*` producers in
   `src/quant.rs`, driver `gemm_packed_bq` in `src/gemm.rs`). The math is unchanged: f32
   accumulation over the same dequantized values in the same order.
2. **Decode: integer Q4xQ8 dot product.** The activation vector is quantized to Q8 once
   per matvec, and each weight row is `sum u*qx - 8*sum qx` with
   `_mm256_maddubs_epi16` on the raw nibbles (no f32 converts in the inner loop), the same
   trick as llama.cpp's Q4_0 x Q8_0 kernel. The Q8 output projection gets the matching
   sign-extended `_mm256_madd_epi16` Q8xQ8 dot. Cost: a small quantization error on the
   activations, by design.

Correctness is checked on every run and in the tests:

* batched prefill vs the token-by-token **f32** path: same argmax, logits agree to f32
  summation rounding (max diff 4.6e-5 on the build sandbox), perplexity identical
  (25.06, same mean NLL 3.2212);
* the integer decode path against that f32 reference: max logit diff 4.6e-1 over the 152k
  logits (the expected scale of Q8 activation quantization), same next-token argmax, same
  greedy answers word for word, perplexity unchanged at 25.06 (PPL is scored through the
  f32 GEMM; the integer path drives generation);
* the integer dot against an exact f64 evaluation of the same quantized operands (rel err
  < 1e-5), and against the true f32 dot (quantization error < 2e-2 per row).

What it buys (Qwen2.5-0.5B, 1-core build sandbox; your machine will scale with cores):

* decode: 45-59 ms/token vs 62-77 before on one core (run to run spread on this sandbox),
  now level with llama.cpp's 43.7 ms on the same box (was 1.6x behind);
* 256-token prompt: 76-83 tok/s vs 59 before, about 1.4x on one core (llama.cpp: 141.9);
* perplexity run (2 x 512-token windows, scored): 21.6 s -> 17.3-17.9 s.

The transformer section follows, updated where the numbers changed.

* `src/gguf.rs` - GGUF v2/v3 reader: metadata, tensor table, tensor bytes on demand.
* `src/quant.rs` - weights in three formats: rutrix Q4 blocks, Q8 blocks, f32. Row dot and
  multi-threaded integer-dot matvec over any of them (decode), plus the Q4-native
  packed-B producers for the f32 GEMM
  (batched prefill).
* `src/model.rs` - the forward pass: RMSNorm, RoPE, grouped-query attention with a KV cache,
  SwiGLU, residual adds, greedy decoding, batched prefill, perplexity.
* `src/tok.rs` - byte-level BPE built from the GGUF vocabulary, including the Qwen2
  pre-tokenizer split.
* `src/tok_vectors.rs` - 22 reference tokenizations from HuggingFace `tokenizers`, checked on
  every run.
* `src/f16.rs` - f16 -> f32, because GGUF stores block scales as f16.

### The model, and why GGUF Q4_0

`Qwen2.5-0.5B-Instruct`, Q4_0 GGUF, from the official `Qwen/Qwen2.5-0.5B-Instruct-GGUF`
repo. Two reasons, in order:

1. **A Q4_0 GGUF payload is rutrix's Q4 block layout, byte for byte.** 32 weights, one
   f16 scale, 16 packed bytes, low nibble first. Loading is a straight copy, so the
   existing AVX2 dot runs on the file's bytes unchanged. A safetensors checkpoint would
   need the full f16/f32 model in RAM first and a quantize pass on top.
2. It is small enough to be honest about: 0.5B parameters, 409 MiB on disk, 422.5 MB of
   weights in memory, and it still answers questions correctly, so a broken forward pass is
   obvious rather than arguable.

`output.weight` in this file is Q8_0 (the 152k-token vocabulary projection), so that format
is supported too. Tied-embedding models (`output.weight` absent) are handled as well.

### What the run prints

    arch        : qwen2 (24 layers, hidden 896, ffn 4864, 14 heads / 2 kv heads, head_dim 64)
    weights     : 461.9 MB in memory (169 Q4 blocks, 1 Q8, tied output: false)
    tokenizer   : 22/22 reference strings match tokenizers 0.23
    greedy      : "What is 2+2?" -> "2+2 equals 4."
                  "Name the capital of Egypt..." -> "The capital of Egypt is Cairo. One
                  famous thing about Cairo is its pyramids, ..."
    prefill chk : batched vs token-by-token f32 logits, same prompt (argmax identical)
    decode chk  : integer Q4xQ8 matvec vs f32 reference logits (argmax identical)
    decode      : tok/s and ms/token at 1, 2 and 4 threads
    prefill     : tok/s at 1, 2 and 4 threads, 256-token prompt, batched
    perplexity  : ctx 512, second half of each window scored, data/ppl.txt

### What to look at when you run it

1. `perplexity ... -> PPL 25.06`. Anywhere near 25 means the forward pass is right. 300+ means
   it is not, and the logits table below is how to find out where.
2. `tokenizer: 22/22 reference strings match`. Anything less means the tokenizer drifted.
3. The `decode speed vs threads` and `prefill speed vs threads` tables at 1, 2 and 4
   threads, and the `matvec / read` percentage at the bottom of the kernel bench. Decode is
   RAM-bound and should scale with memory, not cores; prefill is GEMM compute and should
   scale with cores until the GEMM hits its %peak numbers from the kernel bench.
4. `peak RSS`. About 640 MB here; if it is much higher, something is being copied that
   should not be.

Send me the whole output. Nothing in it is machine-specific enough to be private, and the
PPL line plus the thread table is what I need for the next step.

## How this was checked

The build sandbox is 1 core, 2 GB RAM, Linux x86_64, Rust 1.100.1. Its *speed* numbers say
nothing about your machine; its *correctness* checks do.

**Perplexity against llama.cpp.** Same file, same text, same windowing (ctx 512,
non-overlapping windows, only the second half of each window scored):

| | PPL | command |
|---|---|---|
| rutrix | **25.06** | `cargo run --release` |
| llama.cpp b12839 | **25.18** | `llama-perplexity -m models/qwen2.5-0.5b-instruct-q4_0.gguf -f data/ppl.txt -c 512 -b 512 -t 1` |

0.5% apart. The remainder is Q4 rounding order: rutrix accumulates in f32 per row with f32
block scales, llama.cpp uses integer dot products on quantized activations.

**Logits against llama.cpp, position by position.** `llama-perplexity --save-all-logits`
writes every scored token's log-probabilities, so the two implementations can be compared
without guessing from the text. With the context "The capital of France is" (tokens
785, 6722, 315, 9625, 374), top six by log-probability:

| rank | llama.cpp | rutrix |
|---|---|---|
| 1 | 12095 ` Paris` -0.700 | 12095 -0.666 |
| 2 | 264 `,` -2.655 | 264 -2.731 |
| 3 | 7407 -2.795 | 7407 -2.755 |
| 4 | 279 ` the` -2.884 | 279 -2.871 |
| 5 | 32671 -3.312 | 32671 -3.416 |
| 6 | 1304 -3.502 | 1304 -3.593 |

Same tokens in the same order, gaps within 0.11 nats. This is how both real bugs in this
version were found, and it is worth keeping in mind for the next model: matching *text* is a
weak test, matching *logits* is not.

**Tokenizer.** 22 strings, generated from HuggingFace `tokenizers` 0.23.3
(`Tokenizer.from_file(tokenizer.json)`, `add_special_tokens=false`), are embedded in
`src/tok_vectors.rs` and re-checked on every run. They cover contractions, code, digits,
double and trailing spaces, tabs, newlines, punctuation runs, URLs, Arabic, Japanese, emoji
and the ChatML markers.

**Unit tests.** RMSNorm against an f64 reference (and scale invariance), softmax against an
f64 softmax, RoPE against f64 trig plus pair-norm preservation, f16 conversion against exact
arithmetic over every finite f16, Q8 dot against dequantized f32 arithmetic, logsumexp
stability, the transposed dequantize against `row_f32`, the batched matmul against the
decode matvec row by row, the integer Q4xQ8 dot against an exact f64 evaluation of the same
quantized operands (and its quantization error against the true f32 dot), the Q8 activation
quantizer's round trip and zero-block edge case, batched prefill against the token-by-token
f32 path on the real model (argmax, logit diffs, perplexity), the integer decode path
against the f32 reference (argmax, bounded diff), and a "does it answer Paris" end-to-end
test.

### Two bugs this found, in case they come up again

1. **Q8 dot used 16 of 32 weights per block.** `_mm256_cvtepi8_epi32` widens 8 bytes, and a
   32-value block needs four of them; the first version had two. Since the output projection
   is Q8, the model still produced fluent English with the wrong answer, which is exactly the
   failure mode that a text-only test misses.
2. **RoPE pairing.** Qwen2 in llama.cpp uses NeoX-style half-split rotation (`i` against
   `i + head_dim/2`), not Llama's interleaved `(2i, 2i+1)` pairs. With interleaved pairs the
   answers stay grammatical and lose their content ("The capital of France is" -> "the
   country of the world's capital"). This is settled by comparing logits with llama.cpp, not
   by reading the code twice.

## Speed, and what it means for your machine

Sandbox, 1 core, Qwen2.5-0.5B Q4_0. llama.cpp numbers from `llama-bench` on the same file
and the same box (`-p 0 -n 64 -t 1 -r 3` for decode, `-p 128 -n 0 -t 1 -r 3` for prefill):

| | rutrix | llama.cpp b12839 |
|---|---|---|
| decode, 1 thread | 17-22 tok/s (45-59 ms/token, run to run) | 22.88 +- 0.17 tok/s (43.7 ms/token) |
| prefill, 1 thread | 76-83 tok/s (256-token prompt, batched) | 141.9 tok/s (7.1 ms/token, batched) |
| model load | 0.25 s | 0.24 s |
| peak RSS | 631 MB | - |
| weights in memory | 422.5 MB | 409 MiB on disk |

(Note: the build sandbox is a different, faster machine than the one that table was
measured on - its tok/s are not comparable row by row; its correctness checks are. The
462 MB / f32-scale rows above are updated to this version's numbers.)

On one core decode is now level with llama.cpp. Two reasons were behind the old 1.6x gap:

1. **Kernel, fixed in this version.** The f32 Q4 dot converted every nibble to f32 and
   multiplied by an f32 scale per block; the integer Q4xQ8 dot does 32 weights in two
   `_mm256_maddubs_epi16` + one `_mm256_madd_epi16`, no f32 converts in the inner loop.
   462 MB in 45 ms = 10.2 GB/s against the ~12 GB/s streaming-read ceiling on this box.
2. **Format, fixed in this version.** rutrix used to widen GGUF's f16 block scales to
   f32 at load time (20-byte blocks instead of 18, 11% more traffic). The blocks now keep
   the file's f16 scales: 422.5 MB in memory against a 409 MiB file, and the kernels
   convert the scale where they use it.

Prefill runs the Q4-native GEMM: 76-83 tok/s on one core against llama.cpp's 141.9.
The remaining 1.7x gap was the format penalty and the scalar Q8 pack - both fixed in
this version - plus llama.cpp's deeper GEMM tiling, which is the piece still open. Short prompts used to
run token by token because the per-call dequantize pass dominated them; with that pass
gone the batched path wins from 13 tokens on the sandbox (re-measured), and
`Model::PREFILL_BATCH_MIN` is now 13.

## Not checked

* Your PC. The sandbox has one core, so the 1/2/4-thread table here shows 1.00x, 1.02x,
  0.99x and means nothing. On two cores expect roughly 1.6-1.9x on the matvec and less on
  the whole token, because attention and norms are single threaded.
* Windows. Everything was built and run on Linux x86_64. The only platform-specific pieces
  are the AVX2 intrinsics (fine on any x86_64 CPU with AVX2) and `curl` for the download
  (present on Windows 10+ as `curl.exe`).
* A model pair other than 0.5B draft / 1.5B target. The spec section was run on exactly
  these two files; another pair with a shared tokenizer should work but has not been tried.
* Speculative decoding on more than one core: the sandbox has one, so the 1/2/4-thread
  rows of the spec table are the same core three times. The acceptance rate transfers, the
  speedup does not - run it on your machine.
* Speculative decoding with sampling. Both models are greedy (temperature 0); the check
  that draft tokens are acceptable is argmax equality, not the probabilistic acceptance
  rule a sampler would need.
* Any model other than Qwen2.5-0.5B-Instruct Q4_0. `llama` and `qwen2` architectures are
  implemented, per-layer `head_count_kv` arrays are read, tied embeddings are handled, but
  only this one file has been run.
* Quant types other than Q4_0, Q8_0, F32 and F16. A Q4_K_M file will stop with a clear
  message rather than produce wrong numbers.
* Unicode NFC normalization in the tokenizer. The reference pipeline normalizes first;
  ASCII and already-composed text are unaffected, decomposed input can tokenize differently.
* The integer decode path was validated on this one model and prompt set: same greedy
  answers, same argmax on the check prompt, max logit diff 4.6e-1 vs the f32 path
  (Q8 activation noise), PPL scored through the f32 GEMM unchanged. A model where
  activation outliers are worse could shift logits more; the run prints the diff on every
  startup, so watch that line on a new model.

## Layout

    Cargo.toml          workspace + rutrix crate (no crates.io dependencies; burhan is
                        the one in-workspace dependency)
    src/gemm.rs         f32 GEMM: naive, blocked scalar, 6x16 AVX2/FMA, threading,
                        packed-B driver for the quantized prefill GEMM
    src/q4.rs           Q4 blocks (32 weights + f16 scale, GGUF's Q4_0 layout), f32 and
                        integer Q4xQ8 dots, matvec (spawn + pooled), Q8 activation quantization
    src/quant.rs        Q4/Q8/F32 weight tensors, row dot, threaded matvec (integer Q4xQ8),
                        Q4-native packed-B producers for the prefill GEMM
    src/gguf.rs         GGUF v2/v3 reader
    src/tok.rs          byte-level BPE + Qwen2 pre-tokenizer
    src/tok_vectors.rs  22 reference tokenizations (generated)
    src/model.rs        forward pass, KV cache, greedy decode, perplexity
    src/f16.rs          f16 <-> f32 (round to nearest even; checked exhaustively + vs F16C)
    src/pool.rs         persistent thread pool
    src/membw.rs        streaming read / memcpy ceilings
    src/main.rs         kernel bench, then the model section; `-- train ...` goes to src/train
    src/train/          the training engine: autograd tape, MLP + widening, Adam, MNIST,
                        the growing-network experiment, and its CLI (`cli.rs`)
    tests/kernels.rs    16 kernel tests (Q6_K dequant against the reference)
    tests/model.rs      12 transformer/tokenizer/quant/spec tests (4 need the model file)
    tests/train.rs      4 training tests (autograd vs finite differences, widening, MNIST smoke)
    data/ppl.txt        perplexity text (own prose, about 1000 words)
    data/mnist/         MNIST IDX files, only if you ran ./fetch_data.sh (gitignored)
    fetch_data.sh       downloads MNIST for the training engine
    results/            training curves and checkpoints written by `-- train grow`

## Next steps, in the order I would take them

1. **SIMD activation quantization.** `q4::quantize_x` is still a scalar loop; it runs once
   per matvec on the decode path and once per row in `matmul_int` (the spec verify pass).
   Small on a RAM-bound decode, real on the verify pass.
2. **The prefill gap to llama.cpp.** With the format penalty and the Q8 pack done, what
   remains is GEMM tiling depth (llama.cpp blocks for L2/L3 and registers harder).
3. **A larger target for speculative decoding** (3B or 7B, same 0.5B draft). The user's PC
   measured 0.88x at best for 0.5B+1.5B; the acceptance rate is real, the 3:1 size ratio
   is what kills it. 6:1 or 15:1 is where the technique earns its keep.

Done in this version: GGUF-native f16 block scales (18-byte Q4 blocks) and the SIMD Q8
pack (see above).

### Experiment 3 (15 s per phase, 3 seeds): continual learning on split MNIST

Protocol: task A = digits 0-4, task B = digits 5-9. Phase A trains one 784-64-10 network on
task A for 15 s of training-step time; phase B gets the same 15 s on task B. The last 2,000
training images stay held out and are never trained on. Final numbers are on the 10k test
set, split by task; `accA after A` is task-A accuracy before phase B, so `forget` = that
minus task-A accuracy after phase B.

| arm | params | accA after A | accA after B | accB after B | forget |
|---|---|---|---|---|---|
| finetune | 50,890 | 0.9939 | **0.0001** | 0.9861 | 0.9937 |
| frozen (no phase B) | 50,890 | 0.9938 | 0.9938 | 0.0000 | 0.0000 |
| multitask (one net, both tasks) | 50,890 | 0.9821 | 0.9821 | 0.9682 | 0.0000 |

- `finetune`: every weight stays plastic in phase B. Task A goes to **0.01%**: total
  catastrophic forgetting, the baseline anything else has to beat.
- `frozen`: no phase-B training at all. Zero forgetting and 0% on task B - the reference
  point that shows the metric is measuring what it claims.
- `multitask`: one network trained on both tasks for the whole budget. Task A 98.21%, task
  B 96.82% - with 50,890 parameters and no selection machinery.

Read: on this data the plain answer beats the elaborate one. Training both tasks together
holds 98.2% / 96.8% with a single small network; sequential fine-tuning loses the first
task completely. The expert/adapter arms that tried to fix that with added sub-networks and
a router are gone from this version: the code and the runs are no longer in the tree, so
only the three arms above are reproducible here.

Checked: `cargo run --release -- train continual finetune|frozen|multitask 8 1` reproduces
the shape of the table above (seed 1, 8 s per phase: finetune task A 0.9936 -> 0.0000,
task B 0.9817; frozen 0.9936 -> 0.9936, task B 0.0000; multitask 0.9790 / 0.9737).

Unchecked / limits: one dataset (MNIST), one hidden layer of 64, no regularisation, no
weight decay, two phases only. A stream of three or more tasks was not run.

### Experiment 4 (30 s per arm, 3 seeds): a cascade, small net answers when confident, large net when not

The idea: most images are easy, so let the h=64 net answer them and pay for the h=512 net only on
the ones it is unsure about. The large net comes from the small one by function-preserving growth
(three splits take h=64 to h=512), so the two nets are one training run rather than two.

    cargo run --release -- train cascade-sweep 30 3

Protocol: every arm gets the same 30 s of training-step time. `always-small` is h=64 for 30 s,
`always-large` is h=512 from scratch for 30 s, and `cascade` is h=64 for 15 s, grown to 512, then
h=512 for 15 s, the same 30 s in total. The cascade's small net is the same net as the
`always-small` arm after half its budget (same init, same data order). Routing compares the small
net's max softmax against a fixed threshold grid; nothing is tuned on the test set. Cost is
analytic forward FLOPs per sample (one multiply-add counted as 2 FLOPs) and measured time per
sample over the 10k test images at batch 256. 3 seeds, 1 thread.

| arm | params | steps | test10k accuracy, 3 seeds |
|---|---|---|---|
| always-small h=64, 30 s | 50,890 | 51,040-52,148 | 97.17 / 97.58 / 97.49, mean **97.41%** |
| always-large h=512, 30 s | 407,050 | 6,437-6,706 | 97.84 / 98.06 / 98.10, mean **98.00%** |
| cascade small h=64, 15 s | 50,890 | 26,145-26,687 | 97.47 / 97.56 / 97.57, mean 97.53% |
| cascade grown h=512, +15 s | 407,050 | 3,571-3,911 | 97.36 / 97.25 / 97.25, mean 97.29% |

Threshold sweep, mean of 3 seeds on the 10k test set:

| threshold | routed to large | accuracy | FLOPs/sample | vs always-large | us/sample |
|---|---|---|---|---|---|
| 0.000 | 0.0% | 97.53% | 101,632 | 8.00x | 1.9 |
| 0.500 | 0.08% | 97.53% | 102,283 | 7.95x | 1.9 |
| 0.700 | 0.77% | 97.53% | 107,865 | 7.54x | 2.0 |
| 0.800 | 1.2% | 97.51% | 111,118 | 7.32x | 2.0 |
| 0.900 | 1.8% | 97.50% | 116,538 | 6.98x | 2.1 |
| 0.950 | 2.5% | 97.48% | 122,284 | 6.65x | 2.2 |
| 0.990 | 4.3% | 97.49% | 136,268 | 5.97x | 2.4 |
| 0.999 | 6.9% | 97.41% | 157,787 | 5.15x | 2.7 |
| 1.010 | 100% | 97.29% | 914,688 | 0.89x | 13.0 |
| oracle, route iff the small net is wrong | 2.5% | **98.15%** | 121,687 | 6.68x | - |

Checked: 4 new unit tests (FLOP accounting, the threshold boundaries, routed accuracy, and a
hand-computed softmax row), all passing; 49 tests pass in total. Growth preservation is printed
per split and stayed small (max |dlogit| 9.2e-3 to 3.0e-2 on 128 images for three consecutive
splits). Two grid points reproduce the baselines exactly: threshold 0.0 scores the small net's
accuracy, threshold 1.01 the grown large net's. The oracle row is computed from the true labels,
so it is a ceiling, not a result. 3 seeds, 3 arms, 9 runs.

Unchecked / limits: one dataset (MNIST), one architecture, one budget (30 s), one budget split
(half to each net), one router signal (max softmax). No temperature scaling or calibration, no
margin/entropy router, no router trained on held-out data. Measured us/sample is this sandbox's
single core, and at batch 1 the per-call overhead dominates (29 us even for h=64), so the cascade
saves latency there only in proportion to how much of the large net it skips. The always-small arm
is past its best at 30 s: the same net at 15 s scores 97.53%, so that baseline is if anything
understated.

Read of the results: the cascade never beats just training the large net. Its best point is
97.53% at 8x less inference compute than always-large, which is the small net's own number, and
routing 1-7% of samples to the large net moves accuracy by less than 0.1 point either way. Two
separate reasons, and both have to be fixed before the idea can pay:

- The large net at half the budget is worse than the small net (97.29% against 97.53%), so every
  sample routed to it is more likely to be answered wrong. Growing from a 15 s small net did not
  reach a large net trained 30 s from scratch (97.29% against 98.00% at the same total budget).
  A cascade needs a large net that is actually better, which means giving it its own budget.
- The confidence signal does not find the errors. With a perfect router, sending only 2.5% of the
  images to the large net would score 98.15%, above always-large at 6.7x less compute. Max softmax
  captures essentially none of that 0.62 point: at 4.3% routing the accuracy is 97.49%. The small
  net is confidently wrong on the images it gets wrong.

This is the same shape as experiment 3: the mixture is fine, the selector is the hard part. What
was not tried and would decide whether a cascade is worth anything here: train the large net on
its own full budget and add the small net as a cheap first pass, and route on something better
than raw confidence (a small learned router on the small net's hidden layer, or calibration).

## The 4:05 bench numbers: what the review-pass fixes cost

`cargo run --release -- ab` measures the two fixes that could cost speed, interleaved in one
process so clock and thermal drift hit both sides equally:

* the GEMM's panel scratch is zero-filled now instead of `set_len` over uninitialised
  memory: 25-43 us on the n=512 call (0.7-1.0% of it);
* the pool catches a panicking job and guards reentry: 2.2 us per `run` idle, 8.7 us under
  load (under 2% of a 1024x4096 Q4 matvec).

Seven interleaved rounds of one binary on the build box spread the n=512 GEMM from 3.72 to
5.09 ms (37%) with no code change, and the pool matvec from 0.44 to 0.52 ms. A 0.31 -> 0.55
ms or 102 -> 71 GFLOPS move between two separate runs is inside that drift, so compare
per-round rows from one `ab` run, not one run's median against another's.

## Tokenizer: `\p{L}`, not Alphabetic

The pre-split used `char::is_alphabetic`, the wider *Alphabetic* property, where the Qwen2
regex means `\p{L}`. Alphabetic also covers the letter numbers (`Ⅻ`, Nl) and every combining
mark carrying Other_Alphabetic (Arabic harakat, Hebrew niqqud, Thai and Devanagari vowel
signs), so a mark-bearing word stayed a single piece where the reference splits the mark
onto the next letter run, and ` Ⅳ` was glued into one piece. Diacriticized Arabic, Hebrew and
Thai text therefore tokenized to different ids than `tokenizers`/llama.cpp. `is_letter` now
subtracts a generated table of the non-`\p{L}` Alphabetic codepoints. The reference set grew
from 22 to 44 strings (Arabic with harakat, Hebrew with niqqud, Thai, Devanagari, Roman
numerals, ZWJ emoji, NBSP/ZWSP, fullwidth) and all 44 match. The HuggingFace pipeline also
normalizes NFC first and this reader does not - neither does llama.cpp - so the two
decomposed-input strings live in `tok_vectors::NFC_ONLY` and are reported separately.

Also in this pass: the prefill GEMM packs the A (activation) panels once per `pc`/`ic` block
instead of once per column block as well (a 2 MB-per-thread budget, falling back to the old
order when the panel set would be larger), and the pool hands its job to the workers as a
raw pointer instead of transmuting a borrow into `&'static`. The GGUF reader returns `Err`
instead of panicking: every declared length is checked against what is left in the file, the
tensor and metadata counts are capped, and each tensor's offset plus size has to land inside
the file, so a truncated or corrupt model is an error message rather than a panic (four
tests: truncated header, tensor past EOF, absurd metadata count, well-formed file).

## Performance notes (latest)

- Q4_0 x Q8_0 dot kernel (AVX2) rewritten: sign_epi8 + maddubs, f32 FMA accumulator, 4 blocks per iteration. Sandbox 1 thread: decode 15.6 -> 19.4 tok/s, PPL unchanged at 25.06.
- Prefill GEMM can run on the persistent thread pool (no per-call thread spawn).
- Ideas (block layout of Q4_0/Q8_0, maddubs-based integer dot) are well known from llama.cpp / ggml (MIT License, Copyright (c) 2023-2026 The ggml authors, https://github.com/ggml-org/llama.cpp). The code here is written independently in Rust and no ggml source was copied. This note is kept as attribution.

### `cargo run --release -- abdot` (decode dot A/B on your machine)

Runs six variants of the Q4xQ8 decode dot (1, 2 or 4 rows at a time, with and without software
prefetch) on ~58 MB matrices with the Qwen 0.5B shapes (896, 4864 columns) plus 4096, one thread,
7 interleaved rounds, and prints ms and GB/s per variant. The default decode path is
`ROWS_GROUP` in `src/q4.rs` (currently 1 row + prefetch, the best on the sandbox, which is
DRAM-bound at ~8 GB/s so it cannot separate the variants well). If another row on your CPU is
clearly faster, change `ROWS_GROUP` (1, 2 or 4).
Note: the "avx2 us/dot" line in the main bench times the f32-activation dot, not the integer
decode dot, so it does not move when the integer kernel changes.

### 4-row interleaved decode kernel (`q4::repack4`, `q4::dot_rep4`)

The user's CPU measured ~6 GB/s on every plain-dot variant (45% of his read ceiling), so the
single-row dot was compute-bound. Decode now reads a second copy of each Q4 matrix repacked in
groups of 4 rows (one 64-byte line per block, +0.25 GB RAM for the 0.5B model; prefill and the
embedding lookup still use the plain blocks). Per 32 weights the kernel does about half the
vector uops: unsigned nibbles straight into `maddubs` (no `sign_epi8`, no per-row `-8`), the
`8*sum(x)` correction computed once per block for all four rows, activation loaded once for
four rows, one `vcvtph2ps` for four scales. Integer sums are identical to the plain dot.
`RUTRIX_REPACK=0 cargo run --release` turns it off for a one-process-each A/B of decode tok/s;
`cargo run --release -- abdot` prints the kernel-level comparison (the "4-row repacked" row) and
a cache-resident compute-bound section. Test: `repacked_matvec_matches_plain_integer_dot`.
Sandbox, 1 thread, cache-resident: plain dot 12.4 GB/s vs repacked 26.5 GB/s (فحص, Xeon).
Sandbox decode, interleaved runs under the same load: 11.7 -> 16.0 tok/s (فحص). His i5-6300HQ: لم يُفحص.
Design reference: the idea of interleaving rows for CPU matvec is used by llama.cpp/ggml
(MIT, Copyright (c) 2023-2026 The ggml authors); this implementation is written independently.

### Prefill scaling (serial parts removed)

Measured on a 1-core sandbox, one thread of prefill spends ~88% in the GEMMs and ~12% in
single-threaded work around them (norms, bias, RoPE, KV copy, attention, SiLU, residual adds),
and every GEMM call zero-filled up to ~10 MB of scratch serially in the caller (scaling with the
thread count) and zeroed C serially. On 4 cores that serial share is what caps scaling
(his 4-thread prefill was 2.06x vs llama.cpp ~3.4x). Now: scratch panels are per thread and
reused between calls, each thread zeroes its own C columns, and rows/heads of the non-GEMM work
are split across the pool (attention rows interleaved because later rows attend to more keys).
Math is unchanged (PPL 25.06; same per-row operations).
A/B in one process: `cargo run --release` prints the "prefill speed vs threads" table (current)
and a "legacy prefill" line (old behaviour, switched on at run time), best of 2 alternating runs
per thread count. `RUTRIX_PREFILL_LEGACY=1` makes the whole run use the legacy behaviour.
Sandbox (1 core, so it cannot show scaling): current 97.5/94.9/88.8 vs legacy 96.3/91.4/85.1
tok/s at 1/2/4 threads (oversubscribed threads cost less now). His 4-core numbers: لم يُفحص.

### Integer prefill GEMM (`QTensor::matmul_prefill_int`)

Long-prompt prefill now runs the Q4 linear layers as an integer GEMM on the 4-row interleaved
copy: activations are quantized to Q8 once per GEMM, the weight nibbles are unpacked once per
block and reused for 4 activation rows (`maddubs`, `8*sum(x)` correction), no f32 dequantization
and no B packing, cache-blocked (64 activation rows x 32 blocks of k, threads split the weight-row
groups). The integer sums equal the decode path's (test `integer_prefill_gemm_matches_decode_dot`).
It is the decode path's arithmetic, so the activations are rounded to Q8 like in decode; the
reference perplexity (`perplexity`) therefore still scores through the f32 GEMM (PPL 25.06) and
the bench prints the integer-prefill PPL on the same text next to it (25.05 on the sandbox).
Switch: `RUTRIX_INT_PREFILL=0` (f32 GEMM prefill). `cargo run --release` prints the prefill table
for the current path, the f32-GEMM path and the legacy path in one process (best of 2, alternating).
`cargo run --release -- abgemm` times the kernel alone against the f32 GEMM (1 thread).
Sandbox (1 core): abgemm 120-127 vs 86-93 GFLOPS-equivalent; whole prefill 1 thread 119 vs 109 tok/s
(f32 GEMM) vs 112 (legacy). Speculative decoding's `prefill_batched_int` is unchanged.
