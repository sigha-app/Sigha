# rutrix

A model in the integers, and the arithmetic under it: the Eisenstein ring `Z[w]`, the state a
byte is folded into, and the readout that answers from it.

## What is in here

One crate, `rutrix`, in `src/`.

**The arithmetic.**

- `src/eis.rs` - the Eisenstein integers `a + b*w` with `w*w = -1 - w`, and the operations on
  them, each one deciding its own overflow.
- `src/algebra.rs` - the ring with an increment beside the value, `v + e * eps` with
  `eps * eps = 0`, so no coordinate is cut to make room for another.
- `src/gates.rs` - the same arithmetic as a circuit of AND, XOR and NOT, sixty-four lanes a
  wire, with the gate count kept as the circuit is built.

**The model.**

- `src/pattern.rs` - the state of three Eisenstein coordinates, the pattern of thirty-six bits
  it folds to, the table that counts the byte which followed, and the measure of how often the
  table is right on held-out text.
- `src/reference.rs` - the ladder every comparison is against: three letters of context, then
  two, then one, then the unigram.
- `src/inverse.rs` - the table asked the other way: a byte, and every window that produces it.
- `src/model_reference.rs` - the model's numbers, and the line that says which model each one
  is a number about.
- `src/recurrent.rs` - the state as a product of matrices over the ring, one 3x3 a byte, so a
  single zero determinant loses the information for good.
- `src/stream.rs` - a reader that learns as it reads: one pass, no gradient, integer state only.
- `src/attention.rs` - one head over the same context, with weights instead of counters.
- `src/transformer.rs` - a byte-level decoder: pre-norm layers, several heads, and a key-value
  cache that only grows.
- `src/cells.rs` - attention over the table's own cells, with a value vector the gradient learns.
- `src/cell.rs` - a cell that computes: the points it saw, the polynomial through them, and the
  average.
- `src/cell_contract.rs` - what a cell promises: a fixed input width, a fixed output width, and
  the same input always giving the same output.
- `src/ratio.rs` - the ratio a policy update reads, kept as a numerator and a denominator with a
  band that is checked and not assumed, because the engine has no division.

**The two feature-gated models.**

- `src/bits.rs` - the model with one bit a weight, where a product is a `popcount` of an `xnor`.
- `src/lattice.rs` - the model on the lattice: three coordinates a lane at six bits, and a
  product that is the ring's product.
- `src/lattice_dual.rs` - the same with a value and its increment a lane.

**The text.**

- `src/tokenizer256.rs` - every byte is a token and its id is its own value, so
  `decode(encode(x)) == x` for every text and no byte is unknown.
- `src/letters.rs` - the alphabet as letters, a code point a symbol, and a ladder of windows
  over them.
- `src/train.rs` - the corpus the measurements run on, and nothing else.
- `src/lib.rs` - the modules above.

`bits` and `lattice` are off by default: a build without them has neither the module nor the
branch, and a build with `--features bits` or `--features lattice` has both.

## Commands

```
cargo test
cargo run --example recurrent
cargo run --example eis36
cargo run --example pattern_inc
cargo run --example readout_bench
cargo run --example table_size
cargo run --example bits --features bits
```

Every example in `examples/` is one measurement: it prints a number and says what it was
measured on.
