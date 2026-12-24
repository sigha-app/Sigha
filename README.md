# rutrix

A model in the integers, and the arithmetic under it: the Eisenstein ring `Z[w]`, the state a
byte is folded into, and the readout that answers from it.

## What is in here

One crate, `rutrix`, in `src/`:

- `src/eis.rs` - the Eisenstein integers `a + b*w` with `w*w = -1 - w`, and the operations on
  them, each one deciding its own overflow.
- `src/algebra.rs` - the ring with an increment beside the value, `v + e * eps` with
  `eps * eps = 0`, so no coordinate is cut to make room for another.
- `src/pattern.rs` - the model: a state of three Eisenstein coordinates, a pattern of
  thirty-six bits, a table counting the byte that followed, and the measure of how often the
  table is right on held-out text.
- `src/recurrent.rs` - the state as a product of matrices over the ring, one 3x3 a byte, so a
  single zero determinant loses the information for good.
- `src/gates.rs` - the arithmetic as a circuit of AND, XOR and NOT, sixty-four lanes a wire,
  with the gate count kept as the circuit is built.
- `src/lattice.rs` - the model on the lattice: three coordinates a lane at six bits, and a
  product that is the ring's product.
- `src/lattice_dual.rs` - the same with a value and its increment a lane.
- `src/bits.rs` - the model with one bit a weight, where a product is a `popcount` of an `xnor`.
- `src/tokenizer256.rs` - every byte is a token and its id is its own value, so
  `decode(encode(x)) == x` for every text and no byte is unknown.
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
```

Every example in `examples/` is one measurement: it prints a number and says what it was
measured on.
