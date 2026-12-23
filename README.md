# rutrix

A CPU inference and training engine in Rust, in the integers: the ring the model counts in,
the product it spends, one forward pass, and the document types it reads.

## What is in here

One crate, `rutrix`, in `src/`:

- `src/eis.rs` - the Eisenstein integers `a + b*w` with `w*w = -1 - w`, and the operations
  on them, each one deciding its own overflow.
- `src/matmul.rs` - the product over that ring, which is the shape of the whole engine's cost.
- `src/rope.rs`, `src/embed.rs`, `src/attention.rs`, `src/forward.rs`, `src/ops.rs`,
  `src/block.rs` - the pass: the rotation, the embedding, the attention, the stages, the
  arithmetic on a whole number, and the block.
- `src/model.rs` - the model in the integers, and the seven operations its forward spends.
- `src/lib.rs` - the document types: a page is blocks, a block is cells and inlines.
- `src/bin/logits.rs` - one forward pass on a fixed input, printed: `logit[0] = 45270`.
- `src/bin/readouts.rs` - one pass of the pair model on two fixed inputs, printed.

## Three commands

```
cargo run --bin logits
cargo run --bin readouts
cargo test
```

The numbers the two printers print are the claim: they are the same on every run, and they are
what a change to the pass is measured against.
