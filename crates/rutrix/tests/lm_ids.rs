//! A vocabulary is not a byte.
//!
//! `Lm::generate` used to push `next as u8`, so in a vocabulary wider than 256 the id
//! 2000 came out as 208 and 208 went into the next step as if it were the model's own
//! choice. Both paths now carry `u32`, and this is the case that would have hidden it:
//! the whole vocabulary is zero except the id the model has to pick.

use rutrix::train::lm::Lm;
use rutrix::train::rng::Rng;

#[test]
fn an_id_above_a_byte_comes_back_whole() {
    let vocab = 2233usize;
    let mut table = vec![0.0f32; vocab];
    table[7] = 1.0;
    table[2000] = 5.0;
    // One dimension, no blocks: the head is tied to `table`, so the logits are the row
    // of `table` the last position lands on, and 2000 is the only id above the rest.
    let m = Lm {
        vocab,
        d: 1,
        ctx: 8,
        table,
        pos: Vec::new(),
        blocks: Vec::new(),
        norm_f: vec![1.0],
        eps: 1e-5,
    };
    let mut rng = Rng::new(3);
    let out = m.generate(&[7], 1, 0.0, &mut rng);
    assert_eq!(
        out,
        vec![7u32, 2000],
        "the id came back as {:?}: a vocabulary of {vocab} does not fit in a byte",
        out
    );
}

#[test]
fn the_cached_path_returns_the_same_whole_id() {
    // The same model, through the row path: it has to answer 2000 too. A cached path
    // that keeps the byte cast is the one that would be used later, so the case that
    // hid the bug has to run on both.
    let vocab = 2233usize;
    let mut table = vec![0.0f32; vocab];
    table[7] = 1.0;
    table[2000] = 5.0;
    let m = Lm {
        vocab,
        d: 1,
        ctx: 8,
        table,
        pos: Vec::new(),
        blocks: Vec::new(),
        norm_f: vec![1.0],
        eps: 1e-5,
    };
    let out = m.generate_cached(&[7], 1);
    assert_eq!(
        out,
        vec![7u32, 2000],
        "the cached path came back as {out:?}: a vocabulary of {vocab} does not fit in a byte"
    );
}

#[test]
fn a_logprob_is_a_probability() {
    // `exp` of a log probability is a number in (0, 1], and the one the model puts on the
    // id it would pick is the largest of them. That is the whole contract the measurement
    // leans on: without it the number is an arbitrary score with a `ln` in front.
    let mut rng = Rng::new(9);
    let m = Lm::with_position(&mut rng, 2233, 32, 2, 16, 2, true);
    let ids: Vec<u32> = (0..6).map(|i| (i * 37) as u32).collect();
    let row = m.logits_at(&ids, ids.len() - 1);
    assert_eq!(row.len(), 2233);
    let mut best = 0usize;
    for (i, &v) in row.iter().enumerate() {
        if v > row[best] {
            best = i;
        }
    }
    let p = m.token_logprob(&ids, best as u32, ids.len() - 1).exp();
    assert!(p > 0.0 && p <= 1.0, "the argmax's probability is {p}");
    for y in [0u32, 1, 500, 2232] {
        let q = m.token_logprob(&ids, y, ids.len() - 1).exp();
        assert!(q > 0.0 && q <= p + 1e-6, "id {y} has probability {q}, above the argmax's {p}");
    }
}
