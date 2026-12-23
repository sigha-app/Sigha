//! One forward pass on a real input, printed. This binary is the proof that the crate runs:
//! it builds a model from a seed, runs the tokens of a short sentence, and prints the logits
//! and the trace.

use rutrix::model::{Model, Trace, Z};

fn main() {
    // The rotation is a sixth root of unity: `(1+w)^2 = w` and `(1+w)^3 = -1`.
    let u = Z::UNIT;
    let u2 = u.times(u).expect("a unit times a unit fits");
    let u3 = u2.times(u).expect("a unit times a unit fits");
    assert_eq!(u2, Z::new(0, 1), "(1+w)^2 = w");
    assert_eq!(u3.plus(Z::ONE), Some(Z::ZERO), "(1+w)^3 + 1 = 0");
    assert_eq!(u.norm(), Some(1), "a rotation cannot change a size");

    let vocab = 256usize;
    let m = Model::seeded(7, vocab, 1);
    let tokens: Vec<u32> = vec![12, 5, 33, 5, 12, 60];
    let mut trace = Trace::default();
    let logits = m.forward(&tokens, &mut trace).expect("this run fits the type");

    let (arg, best) = logits
        .iter()
        .enumerate()
        .fold((0usize, logits[0]), |acc, (i, &v)| {
            if v > acc.1 {
                (i, v)
            } else {
                acc
            }
        });

    println!("tokens      {tokens:?}");
    println!("logits      {} values, first {}", logits.len(), logits[0]);
    println!("logit[0]    {}", logits[0]);
    println!("argmax      {arg} at {best}");
    println!("positions   {}", trace.positions);
    println!("rotations   {}", trace.rotations);
    println!("widest score        {}", trace.widest_score);
    println!("tightest divisor    {}", trace.tightest_divisor);
    println!("widest activation   {}", trace.widest_activation);
}
