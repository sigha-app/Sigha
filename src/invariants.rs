//! THE PROPERTIES THE MODEL MUST KEEP, whatever the code around them does.
//!
//! This file does not check numbers. A number is one run's answer and a change is allowed
//! to move it; these are the statements that must survive every change, because a tree
//! that fails one of them is not a slower model or a smaller model, it is a model that
//! stopped being a model:
//!
//! 1. the same input is the same answer, a hundred times over;
//! 2. a different input is a different answer - the whole vector, not one logit, and an
//!    `argmax` that moves with it, so a ceiling that clips every activation cannot pass
//!    by printing one constant;
//! 3. the shortest run and the longest run the shape allows both hold, and the longest
//!    one does not leave `i64`;
//! 4. an `argmax` always exists, and a tie goes to the smallest index - the rule is
//!    written here, not left to whichever fold a reader finds first;
//! 5. the longest run the model holds is a number this file prints, so raising the
//!    activation scale has a price a reader can see before the run stops working;
//! 6. the logits are not a constant: their sum is not zero and they are not all equal.
//!
//! Every number this file prints is named by the assertion that reads it.

use crate::model::{CTX, Model, Trace};

/// The seed every property is stated at: one model, reproducible from the name alone.
const SEED: u64 = 7;
/// The vocabulary every property is stated at.
const VOCAB: usize = 256;
/// The blocks every property is stated at: one, because a property is not about depth.
const BLOCKS: usize = 1;
/// How many times the determinism property runs the same input.
const RUNS: usize = 100;

fn model() -> Model {
    Model::seeded(SEED, VOCAB, BLOCKS)
}

/// One run: the logits and what the run spent.
fn run(m: &Model, tokens: &[u32]) -> (Vec<i64>, Trace) {
    let mut trace = Trace::default();
    // The runs these invariants make are inside `CTX` and inside the type; a refusal here
    // would be a finding and not a shape the test can carry on past.
    let logits = m.forward(tokens, &mut trace).expect("the invariant's run fits the type");
    (logits, trace)
}

/// The answer: the first index that reaches the largest logit.
///
/// The rule is the smallest index, because the fold replaces only on `>`. A tie is not an
/// error to report - it is an answer with a stated rule - and this function is the rule
/// the binaries print with.
fn argmax(logits: &[i64]) -> Option<usize> {
    let mut best: Option<(usize, i64)> = None;
    for (i, &v) in logits.iter().enumerate() {
        match best {
            Some((_, b)) if v <= b => {}
            _ => best = Some((i, v)),
        }
    }
    best.map(|(i, _)| i)
}

/// The inputs the properties below are stated over: one token, two tokens, and the six the
/// binaries run. They differ in length and in content, which is what makes the second
/// property a statement about the input and not about the seed.
const INPUTS: [&[u32]; 8] = [
    &[0],
    &[1],
    &[12],
    &[63],
    &[12, 5],
    &[12, 63],
    &[12, 5, 33, 5, 12, 60],
    &[12, 5, 33, 5, 12, 61],
];

/// 1. The same input is the same answer, a hundred times: the logits byte for byte and
///    every number the trace spent. A model that reads a clock, a seed or an address
///    fails here and nowhere else.
#[test]
fn the_same_input_is_the_same_answer_a_hundred_times() {
    let m = model();
    let sentence = INPUTS.get(6).copied().unwrap_or(&[]);
    let (first, first_trace) = run(&m, sentence);
    for attempt in 0..RUNS {
        let (again, trace) = run(&m, sentence);
        assert_eq!(again, first, "logits at run {attempt}");
        assert_eq!(trace.positions, first_trace.positions, "positions at run {attempt}");
        assert_eq!(trace.widest_score, first_trace.widest_score, "widest score at {attempt}");
        assert_eq!(
            trace.tightest_divisor, first_trace.tightest_divisor,
            "tightest divisor at {attempt}"
        );
        assert_eq!(
            trace.widest_activation, first_trace.widest_activation,
            "widest activation at {attempt}"
        );
        assert_eq!(trace.rotations, first_trace.rotations, "rotations at {attempt}");
    }
}

/// 2. A different input is a different answer: every pair of inputs gives a different
///    vector of logits, and the `argmax` is not one value for all of them.
///
/// The second half is the half that matters. A model whose activation ceiling clipped
/// every coordinate would still print a different `logit[0]` for a different input; what
/// it would not do is move its answer, so the assertion is on the whole vector and on a
/// set of answers with more than one member.
#[test]
fn a_different_input_is_a_different_answer() {
    let m = model();
    let answers: Vec<(Vec<i64>, Option<usize>)> =
        INPUTS.iter().map(|tokens| {
            let (logits, _) = run(&m, tokens);
            let answer = argmax(&logits);
            (logits, answer)
        })
        .collect();

    for (i, (left, _)) in answers.iter().enumerate() {
        for (j, (right, _)) in answers.iter().enumerate().skip(i + 1) {
            assert_ne!(left, right, "inputs {i} and {j} gave the same logits");
        }
    }

    let mut distinct: Vec<usize> = Vec::new();
    for (_, answer) in &answers {
        if let Some(answer) = *answer
            && !distinct.contains(&answer)
        {
            distinct.push(answer);
        }
    }
    assert!(
        distinct.len() > 1,
        "the answer never moved across {} inputs: {distinct:?}",
        answers.len()
    );
}

/// 3. The shortest run and the longest run the shape allows both hold, and the longest one
///    does not leave `i64`.
///
/// This build panics on an overflow, so a run that returns is a run that stayed inside the
/// type; the numbers printed beside it say how much room was left when it did.
#[test]
fn the_shortest_and_the_longest_run_both_hold() {
    let m = model();
    let shortest: Vec<u32> = vec![0];
    let longest: Vec<u32> = (0..CTX).map(|i| (i as u32 * 7) % VOCAB as u32).collect();

    let (short_logits, short_trace) = run(&m, &shortest);
    assert_eq!(short_logits.len(), VOCAB, "one logit per token at the shortest run");
    assert_eq!(short_trace.positions, 1, "the shortest run is one position");

    let (long_logits, long_trace) = run(&m, &longest);
    assert_eq!(long_logits.len(), VOCAB, "one logit per token at the longest run");
    assert_eq!(long_trace.positions, CTX, "the longest run is CTX positions");
    assert!(long_trace.tightest_divisor >= 1, "the divisor's law holds at the longest run");
    assert!(
        long_trace.widest_activation > 0,
        "the longest run activated something: {}",
        long_trace.widest_activation
    );
}

/// 4. An `argmax` always exists, and a tie goes to the smallest index.
///
/// The rule is stated once, here, and the fold in [`argmax`] is the statement of it: the
/// first index that reaches the largest value wins. A tie is not a failure - an answer
/// that depends on the order a machine happened to walk the vector would be.
#[test]
fn an_argmax_always_exists_and_a_tie_goes_to_the_smallest_index() {
    let m = model();
    for tokens in INPUTS {
        let (logits, _) = run(&m, tokens);
        let answer = argmax(&logits);
        assert!(answer.is_some(), "no answer for {tokens:?}");
        if let Some(answer) = answer {
            let largest = logits.iter().copied().max();
            assert_eq!(logits.get(answer).copied(), largest, "the answer reaches the largest");
            for (i, &v) in logits.iter().enumerate().take(answer) {
                assert!(v < logits.get(answer).copied().unwrap_or(v), "nothing before {i} ties it");
            }
        }
    }

    // The rule itself, on a vector where it decides: two equal largest, the first wins.
    assert_eq!(argmax(&[5, 9, 9, 3]), Some(1), "a tie goes to the smallest index");
    assert_eq!(argmax(&[9, 9, 9]), Some(0), "all equal is the first");
    assert_eq!(argmax(&[]), None, "an empty vector has no answer");
}

/// 5. The longest run the model holds, and the price of raising the scale.
///
/// The shape allows [`CTX`] positions, and the arithmetic holds all the way to it, so the
/// cap is the position table and not an overflow. The headroom is printed as an integer
/// multiple: the activation would have to grow by that factor before its square left
/// `i64`. Raising `EMBED_SCALE` spends from exactly that multiple.
#[test]
fn the_longest_run_the_model_holds_is_the_whole_context() {
    let m = model();
    let tokens_at = |n: usize| -> Vec<u32> { (0..n).map(|i| (i as u32 * 7) % VOCAB as u32).collect() };

    let mut holds = 0usize;
    for n in 1..=CTX {
        let ran = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let (logits, _) = run(&m, &tokens_at(n));
            logits.len()
        }));
        if ran.is_ok() {
            holds = n;
        }
    }
    assert_eq!(holds, CTX, "the longest run that holds is the whole context");

    let past = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        run(&m, &tokens_at(CTX + 1)).0.len()
    }));
    assert!(past.is_err(), "a run past the context is refused, not wrapped");

    let (_, trace) = run(&m, &tokens_at(CTX));
    let widest = trace.widest_activation;
    let room = if widest > 0 { crate::ops::isqrt(i64::MAX) / widest } else { 0 };
    assert!(widest > 0, "the longest run activated something: {widest}");
    assert!(
        room > 1,
        "the activation of the longest run ({widest}) has room for {room} times itself before i64"
    );
    println!(
        "the longest run that holds: {holds} positions (CTX = {CTX}); past it: refused. \
         widest activation {widest}, widest score {}, tightest divisor {}: the activation \
         has room for {room} times itself before its square leaves i64",
        trace.widest_score, trace.tightest_divisor
    );
}

/// 6. The logits are not a constant: their sum is not zero, both signs are present, and
///    the vector is not one value repeated.
///
/// A forward that returned zeros would have a sum of zero and no sign at all; a forward
/// that returned one number would have both. Neither is a model that read its input.
#[test]
fn the_logits_are_not_a_constant() {
    let m = model();
    for tokens in INPUTS {
        let (logits, _) = run(&m, tokens);
        let sum: i64 = logits.iter().sum();
        let largest = logits.iter().copied().max().unwrap_or(0);
        let smallest = logits.iter().copied().min().unwrap_or(0);
        assert_ne!(sum, 0, "the logits of {tokens:?} sum to zero");
        assert!(largest > 0, "the logits of {tokens:?} are never positive");
        assert!(smallest < 0, "the logits of {tokens:?} are never negative");
        assert_ne!(largest, smallest, "the logits of {tokens:?} are one value repeated");
    }
}
