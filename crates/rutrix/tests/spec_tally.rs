//! A verification round's counts, without a model.
//!
//! The acceptance rate is the target's: of the draft tokens it was shown, how many it
//! agreed with. A round whose answer ends early - a stop token, or `max_new` - still has
//! every one of its proposals verified, so the tokens that did not fit are dropped from the
//! answer, not from the count.
//!
//! Measured with the same model as draft and target, `k=64` and `max_new=16`: the round
//! showed the target 63 proposals, it agreed with 49 of them (the batched verification
//! pass and the draft's one-token-at-a-time forwards do not pick the same argmax on every
//! row), and 15 fit into the 16-token answer. The count read 15 of 63 - acceptance 0.24
//! where the target's own rate was 49 of 63, 0.78 - because it counted the tokens that
//! fit rather than the tokens the target agreed with.

use rutrix::spec::tally_round;

/// The shape of the case, as a rule and not as a measurement: 63 proposals, 63 of them
/// agreed, 15 of those fitting into the answer. What the old count did with this row was
/// take the 15.
#[test]
fn a_round_that_fills_the_answer_counts_every_agreement() {
    let t = tally_round(63, 63, 15);
    assert_eq!((t.drafted, t.accepted), (63, 63), "accepted must be what the target agreed with");
    assert_eq!(t.dropped, 48, "the 48 the answer had no room for are dropped, not rejected");
}

/// A stop token inside the accepted run cuts the answer, not the count.
#[test]
fn a_stop_token_cuts_the_answer_not_the_count() {
    let t = tally_round(7, 5, 3);
    assert_eq!((t.drafted, t.accepted), (7, 5));
    assert_eq!(t.dropped, 2);
}

/// The ordinary case: a round that fits entirely.
#[test]
fn a_round_that_fits_counts_what_it_proposed() {
    let t = tally_round(3, 3, 3);
    assert_eq!((t.drafted, t.accepted, t.dropped), (3, 3, 0));
}

/// A round where the target rejected part of the run: only the agreements count.
#[test]
fn a_rejected_tail_is_not_accepted() {
    let t = tally_round(7, 2, 2);
    assert_eq!((t.drafted, t.accepted, t.dropped), (7, 2, 0));
}
