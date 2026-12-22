//! A verification round's counts, without a model.
//!
//! The acceptance rate is the target's: of the draft tokens it was shown, how many it
//! agreed with. A round whose answer ends early - a stop token, or `max_new` - still has
//! every one of its proposals verified, so the tokens that did not fit are dropped from the
//! answer, not from the count.
//!
//! It read 15 of 63: with the same model as draft and target at `k=64` and `max_new=16`,
//! the target agreed with all 63 proposals and 15 fit into the answer, and the round
//! counted the 15. Acceptance printed 0.24 for a pair that agreed every time, and the
//! number moved with where the answer happened to end.

use rutrix::spec::tally_round;

/// `k=64`, `max_new=16`, identical draft and target: 63 proposals, 63 agreements, 15 fit.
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
