//! `train lm` refuses a step it cannot draw, instead of training nothing.

mod common;

#[test]
fn a_step_that_does_not_fit_the_training_split_is_refused() {
    let dir = common::scratch("does-not-fit");
    // 8000 bytes: the validation split holds one 193-byte window, so VAL_BATCHES=1 is
    // accepted, and the training split is 7600 bytes, less than BATCH*CTX = 8192.
    let corpus = common::corpus(&dir, 8000);
    let out = common::run_lm(
        &dir,
        &[corpus.to_str().expect("a path"), "1"],
        &[("BATCH", "64"), ("CTX", "128"), ("VAL_BATCHES", "1")],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success(),
        "a run that cannot draw one batch exited 0. stdout:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    assert!(
        !stderr.contains("panicked"),
        "the run panicked on a configuration it accepted instead of refusing it:\n{stderr}"
    );
    assert!(
        stderr.contains("BATCH") && stderr.contains("CTX"),
        "the refusal does not name the two settings that make the window too big:\n{stderr}"
    );
}
