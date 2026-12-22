//! `train lm` ends where its schedule ends.

mod common;

#[test]
fn a_cosine_run_ends_where_its_schedule_ends() {
    let dir = common::scratch("total");
    let corpus = common::corpus(&dir, 4000);
    let out = common::run_lm(
        &dir,
        &[corpus.to_str().expect("a path")],
        &[
            ("SCHEDULE", "cosine"),
            ("TOTAL", "6"),
            ("D", "8"),
            ("HEADS", "1"),
            ("CTX", "8"),
            ("BLOCKS", "1"),
            ("BATCH", "1"),
            ("VAL_BATCHES", "1"),
        ],
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert!(
        stdout.contains("done: steps=6 (ran 6)"),
        "a run whose schedule ends at TOTAL=6 ran past it: the step count came from the default instead of TOTAL. stdout:\n{stdout}"
    );
}
