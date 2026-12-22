//! A resumed run that would do nothing says so instead of reporting a finished run.

mod common;

#[test]
fn a_resume_with_no_step_count_is_refused() {
    let dir = common::scratch("resume");
    let corpus = common::corpus(&dir, 4000);
    let shape = [
        ("D", "8"),
        ("HEADS", "1"),
        ("CTX", "8"),
        ("BLOCKS", "1"),
        ("BATCH", "1"),
        ("VAL_BATCHES", "1"),
    ];
    let path = corpus.to_str().expect("a path");
    // A checkpoint at step 3, from a run that is told where it ends.
    let first = common::run_lm(&dir, &[path, "3"], &shape);
    assert!(
        first.status.success(),
        "the run that makes the checkpoint failed: {}",
        String::from_utf8_lossy(&first.stderr)
    );
    let checkpoint = dir.join("lm.bin");
    assert!(checkpoint.exists(), "no checkpoint at {}", checkpoint.display());

    // The same checkpoint, resumed with no step count. On main the run's length is the
    // default 200, so this one runs 197 more steps (`done: steps=200 (ran 197)`), and a
    // checkpoint already at step 200 runs none at all (`done: steps=200 (ran 0)`) and
    // still exits 0.
    let mut env = shape.to_vec();
    let resume = checkpoint.to_str().expect("a path").to_string();
    env.push(("RESUME", &resume));
    let out = common::run_lm(&dir, &[path], &env);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        !out.status.success(),
        "a resumed run with no step count exited 0. stdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stderr.contains("step") && stderr.contains("second argument"),
        "the refusal does not say what the run is missing:\n{stderr}"
    );
}
