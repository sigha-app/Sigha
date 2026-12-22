//! A resumed run is the same run, not a second one: two runs of two steps must write
//! the checkpoint one run of four writes.

mod common;

#[test]
fn a_resume_continues_the_data_stream_it_stopped_on() {
    let dir = common::scratch("resume-stream");
    let corpus = common::corpus(&dir, 8000);
    let shape = [
        ("D", "8"),
        ("HEADS", "1"),
        ("CTX", "8"),
        ("BLOCKS", "1"),
        ("BATCH", "1"),
        ("VAL_BATCHES", "1"),
    ];
    let path = corpus.to_str().expect("a path");

    let four = dir.join("four.bin");
    let mut env = shape.to_vec();
    env.push(("SAVE", four.to_str().expect("a path")));
    let run = common::run_lm(&dir, &[path, "4"], &env);
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));

    let two = dir.join("two.bin");
    let mut env = shape.to_vec();
    env.push(("SAVE", two.to_str().expect("a path")));
    let run = common::run_lm(&dir, &[path, "2"], &env);
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));

    let resumed = dir.join("resumed.bin");
    let resume = two.to_str().expect("a path").to_string();
    let mut env = shape.to_vec();
    env.push(("SAVE", resumed.to_str().expect("a path")));
    env.push(("RESUME", &resume));
    let run = common::run_lm(&dir, &[path, "4"], &env);
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));

    let four = std::fs::read(&four).expect("the four-step checkpoint");
    let resumed = std::fs::read(&resumed).expect("the resumed checkpoint");
    assert_eq!(
        four.len(),
        resumed.len(),
        "the two checkpoints are not even the same size"
    );
    let first = four
        .iter()
        .zip(&resumed)
        .position(|(a, b)| a != b)
        .map(|at| format!("the first difference is at byte {at}"));
    assert!(
        first.is_none(),
        "a run of four steps and a run of two plus a resume of two wrote different \
         checkpoints: {}. The resumed run draws its batches from the start of the stream \
         instead of where the checkpoint left it",
        first.unwrap_or_default()
    );
}
