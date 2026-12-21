//! The depth limit is the number the parser refuses past, read at the boundary.

/// `src/lib.rs::value`, `if depth > 128 {`: the root is depth 0, so the 129th
/// level is parsed at depth 128 and the 130th at 129, which the guard refuses.
#[test]
fn a_hundred_and_twenty_nine_levels_are_read_and_one_more_is_refused() {
    let ok = format!("{}{}", "[".repeat(129), "]".repeat(129));
    let value = rutrix_json::parse(&ok).expect("129 levels are read");
    assert!(
        matches!(value, rutrix_json::Value::Arr(_)),
        "the value at the limit is the array the brackets wrote"
    );
    let deep = format!("{}{}", "[".repeat(130), "]".repeat(130));
    let err = rutrix_json::parse(&deep).expect_err("130 levels are refused");
    assert!(
        err.contains("nesting too deep"),
        "the refusal names the limit, and it said: {err}"
    );
    println!("nesting = 129 levels read, 130 refused");
}
