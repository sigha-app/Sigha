//! `burhan-calc --check --layer` replays an entry that asked for the layer.
//!
//! `real_lift_identity` carries `layer: on`, and before this flag the only thing that
//! could replay it was `xtask probes` - which is also the thing that read the header
//! and decided the entry needed the layer. The replay and the decision were one file,
//! so the class had no reader from outside, and every other class has one:
//! `burhan-calc --check` is the process that never saw the proof.
//!
//! What this asserts is the flag and not the entry's number: the step count is read
//! from the entry's own `state:` line, so a proof that gets shorter does not turn
//! this red for the wrong reason.

use std::process::Command;

const NAME: &str = "real_lift_identity";

/// The entry's `state:` line, as `(steps, aux_vars)`.
///
/// Read from the library text rather than typed here: a number in a test goes stale
/// the moment the proof it counts changes, and the file that owns it is one `split`
/// away.
fn entry_state(name: &str) -> (usize, usize) {
    let library = include_str!("../library.proofs");
    let entry = library
        .split("=== ")
        .find(|e| e.starts_with(name))
        .unwrap_or_else(|| panic!("no entry `{name}` in the library"));
    let state = entry
        .lines()
        .find(|l| l.starts_with("state: "))
        .unwrap_or_else(|| panic!("`{name}` has no `state:` line"));
    let number = |key: &str| -> usize {
        state
            .split_whitespace()
            .find_map(|w| w.strip_prefix(key))
            .unwrap_or_else(|| panic!("`{name}`'s state line has no `{key}`: {state}"))
            .parse()
            .unwrap_or_else(|_| panic!("`{name}`'s `{key}` is not a number: {state}"))
    };
    (number("steps="), number("aux_vars="))
}

fn calc(args: &[&str]) -> (Option<i32>, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_burhan-calc"))
        .args(args)
        .output()
        .expect("run burhan-calc");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.code(), text)
}

#[test]
fn a_layer_entry_refuses_without_the_flag_and_replays_with_it() {
    assert!(
        burhan::library::layer_on(NAME),
        "`{NAME}` no longer carries `layer: on`, so this test is about nothing"
    );
    let script = burhan::library::script(NAME).expect("the entry is in the library");
    let path = std::env::temp_dir().join("calc-check-layer.script");
    std::fs::write(&path, &script).expect("write the entry's script");
    let path = path.to_string_lossy();

    let (code, text) = calc(&["--check", path.as_ref()]);
    assert_eq!(
        code,
        Some(1),
        "`--check` without `--layer` replayed an entry that needs the layer, or refused for another reason: {text}"
    );
    assert!(
        text.contains("layer"),
        "the refusal does not say the layer is what is missing: {text}"
    );

    let (code, text) = calc(&["--check", "--layer", path.as_ref()]);
    let (steps, _aux_vars) = entry_state(NAME);
    assert_eq!(code, Some(0), "`--check --layer` did not replay `{NAME}`: {text}");
    assert!(
        text.contains(&format!("checked: script, {steps} steps")),
        "the replay closed at a different count than the entry's own `state:` line says ({steps}): {text}"
    );
}

#[test]
fn the_layer_flag_alone_is_a_usage_error_and_not_a_statement() {
    let (code, text) = calc(&["--layer", "a + b = b + a"]);
    assert_eq!(
        code,
        Some(2),
        "`--layer` without `--check` was read as something other than a mistake: {text}"
    );
    assert!(
        text.contains("--check"),
        "the refusal does not say which mode `--layer` belongs to: {text}"
    );
}
