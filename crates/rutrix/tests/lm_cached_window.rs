//! `generate_cached` is the reference `generate` without the recomputation: inside the
//! window the two produce the same tokens, and a run that would leave the window is
//! refused instead of coming back shorter.

use rutrix::train::lm::Lm;
use rutrix::train::rng::Rng;

fn rope_model(ctx: usize) -> Lm {
    let mut rng = Rng::new(23);
    let mut model = Lm::with_position(&mut rng, 256, 8, 2, ctx, 1, true);
    for p in model.params_mut() {
        for v in p.iter_mut() {
            *v += 0.05 * rng.normal();
        }
    }
    model
}

#[test]
fn inside_the_window_the_two_agree() {
    let model = rope_model(8);
    let prompt = [65u32, 66, 67];
    let room = 8 - prompt.len();
    let mut rng = Rng::new(5);
    assert_eq!(
        model.generate(&prompt, room, 0.0, &mut rng),
        model.generate_cached(&prompt, room),
        "the cached path differs from the reference inside the window"
    );
}

#[test]
#[should_panic(expected = "generate_cached fills the window")]
fn a_run_past_the_window_is_refused_not_truncated() {
    let model = rope_model(8);
    let prompt = [65u32, 66, 67];
    // Five tokens fit after a prompt of three in a window of eight; this asks for eight.
    let tokens = model.generate_cached(&prompt, 8);
    panic!(
        "a run past the window came back with {} tokens instead of refusing",
        tokens.len()
    );
}
