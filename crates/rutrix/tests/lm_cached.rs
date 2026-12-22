//! Does the cached path emit the same tokens as the reference?
//!
//! `generate` is the reference: it feeds the whole window every token. `generate_cached`
//! writes the cache once in prefill and reads one row per token. The two have to agree
//! token for token, and that is the whole of this test - the timing is a report, not a pin.

use rutrix::train::lm::Lm;
use rutrix::train::rng::Rng;

fn model(ctx: usize) -> Lm {
    let mut rng = Rng::new(7);
    Lm::with_position(&mut rng, 2233, 128, 4, ctx, 4, true)
}

#[test]
fn the_cached_path_emits_the_same_tokens() {
    for ctx in [32usize, 256] {
        let m = model(ctx);
        let mut rng = Rng::new(11);
        let mut compared = 0usize;
        for case in 0..10usize {
            // Ten prompts of different lengths and different bytes.
            let len = (ctx / 4).max(3) + case;
            let prompt: Vec<u32> = (0..len).map(|i| ((i * 37 + case * 11) % 2233) as u32).collect();
            let n = 8usize;
            let reference = m.generate(&prompt, n, 0.0, &mut rng);
            let cached = m.generate_cached(&prompt, n);
            let a = &reference[prompt.len()..];
            let b = &cached[prompt.len()..];
            if a != b {
                let at = a.iter().zip(b.iter()).position(|(x, y)| x != y).unwrap_or(a.len().min(b.len()));
                panic!(
                    "window {ctx} prompt {case}: the two paths differ at token {at}: reference {:?} cached {:?}",
                    &a[..a.len().min(at + 3)],
                    &b[..b.len().min(at + 3)]
                );
            }
            compared += a.len();
        }
        println!("lm_cached: window {ctx}: {compared} tokens identical over 10 prompts");
    }
}
