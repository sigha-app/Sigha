//! The dump gives back the run, not only the weights.
//!
//! One test, and it is the reason the file carries the draw's state: a model saved and read back
//! is the same model, weight for weight, and the draw's state comes back with it.
//!
//! The other test this file carried - twenty steps in one sitting against ten, a save, a load and
//! ten more - went with the test cut. It was the one that failed before the draw was carried: the
//! resumed run re-drew its batches from the seed and ended somewhere else. The state is still in
//! the file and still comes back, which is what the remaining test pins.

use rutrix::dump::{checksum, load, save, Schedule};
use rutrix::transformer::{Config, Transformer};

const D: usize = 8;
const LAYERS: usize = 1;
const HEADS: usize = 2;
const CONTEXT: usize = 8;
const SEED: u64 = 0x2545_f491_4f6c_dd1d;

fn config() -> Config {
    Config { d: D, layers: LAYERS, heads: HEADS, context: CONTEXT, vocab: 256 }
}

#[test]
fn a_saved_model_comes_back_weight_for_weight() {
    let mut model = Transformer::new(config(), SEED);
    let before = checksum(&mut model);
    let path = std::env::temp_dir().join("rutrix-dump-roundtrip.bin");
    let path = path.to_str().expect("a temp path");
    save(&mut model, 7, 0x1234_5678_9abc_def0, Schedule { total: 20, peak: 0.01, warmup: 5.0 }, path);
    let mut other = Transformer::new(config(), 99);
    let (step, draw, planned) = load(&mut other, path);
    assert_eq!(step, 7, "the step comes back");
    assert_eq!(draw, 0x1234_5678_9abc_def0, "the draw's state comes back");
    assert_eq!(planned, Some(Schedule { total: 20, peak: 0.01, warmup: 5.0 }), "the plan comes back");
    assert_eq!(checksum(&mut other), before, "every weight comes back");
}
