//! One interface for both models: the engine asks the same question and gets scores.

use rutrix::counting::{count_rows, CountModel, Counting};
use rutrix::token_model::{Loaded, TokenModel};

fn table_text() -> String {
    let mut s = String::new();
    for a in 0..64usize {
        for b in 0..32usize {
            s.push_str(&format!("{a} {b}\n"));
            if (a + b) % 5 == 0 {
                s.push_str(&format!("{a} {b}\n"));
            }
        }
    }
    s
}

/// The same weights as a table: one line per state, one weight per symbol - the form the
/// generated loader reads.
fn table_text_rows() -> String {
    let rows = count_rows(&table_text(), Counting::STATES, Counting::ALPHABET);
    let mut s = String::new();
    for row in rows {
        let fields: Vec<String> = row.iter().map(|w| w.to_string()).collect();
        s.push_str(&fields.join(" "));
        s.push('\n');
    }
    s
}

fn table() -> Counting {
    Counting::from_rows(count_rows(&table_text(), Counting::STATES, Counting::ALPHABET)).unwrap()
}

#[test]
fn the_counting_table_loads_through_the_one_load_path() {
    let loaded = Loaded::counting(&table_text_rows()).unwrap();
    assert_eq!(loaded.kind(), "counting");
    assert_eq!(loaded.vocab_size(), Counting::ALPHABET);
}

#[test]
fn a_token_then_scores_is_the_interface_the_engine_uses() {
    let mut loaded = Loaded::counting(&table_text_rows()).unwrap();
    loaded.forward_token(9, 0);
    let mut scores = Vec::new();
    loaded.scores_into(&mut scores).unwrap();
    assert_eq!(scores.len(), Counting::ALPHABET);
    // The scores are logarithms of a distribution, so their exponentials sum to one.
    let total: f32 = scores.iter().map(|s| s.exp()).sum();
    assert!((total - 1.0).abs() < 1e-6, "exp(scores) sums to {total}");
}

#[test]
fn a_token_outside_the_table_is_refused_not_wrapped() {
    let mut m = table();
    assert!(m.set_state(Counting::STATES).is_err());
    assert!(m.set_state(Counting::STATES - 1).is_ok());
}

/// The property, not a number: the fractions sum to one exactly, and the same row summed in
/// f32 does not. A fixed drift figure would change with any table; this holds for all of them.
#[test]
fn exact_sums_to_one_and_the_float_does_not() {
    let m = table();
    let mut saw_float_drift = false;
    for state in 0..m.states() {
        let row = m.forward(state).unwrap();
        let exact = row.iter().fold(rutrix::exact::Frac::ZERO, |a, f| a.add(f).unwrap());
        assert!(exact.is_one(), "state {state} does not sum to one exactly");
        let float: f32 = row.iter().map(|f| f.to_f32()).sum();
        if float != 1.0 {
            saw_float_drift = true;
        }
    }
    assert!(saw_float_drift, "no row showed the float drifting, so the test proves nothing");
}

#[test]
fn the_counting_model_generates_without_a_cache() {
    let mut loaded = Loaded::counting(&table_text_rows()).unwrap();
    let ids = loaded.generate_ids(&[3], 8).unwrap();
    assert_eq!(ids.len(), 8);
    // The same prompt twice gives the same tokens: nothing hidden carries over.
    let mut again = Loaded::counting(&table_text_rows()).unwrap();
    assert_eq!(again.generate_ids(&[3], 8).unwrap(), ids);
    // And each step is the exact argmax of the row it started from.
    let m = table();
    let row = m.forward(3).unwrap();
    assert_eq!(ids[0] as usize, rutrix::exact::argmax(&row).unwrap());
}

#[test]
fn a_text_prompt_on_the_counting_model_is_refused_not_guessed() {
    let mut loaded = Loaded::counting(&table_text_rows()).unwrap();
    assert!(loaded.generate("hello", 4, &[]).is_err());
}
