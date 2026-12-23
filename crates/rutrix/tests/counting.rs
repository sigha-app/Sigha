//! The counting model: exact fractions in, an equality check out, and the float it is not.

use rutrix::counting::{count_rows, CountModel, Counting};
use rutrix::exact::Frac;

/// A text whose transitions cover the alphabet: every symbol follows every other, so no row
/// is empty and the counts are not all equal.
fn text() -> String {
    let mut s = String::new();
    for a in 0..64usize {
        for b in 0..32usize {
            s.push_str(&format!("{a} {b}\n"));
            if (a + b) % 3 == 0 {
                s.push_str(&format!("{a} {b}\n"));
            }
        }
    }
    s
}

#[test]
fn the_declared_shape_is_the_loaded_shape() {
    let rows = count_rows(&text(), Counting::STATES, Counting::ALPHABET);
    let m = Counting::from_rows(rows).expect("rows match the declaration");
    assert_eq!(m.states(), 64);
    assert_eq!(m.alphabet(), 32);
}

#[test]
fn a_row_of_the_wrong_length_is_refused_at_load() {
    let mut rows = count_rows(&text(), Counting::STATES, Counting::ALPHABET);
    rows[7].push(1);
    assert!(Counting::from_rows(rows).is_err(), "a short row must not load");
}

#[test]
fn every_row_sums_to_one_exactly() {
    let rows = count_rows(&text(), Counting::STATES, Counting::ALPHABET);
    let m = Counting::from_rows(rows).unwrap();
    m.rows_sum_to_one().expect("every row is a distribution");
}

#[test]
fn the_same_row_in_f32_is_not_one() {
    let rows = count_rows(&text(), Counting::STATES, Counting::ALPHABET);
    let m = Counting::from_rows(rows).unwrap();
    let mut worst: f32 = 0.0;
    for state in 0..m.states() {
        let exact = m.forward(state).unwrap();
        let float: f32 = exact.iter().map(|f| f.to_f32()).sum();
        let drift = (float - 1.0).abs();
        if drift > worst {
            worst = drift;
        }
    }
    println!("worst f32 row-sum drift: {worst:.3e}");
    assert!(worst > 0.0, "the float sum should not land on 1 for every row");
    assert!(worst < 1e-6, "drift {worst:.3e} is larger than f32 rounding");
}

#[test]
fn a_third_of_a_row_is_the_fraction_not_the_float() {
    let m = Counting::from_rows(vec![vec![1u32; 32]; 64]).unwrap();
    let row = m.forward(0).unwrap();
    assert_eq!(row, vec![Frac::new(1, 32).unwrap(); 32]);
    assert!(row.iter().fold(Frac::ZERO, |acc, f| acc.add(f).unwrap()).is_one());
}
