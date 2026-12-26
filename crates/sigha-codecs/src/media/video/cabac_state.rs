//! The CABAC state machine the two video codecs run on.
//!
//! A CABAC context carries a state from 0 to 63 and the bit it believes more
//! likely; a decision moves it along the ladder these two tables state. H.264
//! and HEVC run the same ladder - what differs between them is the range tables
//! and how a context is initialised, not the states - so the tables live here
//! once and each codec reads them under the name its own decoder indexes by.
//!
//! `TRANS_IDX_LPS` is a designed table: the state a surprise sends a context to
//! is not a formula, and it is written out as the standard states it.
//! `TRANS_IDX_MPS` is the ladder itself and is built from that rule: one step up
//! per decision in line with the more probable symbol, and the last two states
//! are the end of it.

/// Where a decision against the more probable symbol sends the context, by
/// state.
pub static TRANS_IDX_LPS: [u8; 64] = [
    0, 0, 1, 2, 2, 4, 4, 5, 6, 7, 8, 9, 9, 11, 11, 12,
    13, 13, 15, 15, 16, 16, 18, 18, 19, 19, 21, 21, 22, 22, 23, 24,
    24, 25, 26, 26, 27, 27, 28, 29, 29, 30, 30, 30, 31, 32, 32, 33,
    33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 63,
];

/// Where a decision in line with the more probable symbol sends it: one step up
/// the ladder, and the last two states are the end of it, so 62 stays 62 and 63
/// stays 63.
const fn mps_after(state: u8) -> u8 {
    if state >= 62 { state } else { state + 1 }
}

const fn mps_table() -> [u8; 64] {
    let mut table = [0u8; 64];
    let mut state = 0;
    while state < 64 {
        table[state] = mps_after(state as u8);
        state += 1;
    }
    table
}

pub static TRANS_IDX_MPS: [u8; 64] = mps_table();

#[cfg(test)]
mod tests {
    use super::*;

    /// The tables as the standard states them, so the rule and the shared copy
    /// are checked against the numbers rather than against themselves.
    const LPS_STATED: [u8; 64] = [
        0, 0, 1, 2, 2, 4, 4, 5, 6, 7, 8, 9, 9, 11, 11, 12, 13, 13, 15, 15, 16, 16, 18, 18, 19, 19,
        21, 21, 22, 22, 23, 24, 24, 25, 26, 26, 27, 27, 28, 29, 29, 30, 30, 30, 31, 32, 32, 33, 33,
        33, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 63,
    ];

    const MPS_STATED: [u8; 64] = [
        1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
        26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
        49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 62, 63,
    ];

    #[test]
    fn the_tables_are_the_states_the_standard_names() {
        assert_eq!(TRANS_IDX_LPS, LPS_STATED);
        assert_eq!(TRANS_IDX_MPS, MPS_STATED);
    }

    /// The ladder never comes back down and never skips a state, which are the
    /// two properties a transcribed table is most likely to lose.
    #[test]
    fn the_mps_ladder_is_one_step_up_and_a_stop() {
        assert!(TRANS_IDX_MPS.windows(2).all(|w| w[0] <= w[1]), "the ladder is not monotone");
        assert!(TRANS_IDX_MPS.windows(2).all(|w| w[1] - w[0] <= 1), "the ladder skips a state");
        for (state, &next) in TRANS_IDX_MPS.iter().enumerate().take(62) {
            assert_eq!(next, state as u8 + 1, "state {state} is not one step up");
        }
        assert_eq!(TRANS_IDX_MPS[62], 62);
        assert_eq!(TRANS_IDX_MPS[63], 63);
    }
}
