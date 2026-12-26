//! The measurement harness: scripts in, rows out.
//!
//! This module used to measure the old proofs - it called `peano::add_comm_at` and
//! its neighbours, built theorems with them, and counted what the kernel had done.
//! Those proofs are gone, so the subject changes rather than the purpose: a script
//! is the only thing in the tree that produces a theorem now, so the harness
//! measures scripts.
//!
//! What a row carries is what a `Thm` can still answer: the number of kernel
//! records, the size of the goal, the hypotheses it is proved under, and the
//! statement as the kernel prints it. It carries nothing about occurrences,
//! derivation state or prover backing: those are retired, and a column that reads
//! zero on every row is a lie rather than a measurement.
//!
//! A script that refuses is a row too. A harness that counted only the successes
//! could not tell a broken corpus from an empty one, and the refusal message is the
//! whole measurement of a script that does not close.
//!
//! The corpus is a list of `(name, source, text)` - the name the row reports, where
//! the text came from (a constant, a file, a literal), and the text itself. No
//! script is written here: this module measures scripts, it does not hold them.

use crate::kernel::{self, Env, Thm};

/// One measured script.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    /// The name the row reports.
    pub name: &'static str,
    /// Where the text came from: a constant's name, a path, or `literal`.
    pub source: &'static str,
    /// Kernel records behind the theorem, once per record.
    pub steps: usize,
    /// The nodes of the statement.
    pub goal_size: usize,
    /// The hypotheses it is proved under.
    pub hyps: usize,
    /// The statement as the kernel prints it.
    pub statement: String,
    /// Why the script stopped, when it did not close. A value and not a sentence: a
    /// caller that needs to tell "ran out of steps" from "a step did not apply" reads
    /// the variant instead of matching the text.
    pub refusal: Option<crate::kernel::ScriptEnd>,
}

impl Row {
    /// Whether the script behind this row closed.
    pub fn closed(&self) -> bool {
        self.refusal.is_none()
    }

    /// The row as one line: a closed script carries its numbers, a refused one
    /// carries the message the runner gave.
    pub fn line(&self) -> String {
        match &self.refusal {
            None => format!(
                "{} [{}]: steps {} goal {} hyps {} : {}",
                self.name, self.source, self.steps, self.goal_size, self.hyps, self.statement
            ),
            Some(why) => format!("{} [{}]: NOT CLOSED: {why}", self.name, self.source),
        }
    }
}

/// One script, measured.
pub fn row_of(name: &'static str, source: &'static str, text: &str) -> Row {
    let env = Env::nat();
    match kernel::run_script_typed(&env, text) {
        Ok(thm) => row_from(name, source, &thm),
        Err(why) => Row {
            name,
            source,
            steps: 0,
            goal_size: 0,
            hyps: 0,
            statement: String::new(),
            refusal: Some(why),
        },
    }
}

/// A theorem already built, as a row.
pub fn row_from(name: &'static str, source: &'static str, thm: &Thm) -> Row {
    Row {
        name,
        source,
        steps: thm.steps(),
        goal_size: thm.goal_size(),
        hyps: thm.hyps().len(),
        statement: crate::show::show(thm.concl()),
        refusal: None,
    }
}

/// Every script in the corpus, measured, in the order the corpus lists them.
pub fn measure(corpus: &[(&'static str, &'static str, &'static str)]) -> Vec<Row> {
    corpus
        .iter()
        .map(|(name, source, text)| row_of(name, source, text))
        .collect()
}

/// How many rows closed, and how many did not.
pub fn tally(rows: &[Row]) -> (usize, usize) {
    let closed = rows.iter().filter(|r| r.closed()).count();
    (closed, rows.len() - closed)
}
