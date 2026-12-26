//! What a cell asks when it wants a statement decided by a kernel it does not own.
//!
//! The cell is a row of twelve bytes and no room for a trait object: `CellRow` is
//! `#[repr(C)]`, `Copy`, and its fields were chosen so that the twelve bytes carry no
//! padding - "a row that carried four bytes of padding would be a quarter of the table
//! spent on nothing", as its own doc says. A `&dyn` is a fat pointer, sixteen bytes on
//! every row, and it would cost `Copy` besides. So the hook does not live in the row.
//!
//! It lives here, beside the row, for the thing that owns rows: a table that has a
//! kernel behind it hands one of these to whatever asks, and the ask is a statement
//! and an answer. `rule` on the row is the kernel's own rule index, which is the key
//! this trait is joined on; the row says which rule, this says what the rule decides.
//!
//! The direction of the dependency is the point: `sigha-base` does not depend on
//! `burhan`, and `burhan` depends on `sigha-base`. A trait here lets the kernel
//! implement it and the tables accept it without either crate learning about the
//! other, which is the same reason `CellRow` itself is here.

/// A statement decided, or not, with the number of kernel steps it took.
///
/// `Some(steps)` is a decision and a measurement: the statement closed in that many
/// kernel steps. `None` is not a refutation - a decider that does not close a
/// statement has said nothing about whether it is true, and a caller that read `None`
/// as `false` would be reading a search that gave up as a proof.
pub trait DecideEq {
    /// The steps `goal` closed in, or `None` when this decider did not close it.
    ///
    /// The statement is written in the surface the decider's own kernel reads, which
    /// for a cell that carries a `rule` is the rule's surface. A decider that does not
    /// parse the statement returns `None` rather than panicking: a table asking about
    /// a statement in another kernel's surface is a caller's mistake and not a reason
    /// to take the table down.
    fn closes(&self, goal: &str) -> Option<u32>;
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A decider that closes nothing, to show `None` is the shape of an answer and not
    /// an error.
    struct Nothing;

    impl DecideEq for Nothing {
        fn closes(&self, _goal: &str) -> Option<u32> {
            None
        }
    }

    /// A decider that answers by looking the statement up, the way a table would.
    struct Table(Vec<(&'static str, u32)>);

    impl DecideEq for Table {
        fn closes(&self, goal: &str) -> Option<u32> {
            self.0.iter().find(|(g, _)| *g == goal).map(|(_, s)| *s)
        }
    }

    #[test]
    fn a_decider_answers_with_steps_or_with_nothing() {
        let table = Table(vec![("forall a. a + 0 = a", 3)]);
        assert_eq!(table.closes("forall a. a + 0 = a"), Some(3));
        assert_eq!(table.closes("forall a. a + 1 = a"), None);
        assert_eq!(Nothing.closes("forall a. a + 0 = a"), None);
    }

    /// The hook is used behind a reference, which is what a caller holding a table and
    /// not its type can do.
    #[test]
    fn a_decider_is_asked_through_a_reference() {
        fn ask(d: Option<&dyn DecideEq>, goal: &str) -> Option<u32> {
            d.and_then(|d| d.closes(goal))
        }
        let table = Table(vec![("p", 7)]);
        assert_eq!(ask(Some(&table), "p"), Some(7));
        assert_eq!(ask(None, "p"), None);
    }
}
