//! Negation, as notation over the arrow.
//!
//! `not p` is `p -> False`. That is the whole definition: `imp_intro` states a
//! negation by discharging `p` and leaving `False`, `imp_elim` uses one against a
//! proof of `p`, and neither is a new rule. What a negation needs from the kernel
//! is a way to reach `False`, and that is `succ_ne_zero`.
//!
//! This module stays intuitionistic. `p or not p` is not provable here and is
//! not meant to be, and neither is `not (not p) -> p`.

use crate::kernel::{Error, Prop, Thm};
use crate::recorder::{imp_elim, imp_intro};
use crate::recorder::nat_env;

/// `not p`, as the proposition `p -> False`.
pub fn not(p: &Prop) -> Prop {
    Prop::Imp(Box::new(p.clone()), Box::new(Prop::False))
}



