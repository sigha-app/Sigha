//! The mask a width builds, tied to the number the field proofs use.
//!
//! The code writes a mask as `(1 << w) - 1` and the field proofs bound a value
//! by `bounds::top(w)`, which is `2^w - 1`. They are the same number, and this
//! is the claim that says so: the power is `pow::pow_at`'s, and the top is
//! `bounds::top`'s, so the two halves were proved in different places and meet
//! here.
//!
//! What this cannot say is as important: the term language has no `-`, so the
//! mask itself is not a term, and the claim is written as `top + 1 = 2^w`. A
//! width has to be a numeral for that, which is why the caller passes one.

use crate::bounds;
use crate::kernel::{Error, Term, Prop, Thm};
use crate::numeral::Op;
use crate::pow;
use crate::recorder::*;
use crate::recorder::nat_env;



