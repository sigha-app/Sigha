//! A sum, in one order, with the proof that it got there.
//!
//! `+` on the naturals is commutative and associative, and two sums of the same atoms
//! in different orders are the same number. Proving that needs a proof, not a
//! comparison: every reordering is a `add_comm_at` and every renesting is an
//! `add_assoc_at`, and the derivation has to hold all of them.
//!
//! The canonical form is the atoms in the order their printed forms sort, rebuilt
//! right-nested: `a + (b + c)`. Two terms reach the same canonical form exactly when
//! they are the same atoms in some order, and the proof is the composition of the two
//! journeys.












