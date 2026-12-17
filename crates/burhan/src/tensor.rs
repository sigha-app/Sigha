//! The multiplication tensor of `Z[omega]` as eight integers, and rank <= 2 as a
//! sentence the kernel can hold.
//!
//! The basis is `e1 = 1`, `e2 = omega`, with `omega^2 = -1 - omega`. The structure
//! constants are `e_i e_j = c^1_{ij} e1 + c^2_{ij} e2`, at `(ij) = (11, 12, 21, 22)`:
//!
//! ```text
//! c^1: 1, 0, 0, -1
//! c^2: 0, 1, 1, -1
//! ```
//!
//! so the eight integers `T(i,j,k)` are `1, 0, 0, 1, 0, 1, -1, -1` read as
//! `(i,j,k) = (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)`.
//!
//! What is here is what `rank_two` needs and nothing else: the eight structure
//! constants, the elementary tensor the equations are written with, and the
//! statement itself. `rank_two` is the positive existence proposition - the tensor is
//! a sum of two elementary tensors - and it is a statement the kernel holds, not a
//! theorem it has: proving or refuting it is the open `rank_two` todo. The signed
//! decomposition, the pencil and the slice that used to live here are gone with the
//! proofs that measured them.

use crate::kernel::{Term, Prop};
use crate::t2::{int_add, int_lit, int_neg, Int};

/// One structure constant, as the integer it is.
pub fn structure(i: usize, j: usize, k: usize) -> i128 {
    // c^1 and c^2 at (11, 12, 21, 22), with the basis index 0 standing for e1.
    const C1: [i128; 4] = [1, 0, 0, -1];
    const C2: [i128; 4] = [0, 1, 1, -1];
    let at = match (i, j) {
        (0, 0) => 0,
        (0, 1) => 1,
        (1, 0) => 2,
        (1, 1) => 3,
        _ => return 0,
    };
    match k {
        0 => C1[at],
        1 => C2[at],
        _ => 0,
    }
}

/// The tensor's coefficient at `(i, j, k)`, as the kernel's integer pair.
pub fn tensor_entry(i: usize, j: usize, k: usize) -> Int {
    let v = structure(i, j, k);
    if v < 0 {
        int_neg(&int_lit((-v) as u128))
    } else {
        int_lit(v as u128)
    }
}

/// One elementary tensor `u (x) v (x) w`: its coefficient at `(i, j, k)` is
/// `u_i * v_j * w_k`.
pub fn elementary(u: &[Term; 2], v: &[Term; 2], w: &[Term; 2], i: usize, j: usize, k: usize) -> Int {
    let n = |a: &Term, b: &Term| (a.clone() * b.clone(), Term::lit(0));
    let uv = n(&u[i], &v[j]);
    n(&uv.0, &w[k])
}

/// The twelve witnesses a rank-two decomposition names, as variable names.
pub const RANK_TWO_WITNESSES: [&str; 12] = [
    "u11", "u12", "v11", "v12", "w11", "w12", "u21", "u22", "v21", "v22", "w21", "w22",
];

/// The body of the rank-two statement: eight equations, one per coefficient.
///
/// Each is `T(i,j,k) = u1_i v1_j w1_k + u2_i v2_j w2_k`, written with `ZEq`, so a
/// negative coefficient is an equation between pairs and not a subtraction.
pub fn rank_two_body() -> Prop {
    let vars: Vec<Term> = RANK_TWO_WITNESSES.iter().map(|n| Term::var(n)).collect();
    let pick = |base: usize, idx: usize| vars[base + idx].clone();
    let u1 = [pick(0, 0), pick(0, 1)];
    let v1 = [pick(2, 0), pick(2, 1)];
    let w1 = [pick(4, 0), pick(4, 1)];
    let u2 = [pick(6, 0), pick(6, 1)];
    let v2 = [pick(8, 0), pick(8, 1)];
    let w2 = [pick(10, 0), pick(10, 1)];

    let mut equations: Vec<Prop> = Vec::with_capacity(8);
    for i in 0..2 {
        for j in 0..2 {
            for k in 0..2 {
                let t = tensor_entry(i, j, k);
                let first = elementary(&u1, &v1, &w1, i, j, k);
                let second = elementary(&u2, &v2, &w2, i, j, k);
                let sum = int_add(&first, &second);
                equations.push(Prop::Eq(t.0.clone() + sum.1.clone(), sum.0.clone() + t.1.clone()));
            }
        }
    }
    let mut body = equations.pop().expect("eight equations");
    while let Some(e) = equations.pop() {
        body = Prop::And(Box::new(e), Box::new(body));
    }
    body
}


/// `rank_two`: the multiplication tensor is a sum of two elementary tensors.
///
/// Twelve existentials, nested: the kernel quantifies one name at a time, so a
/// twelve-witness decomposition is twelve `Exists` in a row. The body is the eight
/// coefficient equations.
pub fn rank_two() -> Prop {
    let mut p = rank_two_body();
    for name in RANK_TWO_WITNESSES.iter().rev() {
        p = Prop::Exists(name.to_string(), Box::new(p));
    }
    p
}
