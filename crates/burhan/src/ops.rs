//! A term lowered to a flat list, and the loop that runs it.
//!
//! [`crate::spot::eval`] walks the term it is handed: every node asks the variable list
//! for a name's position and every application compares a function's name against
//! `"add"`, `"mul"` and `"pow"`. That is the right shape for one evaluation and the wrong
//! one for a search, because a search evaluates the same equation at every point of a
//! domain: the same names, the same positions, the same three comparisons, `N^k` times.
//!
//! This module moves that work out of the loop. [`lower`] resolves a variable to its slot
//! and a rule to its opcode once, and [`run`] is a stack machine over the result: it reads
//! an opcode and does it, with no name in the loop and no string to compare. What a name
//! meant is decided before the first point is evaluated, which is also the point at which
//! it can be refused.
//!
//! The two agree by construction and are held to it by a test that lowers a term, runs it
//! at points, and compares with [`crate::spot::eval`] on the same term and the same
//! points: a lowering that dropped a `pow`'s guard or read `Sub` as subtraction would be a
//! second arithmetic, and a second arithmetic is how a search finds a solution the kernel
//! does not have.

use crate::kernel::Term;

/// One step of the flat form.
///
/// `Const` and `Load` push; `Add`, `Mul`, `Sub` and `Pow` take two and push one; `Neg` and
/// `Succ` take one and push one. The stack never grows past the expression's depth, and
/// nothing here carries a name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Const(i128),
    Load(u16),
    Add,
    Mul,
    Sub,
    Pow,
    Neg,
    Succ,
}

/// A term as ops, or `None` when the term is not arithmetic.
///
/// The refusals are the ones [`crate::spot::eval`] makes, made once instead of at every
/// point: a binder has no number, a name that is not `zero` has none either, and an
/// application of anything but `add`, `mul` and `pow` is not arithmetic this reads. A
/// variable that is not in `vars` is refused here rather than at evaluation time, because
/// a search that discovers at point ten thousand that a name was never bound has already
/// spent the search.
pub fn lower(term: &Term, vars: &[&str]) -> Option<Vec<Op>> {
    let mut out = Vec::new();
    lower_into(term, vars, &mut out)?;
    Some(out)
}

fn lower_into(term: &Term, vars: &[&str], out: &mut Vec<Op>) -> Option<()> {
    match term {
        Term::Lit(n) => out.push(Op::Const(*n as i128)),
        Term::Var(name) => {
            let at = vars.iter().position(|v| *v == name.as_str())?;
            out.push(Op::Load(u16::try_from(at).ok()?));
        }
        Term::Name(name) if name == "zero" => out.push(Op::Const(0)),
        Term::Succ(inner) => {
            lower_into(inner, vars, out)?;
            out.push(Op::Succ);
        }
        Term::Neg(inner) => {
            lower_into(inner, vars, out)?;
            out.push(Op::Neg);
        }
        Term::Sub(a, b) => {
            lower_into(a, vars, out)?;
            lower_into(b, vars, out)?;
            out.push(Op::Sub);
        }
        Term::Lam(..) => return None,
        Term::App(head, args) => {
            let Term::Name(name) = head.as_ref() else {
                return None;
            };
            match (name.as_str(), args.as_slice()) {
                ("add", [a, b]) => {
                    lower_into(a, vars, out)?;
                    lower_into(b, vars, out)?;
                    out.push(Op::Add);
                }
                ("mul", [a, b]) => {
                    lower_into(a, vars, out)?;
                    lower_into(b, vars, out)?;
                    out.push(Op::Mul);
                }
                ("pow", [a, b]) => {
                    lower_into(a, vars, out)?;
                    lower_into(b, vars, out)?;
                    out.push(Op::Pow);
                }
                _ => return None,
            }
        }
        Term::Name(_) => return None,
    }
    Some(())
}

/// The deepest stack a lowered term needs.
///
/// A lowered term is a post-order walk of a tree, so the stack holds one value per level of
/// that tree and never more. The deepest the library asks for is eight, over 552 lowered
/// sides, which is what `the_librarys_equations_fit_the_stack` reads out of `library.proofs`;
/// sixty-four is eight times that, and a row of `i128`s of it is one kilobyte on the stack,
/// which is a frame this loop can have and a heap allocation per call is not.
pub const MAX_DEPTH: usize = 64;

/// The value of a lowered term at a point, or `None` where the arithmetic leaves the numbers.
///
/// This is the loop the search runs. It holds no name and compares no string: an opcode is
/// matched and done, and the stack is an array on this frame rather than a `Vec`, so a call
/// allocates nothing. A term that nests deeper than `MAX_DEPTH` has no value here, which is
/// the same answer the arithmetic gives for a term that leaves the numbers.
pub fn run(ops: &[Op], point: &[i128]) -> Option<i128> {
    let mut stack = [0i128; MAX_DEPTH];
    let mut depth = 0usize;    for op in ops {
        match *op {
            Op::Const(n) => {
                *stack.get_mut(depth)? = n;
                depth += 1;
            }
            Op::Load(slot) => {
                *stack.get_mut(depth)? = *point.get(slot as usize)?;
                depth += 1;
            }
            Op::Succ => {
                let a = stack.get_mut(depth.checked_sub(1)?)?;
                *a += 1;
            }
            Op::Neg => {
                let a = stack.get_mut(depth.checked_sub(1)?)?;
                *a = -*a;
            }
            Op::Add => {
                depth = depth.checked_sub(1)?;
                let b = stack[depth];
                let a = stack.get_mut(depth.checked_sub(1)?)?;
                *a += b;
            }
            Op::Mul => {
                depth = depth.checked_sub(1)?;
                let b = stack[depth];
                let a = stack.get_mut(depth.checked_sub(1)?)?;
                *a = (*a).checked_mul(b)?;
            }
            // Truncated at zero, which is what the kernel's reduction says a difference is.
            Op::Sub => {
                depth = depth.checked_sub(1)?;
                let b = stack[depth];
                let a = stack.get_mut(depth.checked_sub(1)?)?;
                *a = (*a - b).max(0);
            }
            Op::Pow => {
                depth = depth.checked_sub(1)?;
                let exponent = stack[depth];
                if !(0..=64).contains(&exponent) {
                    return None;
                }
                let a = stack.get_mut(depth.checked_sub(1)?)?;
                let mut out: i128 = 1;
                for _ in 0..exponent {
                    out = out.checked_mul(*a)?;
                }
                *a = out;
            }
        }
    }
    stack.get(depth.checked_sub(1)?).copied()
}


/// A flat form as Rust source: a pure function, one `let` a step.
///
/// The loop in [`run`] reads an opcode and does it; this writes the same steps out as code, so
/// that a term the kernel has a proof about can be a function the compiler sees. What comes
/// back is a function of `p: &[i128; N]`, where `N` is one past the highest slot the ops load,
/// and it allocates nothing and holds no stack machine: every push becomes a named value and
/// every op becomes the expression that names it.
///
/// The eight opcodes, one line each:
///
/// | op | what it becomes |
/// |---|---|
/// | `Const(n)` | `let tK: i128 = n;` |
/// | `Load(slot)` | `let tK: i128 = p[slot];` |
/// | `Succ` | `let tK: i128 = tA + 1;` |
/// | `Neg` | `let tK: i128 = -tA;` |
/// | `Add` | `let tK: i128 = tA + tB;` |
/// | `Mul` | `let tK: i128 = tA * tB;` |
/// | `Sub` | `let tK: i128 = (tA - tB).max(0);` |
/// | `Pow` | `let tK: i128 = tA.pow(tB as u32);` |
///
/// `Sub` keeps the kernel's truncation at zero, because that is what the kernel's reduction
/// says a difference is. `Mul` and `Pow` are the plain operators: [`run`] answers `None` where
/// the arithmetic leaves the numbers, and a function has no `None` to answer, so the generated
/// code carries the assumption that the values stay in range - which for an equation over a
/// domain the search walks is the domain's job to keep, and is written at the top of the
/// output.
pub fn emit(ops: &[Op]) -> String {
    let slots = ops
        .iter()
        .filter_map(|op| match op {
            Op::Load(slot) => Some(*slot as usize + 1),
            _ => None,
        })
        .max()
        .unwrap_or(0);
    let mut out = String::new();
    out.push_str("// Generated by `burhan --bin emit_ops` from a library equation.\n");
    out.push_str("// Arithmetic is `i128` and unchecked: the equation's domain keeps it in range.\n");
    out.push_str(&format!("pub fn f(p: &[i128; {}]) -> i128 {{\n", slots));
    let mut names: Vec<String> = Vec::new();
    let mut next = 0usize;
    let fresh = |next: &mut usize| {
        let name = format!("t{}", *next);
        *next += 1;
        name
    };
    for op in ops {
        match *op {
            Op::Const(n) => {
                let name = fresh(&mut next);
                out.push_str(&format!("    let {name}: i128 = {n};\n"));
                names.push(name);
            }
            Op::Load(slot) => {
                let name = fresh(&mut next);
                out.push_str(&format!("    let {name}: i128 = p[{slot}];\n"));
                names.push(name);
            }
            Op::Succ | Op::Neg => {
                let a = names.pop().expect("a value for a unary op");
                let name = fresh(&mut next);
                let body = match *op {
                    Op::Succ => format!("{a} + 1"),
                    _ => format!("-{a}"),
                };
                out.push_str(&format!("    let {name}: i128 = {body};\n"));
                names.push(name);
            }
            Op::Add | Op::Mul | Op::Sub | Op::Pow => {
                let b = names.pop().expect("a right value for a binary op");
                let a = names.pop().expect("a left value for a binary op");
                let name = fresh(&mut next);
                let body = match *op {
                    Op::Add => format!("{a} + {b}"),
                    Op::Mul => format!("{a} * {b}"),
                    Op::Sub => format!("({a} - {b}).max(0)"),
                    _ => format!("{a}.pow({b} as u32)"),
                };
                out.push_str(&format!("    let {name}: i128 = {body};\n"));
                names.push(name);
            }
        }
    }
    out.push_str(&format!("    {}\n}}\n", names.pop().expect("a value to return")));
    out
}
