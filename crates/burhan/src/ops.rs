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

/// The value of a lowered term at a point, or `None` where the arithmetic leaves the numbers.
///
/// This is the loop the search runs. It holds no name and compares no string: an opcode is
/// matched and done, and the stack is a fixed slice of the caller's.
pub fn run(ops: &[Op], point: &[i128]) -> Option<i128> {
    let mut stack: Vec<i128> = Vec::with_capacity(ops.len().min(64));
    for op in ops {
        match *op {
            Op::Const(n) => stack.push(n),
            Op::Load(slot) => stack.push(*point.get(slot as usize)?),
            Op::Succ => {
                let a = stack.pop()?;
                stack.push(a + 1);
            }
            Op::Neg => {
                let a = stack.pop()?;
                stack.push(-a);
            }
            Op::Add => {
                let b = stack.pop()?;
                let a = stack.pop()?;
                stack.push(a + b);
            }
            Op::Mul => {
                let b = stack.pop()?;
                let a = stack.pop()?;
                stack.push(a.checked_mul(b)?);
            }
            // Truncated at zero, which is what the kernel's reduction says a difference is.
            Op::Sub => {
                let b = stack.pop()?;
                let a = stack.pop()?;
                stack.push((a - b).max(0));
            }
            Op::Pow => {
                let exponent = stack.pop()?;
                let base = stack.pop()?;
                if !(0..=64).contains(&exponent) {
                    return None;
                }
                let mut out: i128 = 1;
                for _ in 0..exponent {
                    out = out.checked_mul(base)?;
                }
                stack.push(out);
            }
        }
    }
    stack.pop()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::Term;

    fn vars() -> [&'static str; 3] {
        ["a", "b", "c"]
    }

    /// The same term through both readers, at every point of a small grid: the lowering is
    /// only worth having if it is the same arithmetic, and this is the test that says so.
    #[test]
    fn the_flat_form_agrees_with_the_tree() {
        let v = Term::var;
        let add = |x, y| Term::call("add", vec![x, y]);
        let mul = |x, y| Term::call("mul", vec![x, y]);
        let terms = vec![
            v("a"),
            add(v("a"), v("b")),
            mul(add(v("a"), v("b")), v("c")),
            Term::call("pow", vec![add(v("a"), Term::lit(1)), Term::lit(3)]),
            Term::Sub(Box::new(v("a")), Box::new(v("b"))),
            Term::Neg(Box::new(v("c"))),
            Term::Succ(Box::new(v("a"))),
            mul(v("a"), add(v("b"), Term::lit(2))),
        ];
        let names = vars();
        for term in terms {
            let ops = lower(&term, &names).expect("arithmetic");
            for a in 0..=4i128 {
                for b in 0..=4i128 {
                    for c in 0..=2i128 {
                        let point = [a, b, c];
                        assert_eq!(
                            run(&ops, &point),
                            crate::spot::eval(&term, &point, &names),
                            "the two readers disagree at {:?}",
                            point
                        );
                    }
                }
            }
        }
    }

    /// A name that is not arithmetic is refused by the lowering, not by the loop.
    #[test]
    fn a_name_the_lowering_cannot_read_is_refused_before_the_loop() {
        let term = Term::call("gcd", vec![Term::var("a"), Term::var("b")]);
        assert_eq!(lower(&term, &vars()), None);
        let free = Term::var("zzz");
        assert_eq!(lower(&free, &vars()), None);
    }

    /// `pow`'s exponent guard is the same in both readers: past sixty four the term has no
    /// value, and a loop that wrapped instead would report a solution that is not one.
    #[test]
    fn an_exponent_past_sixty_four_has_no_value() {
        let term = Term::call("pow", vec![Term::lit(2), Term::lit(65)]);
        let ops = lower(&term, &vars()).expect("arithmetic");
        assert_eq!(run(&ops, &[0, 0, 0]), None);
        assert_eq!(crate::spot::eval(&term, &[0, 0, 0], &vars()), None);
    }
}
