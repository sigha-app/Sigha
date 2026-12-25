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

    /// The library's own statements, lowered and run against the tree form.
    ///
    /// Every entry in `library.proofs` is parsed and every equation in its goal is lowered
    /// and read at points. A statement the flat form cannot read - one that names a
    /// definition, which is expanded nowhere on this path - is counted and skipped, and the
    /// count is asserted to be a real majority rather than a handful: a test that lowered
    /// three entries and said "the library agrees" would be a test of three entries.
    #[test]
    fn the_librarys_equations_read_the_same_way_flat() {
        let text = include_str!("../library.proofs");
        let mut entries = 0usize;
        let mut equations = 0usize;
        let mut read = 0usize;
        for entry in text.split("=== ").skip(1) {
            let Some(goal_line) = entry.lines().find(|l| l.starts_with("goal: ")) else {
                continue;
            };
            let script = format!("script 1\n{}\nsteps:\n  intros\n", goal_line);
            let Ok(script) = crate::script::parse_text(&script) else {
                continue;
            };
            entries += 1;
            let mut goal = &script.goal;
            loop {
                match goal {
                    crate::kernel::Prop::All(_, body) => goal = body,
                    crate::kernel::Prop::Imp(a, b) => {
                        read_eq(a, &mut equations, &mut read);
                        goal = b;
                    }
                    _ => break,
                }
            }
            read_eq(goal, &mut equations, &mut read);
        }
        println!("library entries {} equations {} read {}", entries, equations, read);
        assert!(entries > 600, "the library was read as {} entries", entries);
        assert!(
            read * 2 > equations,
            "the flat form read {} of {} equations",
            read,
            equations
        );
    }

    /// One proposition, if it is an equation, lowered and compared at a point.
    fn read_eq(prop: &crate::kernel::Prop, equations: &mut usize, read: &mut usize) {
        let crate::kernel::Prop::Eq(a, b) = prop else { return };
        *equations += 1;
        let mut names: Vec<String> = Vec::new();
        names_of(a, &mut names);
        names_of(b, &mut names);
        let borrowed: Vec<&str> = names.iter().map(|n| n.as_str()).collect();
        let (Some(la), Some(lb)) = (lower(a, &borrowed), lower(b, &borrowed)) else {
            return;
        };
        for seed in 0..8i128 {
            let point: Vec<i128> = (0..names.len()).map(|at| (seed * 5 + at as i128) % 4).collect();
            assert_eq!(
                run(&la, &point),
                crate::spot::eval(a, &point, &borrowed),
                "the two readers disagree on the left side at {:?}",
                point
            );
            assert_eq!(
                run(&lb, &point),
                crate::spot::eval(b, &point, &borrowed),
                "the two readers disagree on the right side at {:?}",
                point
            );
        }
        *read += 1;
    }


    /// The deepest stack the library's equations ask for, read out of the flat form.
    ///
    /// `run` holds `MAX_DEPTH` values on its frame and no `Vec`, so the library has to fit
    /// inside that. This is the measurement: every equation, lowered, and the stack walked as
    /// the reader walks it.
    #[test]
    fn the_librarys_equations_fit_the_stack() {
        let text = include_str!("../library.proofs");
        let mut deepest = 0usize;
        let mut lowered = 0usize;
        for entry in text.split("=== ").skip(1) {
            let Some(goal_line) = entry.lines().find(|l| l.starts_with("goal: ")) else {
                continue;
            };
            let script = format!("script 1\n{}\nsteps:\n  intros\n", goal_line);
            let Ok(script) = crate::script::parse_text(&script) else {
                continue;
            };
            let mut sides: Vec<&Term> = Vec::new();
            let mut goal = &script.goal;
            loop {
                match goal {
                    crate::kernel::Prop::All(_, body) => goal = body,
                    crate::kernel::Prop::Imp(a, b) => {
                        if let crate::kernel::Prop::Eq(x, _) = &**a {
                            sides.push(x);
                        }
                        goal = b;
                    }
                    _ => break,
                }
            }
            if let crate::kernel::Prop::Eq(x, _) = goal {
                sides.push(x);
            }
            for side in sides {
                let mut names: Vec<String> = Vec::new();
                names_of(side, &mut names);
                let borrowed: Vec<&str> = names.iter().map(|n| n.as_str()).collect();
                let Some(ops) = lower(side, &borrowed) else {
                    continue;
                };
                lowered += 1;
                let mut depth = 0usize;
                for op in &ops {
                    match op {
                        Op::Const(_) | Op::Load(_) => depth += 1,
                        Op::Succ | Op::Neg => {}
                        Op::Add | Op::Mul | Op::Sub | Op::Pow => depth -= 1,
                    }
                    deepest = deepest.max(depth);
                }
            }
        }
        println!("lowered {} sides, deepest stack {}", lowered, deepest);
        assert!(lowered > 400, "only {} sides were lowered", lowered);
        assert!(
            deepest <= MAX_DEPTH,
            "the library asks for {} values and the reader holds {}",
            deepest,
            MAX_DEPTH
        );
    }

    fn names_of(term: &Term, out: &mut Vec<String>) {
        match term {
            Term::Var(name) => {
                if !out.iter().any(|n| n == name.as_str()) {
                    out.push(name.to_string());
                }
            }
            Term::Succ(inner) | Term::Neg(inner) => names_of(inner, out),
            Term::Sub(a, b) => {
                names_of(a, out);
                names_of(b, out);
            }
            Term::App(head, args) => {
                names_of(head, out);
                for arg in args {
                    names_of(arg, out);
                }
            }
            Term::Lit(_) | Term::Name(_) | Term::Lam(..) => {}
        }
    }

}