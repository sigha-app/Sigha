//! Three elements and a multiplication table.
//!
//! This is not a group and nothing here says it is: it is a declared type with
//! three constructors and three folds that read a nine-entry table, one fold per
//! left operand. A fold cannot split on a second argument (the burhan README's
//! sixth trap), so the table is three folds of three cases each rather than one
//! fold of nine.
//!
//! What it is for: a sign that takes three values. The theorem it serves needs two
//! things from the table and nothing else - that `g*g` and `g2*g2` are not `e`, and
//! that the three constructors are different. No associativity, no identity, no
//! inverses: those would be a claim about a group, and the argument does not use
//! them.

use crate::data::{Case, Ctor, Env, Fn, Signature};
use crate::kernel::{Error, Term, Prop, Thm, Side};
use crate::recorder::subst_eq;
use crate::recorder::{all_elim, assume, convert, false_elim, imp_elim, imp_intro, lit_ne, refl, sym, trans};
use crate::recorder::nat_env;

pub const C3: &str = "C3";
pub const CE: &str = "c3_e";
pub const CG: &str = "c3_g";
pub const CG2: &str = "c3_g2";
pub const MUL_E: &str = "c3_mul_e";
pub const MUL_G: &str = "c3_mul_g";
pub const MUL_G2: &str = "c3_mul_g2";
pub const CODE: &str = "c3_code";

fn at(name: &str, t: &Term) -> Term {
    Term::sym(name.into(), vec![t.clone()])
}

fn ctor(name: &str) -> Ctor {
    Ctor {
        name: name.into(),
        args: vec![],
    }
}

fn term(name: &str) -> Term {
    Term::sym(name.into(), vec![])
}

fn table(empty: Term, one: Term, two: Term) -> Vec<Case> {
    vec![
        Case {
            depth: 0,
            ctor: CE.into(),
            binders: vec![],
            body: empty,
        },
        Case {
            depth: 0,
            ctor: CG.into(),
            binders: vec![],
            body: one,
        },
        Case {
            depth: 0,
            ctor: CG2.into(),
            binders: vec![],
            body: two,
        },
    ]
}

fn define(env: &mut Env, name: &str, cases: Vec<Case>) -> Result<(), Error> {
    env.define(Fn {
        name: name.into(),
        params: vec![],
        ind: C3.into(),
        cases,
    })
    .map_err(|_| Error::Shape("c3: fold definition failed"))
}

/// The type, its nine-entry table, and the code that tells the three elements
/// apart.
///
/// `c3_mul_e`, `c3_mul_g` and `c3_mul_g2` are the table read by its left operand:
/// `c3_mul_g(x)` is `g * x`, so the three folds together are the whole table.
/// `c3_code` is `0`, `1`, `2` at `e`, `g`, `g2`, which is what makes two different
/// constructors two different values: a declared type has no discrimination rule of
/// its own, and a fold to `Nat` plus `lit_ne` is how this tree gets one.
pub fn c3_environment() -> Result<Env, Error> {
    let mut env = Env::new();
    env.declare(Signature {
        name: C3.into(),
        params: vec![],
        ctors: vec![ctor(CE), ctor(CG), ctor(CG2)],
    })
    .map_err(|_| Error::Shape("c3: the type declaration failed"))?;
    define(&mut env, MUL_E, table(term(CE), term(CG), term(CG2)))?;
    define(&mut env, MUL_G, table(term(CG), term(CG2), term(CE)))?;
    define(&mut env, MUL_G2, table(term(CG2), term(CE), term(CG)))?;
    define(
        &mut env,
        CODE,
        table(Term::lit(0), Term::lit(1), Term::lit(2)),
    )?;
    Ok(env)
}

/// `c3_code(left) = c3_code(right)  |-  False`, for two constructors whose codes
/// differ: a declared type's constructors are different, and the fold is what says
/// so.
fn distinct(env: &Env, left: &Term, right: &Term, left_code: u128, right_code: u128) -> Result<Thm, Error> {
    let hyp = Prop::Eq(left.clone(), right.clone());
    let h = assume(nat_env(), hyp.clone())?;
    let start = refl(nat_env(), &at(CODE, left))?; // code(left) = code(left)
    let moved = subst_eq(nat_env(), env, &h, &start, Side::Left)?; // code(left) = code(right)
    let here = convert(env, &at(CODE, left), &Term::lit(left_code))?; // code(left) = left_code
    let there = convert(env, &at(CODE, right), &Term::lit(right_code))?; // code(right) = right_code
    // `subst_eq` rewrites the equation's left side, so `moved` reads
    // `code(right) = code(left)` and is reversed before it is used.
    let same = trans(nat_env(), &sym(nat_env(), &here)?, &trans(nat_env(), &sym(nat_env(), &moved)?, &there)?)?; // left_code = right_code
    let no = lit_ne(&same)?;
    imp_intro(nat_env(), &hyp, &no)
}

/// `Eq(c3_g, c3_e)  |-  False`: the three constructors are different.
pub fn c3_g_is_not_e() -> Result<Thm, Error> {
    let env = c3_environment()?;
    distinct(&env, &term(CG), &term(CE), 1, 0)
}

/// `Eq(c3_g2, c3_e)  |-  False`.
pub fn c3_g2_is_not_e() -> Result<Thm, Error> {
    let env = c3_environment()?;
    distinct(&env, &term(CG2), &term(CE), 2, 0)
}

/// `Eq(c3_g, c3_g2)  |-  False`.
pub fn c3_g_is_not_g2() -> Result<Thm, Error> {
    let env = c3_environment()?;
    distinct(&env, &term(CG), &term(CG2), 1, 2)
}

/// `c3_mul_g(c3_g) = c3_g2`: the table's entry for `g * g`.
pub fn c3_g_times_g() -> Result<(Env, Thm), Error> {
    let env = c3_environment()?;
    let t = convert(&env, &at(MUL_G, &term(CG)), &term(CG2))?;
    Ok((env, t))
}

/// `c3_mul_g2(c3_g2) = c3_g`: the table's entry for `g2 * g2`.
pub fn c3_g2_times_g2() -> Result<(Env, Thm), Error> {
    let env = c3_environment()?;
    let t = convert(&env, &at(MUL_G2, &term(CG2)), &term(CG))?;
    Ok((env, t))
}

/// `Eq(c3_mul_g(c3_g), c3_e)  |-  Eq(c3_g, c3_e)`: if `g`'s square were the
/// identity, `g` would be the identity.
///
/// The premise is false: the table says `g * g` is `g2`, and `g2` is not `e`, so
/// the implication holds by `false_elim` and says nothing about `g`. That is the
/// shape the sign argument uses: an element whose square is the identity is the
/// identity, and here there is no such element besides `e` itself.
pub fn c3_square_of_g_is_one() -> Result<Thm, Error> {
    let env = c3_environment()?;
    let hyp = Prop::Eq(at(MUL_G, &term(CG)), term(CE));
    let h = assume(nat_env(), hyp.clone())?;
    let squared = convert(&env, &at(MUL_G, &term(CG)), &term(CG2))?; // g*g = g2
    let premise = trans(nat_env(), &sym(nat_env(), &squared)?, &h)?; // g2 = e
    let no = c3_g2_is_not_e()?; // g2 = e -> False
    let absurd = imp_elim(nat_env(), &no, &premise)?;
    let goal = false_elim(nat_env(), &absurd, &Prop::Eq(term(CG), term(CE)))?;
    imp_intro(nat_env(), &hyp, &goal)
}

/// `Eq(c3_mul_g2(c3_g2), c3_e)  |-  Eq(c3_g2, c3_e)`: the same for `g2`.
pub fn c3_square_of_g2_is_one() -> Result<Thm, Error> {
    let env = c3_environment()?;
    let hyp = Prop::Eq(at(MUL_G2, &term(CG2)), term(CE));
    let h = assume(nat_env(), hyp.clone())?;
    let squared = convert(&env, &at(MUL_G2, &term(CG2)), &term(CG))?; // g2*g2 = g
    let premise = trans(nat_env(), &sym(nat_env(), &squared)?, &h)?; // g = e
    let no = c3_g_is_not_e()?; // g = e -> False
    let absurd = imp_elim(nat_env(), &no, &premise)?;
    let goal = false_elim(nat_env(), &absurd, &Prop::Eq(term(CG2), term(CE)))?;
    imp_intro(nat_env(), &hyp, &goal)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_table_and_the_three_elements() {
        let (_, gg) = c3_g_times_g().expect("the table has g*g");
        let (_, g2g2) = c3_g2_times_g2().expect("the table has g2*g2");
        assert!(gg.hyps().is_empty(), "a table entry carries nothing");
        assert!(g2g2.hyps().is_empty(), "a table entry carries nothing");
        println!("g*g {}", crate::peano::show(gg.concl()));
        println!("g2*g2 {}", crate::peano::show(g2g2.concl()));
        for (name, t) in [
            ("g != e", c3_g_is_not_e()),
            ("g2 != e", c3_g2_is_not_e()),
            ("g != g2", c3_g_is_not_g2()),
        ] {
            let t = t.expect("the constructors are different");
            assert!(t.hyps().is_empty(), "{name} is an implication, so its hypothesis is discharged");
            println!("{name} kernel_steps={} {}", t.steps(), crate::peano::show(t.concl()));
        }
        for (name, t) in [
            ("square of g", c3_square_of_g_is_one()),
            ("square of g2", c3_square_of_g2_is_one()),
        ] {
            let t = t.expect("the square lemma builds");
            assert!(t.hyps().is_empty(), "{name} is an implication, so its hypothesis is discharged");
            println!("{name} kernel_steps={} {}", t.steps(), crate::peano::show(t.concl()));
        }
    }
}

// ---------------------------------------------------------------------------
// The demo: a multiplicative sign to three values, on the units of `Z/7`.
//
// The general statement - any multiplicative map from a field's nonzero elements to
// a three-element group sends `-1` to the identity, so `1 + (-1)` would be positive
// - is not writable in this kernel: `All` binds naturals only, so there is no
// variable for a map and none for a predicate, and a definition has to be a fold
// over a declared type, which the kernel's `Nat` is not (it is a type, not a
// declaration with constructors in the environment).
//
// The case below is the same argument at a field small enough to write down. `Z/7`
// has seven elements; `R7` is the residues and `C4` is `{e, g, g2, none}`, where
// `none` is the class of zero. `phi(n)` is the class of `n` modulo seven read as an
// exponent modulo three: `1` and `6 = 3^3` are `e`, and `7` is `none`. Closure of
// the positive class under addition is a hypothesis and not a definition, which is
// what keeps the contradiction from being assumed.
//
// The naturals here are a declared type `SignNat` with `sn_zero` and `sn_succ`,
// because a fold needs a declaration with constructors behind it.

pub const R7: &str = "R7";
pub const C4: &str = "C4";
pub const CE4: &str = "c4_e";
pub const CG4: &str = "c4_g";
pub const CG24: &str = "c4_g2";
pub const CNONE: &str = "c4_none";
pub const SIGN_NAT: &str = "SignNat";
pub const SN_ZERO: &str = "sn_zero";
pub const SN_SUCC: &str = "sn_succ";
pub const SN_ADD: &str = "sn_add";
pub const INC: &str = "r7_inc";
pub const REM7: &str = "r7_of";
pub const CLS: &str = "c4_of";
pub const C4_CODE: &str = "c4_code";

fn residue(i: usize) -> Term {
    Term::sym(format!("r7_{i}"), vec![])
}

/// `n` as a successor tower over `sn_zero`.
fn sn(n: usize) -> Term {
    let mut t = term(SN_ZERO);
    for _ in 0..n {
        t = Term::sym(SN_SUCC.into(), vec![t]);
    }
    t
}

fn plain_case(ctor: &str, body: Term) -> Case {
    Case {
            depth: 0,
        ctor: ctor.into(),
        binders: vec![],
        body,
    }
}

/// The residues, the four classes, and the folds that read a natural's class.
///
/// `r7_of` walks the residues one step at a time, `r7_inc` is the seven-entry step,
/// and `c4_of` reads a residue as a class: together they are
/// `phi(n) = c4_of(r7_of(n))`. `sn_add(y, n)` is `y + n`, recursing on the second
/// argument's constructors with the first held as the fold's parameter.
pub fn sign_environment() -> Result<Env, Error> {
    let mut env = c3_environment()?;
    env.declare(Signature {
        name: SIGN_NAT.into(),
        params: vec![],
        ctors: vec![
            ctor(SN_ZERO),
            Ctor {
                name: SN_SUCC.into(),
                args: vec![crate::data::Ty::SelfType],
            },
        ],
    })
    .map_err(|_| Error::Shape("sign: the natural declaration failed"))?;
    env.declare(Signature {
        name: R7.into(),
        params: vec![],
        ctors: (0..7).map(|i| ctor(&format!("r7_{i}"))).collect(),
    })
    .map_err(|_| Error::Shape("sign: the residue declaration failed"))?;
    env.declare(Signature {
        name: C4.into(),
        params: vec![],
        ctors: vec![ctor(CE4), ctor(CG4), ctor(CG24), ctor(CNONE)],
    })
    .map_err(|_| Error::Shape("sign: the class declaration failed"))?;
    env.define(Fn {
        name: SN_ADD.into(),
        params: vec!["y".into()],
        ind: SIGN_NAT.into(),
        cases: vec![
            plain_case(SN_ZERO, Term::var("y")),
            Case {
            depth: 0,
                ctor: SN_SUCC.into(),
                binders: vec!["x".into()],
                body: Term::sym(SN_SUCC.into(), vec![Term::sym(SN_ADD.into(), vec![Term::var("y"), Term::var("x")])]),
            },
        ],
    })
    .map_err(|_| Error::Shape("sign: the addition fold failed"))?;
    env.define(Fn {
        name: INC.into(),
        params: vec![],
        ind: R7.into(),
        cases: (0..7)
            .map(|i| plain_case(&format!("r7_{i}"), residue((i + 1) % 7)))
            .collect(),
    })
    .map_err(|_| Error::Shape("sign: the step definition failed"))?;
    env.define(Fn {
        name: REM7.into(),
        params: vec![],
        ind: SIGN_NAT.into(),
        cases: vec![
            plain_case(SN_ZERO, residue(0)),
            Case {
            depth: 0,
                ctor: SN_SUCC.into(),
                binders: vec!["n".into()],
                body: at(INC, &at(REM7, &Term::var("n"))),
            },
        ],
    })
    .map_err(|_| Error::Shape("sign: the residue fold failed"))?;
    env.define(Fn {
        name: CLS.into(),
        params: vec![],
        ind: R7.into(),
        cases: vec![
            plain_case("r7_0", term(CNONE)),
            plain_case("r7_1", term(CE4)),
            plain_case("r7_2", term(CG24)),
            plain_case("r7_3", term(CG4)),
            plain_case("r7_4", term(CG4)),
            plain_case("r7_5", term(CG24)),
            plain_case("r7_6", term(CE4)),
        ],
    })
    .map_err(|_| Error::Shape("sign: the class fold failed"))?;
    env.define(Fn {
        name: C4_CODE.into(),
        params: vec![],
        ind: C4.into(),
        cases: vec![
            plain_case(CE4, Term::lit(0)),
            plain_case(CG4, Term::lit(1)),
            plain_case(CG24, Term::lit(2)),
            plain_case(CNONE, Term::lit(3)),
        ],
    })
    .map_err(|_| Error::Shape("sign: the class code fold failed"))?;
    Ok(env)
}

/// `phi(n)`: the class of `n` in `Z/7`, as an exponent modulo three.
pub fn phi(n: &Term) -> Term {
    at(CLS, &at(REM7, n))
}

/// `Eq(class, c4_none)  |-  False` for a class whose code is not `none`'s.
fn not_none(env: &Env, class: &Term, code: u128) -> Result<Thm, Error> {
    let hyp = Prop::Eq(class.clone(), term(CNONE));
    let h = assume(nat_env(), hyp.clone())?;
    let start = refl(nat_env(), &at(C4_CODE, class))?;
    let moved = subst_eq(nat_env(), env, &h, &start, Side::Left)?;
    let here = convert(env, &at(C4_CODE, class), &Term::lit(code))?;
    let there = convert(env, &at(C4_CODE, &term(CNONE)), &Term::lit(3))?;
    let same = trans(nat_env(), &sym(nat_env(), &here)?, &trans(nat_env(), &sym(nat_env(), &moved)?, &there)?)?;
    let no = lit_ne(&same)?;
    imp_intro(nat_env(), &hyp, &no)
}

/// The closure the argument assumes, written out: `phi(x) = e` and `phi(y) = e`
/// give `phi(x + y) = e`.
///
/// This is a hypothesis and not a definition. Defining the positive class as the
/// preimage of `e` would make closure something to prove about one particular map;
/// assuming it says the argument is about any map whose positive class behaves that
/// way, and that is what the sign claim is.
pub fn positive_is_closed_under_addition() -> Prop {
    let (x, y) = (Term::var("sx"), Term::var("sy"));
    let e = term(CE4);
    let implies = |a: Prop, b: Prop| Prop::Imp(Box::new(a), Box::new(b));
    Prop::All(
        "sx".into(),
        Box::new(Prop::All(
            "sy".into(),
            Box::new(implies(
                Prop::Eq(phi(&x), e.clone()),
                implies(
                    Prop::Eq(phi(&y), e.clone()),
                    Prop::Eq(
                        phi(&Term::sym(SN_ADD.into(), vec![x.clone(), y.clone()])),
                        e,
                    ),
                ),
            )),
        )),
    )
}

/// `positive_is_closed_under_addition()  |-  False`.
///
/// `1` and `6` are both positive: `phi(1)` and `phi(6)` are `e` by the table, since
/// `1` and `6 = 3^3` are both cubes in `Z/7`. Closure then makes `1 + 6 = 7`
/// positive, and `7` is zero modulo seven, whose class is `none`. The class of a
/// number is one value, so `e` and `none` are equal, and the four classes are four
/// different values: the two steps meet in the kernel and the assumption is
/// refuted.
pub fn the_sign_cannot_be_closed() -> Result<Thm, Error> {
    let env = sign_environment()?;
    let hyp = positive_is_closed_under_addition();
    let h = assume(nat_env(), hyp.clone())?;
    let (one, six, seven) = (sn(1), sn(6), sn(7));
    let sum = Term::sym(SN_ADD.into(), vec![one.clone(), six.clone()]);
    let instantiated = all_elim(nat_env(), &all_elim(nat_env(), &h, &one)?, &six)?;
    let phi_one = convert(&env, &phi(&one), &term(CE4))?; // phi(1) = e
    let phi_six = convert(&env, &phi(&six), &term(CE4))?; // phi(6) = e
    let closed = imp_elim(nat_env(), &imp_elim(nat_env(), &instantiated, &phi_one)?, &phi_six)?; // phi(1+6) = e
    // `1 + 6` and `7` reduce to the same residue, so they have the same class:
    // `convert` reads both sides to one term, and no substitution is needed.
    let bridge = convert(&env, &phi(&sum), &phi(&seven))?; // phi(1+6) = phi(7)
    let at_seven = trans(nat_env(), &sym(nat_env(), &bridge)?, &closed)?; // phi(7) = e
    let at_none = convert(&env, &phi(&seven), &term(CNONE))?; // phi(7) = none
    let same = trans(nat_env(), &sym(nat_env(), &at_none)?, &at_seven)?; // none = e
    let no = not_none(&env, &term(CE4), 0)?; // e = none -> False
    let absurd = imp_elim(nat_env(), &no, &sym(nat_env(), &same)?)?;
    imp_intro(nat_env(), &hyp, &absurd)
}

#[cfg(test)]
mod sign_tests {
    use super::*;

    #[test]
    fn the_sign_is_refuted_by_the_table() {
        let t = the_sign_cannot_be_closed().expect("the assumption is refuted");
        assert!(t.hyps().is_empty(), "the assumption is discharged into the statement");
        println!("refuted {}", crate::peano::show(t.concl()));
        println!("refuted kernel_steps={}", t.steps());
    }
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the three-element group";

/// The theorems this module proves, in the order they are built.
///
/// the three-element group and the sign it cannot carry. This list did not exist until 15 December 2026: the
/// module proved its theorems and no index saw them, so every count the tree
/// quoted was short of it.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("c3_g_is_not_e", c3_g_is_not_e()?),
        ("c3_g2_is_not_e", c3_g2_is_not_e()?),
        ("c3_g_is_not_g2", c3_g_is_not_g2()?),
    ])
}
