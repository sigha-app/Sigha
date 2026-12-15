//! Counting the triangles of a triangulation given as data.
//!
//! The polygon is a cycle of vertices and a triangulation is a list of steps,
//! each one gluing a triangle onto an edge that is on the boundary. The edge is
//! given as the prefix of the boundary before it, not as an index: an index is
//! not part of the data, and the kernel has no case on a natural inside a fold,
//! so an index would have had to be branched on and could not be.
//!
//! This module holds the list half. `plen(append(a, xs)) = plen(a) + plen(xs)`
//! is the lemma every step of the count runs through, and it is the first
//! theorem in this tree closed by `induction_on` outside the kernel's own tests.
//!
//! Two things that cost time and are not written anywhere else:
//!
//! * A fold may take a parameter, and the recursive call must leave it alone.
//!   `Env::define` accepts a call that changes it - `ins(x, i, xs)` with `i`
//!   becoming `pred(i)` defines - but a parameter that changes is not a
//!   structural descent, and `induction_on` then has nothing to induct on.
//! * The induction hypothesis has to be a *hypothesis of the case*, not an
//!   implication in front of it. `imp_intro` on the hypothesis is refused with
//!   "a premise is not the case it belongs to".

use crate::data::{Case, Ctor, Env, Fn, Signature, Ty};
use crate::kernel::{self, convert, Error, Expr, Prop, Thm};
use crate::peano;

/// The two constructors of a boundary, as `Sym` values.
fn sym(name: &str, args: Vec<Expr>) -> Expr {
    Expr::Sym(name.to_string(), args)
}

/// `Poly`: a boundary is a list of vertices, `pnil` or `pcons(vertex, rest)`.
pub fn poly_environment() -> Result<Env, Error> {
    let mut env = Env::new();
    env.declare(Signature {
        name: "Poly".to_string(),
        params: Vec::new(),
        ctors: vec![
            Ctor {
                name: "pnil".to_string(),
                args: Vec::new(),
            },
            Ctor {
                name: "pcons".to_string(),
                args: vec![Ty::Nat, Ty::SelfType],
            },
        ],
    })
    .map_err(|_| Error::Shape("triangulation: Poly did not declare"))?;
    env.define(Fn {
        name: "plen".to_string(),
        params: Vec::new(),
        ind: "Poly".to_string(),
        cases: vec![
            Case {
                ctor: "pnil".to_string(),
                binders: Vec::new(),
                body: Expr::lit(0),
            },
            Case {
                ctor: "pcons".to_string(),
                binders: vec!["y".to_string(), "ys".to_string()],
                body: Expr::Succ(Box::new(sym("plen", vec![Expr::var("ys")]))),
            },
        ],
    })
    .map_err(|_| Error::Shape("triangulation: plen did not define"))?;
    env.define(Fn {
        name: "append".to_string(),
        params: vec!["a".to_string()],
        ind: "Poly".to_string(),
        cases: vec![
            Case {
                ctor: "pnil".to_string(),
                binders: Vec::new(),
                body: Expr::var("a"),
            },
            Case {
                ctor: "pcons".to_string(),
                binders: vec!["y".to_string(), "ys".to_string()],
                body: sym(
                    "pcons",
                    vec![
                        Expr::var("y"),
                        sym("append", vec![Expr::var("a"), Expr::var("ys")]),
                    ],
                ),
            },
        ],
    })
    .map_err(|_| Error::Shape("triangulation: append did not define"))?;
    Ok(env)
}

/// `plen(append(a, xs)) = plen(a) + plen(xs)`, by induction on `xs`.
///
/// The base case is `plen(a) + 0 = plen(a)` and the step is
/// `S(plen(append(a, ys))) = S(plen(a) + plen(ys))` followed by
/// `plen(a) + S(plen(ys)) = S(plen(a) + plen(ys))`, which is `add_succ`.
pub fn plen_append(env: &Env) -> Result<Thm, Error> {
    let a = Expr::var("a");
    let plen = |x: Expr| sym("plen", vec![x]);
    let app = |x: Expr, y: Expr| sym("append", vec![x, y]);
    let nil = || sym("pnil", Vec::new());
    let motive = |xs: Expr| Prop::Eq(plen(app(a.clone(), xs.clone())), plen(a.clone()) + plen(xs));

    let at_nil = {
        let lhs = plen(app(a.clone(), nil()));
        let to_a = convert(env, &lhs, &plen(a.clone()))?;
        let rhs = plen(a.clone()) + plen(nil());
        let from = convert(env, &rhs, &(plen(a.clone()) + Expr::lit(0)))?;
        let zero = peano::add_zero_at(&plen(a.clone()))?;
        kernel::trans(&to_a, &kernel::trans(&kernel::sym(&zero)?, &kernel::sym(&from)?)?)?
    };

    let at_cons = {
        let (y, ys) = (Expr::var("y"), Expr::var("ys"));
        let ih_prop = motive(ys.clone());
        let ih = kernel::assume(ih_prop)?;
        let lhs = plen(app(a.clone(), sym("pcons", vec![y.clone(), ys.clone()])));
        let inner = plen(app(a.clone(), ys.clone()));
        let to_succ = convert(env, &lhs, &Expr::Succ(Box::new(inner.clone())))?;
        let step = kernel::succ_congr(&ih)?;
        let rhs = plen(a.clone()) + plen(sym("pcons", vec![y, ys.clone()]));
        let from = convert(
            env,
            &rhs,
            &(plen(a.clone()) + Expr::Succ(Box::new(plen(ys.clone())))),
        )?;
        let add_succ = peano::add_succ_at(&plen(a.clone()), &plen(ys))?;
        kernel::trans(
            &to_succ,
            &kernel::trans(&step, &kernel::trans(&kernel::sym(&add_succ)?, &kernel::sym(&from)?)?)?,
        )?
    };

    kernel::induction_on(
        env,
        "Poly",
        "xs",
        &motive(Expr::var("xs")),
        &[(&[], &at_nil), (&["y", "ys"], &at_cons)],
    )
}
