use burhan::data::{Case, Ctor, Env, Fn, Signature, Ty};
use burhan::kernel::{self, convert, Expr, Prop, Thm};
use burhan::peano;

fn sym(name: &str, args: Vec<Expr>) -> Expr { Expr::Sym(name.to_string(), args) }
fn chain(ts: &[Thm]) -> Result<Thm, kernel::Error> {
    let mut acc = ts[0].clone();
    for t in &ts[1..] { acc = kernel::trans(&acc, t)?; }
    Ok(acc)
}

fn env() -> Env {
    let mut env = Env::new();
    env.declare(Signature {
        name: "Poly".into(), params: vec![],
        ctors: vec![
            Ctor { name: "pnil".into(), args: vec![] },
            Ctor { name: "pcons".into(), args: vec![Ty::Nat, Ty::SelfType] },
        ],
    }).expect("Poly");
    env.define(Fn { name: "plen".into(), params: vec![], ind: "Poly".into(), cases: vec![
        Case { ctor: "pnil".into(), binders: vec![], body: Expr::lit(0) },
        Case { ctor: "pcons".into(), binders: vec!["y".into(), "ys".into()],
               body: Expr::Succ(Box::new(sym("plen", vec![Expr::var("ys")]))) },
    ]}).expect("plen");
    env.define(Fn { name: "append".into(), params: vec!["a".into()], ind: "Poly".into(), cases: vec![
        Case { ctor: "pnil".into(), binders: vec![], body: Expr::var("a") },
        Case { ctor: "pcons".into(), binders: vec!["y".into(), "ys".into()],
               body: sym("pcons", vec![Expr::var("y"),
                    sym("append", vec![Expr::var("a"), Expr::var("ys")])]) },
    ]}).expect("append");
    env
}

fn main() -> Result<(), kernel::Error> {
    let env = env();
    let b = Expr::var("b");
    let plen = |x: Expr| sym("plen", vec![x]);
    let app = |x: Expr, y: Expr| sym("append", vec![x, y]);
    let nil = || sym("pnil", vec![]);
    let motive = |xs: Expr| Prop::Eq(plen(app(b.clone(), xs.clone())), plen(b.clone()) + plen(xs));

    let at_nil = {
        let lhs = plen(app(b.clone(), nil()));
        let to_b = convert(&env, &lhs, &plen(b.clone()))?;
        let rhs = plen(b.clone()) + plen(nil());
        let from = convert(&env, &rhs, &(plen(b.clone()) + Expr::lit(0)))?;
        let za = peano::add_zero_at(&plen(b.clone()))?;
        chain(&[to_b, kernel::sym(&za)?, kernel::sym(&from)?])?
    };

    let at_cons = {
        let (y, ys) = (Expr::var("y"), Expr::var("ys"));
        let ih_p = motive(ys.clone());
        let ih = kernel::assume(ih_p.clone())?;
        let lhs = plen(app(b.clone(), sym("pcons", vec![y.clone(), ys.clone()])));
        let inner = plen(app(b.clone(), ys.clone()));
        let to_s = convert(&env, &lhs, &Expr::Succ(Box::new(inner.clone())))?;
        let step = kernel::succ_congr(&ih)?;
        let rhs = plen(b.clone()) + plen(sym("pcons", vec![y.clone(), ys.clone()]));
        let from = convert(&env, &rhs, &(plen(b.clone()) + Expr::Succ(Box::new(plen(ys.clone())))))?;
        let asx = peano::add_succ_at(&plen(b.clone()), &plen(ys.clone()))?;
        let body = chain(&[to_s, step, kernel::sym(&asx)?, kernel::sym(&from)?])?;
        body
    };

    let t = kernel::induction_on(&env, "Poly", "xs", &motive(Expr::var("xs")),
        &[(&[], &at_nil), (&["y", "ys"], &at_cons)])?;
    println!("plen_append steps {}", t.steps());
    Ok(())
}
