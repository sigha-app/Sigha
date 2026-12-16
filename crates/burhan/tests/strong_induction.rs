//! Strong induction runs off the ordinary induction rule.
//!
//! The statement proved here is only `forall n. n = n`: what this file checks is
//! the shape the rule demands, not a mathematical corollary. `induction` reads
//! the step at `S(var)` with `var` the induction variable itself, refuses a step
//! stated as an implication, and refuses a step that does not carry `p` in its
//! hypotheses, so a step for strong induction has to assume `Q(__m)` and prove
//! `Q(S __m)` with `Q(__m)` still assumed. `peano::strong_induction` builds that
//! step from `Q(y) = forall k. k < y -> p[k]`, `le_succ_cases` and
//! `nothing_is_below_zero`; the numbers below are what it costs.
use burhan::kernel::{all_intro, and_elim_right, and_intro, assume, imp_intro, refl, Expr, Prop};

fn lt(x: &Expr, y: &Expr) -> Prop {
    Prop::Exists(
        "i".to_string(),
        Box::new(Prop::Eq(
            Expr::Succ(Box::new(x.clone())) + Expr::var("i"),
            y.clone(),
        )),
    )
}

#[test]
fn strong_induction_gives_forall_n_n_eq_n() {
    let n = Expr::var("n");
    let k = Expr::var("k");
    let p = Prop::Eq(n.clone(), n.clone());
    let premise = Prop::All(
        "k".to_string(),
        Box::new(Prop::Imp(
            Box::new(lt(&k, &n)),
            Box::new(Prop::Eq(k.clone(), k.clone())),
        )),
    );
    let step = {
        let ih = assume(premise.clone()).expect("assume");
        let body = refl(&n).expect("refl");
        let carried = and_elim_right(&and_intro(&ih, &body).expect("and")).expect("right");
        let t = imp_intro(&premise, &carried).expect("intro");
        all_intro("n", &t).expect("forall")
    };
    let t = burhan::peano::strong_induction("n", &p, &step).expect("strong induction");
    assert_eq!(burhan::peano::show(t.concl()), "forall n. n = n");
}
