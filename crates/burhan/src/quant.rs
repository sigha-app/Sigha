//! The two statements this kernel could not write before.
//!
//! A statement that quantifies over a domain that is not `Nat` needs a quantifier
//! that says what it ranges over, and a statement about a map needs a way to
//! apply one to a variable. Both are here, and both are theorems with no
//! hypotheses rather than demonstrations: the point of the module is the shape of
//! the statement, so the proofs are the shortest ones the kernel has.
//!
//! **The integers.** `z` and `zorder` write an integer as a pair of naturals, and
//! `ZLe(a, b, c, d, k)` is `a + d <= c + b` with `k` the difference. A quantifier
//! over the integers therefore binds two names, which is why the domain-carrying
//! quantifier binds a list: `AllOf("Z", ["a", "b"], p)` reads "for all integers
//! `a - b`, `p`". Before this, the only quantifier was `All`, which carries no
//! domain, and the Pi bridge read it as `Nat` - true of every statement that
//! existed and false the moment one was about anything else.
//!
//! **The application.** `Expr::Apply` puts a term in the head position, so
//! `f(x)` is a term when `f` is a variable. `Expr::App` names a definition and
//! `Expr::Sym` names a symbol of the inductive environment; neither can be a
//! variable, and a statement that quantifies over a map has nothing else to apply.
//!
//! Neither theorem needed a rule for its own shape: `le_intro`, `refl`,
//! `assume` and `imp_intro` are generic over terms, and `Apply` is a term like any
//! other. What needed rules is the quantifier - `all_intro_of` and `all_elim_of`,
//! two, both named and counted in `kernel::trusted_lists`.

use crate::kernel::{self, Error, Expr, Prop, Thm};

/// `forall (a b : Z). ZLe(a, b, a, b, 0)`: every integer is at most itself.
///
/// The first statement in the tree whose quantifier names a domain that is not
/// `Nat`. The proof is `le_intro` at the two sides and the domain closes it, so
/// the steps are the arithmetic and nothing else.
///
/// **Replayable, with the induction written out.** Its leaf is `peano::add_zero`,
/// an induction, and a lemma call is not a step the format can print: an artifact
/// that named the lemma would show the audit a theorem it was never shown. So
/// [`z_is_at_most_itself_over_z_artifact`] emits that chain - six steps, the
/// hypothesis assumed and the induction discharging it - and then the three steps
/// this theorem is. Nine steps, no remaining hypothesis, and a replay test holds
/// the two to the same conclusion.
pub fn z_is_at_most_itself_over_z() -> Result<Thm, Error> {
    let (a, b) = (Expr::var("a"), Expr::var("b"));
    let left = a + b;
    let zero = Expr::lit(0);
    let eq = crate::peano::add_zero_at(&left)?;
    let le = kernel::le_intro(&left, &left, &zero, &eq)?;
    kernel::all_intro_of("Z", &["a", "b"], &le)
}

/// The artifact of [`z_is_at_most_itself_over_z`]: the induction that proves
/// `x + 0 = x` written out step by step, instead of the lemma called.
///
/// `peano::add_zero` is an induction, and a lemma call is not a step the format
/// can print: an artifact that named it would show the audit a theorem it was
/// never shown. So the six steps of that chain are emitted here - the base at
/// zero, the hypothesis assumed, the successor's two rewrites, their `trans`, and
/// the induction - and then the three steps this theorem is: the elimination at
/// `a + b`, `le_intro` at the two sides, and the domain closing it.
pub fn z_is_at_most_itself_over_z_artifact() -> String {
    use crate::artifact::{show_prop, show_term, Recorder};
    let (a, b) = (Expr::var("a"), Expr::var("b"));
    let left = a + b;
    let zero = Expr::lit(0);
    let m = Expr::var("__m");
    let p = Prop::Eq(m.clone() + zero.clone(), m.clone());

    let mut rec = Recorder::new();
    // `peano::add_zero`, emitted rather than called: six steps.
    let base = kernel::zero_add_ax(&zero).unwrap();
    let s1 = rec.step("zero_add_ax", &[show_term(&zero)], &[], &base);
    let ih = kernel::assume(p.clone()).unwrap();
    rec.assume("ih", &p);
    let s2 = rec.step("assume", &["ih".to_string()], &[], &ih);
    let up = kernel::succ_add_ax(&m, &zero).unwrap();
    let s3 = rec.step(
        "succ_add_ax",
        &[show_term(&m), show_term(&zero)],
        &[],
        &up,
    );
    let across = kernel::succ_congr(&ih).unwrap();
    let s4 = rec.step("succ_congr", &[], &[s2], &across);
    let chained = kernel::trans(&up, &across).unwrap();
    let s5 = rec.step("trans", &[], &[s3, s4], &chained);
    let lemma = kernel::induction("__m", &p, &base, &chained).unwrap();
    let s6 = rec.step(
        "induction",
        &["__m".to_string(), show_prop(&p)],
        &[s1, s5],
        &lemma,
    );
    // The theorem, in the three steps it always was.
    let at = kernel::all_elim(&lemma, &left).unwrap();
    let s7 = rec.step("all_elim", &[show_term(&left)], &[s6], &at);
    let le = kernel::le_intro(&left, &left, &zero, &at).unwrap();
    let s8 = rec.step(
        "le_intro",
        &[show_term(&left), show_term(&left), show_term(&zero)],
        &[s7],
        &le,
    );
    let general = kernel::all_intro_of("Z", &["a", "b"], &le).unwrap();
    let s9 = rec.step(
        "all_intro_of",
        &["Z".to_string(), "a b".to_string()],
        &[s8],
        &general,
    );
    rec.text(s9)
}

/// `forall (f : C3 -> C3) (x : C3). f(x) = f(x)`: a function applied to a bound
/// variable.
///
/// Two domains, so two quantifiers: the function first, then its argument.
pub fn applying_a_function_to_a_bound_variable() -> Result<Thm, Error> {
    let applied = application();
    let t = kernel::refl(&applied)?;
    let t = kernel::all_intro_of("C3", &["x"], &t)?;
    kernel::all_intro_of("C3 -> C3", &["f"], &t)
}

/// `forall (f : C3 -> C3) (x : C3) (k : C3). f(x) = k -> f(x) = k`: an equation
/// about an application, assumed and discharged.
///
/// The application is in the hypothesis and in the goal, which is what a rule
/// about a map would have to rewrite.
pub fn an_equation_about_an_application() -> Result<Thm, Error> {
    let hyp = Prop::Eq(application(), Expr::var("k"));
    let assumed = kernel::assume(hyp.clone())?;
    let t = kernel::imp_intro(&hyp, &assumed)?;
    let t = kernel::all_intro_of("C3", &["k"], &t)?;
    let t = kernel::all_intro_of("C3", &["x"], &t)?;
    kernel::all_intro_of("C3 -> C3", &["f"], &t)
}

/// `forall (a b : Z). ZEq(a, b, a, b)`: every integer is itself.
///
/// The three-step statement: `refl` at the sum, `z_intro` reading the pair, and
/// the domain closing it. It exists because it is the shortest integer statement
/// whose whole derivation can be written into an artifact, which is what makes
/// the two-name binder testable end to end - see the replay test below.
pub fn an_integer_equality_over_z() -> Result<Thm, Error> {
    let (a, b) = (Expr::var("a"), Expr::var("b"));
    let eq = kernel::refl(&(a.clone() + b.clone()))?;
    let z = kernel::z_intro(&a, &b, &a, &b, &eq)?;
    kernel::all_intro_of("Z", &["a", "b"], &z)
}

/// `f(x)`, with `f` and `x` the variables both statements bind.
fn application() -> Expr {
    Expr::Apply(Box::new(Expr::var("f")), vec![Expr::var("x")])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::peano;

    #[test]
    fn an_integer_statement_carries_its_domain() {
        let t = z_is_at_most_itself_over_z().unwrap();
        let printed = peano::show(t.concl());
        assert!(
            printed.starts_with("forall (a b : Z)."),
            "the statement does not say what it quantifies over: {printed}"
        );
        assert!(t.hyps().is_empty(), "the theorem has no hypotheses");
        println!(
            "Z-QUANTIFIED: assumptions={} kernel_steps={} concl={}",
            t.hyps().len(),
            t.steps(),
            printed
        );
    }

    #[test]
    fn the_integer_statement_instantiates_at_a_pair() {
        let t = z_is_at_most_itself_over_z().unwrap();
        let at = kernel::all_elim_of(&t, &[Expr::lit(3), Expr::lit(1)]).unwrap();
        let printed = peano::show(at.concl());
        assert!(printed.contains("3"), "the instance does not mention 3: {printed}");
        assert!(at.hyps().is_empty());
        println!("Z-INSTANCE: kernel_steps={} concl={}", at.steps(), printed);
    }

    #[test]
    fn a_statement_applies_a_function_to_a_bound_variable() {
        let t = applying_a_function_to_a_bound_variable().unwrap();
        let printed = peano::show(t.concl());
        assert!(
            printed.contains("f(x)"),
            "the statement does not apply f to x: {printed}"
        );
        assert!(t.hyps().is_empty());
        println!(
            "APPLIED: assumptions={} kernel_steps={} concl={}",
            t.hyps().len(),
            t.steps(),
            printed
        );
    }

    #[test]
    fn an_equation_about_an_application_is_discharged() {
        let t = an_equation_about_an_application().unwrap();
        let printed = peano::show(t.concl());
        assert!(printed.contains("->"), "the statement is not an implication: {printed}");
        assert!(t.hyps().is_empty(), "the hypothesis is discharged");
        println!(
            "APPLIED-ARROW: assumptions={} kernel_steps={} concl={}",
            t.hyps().len(),
            t.steps(),
            printed
        );
    }

    #[test]
    fn the_z_statement_replays_with_the_induction_written_out() {
        use crate::artifact;
        let text = z_is_at_most_itself_over_z_artifact();
        let report = artifact::check(&text)
            .unwrap_or_else(|failures| panic!("the artifact replays: {failures:?}\n{text}"));
        let thm = z_is_at_most_itself_over_z().unwrap();
        assert_eq!(report.conclusion, *thm.concl());
        assert!(report.remaining_hypotheses.is_empty());
        println!(
            "ARTIFACT-Z-LEMMA: steps={} kernel_steps={} assumptions={} concl={}",
            report.steps,
            report.kernel_steps,
            report.assumptions,
            peano::show(&report.conclusion)
        );
    }

    #[test]
    fn a_binder_count_that_does_not_match_is_refused() {
        let t = z_is_at_most_itself_over_z().unwrap();
        assert!(kernel::all_elim_of(&t, &[Expr::lit(3)]).is_err());
        assert!(kernel::all_elim_of(&t, &[]).is_err());
    }

    #[test]
    fn an_integer_statement_replays_through_the_artifact() {
        use crate::artifact::{self, Recorder};
        let (a, b) = (Expr::var("a"), Expr::var("b"));
        let sum = a.clone() + b.clone();
        let eq = kernel::refl(&sum).unwrap();
        let z = kernel::z_intro(&a, &b, &a, &b, &eq).unwrap();
        let general = kernel::all_intro_of("Z", &["a", "b"], &z).unwrap();

        let mut rec = Recorder::new();
        let s1 = rec.step("refl", &[crate::artifact::show_term(&sum)], &[], &eq);
        let s2 = rec.step(
            "z_intro",
            &[
                crate::artifact::show_term(&a),
                crate::artifact::show_term(&b),
                crate::artifact::show_term(&a),
                crate::artifact::show_term(&b),
            ],
            &[s1],
            &z,
        );
        // One step, two binders: the shape this patch exists for.
        let s3 = rec.step(
            "all_intro_of",
            &["Z".to_string(), "a b".to_string()],
            &[s2],
            &general,
        );
        let text = rec.text(s3);
        let report = artifact::check(&text)
            .unwrap_or_else(|failures| panic!("the artifact replays: {failures:?}\n{text}"));
        assert_eq!(report.conclusion, *general.concl());
        assert!(report.remaining_hypotheses.is_empty());
        println!(
            "ARTIFACT-Z: steps={} kernel_steps={} assumptions={} concl={}",
            report.steps,
            report.kernel_steps,
            report.assumptions,
            peano::show(&report.conclusion)
        );
    }

    #[test]
    fn an_elimination_at_two_terms_replays_through_the_artifact() {
        use crate::artifact::{self, Recorder};
        let (a, b) = (Expr::var("a"), Expr::var("b"));
        let sum = a.clone() + b.clone();
        let eq = kernel::refl(&sum).unwrap();
        let z = kernel::z_intro(&a, &b, &a, &b, &eq).unwrap();
        let general = kernel::all_intro_of("Z", &["a", "b"], &z).unwrap();
        let at = kernel::all_elim_of(&general, &[Expr::lit(3), Expr::lit(1)]).unwrap();

        let mut rec = Recorder::new();
        let s1 = rec.step("refl", &[crate::artifact::show_term(&sum)], &[], &eq);
        let s2 = rec.step(
            "z_intro",
            &[
                crate::artifact::show_term(&a),
                crate::artifact::show_term(&b),
                crate::artifact::show_term(&a),
                crate::artifact::show_term(&b),
            ],
            &[s1],
            &z,
        );
        let s3 = rec.step(
            "all_intro_of",
            &["Z".to_string(), "a b".to_string()],
            &[s2],
            &general,
        );
        let s4 = rec.step(
            "all_elim_of",
            &[format!("{},{}", crate::artifact::show_term(&Expr::lit(3)), crate::artifact::show_term(&Expr::lit(1)))],
            &[s3],
            &at,
        );
        let text = rec.text(s4);
        let report = artifact::check(&text)
            .unwrap_or_else(|failures| panic!("the artifact replays: {failures:?}\n{text}"));
        assert_eq!(report.conclusion, *at.concl());
        println!(
            "ARTIFACT-Z-INSTANCE: steps={} kernel_steps={} concl={}",
            report.steps,
            report.kernel_steps,
            peano::show(&report.conclusion)
        );
    }

    #[test]
    fn a_name_free_in_a_hypothesis_cannot_be_generalized() {
        // `a = 0` assumed, so `a` is free in a hypothesis and cannot be
        // generalized: the conclusion would be about the assumed variable.
        let hyp = Prop::Eq(Expr::var("a"), Expr::lit(0));
        let h = kernel::assume(hyp).unwrap();
        assert!(kernel::all_intro_of("Z", &["a"], &h).is_err());
        // and a name bound twice is refused too
        let t = kernel::refl(&Expr::var("q")).unwrap();
        assert!(kernel::all_intro_of("Z", &["q", "q"], &t).is_err());
    }
}
