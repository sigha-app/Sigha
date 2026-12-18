//! The `forall` binder's type annotation.
//!
//! `forall x. x = x` and `forall x : Nat. x = x` are one goal; `Bool` is the one
//! inductive the surface declares, so a binder may be written with it; and a split of
//! a binder whose type is not the natural numbers is refused rather than run as one.

#[test]
fn a_nat_annotation_is_the_same_goal_as_no_annotation() {
    let plain = burhan::script::parse_goal("forall x. x = x").expect("the bare binder");
    let typed = burhan::script::parse_goal("forall x : Nat. x = x").expect("the annotated binder");
    assert_eq!(plain, typed);
}

#[test]
fn a_declared_inductive_binds_and_the_identity_closes() {
    let text = "script 1\ngoal: forall o : Bool. o = o\nsteps:\n  intros\n  identity\n";
    let env = burhan::kernel::Env::nat();
    let theorem = burhan::kernel::run_script(&env, text).expect("`o = o` closes");
    assert_eq!(theorem.steps(), 2, "one `all_intro` and one `identity`");
}

#[test]
fn a_split_of_a_bool_binder_is_refused_and_not_run_as_a_nat() {
    let text = "script 1\ngoal: forall o : Bool. o = o\nsteps:\n  intros\n  cases o\n  identity\n";
    let error = burhan::script::parse_text(text).expect_err("`cases o` on a `Bool`");
    let message = error.to_string();
    assert!(message.contains("the binder `o` is `Bool`"), "{message}");
    assert!(message.contains("splits a `Nat`"), "{message}");
}

#[test]
fn a_type_the_script_does_not_have_is_refused_by_name() {
    let error = burhan::script::parse_goal("forall o : Orientation. o = o").expect_err("no such type");
    let message = error.to_string();
    assert!(message.contains("no type `Orientation`"), "{message}");
}

#[test]
fn a_binder_with_a_colon_and_no_type_is_refused() {
    let error = burhan::script::parse_goal("forall x : . x = x").expect_err("no type written");
    let message = error.to_string();
    assert!(message.contains("and no type"), "{message}");
}
