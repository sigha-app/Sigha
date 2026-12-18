//! The `forall` binder's type annotation.
//!
//! `forall x. x = x` and `forall x : Nat. x = x` are one goal, and a type the
//! surface does not have is refused where it is written, by name.

#[test]
fn a_nat_annotation_is_the_same_goal_as_no_annotation() {
    let plain = burhan::script::parse_goal("forall x. x = x").expect("the bare binder");
    let typed = burhan::script::parse_goal("forall x : Nat. x = x").expect("the annotated binder");
    assert_eq!(plain, typed);
}

#[test]
fn a_type_the_script_does_not_have_is_refused_by_name() {
    let error = burhan::script::parse_goal("forall o : Bool. o = o").expect_err("no Bool yet");
    let message = error.to_string();
    assert!(message.contains("Bool"), "{message}");
    assert!(message.contains("`Nat` is the type"), "{message}");
}

#[test]
fn a_binder_with_a_colon_and_no_type_is_refused() {
    let error = burhan::script::parse_goal("forall x : . x = x").expect_err("no type written");
    let message = error.to_string();
    assert!(message.contains("and no type"), "{message}");
}
