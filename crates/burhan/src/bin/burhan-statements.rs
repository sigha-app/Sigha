//! The statements the kernel gives the theorems, for the claims matrix to read.
//!
//! The claims matrix is a file, and a file written by hand can say a statement
//! the code does not prove: that happened twice on 11 December 2026, once with
//! `a^b` where `a^b` is not a term and once with a monotonicity that is false at
//! base zero. The matrix therefore reads the statement from here and not from
//! its own data, so a cell cannot disagree with the theorem it names.
//!
//! Two parts, and they are not the same claim:
//!
//! - every theorem a `derived()` list registers, read from
//!   `catalogue::MODULES`, so a module that registers theorems cannot be left
//!   out of this file by forgetting to edit a list here. Until 13 December 2026
//!   this file named four of the seven lists by hand and the count it printed
//!   omitted `z`, `pow` and `total` - twelve theorems - without a word;
//! - seven theorems the crate builds outside any list, named here one by one.
//!
//! It is not every theorem the crate builds: 156 functions in `src` build one
//! that no list registers. `cargo xtask catalogue` is the index that says which
//! are registered, and `cargo xtask catalogue --check` is what keeps it honest.
//!
//! One line per theorem: `name<TAB>statement`. The order is the crate's.

fn main() {
    let mut out = String::new();
    let mut push = |name: &str, prop: &burhan::kernel::Prop| {
        out.push_str(&format!("{name}\t{}\n", burhan::peano::show(prop)));
    };
    for (module, list) in burhan::catalogue::MODULES {
        for (name, t) in list().unwrap_or_else(|e| panic!("the {module} theorems build: {e:?}")) {
            push(name, t.concl());
        }
    }
    use burhan::fraction::{
        fraction_add_congruence, fraction_mul_congruence, fraction_symmetric, fraction_transitive,
    };
    for (name, theorem) in [
        ("fraction_symmetric", fraction_symmetric()),
        ("fraction_transitive", fraction_transitive()),
        ("fraction_add_congruence", fraction_add_congruence()),
        ("fraction_mul_congruence", fraction_mul_congruence()),
    ] {
        push(name, theorem.expect("the fraction theorem builds").concl());
    }
    let policy = burhan::pua_policy::pua_policy_minimum().expect("the PUA policy theorem builds");
    push("pua_policy_minimum", policy.concl());
    let (_, theorem) = burhan::kraft::kraft_finite_tree().expect("the Kraft theorem builds");
    push("kraft_finite_tree", theorem.concl());
    let (_, cap) = burhan::kraft::kraft_denominator_is_two_to_the_cap()
        .expect("the denominator identity builds");
    push("kraft_denominator_is_two_to_the_cap", cap.concl());
    print!("{out}");
}
