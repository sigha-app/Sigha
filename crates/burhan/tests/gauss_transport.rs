//! `shear_transports_representation` builds, and it needs a bigger stack than a
//! test thread gets by default.
//!
//! The module's note says the identity "cannot be paid for yet". That is half
//! right and worth correcting: the proof builds today, at 237,751 records and
//! 893,659 occurrences, and the derivation is emittable. What it cannot do is
//! build on the default test-thread stack - it aborts with "fatal runtime error:
//! stack overflow" there - so this test gives it 512 MB and states the numbers.
//!
//! For scale: the recorded routes for the shear identity start at 1,539,541 steps
//! (`docs/burhan-routes-measured.md`, route 1), so this is the cheapest route
//! anyone has measured for it, not the most expensive.
//!
//! It stays out of `gauss::derived()` for the same reason the Grassmann theorem
//! does: registering it moves the catalogue pin, and the pin moves only through
//! `cargo xtask catalogue --raise-pin` with a reason.

#[test]
fn the_transport_identity_builds_with_stack_to_spare() {
    let handle = std::thread::Builder::new()
        .stack_size(512 * 1024 * 1024)
        .spawn(|| {
            burhan::gauss::shear_transports_representation()
                .map(|t| {
                    (
                        t.steps(),
                        t.occurrences(),
                        format!("{:?}", t.derivation_state()),
                        t.measure_line(),
                    )
                })
        })
        .expect("the thread starts");
    let (steps, occurrences, state, measure) = handle
        .join()
        .expect("the identity builds")
        .expect("the identity is a theorem");
    println!("{measure}");
    println!("shear_transports_representation: {steps} records, {occurrences} occurrences, {state}");
    assert_eq!(state, "\"emittable\"", "the derivation has to be emittable");
    assert!(steps > 0 && occurrences > 0);
}
