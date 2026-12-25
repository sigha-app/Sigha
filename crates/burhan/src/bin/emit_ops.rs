//! Print a pure Rust function for a library equation, and compare it with the code it replaces.
//!
//! The equation is the luma of BT.601: `299*r + 587*g + 114*b`, which is
//! `0.299*r + 0.587*g + 0.114*b` multiplied by a thousand so that the kernel's arithmetic -
//! naturals, `+`, `*` - can say it at all. The kernel has no division, so the thousand stays
//! in the answer and the caller divides; what the equation is about is the integer the manual
//! code rounds.
//!
//! The comparison is the point of the program: the generated integer kernel and the f64 kernel
//! in `sigha-codecs` are run over every `(r, g, b)` in `0..=255` and the answers are compared
//! in LSBs.

use burhan::kernel::Prop;
use burhan::ops::{emit, lower, run};

const EQUATION: &str = "goal: forall r. forall g. forall b. luma(r, g, b) = 299*r + 587*g + 114*b";

fn main() {
    let text = format!("script 1\n{}\nsteps:\n  intros\n", EQUATION);
    let script = burhan::script::parse_text(&text).expect("the equation parses");
    let mut goal = &script.goal;
    loop {
        match goal {
            Prop::All(_, body) => goal = body,
            Prop::Imp(a, b) => {
                let _ = a;
                goal = b;
            }
            _ => break,
        }
    }
    let Prop::Eq(_, rhs) = goal else {
        panic!("the body is an equation");
    };
    let names = ["r", "g", "b"];
    let ops = lower(rhs, &names).expect("the right side is arithmetic");
    println!("{}", emit(&ops));

    // The equation, read by the stack machine, and the same thing as a function: one number.
    let point = [200i128, 150, 100];
    println!("run:     {}", run(&ops, &point).expect("a value"));
    let generated = generated_kernel(&point);
    println!("emitted: {}", generated);

    // Every triple, in LSBs against the f64 kernel the codecs carry today.
    let mut worst = 0i128;
    let mut mismatched = 0u64;
    let mut halves = 0u64;
    let mut halves_missed = 0u64;
    let mut at = (0u8, 0u8, 0u8);
    for r in 0..=255u8 {
        for g in 0..=255u8 {
            for b in 0..=255u8 {
                let manual = manual_luma(r, g, b);
                let ours = generated_kernel(&[r as i128, g as i128, b as i128]);
                let rounded = (ours + 500) / 1000;
                let half = ours % 1000 == 500;
                if half {
                    halves += 1;
                }
                let diff = (rounded - manual as i128).abs();
                if half && diff != 0 {
                    halves_missed += 1;
                }
                if diff != 0 {
                    mismatched += 1;
                    if diff > worst {
                        worst = diff;
                        at = (r, g, b);
                    }
                }
            }
        }
    }
    println!(
        "16777216 triples, {} differ, worst {} LSB at ({}, {}, {})",
        mismatched, worst, at.0, at.1, at.2
    );
    println!(
        "{} of them are exact halves (sum ends in 500), {} of those differ",
        halves, halves_missed
    );
}

/// The generated function, written here as `emit` writes it.
fn generated_kernel(p: &[i128; 3]) -> i128 {
    let t0: i128 = p[0];
    let t1: i128 = 299;
    let t2: i128 = t0 * t1;
    let t3: i128 = p[1];
    let t4: i128 = 587;
    let t5: i128 = t3 * t4;
    let t6: i128 = t2 + t5;
    let t7: i128 = p[2];
    let t8: i128 = 114;
    let t9: i128 = t7 * t8;
    let t10: i128 = t6 + t9;
    t10
}

/// The kernel in `sigha-codecs/src/media/video/color.rs`: `weights(Bt601)` and `yuv_from_rgb`.
fn manual_luma(r: u8, g: u8, b: u8) -> u8 {
    let (kr, kb) = (0.299f64, 0.114f64);
    let kg = 1.0 - kr - kb;
    let (r, g, b) = (r as f64, g as f64, b as f64);
    let y = kr * r + kg * g + kb * b;
    y.round().clamp(0.0, 255.0) as u8
}
