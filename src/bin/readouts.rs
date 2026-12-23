//! One pass of the model, printed.
//!
//! The input is fixed, so the numbers below are the same on every run: that is the
//! claim the pass makes, and this binary is where a reader can see it. A second input
//! is printed beside the first because two inputs that produced one number would be a
//! model that does not read its input at all.

use rutrix::forward::{self, Pass, WIDTH};

fn show(pass: &Pass) {
    println!("  attended:  ({}, {})   total {}, remainder ({}, {})",
        pass.attended.out.a, pass.attended.out.b,
        pass.attended.total,
        pass.attended.remainder.a, pass.attended.remainder.b);
    print!("  state:");
    for (at, cell) in pass.state.iter().enumerate() {
        if at % WIDTH == 0 {
            print!("\n    ");
        }
        print!("({:>4},{:>4}) ", cell.a, cell.b);
    }
    println!("\n  readout:   ({}, {})", pass.readout.a, pass.readout.b);
}

fn main() -> std::process::ExitCode {
    let inputs: [&[u8]; 2] = [&[1, 3, 5, 7], &[2, 4, 0, 6]];
    for tokens in inputs {
        println!("tokens {tokens:?}");
        match forward::forward(tokens) {
            Some(pass) => show(&pass),
            None => {
                println!("  the pass refused this input");
                return std::process::ExitCode::FAILURE;
            }
        }
        // The activation's own numbers, printed every run. A stage that clamps writes one
        // size for every cell and `clamped` counts its whole width; a stage with no cap
        // writes sizes that differ, and `clamped` is zero.
        match forward::activation(tokens) {
            Some(a) => println!(
                "  activation: cells {}, min {}, max {}, distinct {}, clamped {}",
                a.cells, a.min, a.max, a.distinct, a.clamped
            ),
            None => println!("  the activation refused this input"),
        }
        println!();
    }
    std::process::ExitCode::SUCCESS
}
