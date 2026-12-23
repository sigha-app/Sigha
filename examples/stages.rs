//! The pass, stage by stage, and the three numbers the tree pins - in one command.
//!
//! ```text
//! cargo run --release --features stages --example stages
//! ```
//!
//! # Why one command and not a table built by hand
//!
//! A stage table assembled by hand is a table about whichever sha the hand was on: two of
//! them disagreed by a factor of six once because one was measured before a change landed and
//! the other after, and neither said so. This prints the stage table, the pinned run, the
//! corpus's loss and the hinge at the seeded model together, so a before/after is two runs of
//! this and nothing else.
//!
//! # The clock
//!
//! The stages are timed inside `Model::forward` by the `stages` feature, which is off by
//! default and which only this example asks for. The clock reads on a switch, so the pass is
//! measured twice in one run: once with the switch off, which is the pass a build without the
//! feature states, and once with it on, which is the table. The switch's own cost - a relaxed
//! load and a branch a stage - is inside the first number and bounded by the difference
//! between the two.
//!
//! The shares are of the clocked pass, because that is the pass the stages were timed in.
//! Comparing a stage against a pass that also pays for the clock reads would understate every
//! share by the clock's cost.

use std::time::Instant;

use rutrix::fit::fit_hinge;
use rutrix::model::{ADDRESSES, CTX, Model, Trace, stages};
use rutrix::train::scattered;

/// The processor's counter, for the pass's cycles. Unsafe, and the only unsafe here: a
/// measurement in cycles has no safe way to read one.
#[cfg(target_arch = "x86_64")]
fn cycles() -> u64 {
    // SAFETY: `_rdtsc` reads a hardware counter into a register and does nothing else - no
    // memory is read or written, no pointer is dereferenced, and it has no precondition past
    // being on x86_64, which the `cfg` guarantees.
    unsafe { std::arch::x86_64::_rdtsc() }
}

#[cfg(not(target_arch = "x86_64"))]
fn cycles() -> u64 {
    0
}

/// One pass over `tokens`, in milliseconds, repeated `runs` times.
fn time<F: FnMut()>(runs: u64, mut pass: F) -> f64 {
    let started = Instant::now();
    for _ in 0..runs {
        pass();
    }
    started.elapsed().as_secs_f64() * 1e3 / runs as f64
}

fn main() {
    let names = [
        "embed",
        "qkv and the rotation",
        "the mixer",
        "the output product and its residual",
        "the norm",
        "wu",
        "the activation",
        "wd and its residual",
        "the readout",
    ];
    let n = CTX;
    let vocab = ADDRESSES;
    let m = Model::seeded(7, vocab, 1);
    let tokens: Vec<u32> = (0..n as u32).map(|i| (i * 7 + 3) % 64).collect();
    let mut trace = Trace::default();
    let runs = 200u64;

    // The counter's rate against the wall clock, so a cycle here means something.
    let wall = Instant::now();
    let counted = cycles();
    std::thread::sleep(std::time::Duration::from_millis(200));
    let tsc = (cycles() - counted) as f64 / wall.elapsed().as_secs_f64();

    for _ in 0..runs {
        m.forward(&tokens, &mut trace).expect("the run fits");
    }
    let bare = time(runs, || {
        m.forward(&tokens, &mut trace).expect("the run fits");
    });

    stages::set_on(true);
    stages::take();
    let clocked = time(runs, || {
        m.forward(&tokens, &mut trace).expect("the run fits");
    });
    stages::set_on(false);
    let (nanos, passes) = stages::take();
    let passes = passes.max(1) as f64;

    println!("n {n}, vocab {vocab}, {} blocks, {runs} runs", m.blocks.len());
    println!("tsc {:.3} GHz", tsc / 1e9);
    println!();
    println!("{:<34} {:>15} {:>8}", "stage", "cycles/position", "share");
    let mut sum = 0f64;
    for (name, ns) in names.iter().zip(nanos.iter()) {
        let per_pass = *ns as f64 / passes;
        sum += per_pass;
        println!(
            "{name:<34} {:>15.0} {:>7.1}%",
            per_pass / n as f64 * tsc / 1e9,
            100.0 * per_pass / (clocked * 1e6)
        );
    }
    println!(
        "{:<34} {:>15.0} {:>7.1}%",
        "the stages together",
        sum / n as f64 * tsc / 1e9,
        100.0 * sum / (clocked * 1e6)
    );
    println!();
    println!(
        "the pass      {:.4} ms, {:.0} cycles a pass, {:.0} a position, the switch off",
        bare,
        bare * 1e-3 * tsc,
        bare * 1e-3 * tsc / n as f64
    );
    println!(
        "              {:.4} ms, {:.0} a position, the clock reading: the table's pass",
        clocked,
        clocked * 1e-3 * tsc / n as f64
    );

    // The pinned run: the argmax and the logit it scored.
    let mut pinned = Trace::default();
    let logits = m
        .forward(&[12, 5, 33, 5, 12, 60], &mut pinned)
        .expect("this run fits");
    let (arg, best) = logits
        .iter()
        .enumerate()
        .fold((0usize, logits[0]), |acc, (i, &v)| {
            if v > acc.1 { (i, v) } else { acc }
        });
    println!("the pinned run   {arg} at {best}");

    // The corpus's loss: the thirty-byte corpus every loss in the tree is stated on, which is
    // twenty-six windows of four.
    let corpus = b"abcabcabcabcabcabcabcabcabcabc";
    let mut total = 0i64;
    let mut windows = 0usize;
    for start in 0..(corpus.len() - 4) {
        let window: Vec<u32> = corpus[start..start + 4]
            .iter()
            .map(|b| u32::from(*b))
            .collect();
        let target = usize::from(corpus[start + 4]);
        let mut trace = Trace::default();
        let logits = m.forward(&window, &mut trace).expect("the window runs");
        total += trace.own - logits[target];
        windows += 1;
    }
    println!(
        "the corpus loss  {total} over {windows} windows, {} a window",
        total / windows as i64
    );

    // The hinge at the seeded model: the number twenty steps start from.
    let mut fitted = Model::seeded(7, vocab, 1);
    match fit_hinge(&mut fitted, &scattered(), 20, 0) {
        Some(report) => println!(
            "the hinge at the seed  {}  (twenty steps later {}, accepted {}, flat {})",
            report.first, report.last, report.accepted, report.flat
        ),
        None => println!("the hinge at the seed  refused"),
    }
}
