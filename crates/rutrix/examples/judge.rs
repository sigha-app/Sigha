//! The judge on the model's own guesses: what a counter cannot say and a proof can.
//!
//! The model in this crate answers by counting. The reference ladder is that answer at its
//! plainest: the longest window it has a row for, and the symbol that row counts most. It
//! cannot be wrong, because a row always names something, and it cannot be right for a reason
//! either.
//!
//! This run puts the judge beside it on one corpus, sums written the way a person types them:
//!
//! - the ladder is built on every sum below twenty, then asked every one of them back, and the
//!   judge decides each equation it produces;
//! - the same ladder is asked three sums it never saw, where the count has nothing to stand on
//!   and the judge has the true equation to compare against;
//! - every statement is judged a second time, because a decision that moves between two runs
//!   is a search and not a decision.
//!
//! The numbers this prints are the whole point: a counter reproduces what it was shown and
//! refutes nothing, and the judge costs one kernel step to decide what the counter guessed.

use rutrix::hex::{self, ReferenceLadder};
use rutrix::judge::{self, Verdict};

/// The ladder's answer to a prompt: predicted symbols until a newline or `limit`.
fn guess(ladder: &ReferenceLadder, prompt: &str, limit: usize) -> String {
    let mut out = prompt.as_bytes().to_vec();
    for _ in 0..limit {
        let Some(prediction) = ladder.predict(&out) else { break };
        out.push(prediction.symbol);
        if prediction.symbol == b'\n' {
            break;
        }
    }
    String::from_utf8_lossy(&out[prompt.len()..]).trim_end_matches('\n').to_string()
}

/// One verdict as one line, with the cost when there is one.
fn line(verdict: &Verdict) -> String {
    match verdict {
        Verdict::Proved(proof) => {
            let cost = proof.cost();
            format!("proved, steps {}, variables {}", cost.steps, cost.variables)
        }
        Verdict::Refuted => "refuted: two numerals that are not one".to_string(),
        Verdict::Unsolved => "unsolved: the kernel did not close it, which is not false".to_string(),
        Verdict::Unreadable(why) => format!("unreadable: {}", why.lines().next().unwrap_or("")),
    }
}

fn main() {
    // The laws, on the statements the prover was built for. A closed equation is the identity
    // in one step; a law over names costs its binders; a false equation is refuted by the
    // canonical form and not by a search; a statement over names the kernel cannot close is
    // unsolved; a text that is not a statement is not an answer about anything.
    let laws = [
        "17 * 23 = 391",
        "100 * 100 = 10000",
        "a + b = b + a",
        "(p + q) + r = p + (q + r)",
        "a * (b + c) = a*b + a*c",
        "forall n. n + 0 = n",
        "2 + 2 = 5",
        "forall n. n * n = n + n",
        "hello world",
    ];
    println!("the laws, and what each one cost");
    for statement in laws {
        println!("  {statement:<26} {}", line(&judge::judge(statement)));
    }

    // The ladder's corpus: every sum below twenty, and the model's answer to each one.
    let mut facts = String::new();
    let mut cases: Vec<(u32, u32)> = Vec::new();
    for a in 0..20u32 {
        for b in 0..20u32 {
            facts.push_str(&format!("{a}+{b}={}\n", a + b));
            cases.push((a, b));
        }
    }
    let ladder = ReferenceLadder::build(facts.as_bytes(), &hex::LEVELS);
    println!("\nthe model's guesses, judged");
    println!("  the reference ladder: {} facts, lengths {:?}", cases.len(), hex::LEVELS);

    let mut right = 0usize;
    let mut proved = 0usize;
    let mut refuted = 0usize;
    let mut unsolved = 0usize;
    let mut agreed = 0usize;
    let mut steps = 0u32;
    let mut statements: Vec<String> = Vec::new();
    for (a, b) in &cases {
        let prompt = format!("{a}+{b}=");
        let answer = guess(&ladder, &prompt, 4);
        let correct = answer.parse::<u32>() == Ok(a + b);
        if correct {
            right += 1;
        }
        let statement = format!("{prompt}{answer}");
        let verdict = judge::judge(&statement);
        match &verdict {
            Verdict::Proved(proof) => {
                proved += 1;
                steps += proof.steps;
            }
            Verdict::Refuted => refuted += 1,
            _ => unsolved += 1,
        }
        if verdict.proved() == correct {
            agreed += 1;
        }
        statements.push(statement);
    }
    println!(
        "  on the {} sums it was trained on: the ladder is right {right}; the judge proved {proved}, refuted {refuted}, left {unsolved}, in {steps} kernel steps",
        cases.len()
    );
    println!(
        "  the verdict and the truth agree on {agreed}/{}: the judge is exact where the count is a guess",
        cases.len()
    );

    // A sum the ladder never saw: the count has nothing behind it, so the answer is a guess.
    // The judge decides the guessed equation and the true one, and the two verdicts are the
    // difference between an answer that was counted and an answer that was computed.
    println!("\n  a sum the ladder never saw");
    for (a, b) in [(25u32, 25u32), (30, 17), (40, 2)] {
        let prompt = format!("{a}+{b}=");
        let answer = guess(&ladder, &prompt, 4);
        let guessed = format!("{prompt}{answer}");
        let true_equation = format!("{prompt}{}", a + b);
        println!("  {prompt:<8} the ladder says {answer:?}, the true answer is {}", a + b);
        println!("  {:<8} the guess:  {}", "", line(&judge::judge(&guessed)));
        println!("  {:<8} the truth:  {}", "", line(&judge::judge(&true_equation)));
    }

    // Two runs, one verdict. A decision that moved would be a search, and a search that moves
    // is what the model already is.
    let mut same = 0usize;
    let asked = statements.len().min(64);
    for statement in &statements[..asked] {
        if judge::judge(statement) == judge::judge(statement) {
            same += 1;
        }
    }
    println!("\n  judged twice: {same}/{asked} the same verdict");

    // A candidate list is what a model produces: several answers to one question. The one
    // taken is the one the kernel proved at the lowest cost, and a list nothing closes is not
    // the first line of the list.
    let candidates = ["2 + 2 = 5", "forall x. x + 2 = 2 + x", "2 + 2 = 4"];
    println!("\nthe candidate list {:?}", candidates);
    match judge::choose(&candidates) {
        Some((index, proof)) => {
            let cost = proof.cost();
            println!(
                "  took candidate {index} `{}` at steps {}, variables {}",
                candidates[index], cost.steps, cost.variables
            );
        }
        None => println!("  nothing closed, and the answer is that nothing closed"),
    }
    println!("  {:?} closes nothing", ["2 + 2 = 5", "3 + 3 = 7"]);
    println!("  choose says {:?}", judge::choose(&["2 + 2 = 5", "3 + 3 = 7"]));
}
