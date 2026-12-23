//! The table the two-way search is measured by: the same equation at four bounds, the single
//! search against the two-way one, and the ratio between the points they visited.
//!
//! The claim under test is a law and not a number. An equation split two against one costs
//! `N^2 + N` against `N^3`, so the saving follows the bound: at bound `N` the ratio is about
//! `N`. An equation split two against two costs `2 * N^2` against `N^4`, so its ratio grows
//! with `N^2`. A ratio that does not follow the bound means the law is wrong, whatever the one
//! number at one bound says.
//!
//! Every number here is printed by this run. Nothing is typed in, and nothing is compared
//! against a constant: the last column is the ratio the two counts produced.
//!
//!     cargo run --release -p burhan --bin mitm-table -- --bounds 100,200,400,800

use std::time::Instant;

use burhan::mitm::{single, solve, Domain};

fn main() {
    let mut bounds: Vec<i128> = vec![100, 200, 400, 800];
    // Which case to run, by its position in the list below. The single search on the two-against
    // two equation visits `N^4` points, so the two cases cannot share one bound list.
    let mut only: Option<usize> = None;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--bounds" => {
                if let Some(list) = args.next() {
                    bounds = list
                        .split(',')
                        .filter_map(|n| n.trim().parse().ok())
                        .collect();
                }
            }
            "--case" => only = args.next().and_then(|n| n.parse().ok()),
            _ => {}
        }
    }

    let cases = [
        (
            "x^3 + y^3 = z^3   (two binders against one)",
            "forall x. forall y. forall z. x*x*x + y*y*y = z*z*z",
        ),
        (
            "x^3 + y^3 = z^3 + w^3   (two against two)",
            "forall x. forall y. forall z. forall w. x*x*x + y*y*y = z*z*z + w*w*w",
        ),
    ];

    for (at, (label, goal)) in cases.iter().enumerate() {
        if let Some(only) = only {
            if at != only {
                continue;
            }
        }
        let (label, goal) = (label.to_string(), goal.to_string());
        let prop = match burhan::script::parse_goal(&goal) {
            Ok(prop) => prop,
            Err(why) => {
                eprintln!("mitm-table: `{goal}` does not read: {why:?}");
                std::process::exit(2);
            }
        };
        println!("\n{label}");
        println!("bound\tsingle points\tsingle seconds\tmitm points\tmitm seconds\tratio");
        for bound in &bounds {
            let start = Instant::now();
            let (single_answer, single_points) = single(&prop, *bound);
            let single_seconds = start.elapsed().as_secs_f64();

            let start = Instant::now();
            let two_way = match solve(&prop, Domain::Nat { bound: *bound }) {
                Ok(found) => found,
                Err(refusal) => {
                    eprintln!("mitm-table: refused: {}", refusal.reason());
                    std::process::exit(2);
                }
            };
            let two_way_seconds = start.elapsed().as_secs_f64();
            let two_way_points = two_way.stats.forward + two_way.stats.backward;

            println!(
                "{bound}\t{single_points}\t{single_seconds:.4}\t{two_way_points}\t{two_way_seconds:.4}\t{:.1}",
                single_points as f64 / two_way_points as f64
            );
            // The two searches must agree about whether there is a solution at this bound, or
            // the table is comparing two different questions.
            if single_answer.is_some() != two_way.solution.is_some() {
                eprintln!(
                    "mitm-table: at bound {bound} the single search found {:?} and the two-way one found {:?}",
                    single_answer.is_some(),
                    two_way.solution.is_some()
                );
                std::process::exit(1);
            }
        }
    }
}
