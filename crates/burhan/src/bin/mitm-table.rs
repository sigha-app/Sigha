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

use burhan::mitm::{count, count_single, single, solve, Domain};

/// How many binders the statement opens, which is the exponent of the single search's space.
fn count_binders(prop: &burhan::kernel::Prop) -> usize {
    match prop {
        burhan::kernel::Prop::All(_, body) => 1 + count_binders(body),
        _ => 0,
    }
}

fn main() {
    let mut bounds: Vec<i128> = vec![100, 200, 400, 800];
    // Which case to run, by its position in the list below. The single search on the two-against
    // two equation visits `N^4` points, so the two cases cannot share one bound list.
    let mut only: Option<usize> = None;
    // `--count-only` runs both searches to the end instead of stopping at the first solution:
    // the cost of exhausting the space, which is the comparison, rather than how lucky the order
    // was. `solve` keeps its own behaviour; this is `mitm::count`.
    let mut count_only = false;
    // The single search on a two-against-two equation visits `N^4` points, which is 25.6e9 at
    // 400. Past this budget its column is computed from the space and labelled as computed.
    let mut single_budget: u64 = 200_000_000;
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
            "--count-only" => count_only = true,
            "--single-budget" => {
                single_budget = args.next().and_then(|n| n.parse().ok()).unwrap_or(single_budget)
            }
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
        println!("bound\tsingle points\tsingle seconds\tmitm points\tmitm seconds\tratio\tsingle");
        for bound in &bounds {
            let space = (*bound as u64).saturating_pow(count_binders(&prop) as u32);
            let measured = space <= single_budget;
            let start = Instant::now();
            let (single_points, single_seconds, single_label) = if count_only {
                if measured {
                    let points = count_single(&prop, *bound);
                    (points, start.elapsed().as_secs_f64(), "measured")
                } else {
                    (space, 0.0, "computed")
                }
            } else {
                let (_, points) = single(&prop, *bound);
                (points, start.elapsed().as_secs_f64(), "measured")
            };

            let start = Instant::now();
            let (two_way_points, two_way_seconds) = if count_only {
                let stats = match count(&prop, Domain::Nat { bound: *bound }) {
                    Ok(stats) => stats,
                    Err(refusal) => {
                        eprintln!("mitm-table: refused: {}", refusal.reason());
                        std::process::exit(2);
                    }
                };
                (stats.forward + stats.backward, start.elapsed().as_secs_f64())
            } else {
                let found = match solve(&prop, Domain::Nat { bound: *bound }) {
                    Ok(found) => found,
                    Err(refusal) => {
                        eprintln!("mitm-table: refused: {}", refusal.reason());
                        std::process::exit(2);
                    }
                };
                (found.stats.forward + found.stats.backward, start.elapsed().as_secs_f64())
            };

            println!(
                "{bound}\t{single_points}\t{single_seconds:.4}\t{two_way_points}\t{two_way_seconds:.4}\t{:.1}\t{single_label}",
                single_points as f64 / two_way_points as f64
            );
        }
    }
}
