use rutrix::fit::{block_gradient, block_step, fit_hinge, hinge};
use rutrix::model::Model;
use rutrix::train::scattered;

#[test]
fn block_step_from_the_plateau() {
    let corpus = scattered();
    let mut m = Model::seeded(7, 256, 1);
    let r = fit_hinge(&mut m, &corpus, 200, 0).unwrap();
    let (at, _, _) = hinge(&m, &corpus, 0).unwrap();
    println!("plateau: hinge {at} (accepted {} of {})", r.accepted, r.steps);
    let grad = block_gradient(&m, &corpus, 0).unwrap();
    let widest = grad.iter().map(|&(_, _, g)| g.abs()).max().unwrap();
    let rate = (widest / 8).max(1);
    let mut done = false;
    for attempt in 0..8 {
        let mut trial = m.clone_for_fit();
        if block_step(&mut trial, &grad, rate << attempt).is_none() { continue; }
        let (after, _, _) = hinge(&trial, &corpus, 0).unwrap();
        if after < at {
            println!("block step from the plateau: {at} -> {after} ACCEPTED at attempt {attempt}");
            done = true;
            break;
        }
        println!("  attempt {attempt}: {after} (no better)");
    }
    if !done { println!("block step from the plateau: {at} -> {at} REFUSED at all 8 rates"); }
}
