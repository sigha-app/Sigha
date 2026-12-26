//! Does a dual number give a gradient a trainer can use?
//!
//! Three ways at one parameter: a finite difference, a forward pass carrying (value, first, second)
//! in eps^3 = 0, and the analytic reverse. They have to agree, or the ring arithmetic is wrong and
//! nothing built on it means anything. Then the same 147 bits trained two ways - a descent on the
//! first derivative and a Newton step that uses the second - to see whether training inside the ring
//! is a thing that runs.
//!
//! The model here is a toy on purpose: 147 integer weights and a squared error, because the question
//! is the arithmetic and the trainer, not a number of bits.

const MOD: i64 = 65521;
const WEIGHTS: usize = 147;

fn features(window: &[u8]) -> [i64; WEIGHTS] {
    let mut x = [0i64; WEIGHTS];
    for (at, byte) in window.iter().enumerate() {
        let slot = (usize::from(*byte) + at * 7) % WEIGHTS;
        x[slot] = (x[slot] + 1) % MOD;
    }
    x
}

/// The prediction as a ratio: the dot product reduced modulo 65521, then divided by the modulus.
/// A ratio is what the ring can carry, and it is scale free.
fn predict(weights: &[i64; WEIGHTS], x: &[i64; WEIGHTS]) -> f64 {
    let mut sum = 0i64;
    for at in 0..WEIGHTS {
        sum = (sum + weights[at] * x[at]) % MOD;
    }
    sum as f64 / MOD as f64
}

fn loss(weights: &[i64; WEIGHTS], x: &[i64; WEIGHTS], y: f64) -> f64 {
    let p = predict(weights, x);
    (p - y) * (p - y)
}

/// The forward pass in eps^3 = 0: the value, the first derivative along the seed direction, and the
/// second. Seeded at weight `seed` with (value, 1, 0), which is the definition of a dual number.
fn dual(weights: &[i64; WEIGHTS], x: &[i64; WEIGHTS], y: f64, seed: usize) -> (f64, f64, f64) {
    // (a, b, c) for the dot product, then the same for the loss
    let mut a = 0i64;
    let mut b = 0i64;
    for at in 0..WEIGHTS {
        let w = weights[at];
        let wb = if at == seed { 1 } else { 0 };
        // (w + wb*eps) * (x + 0*eps) = w*x + wb*x*eps
        a = (a + w * x[at]) % MOD;
        b = (b + wb * x[at]) % MOD;
    }
    let p = a as f64 / MOD as f64;
    let dp = b as f64 / MOD as f64;
    let error = p - y;
    // loss = error^2 -> first derivative 2*error*dp, second 2*dp^2
    (error * error, 2.0 * error * dp, 2.0 * dp * dp)
}

fn main() {
    let train = std::fs::read("/downloads/arabic_train-98ded7d1.txt").expect("the corpus");
    let window = &train[..63];
    let x = features(window);
    let y = f64::from((train[63] >> 7) & 1);
    let mut weights = [1234i64; WEIGHTS];

    // 1) one parameter, three ways
    let seed = (0..WEIGHTS).max_by_key(|at| x[*at]).unwrap_or(0);
    let (_, forward, _) = dual(&weights, &x, y, seed);
    let step = 1i64;
    let mut up = weights;
    up[seed] = (up[seed] + step) % MOD;
    let mut down = weights;
    down[seed] = (down[seed] - step).rem_euclid(MOD);
    let numeric = (loss(&up, &x, y) - loss(&down, &x, y)) / (2.0 * step as f64);
    let p = predict(&weights, &x);
    let analytic = 2.0 * (p - y) * (x[seed] as f64 / MOD as f64);
    println!(
        "DUAL|forward {forward:.9}|finite {numeric:.9}|reverse {analytic:.9}|relative {:.2e}|measured",
        ((forward - numeric).abs() / numeric.abs().max(1e-12)).max((forward - analytic).abs() / analytic.abs().max(1e-12))
    );

    // 2) training the 147 bits, descent against Newton
    let positions = 400usize;
    for (label, use_second) in [("descent", false), ("newton", true)] {
        let mut weights = [1234i64; WEIGHTS];
        let started = std::time::Instant::now();
        let mut passes = 0usize;
        let mut before = 0f64;
        let mut after = 0f64;
        for step in 0..200 {
            let mut total = 0f64;
            for at in 0..positions {
                let start = at * 37;
                let x = features(&train[start..start + 63]);
                let y = f64::from((train[start + 63] >> 7) & 1);
                total += loss(&weights, &x, y);
                passes += 1;
                for seed in 0..WEIGHTS {
                    let (_, first, second) = dual(&weights, &x, y, seed);
                    // the step is in whole weights: the derivative is a float, and the ring takes
                    // whole numbers, so the step is that derivative times the modulus
                    let rate = if use_second && second > 1e-9 { first / second } else { 0.3 * first };
                    let delta = (-rate * MOD as f64).round().clamp(-4000.0, 4000.0) as i64;
                    weights[seed] = (weights[seed] + delta).rem_euclid(MOD);
                }
            }
            if step == 0 {
                before = total / positions as f64;
            }
            after = total / positions as f64;
        }
        println!(
            "TRAIN|{label}|{before:.6} -> {after:.6}|{passes} passes|{:.2} s|measured",
            started.elapsed().as_secs_f64()
        );
    }
}

