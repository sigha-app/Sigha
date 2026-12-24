//! The two gradients that were wrong, checked against a difference of the function itself.

fn main() {
    // 1. The sum of relu'd embeddings: the derivative at one slot is one where that embedding's
    // own value is positive, and it does not depend on the sign of the sum.
    let tokens = [3usize, 7, 11];
    let mut embed = vec![0f32; 16 * 4];
    let mut seed = 12345u64;
    for value in embed.iter_mut() {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *value = ((seed >> 33) as f32 / (1u64 << 31) as f32) - 0.5;
    }
    let sum_of = |embed: &[f32], slot: usize| -> f32 {
        tokens.iter().map(|token| embed[token * 4 + slot].max(0.0)).sum()
    };
    let mut worst = 0f32;
    for slot in 0..4 {
        for token in tokens {
            let at = token * 4 + slot;
            let eps = 1e-3f32;
            let mut up = embed.clone();
            up[at] += eps;
            let mut down = embed.clone();
            down[at] -= eps;
            let numeric = (sum_of(&up, slot) - sum_of(&down, slot)) / (2.0 * eps);
            let analytic = if embed[at] > 0.0 { 1.0 } else { 0.0 };
            worst = worst.max((numeric - analytic).abs());
        }
    }
    println!("the embedding relu gate: largest difference {worst:.6} (a wrong gate, taken from the sign of the sum, differs by up to one)");

    // 2. The last level of a stack: its output is relu'd too, so the gate is read from that
    // level's own output, not set to one.
    let mut matrix = vec![0f32; 16];
    for (at, value) in matrix.iter_mut().enumerate() {
        *value = ((at as f32) - 7.5) * 0.13;
    }
    let input = [0.4f32, -1.2, 0.9, 0.3];
    let out_of = |matrix: &[f32], row: usize| -> f32 {
        let mut sum = 0f32;
        for col in 0..4 {
            sum += matrix[row * 4 + col] * input[col];
        }
        sum.max(0.0)
    };
    let mut worst = 0f32;
    for row in 0..4 {
        for col in 0..4 {
            let at = row * 4 + col;
            let eps = 1e-3f32;
            let mut up = matrix.clone();
            up[at] += eps;
            let mut down = matrix.clone();
            down[at] -= eps;
            let numeric = (out_of(&up, row) - out_of(&down, row)) / (2.0 * eps);
            let raw: f32 = (0..4).map(|c| matrix[row * 4 + c] * input[c]).sum();
            let analytic = if raw > 0.0 { input[col] } else { 0.0 };
            worst = worst.max((numeric - analytic).abs());
        }
    }
    println!("the last level's relu gate: largest difference {worst:.6} (a missing gate differs by the whole input wherever the level is off)");
}
