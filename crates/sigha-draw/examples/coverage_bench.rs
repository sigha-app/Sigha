//! A circle of twenty thousand segments swept into a 2048 square tile, timed, with a digest of
//! the tile so two runs can be compared byte for byte.

use sigha_draw::raster::scanline::{fill_edges_bbox_rule, Edge, Rule, SS};

fn digest(bytes: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for b in bytes {
        h ^= u64::from(*b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

fn main() {
    const SEGMENTS: usize = 20_000;
    let (w, h) = (2048u32, 2048u32);
    let (cx, cy, r) = (1024.0f32, 1024.0f32, 900.0f32);
    let ss = SS as f32;
    let mut edges = Vec::with_capacity(SEGMENTS);
    for i in 0..SEGMENTS {
        let a = std::f32::consts::TAU * i as f32 / SEGMENTS as f32;
        let b = std::f32::consts::TAU * (i + 1) as f32 / SEGMENTS as f32;
        edges.push(Edge {
            x0: (cx + r * a.cos()) * ss,
            y0: (cy + r * a.sin()) * ss,
            x1: (cx + r * b.cos()) * ss,
            y1: (cy + r * b.sin()) * ss,
        });
    }
    // a second shape: two circles that overlap, filled even-odd, so the sweep meets holes
    let mut two = Vec::with_capacity(2 * SEGMENTS);
    for (cx, cy, r) in [(820.0f32, 1024.0f32, 700.0f32), (1228.0, 1024.0, 700.0)] {
        for i in 0..SEGMENTS {
            let a = std::f32::consts::TAU * i as f32 / SEGMENTS as f32;
            let b = std::f32::consts::TAU * (i + 1) as f32 / SEGMENTS as f32;
            two.push(Edge {
                x0: (cx + r * a.cos()) * ss,
                y0: (cy + r * a.sin()) * ss,
                x1: (cx + r * b.cos()) * ss,
                y1: (cy + r * b.sin()) * ss,
            });
        }
    }
    let cases: [(&str, &Vec<Edge>, Rule); 2] =
        [("circle", &edges, Rule::NonZero), ("two circles, even odd", &two, Rule::EvenOdd)];
    for (name, list, rule) in cases {
        let mut best = f64::MAX;
        let mut tile = None;
        for _ in 0..5 {
            let start = std::time::Instant::now();
            let cov = fill_edges_bbox_rule(list, w, h, 0.0, 0.0, rule);
            let ms = start.elapsed().as_secs_f64() * 1e3;
            best = best.min(ms);
            tile = Some(cov);
        }
        let cov = tile.expect("a tile");
        let ink: u64 = cov.data.iter().map(|&v| u64::from(v)).sum();
        println!(
            "{name}: tile {}x{} at ({}, {}) | best {:.2} ms | ink {} | digest {:016x}",
            cov.w,
            cov.h,
            cov.x,
            cov.y,
            best,
            ink,
            digest(&cov.data)
        );
    }
}
