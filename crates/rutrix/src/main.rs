//! rutrix: one folder, one binary, one command.
//!
//! * `cargo run --release` checks every kernel against an f64 reference, times them, then
//!   runs a real transformer through them, if `MODEL` names one.
//! * `cargo run --release -- train ...` runs the training engine and the growing-network
//!   experiment (`-- train help` for the sub-commands).
//!
//! The bench measures the two primitives a CPU LLM forward pass needs (f32 GEMM for
//! prefill, Q4 dot/matvec for weight-bound decoding); the training engine reuses the GEMM.

use std::time::Instant;

use rutrix::gemm;
use rutrix::q4;

type GemmFn = fn(&[f32], &[f32], &mut [f32], usize, usize, usize, usize);

fn fill_random(v: &mut [f32], seed: u64) {
    let mut s = seed;
    for x in v.iter_mut() {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *x = ((s >> 40) as f32 / (1u64 << 24) as f32) * 2.0 - 1.0; // [-1, 1)
    }
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

/// One warm-up run (also returned for checking), then `reps` timed runs; median seconds.
fn bench<F: FnMut()>(reps: usize, mut f: F) -> f64 {
    f();
    let mut times = Vec::with_capacity(reps);
    for _ in 0..reps {
        let t = Instant::now();
        f();
        times.push(t.elapsed().as_secs_f64());
    }
    median(times)
}

fn print_usage() {
    println!(
        "rutrix - CPU LLM inference kernels + a small training engine (no dependencies)

usage:
  cargo run --release                      kernel bench, then a model through them (MODEL=path)
  cargo run --release -- ab                what the review-pass fixes cost, interleaved A/B
  cargo run --release -- train <cmd>       training engine (see `-- train help`)

env: THREADS=n  CTX=n  MODEL=/path.gguf  SKIP_MODEL=1  SKIP_KERNELS=1  SPEC=1  RUTRIX_NO_DOWNLOAD=1"
    );
}

/// Truthy environment flag: unset, empty, `0`, `false`, `no` and `off` all mean off, so
/// `SKIP_MODEL=0` no longer disables the model check the way a bare `is_err()` read did.
fn env_on(name: &str) -> bool {
    match std::env::var(name) {
        Ok(v) => {
            let v = v.trim().to_ascii_lowercase();
            !(v.is_empty() || v == "0" || v == "false" || v == "no" || v == "off")
        }
        Err(_) => false,
    }
}

/// A/B of the review-pass fixes against the behaviour they replaced, interleaved in one
/// process so drift (clock, temperature, background load) hits both sides equally.
///
/// The two fixes that could cost speed are the pool's panic handling (one `catch_unwind`
/// and one atomic guard per `run`) and the GEMM's zero-filled panel scratch (a memset per
/// call where the pre-fix code handed out uninitialised memory). Neither touches the
/// kernels. `cargo run --release -- ab` measures both against the shapes the bench uses.
/// `cargo run --release -- abdot`: the decode dot variants on the same DRAM-sized matrix, one
/// process, interleaved rounds, 1 thread. Prints GB/s of weights read (higher is better).
fn run_abdot() {
    // Qwen2.5-0.5B decode shapes: hidden 896 (28 blocks per row) and ffn 4864 (152 blocks),
    // plus 4096; each sized to ~58 MB, bigger than a laptop L3
    for ncols in [896usize, 4864, 4096] {
        let rows = 58_000_000 / (ncols / 32 * 18);
        abdot_shape(rows, ncols, 1);
    }
    // the same kernels with the matrix small enough to stay in L2 (~0.5 MB, repeated 100x per
    // round): no memory limit, so this shows the pure compute cost per block
    println!();
    println!("cache-resident (compute-bound) check, ~0.5 MB matrices x 100 passes:");
    for ncols in [896usize, 4864] {
        let rows = 500_000 / (ncols / 32 * 18) / 4 * 4;
        abdot_shape(rows, ncols, 100);
    }
}

fn abdot_shape(rows: usize, ncols: usize, passes: usize) {
    let bpr = q4::blocks_per_row(ncols);
    let mut row = vec![0.0f32; ncols];
    fill_random(&mut row, 5);
    let base = q4::quantize(&row);
    let mut wq = Vec::with_capacity(rows * bpr);
    for r in 0..rows {
        // cheap per-row variety without quantizing 24k rows
        let mut b = base.clone();
        for (i, blk) in b.iter_mut().enumerate() {
            blk.qs[(r + i) % 16] ^= (r as u8) & 0x33;
        }
        wq.extend_from_slice(&b);
    }
    let mut x = vec![0.0f32; ncols];
    fill_random(&mut x, 777);
    let xq = q4::quantize_x(&x);
    let bytes = (rows * bpr * q4::Q4_BLOCK_BYTES * passes) as f64;
    let variants: [(&str, usize, bool); 6] = [
        ("1 row            ", 1, false),
        ("1 row  + prefetch", 1, true),
        ("2 rows           ", 2, false),
        ("2 rows + prefetch", 2, true),
        ("4 rows           ", 4, false),
        ("4 rows + prefetch", 4, true),
    ];
    let mut out = vec![0.0f32; rows];
    let mut reference = vec![0.0f32; rows];
    q4::dot_rows_q4xq8(&wq, bpr, &xq, &mut reference, 1, false);
    let rep = q4::repack4(&wq, bpr);
    let mut times = vec![Vec::new(); variants.len() + 1];
    let mut out_rep = vec![0.0f32; rep.groups * 4];
    for _ in 0..7 {
        let t = Instant::now();
        for _ in 0..passes {
            q4::dot_rep4(&rep, 0, rep.groups, &xq, &mut out_rep);
        }
        times[variants.len()].push(t.elapsed().as_secs_f64());
        std::hint::black_box(&out_rep);
        for (vi, (_, g, pf)) in variants.iter().enumerate() {
            let t = Instant::now();
            for _ in 0..passes {
                q4::dot_rows_q4xq8(&wq, bpr, &xq, &mut out, *g, *pf);
            }
            times[vi].push(t.elapsed().as_secs_f64());
            std::hint::black_box(&out);
        }
    }
    println!("abdot: Q4xQ8 decode dot, {rows} rows x {ncols} = {:.1} MB read per round, 1 thread, median of 7 interleaved rounds", bytes / 1e6);
    q4::dot_rows_q4xq8(&wq, bpr, &xq, &mut out, 4, true);
    let maxrel = out.iter().zip(&reference).map(|(a, b)| ((a - b).abs() / b.abs().max(1e-3)) as f64).fold(0.0, f64::max);
    for (vi, (name, _, _)) in variants.iter().enumerate() {
        let t = median(times[vi].clone());
        println!("  {name}  {:>8.2} ms  {:>6.2} GB/s", t * 1e3, bytes / t / 1e9);
    }
    let t = median(times[variants.len()].clone());
    println!("  4-row repacked    {:>8.2} ms  {:>6.2} GB/s", t * 1e3, bytes / t / 1e9);
    let maxrel_rep = out_rep.iter().zip(&reference).map(|(a, b)| ((a - b).abs() / b.abs().max(1e-3)) as f64).fold(0.0, f64::max);
    println!("  max relative difference 4 rows+prefetch vs 1 row: {maxrel:.1e}; repacked vs 1 row: {maxrel_rep:.1e}");
    if !(maxrel_rep < 1e-3) {
        println!("  REPACKED KERNEL MISMATCH");
    }
}

/// `cargo run --release -- abgemm`: experimental integer prefill GEMM vs the f32 GEMM that
/// prefill uses, same Q4 weights, same activations, 1 thread, interleaved rounds.
fn run_abgemm() {
    for &(mrows, k, n) in &[(256usize, 896usize, 896usize), (256, 896, 4864), (256, 4864, 896)] {
        // keep each timing short: use a slice of n rows
        let n = n.min(512);
        let bpr = k / 32;
        let mut row = vec![0.0f32; k];
        let mut blocks = Vec::new();
        for r in 0..n {
            fill_random(&mut row, 3000 + r as u64);
            blocks.extend_from_slice(&q4::quantize(&row));
        }
        let rep = q4::repack4(&blocks, bpr);
        let t = rutrix::quant::QTensor::Q4 { blocks, cols: k, rep: None };
        let mut a = vec![0.0f32; mrows * k];
        fill_random(&mut a, 99);
        let pool = rutrix::pool::Pool::new(1);
        let mut c_f = vec![0.0f32; mrows * n];
        let mut c_i = vec![0.0f32; mrows * n];
        let flops = 2.0 * (mrows * k * n) as f64;
        let aq = q4::quantize_acts(&a, mrows, k);
        let mut tf = Vec::new();
        let mut ti = [Vec::new(), Vec::new(), Vec::new()];
        for _ in 0..5 {
            let s = Instant::now();
            t.matmul_into_pool(&a, mrows, &mut c_f, &pool);
            tf.push(s.elapsed().as_secs_f64());
            for (vi, rt) in [2usize, 3, 4].into_iter().enumerate() {
                let s = Instant::now();
                q4::gemm_rep4_int(&rep, &aq, &mut c_i, rt);
                ti[vi].push(s.elapsed().as_secs_f64());
            }
        }
        // exactness against the decode-path integer dot on the same quantized activations
        let mut exact = 0.0f64;
        let mut rms = 0.0f64;
        for v in &c_f {
            rms += (*v as f64) * (*v as f64);
        }
        rms = (rms / c_f.len() as f64).sqrt();
        {
            let mut xq = q4::XQ8::new();
            let wb = match &t { rutrix::quant::QTensor::Q4 { blocks, .. } => blocks, _ => unreachable!() };
            for j in (0..mrows).step_by(37) {
                q4::quantize_x_into(&a[j * k..(j + 1) * k], &mut xq);
                for r in (0..n).step_by(11) {
                    let d = q4::dot_q4xq8(&wb[r * bpr..(r + 1) * bpr], &xq) as f64;
                    exact = exact.max((d - c_i[j * n + r] as f64).abs() / rms);
                }
            }
        }
        let maxrel = c_f.iter().zip(&c_i).map(|(x, y)| ((x - y).abs() as f64) / rms).fold(0.0, f64::max);
        let f = median(tf);
        println!(
            "abgemm m={mrows} k={k} n={n}: f32 GEMM (incl. B pack) {:.1} GFLOPS | int GEMM tile 2/3/4 rows: {:.1} / {:.1} / {:.1} GFLOPS-equiv | max |int-f32|/rms {:.1e}, max |int - decode dot|/rms {:.1e}",
            flops / f / 1e9,
            flops / median(ti[0].clone()) / 1e9,
            flops / median(ti[1].clone()) / 1e9,
            flops / median(ti[2].clone()) / 1e9,
            maxrel,
            exact
        );
    }
}

fn run_ab(threads: usize) -> bool {
    use rutrix::gemm::{KC, MC, NC};
    use rutrix::pool::Pool;

    let rounds = 7usize;
    let (rows, ncols) = (1024usize, 4096usize);
    let n = 512usize;

    // the Q4 matvec shape
    let bpr = q4::blocks_per_row(ncols);
    let mut wq = Vec::with_capacity(rows * bpr);
    for r in 0..rows {
        let mut row = vec![0.0f32; ncols];
        fill_random(&mut row, 1000 + r as u64);
        wq.extend_from_slice(&q4::quantize(&row));
    }
    let mut x = vec![0.0f32; ncols];
    fill_random(&mut x, 777);
    let mut out_pool = vec![0.0f32; rows];
    let mut out_spawn = vec![0.0f32; rows];
    let pool = Pool::new(threads);

    // the GEMM shape
    let mut a = vec![0.0f32; n * n];
    let mut b = vec![0.0f32; n * n];
    fill_random(&mut a, 12345);
    fill_random(&mut b, 67890);
    let mut c = vec![0.0f32; n * n];

    // what the two fixes add per call, measured on their own
    let scratch_floats = threads * MC * KC + threads * KC * NC;

    let mut gemm_ms = Vec::new();
    let mut pool_ms = Vec::new();
    let mut spawn_ms = Vec::new();
    let mut scratch_us = Vec::new();
    let mut guard_us = Vec::new();
    for _ in 0..rounds {
        let t = Instant::now();
        gemm::sgemm_square_avx2(&a, &b, &mut c, n, threads);
        gemm_ms.push(t.elapsed().as_secs_f64() * 1e3);

        let t = Instant::now();
        q4::matvec_pool(&pool, &wq, ncols, &x, &mut out_pool);
        pool_ms.push(t.elapsed().as_secs_f64() * 1e3);

        let t = Instant::now();
        q4::matvec_avx2(&wq, ncols, &x, &mut out_spawn, threads);
        spawn_ms.push(t.elapsed().as_secs_f64() * 1e3);

        // the zero fill the sound scratch adds: same size, same allocation path
        let t = Instant::now();
        let v = vec![0.0f32; scratch_floats];
        std::hint::black_box(&v);
        drop(v);
        scratch_us.push(t.elapsed().as_secs_f64() * 1e6);

        // the pool's per-call panic guard: one empty job through the same path
        let t = Instant::now();
        pool.run(&|_i: usize| {});
        guard_us.push(t.elapsed().as_secs_f64() * 1e6);
    }

    let gm = median(gemm_ms.clone());
    let pm = median(pool_ms.clone());
    let sm = median(spawn_ms.clone());
    let sc = median(scratch_us.clone());
    let gu = median(guard_us.clone());

    println!();
    println!("ab: what the review-pass fixes cost, {threads} thread(s), {rounds} interleaved rounds (medians)");
    println!();
    println!("  {:<34}{:>10}  {:>10}  {:>8}", "shape", "median", "fix costs", "share");
    println!(
        "  {:<34}{:>8.3} ms  {:>7.1} us  {:>7.2}%   ({:.1} GFLOPS)",
        "f32 GEMM n=512 avx2",
        gm,
        sc,
        100.0 * (sc / 1e3) / gm,
        2.0 * (n * n * n) as f64 / (gm / 1e3) / 1e9
    );
    println!(
        "  {:<34}{:>8.3} ms  {:>7.1} us  {:>7.2}%   ({:.1} GFLOPS)",
        "Q4 matvec 1024x4096, pool",
        pm,
        gu,
        100.0 * (gu / 1e3) / pm,
        2.0 * (rows * ncols) as f64 / (pm / 1e3) / 1e9
    );
    println!("  {:<34}{:>8.3} ms  {:>10}  {:>7}   (spawn per call)", "Q4 matvec 1024x4096, no pool", sm, "-", "-");
    println!("  pool is {:.2}x the spawn-per-call matvec", sm / pm);
    println!();
    println!("  fix costs: GEMM = the {scratch_floats} f32 panel scratch zeroed per call (was");
    println!("  uninitialised memory); matvec = one catch_unwind + atomic guard per pool run.");
    println!();
    println!("  per-round ms, GEMM / pool matvec / spawn matvec:");
    for i in 0..rounds {
        println!("    {:>2}  {:>8.3}  {:>8.3}  {:>8.3}", i + 1, gemm_ms[i], pool_ms[i], spawn_ms[i]);
    }
    println!();
    println!("  Two runs of this on the same machine, minutes apart, differ by a few percent when");
    println!("  the CPU is thermally throttled or busy: compare the per-round rows, not one number");
    println!("  from one run against one number from another.");
    true
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        None | Some("bench") => {}
        Some("abgemm") => {
            if !rutrix::gemm::avx2_available() {
                println!("abgemm needs avx2+fma");
                std::process::exit(1);
            }
            run_abgemm();
            std::process::exit(0);
        }
        Some("abdot") => {
            if !rutrix::gemm::avx2_available() {
                println!("abdot needs avx2+fma");
                std::process::exit(1);
            }
            run_abdot();
            std::process::exit(0);
        }
        Some("ab") => {
            let threads: usize = std::env::var("THREADS").ok().and_then(|s| s.parse().ok()).filter(|&t| t >= 1).unwrap_or(2);
            if !rutrix::gemm::avx2_available() {
                println!("ab needs avx2+fma");
                std::process::exit(1);
            }
            run_ab(threads);
            return;
        }
        Some("train") => {
            rutrix::train::cli::run(&args[2..]);
            return;
        }
        Some("ocr") => {
            // rutrix ocr --model X.gguf --mmproj M.gguf --image page.ppm
            //           [--prompt "..."] [--max-tokens N] [--threads N] [--ctx N]
            let mut model = None;
            let mut mmproj = None;
            let mut image = None;
            let mut prompt = rutrix::ocr::DEFAULT_PROMPT.to_string();
            let mut max_tokens = 2048usize;
            let mut threads: usize = std::env::var("THREADS")
                .ok()
                .and_then(|s| s.parse().ok())
                .filter(|&t| t >= 1)
                .unwrap_or(4);
            let mut ctx: usize = std::env::var("CTX")
                .ok()
                .and_then(|s| s.parse().ok())
                .unwrap_or(8192);
            let mut i = 2;
            while i < args.len() {
                let take = |i: &mut usize| -> String {
                    *i += 1;
                    args.get(*i).cloned().unwrap_or_default()
                };
                match args[i].as_str() {
                    "--model" => model = Some(take(&mut i)),
                    "--mmproj" => mmproj = Some(take(&mut i)),
                    "--image" => image = Some(take(&mut i)),
                    "--prompt" => prompt = take(&mut i),
                    "--max-tokens" => max_tokens = take(&mut i).parse().unwrap_or(2048),
                    "--threads" => threads = take(&mut i).parse().unwrap_or(threads),
                    "--ctx" => ctx = take(&mut i).parse().unwrap_or(ctx),
                    other => {
                        eprintln!("ocr: unknown flag '{other}'");
                        std::process::exit(2);
                    }
                }
                i += 1;
            }
            let (Some(model), Some(mmproj), Some(image)) = (model, mmproj, image) else {
                eprintln!("usage: rutrix ocr --model X.gguf --mmproj M.gguf --image page.ppm [--prompt P] [--max-tokens N] [--threads N] [--ctx N]");
                std::process::exit(2);
            };
            let oargs = rutrix::ocr::OcrArgs {
                model: &model,
                mmproj: &mmproj,
                image: &image,
                prompt: &prompt,
                max_tokens,
                threads,
                ctx,
            };
            match rutrix::ocr::run(&oargs) {
                Ok(text) => println!("{text}"),
                Err(e) => {
                    eprintln!("ocr: {e}");
                    std::process::exit(1);
                }
            }
            return;
        }
        Some("vlresize") => {
            // rutrix vlresize in.ppm out.ppm   (smart-resize + bicubic, the ocr path's
            // image step, written back as a PPM so it can be diffed against Pillow)
            let (Some(inp), Some(outp)) = (args.get(2), args.get(3)) else {
                eprintln!("usage: rutrix vlresize in.ppm out.ppm");
                std::process::exit(2);
            };
            let img = rutrix::vlimg::load_ppm(inp).unwrap_or_else(|e| {
                eprintln!("vlresize: {e}");
                std::process::exit(1);
            });
            let (rw, rh) = rutrix::vlimg::smart_resize(img.w, img.h, 28, 8 * 28 * 28, 4096 * 28 * 28);
            let out = if (rw, rh) == (img.w, img.h) { img } else { rutrix::vlimg::resize_bicubic(&img, rw, rh) };
            let mut buf = format!("P6\n{} {}\n255\n", out.w, out.h).into_bytes();
            buf.extend_from_slice(&out.data);
            std::fs::write(outp, &buf).unwrap_or_else(|e| {
                eprintln!("vlresize: write {outp}: {e}");
                std::process::exit(1);
            });
            println!("{}x{} -> {}x{}", out.w, out.h, rw, rh);
            return;
        }
        Some("vitdump") => {
            // rutrix vitdump mmproj.gguf image.ppm out.bin   (vision tower embeddings as
            // raw f32 rows, for comparison against a reference implementation)
            let (Some(mmp), Some(imgp), Some(outp)) = (args.get(2), args.get(3), args.get(4)) else {
                eprintln!("usage: rutrix vitdump mmproj.gguf image.ppm out.bin [threads]");
                std::process::exit(2);
            };
            let threads: usize = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(4);
            let img = rutrix::vlimg::load_ppm(imgp).unwrap_or_else(|e| {
                eprintln!("vitdump: {e}");
                std::process::exit(1);
            });
            let mut g = rutrix::gguf::Gguf::open(mmp).unwrap_or_else(|e| {
                eprintln!("vitdump: {e}");
                std::process::exit(1);
            });
            let mean = [0.48145466f32, 0.4578275, 0.40821073];
            let std = [0.26862955f32, 0.2613026, 0.2757771];
            let (rw, rh) = rutrix::vlimg::smart_resize(img.w, img.h, 28, 8 * 28 * 28, 4096 * 28 * 28);
            let resized = if (rw, rh) == (img.w, img.h) { img } else { rutrix::vlimg::resize_bicubic(&img, rw, rh) };
            let norm = rutrix::vlimg::to_f32_norm(&resized, mean, std);
            let vit = rutrix::vit::Vit::load(&mut g).unwrap_or_else(|e| {
                eprintln!("vitdump: {e}");
                std::process::exit(1);
            });
            let pool = rutrix::pool::Pool::new(threads);
            let (embs, nx, ny) = vit.forward(&norm, rw, rh, &pool).unwrap_or_else(|e| {
                eprintln!("vitdump: {e}");
                std::process::exit(1);
            });
            let bytes: &[u8] = unsafe {
                std::slice::from_raw_parts(embs.as_ptr() as *const u8, embs.len() * 4)
            };
            std::fs::write(outp, bytes).unwrap_or_else(|e| {
                eprintln!("vitdump: write {outp}: {e}");
                std::process::exit(1);
            });
            println!("{} rows x {} dims, merged grid {}x{}", nx * ny, vit.out_dim, nx, ny);
            return;
        }
        Some("help") | Some("-h") | Some("--help") => {
            print_usage();
            return;
        }
        Some(other) => {
            eprintln!("unknown command '{other}'\n");
            print_usage();
            std::process::exit(2);
        }
    }
    let threads: usize = std::env::var("THREADS")
        .ok()
        .and_then(|s| s.parse().ok())
        .filter(|&t| t >= 1)
        .unwrap_or(2);
    let has_avx2 = gemm::avx2_available();

    println!("rutrix bench - CPU LLM kernels (f32 GEMM + Q4 dot)");
    println!("  runtime avx2+fma : {}", if has_avx2 { "yes" } else { "NO (AVX2 kernels skipped)" });
    println!(
        "  build target-cpu : {}",
        if cfg!(target_feature = "avx2") && cfg!(target_feature = "fma") {
            "avx2+fma enabled at compile time"
        } else {
            "baseline (no avx2 at compile time) - the AVX2 kernel still enables it itself, other code does not"
        }
    );
    println!("  threads          : {threads} (THREADS=n to change)");
    println!();

    let mut all_ok = true;
    if !env_on("SKIP_KERNELS") {
    // ---------------- f32 GEMM: correctness on odd sizes ----------------
    print!("gemm self-check (m,k,n = 1,5,6,7,16,17,37,100,131,257 x threads 1,2,3) vs f64 ... ");
    let mut ok = true;
    for &(m, k, n) in &[
        (1usize, 1usize, 1usize),
        (5, 7, 5),
        (6, 6, 6),
        (7, 33, 17),
        (16, 16, 16),
        (17, 18, 19),
        (37, 37, 37),
        (100, 100, 100),
        (131, 65, 131),
        (257, 257, 257),
    ] {
        let mut a = vec![0.0f32; m * k];
        let mut b = vec![0.0f32; k * n];
        fill_random(&mut a, 1 + (m * k) as u64);
        fill_random(&mut b, 99 + (k * n) as u64);
        let r = gemm::reference_f64(&a, &b, m, k, n);
        let mut c = vec![0.0f32; m * n];
        let mut kernels: Vec<(&str, GemmFn)> = vec![
            ("naive", gemm::sgemm_naive),
            ("blocked scalar", gemm::sgemm_blocked_scalar),
        ];
        if has_avx2 {
            kernels.push(("blocked avx2", gemm::sgemm_blocked_avx2));
        }
        for (name, f) in kernels {
            for &th in &[1usize, 2, 3] {
                c.fill(f32::NAN);
                f(&a, &b, &mut c, m, k, n, th);
                let e = gemm::max_rel_err(&c, &r);
                if !(e < 1e-4) {
                    println!("\nSELF-CHECK FAIL: {name} m={m} k={k} n={n} threads={th} rel_err={e:.2e}");
                    ok = false;
                }
            }
        }
    }
    println!("{}", if ok { "ok" } else { "FAILED" });
    if !ok {
        std::process::exit(1);
    }

    // ---------------- f32 GEMM: timing ----------------
    let ghz = 3.0f64; // ASSUMPTION, not measured; peak = 32 FLOPs/cycle/core * GHz * threads
    let peak = 32.0 * ghz * threads as f64;
    println!();
    println!(
        "f32 GEMM, square n, {threads} thread(s). Peak {peak:.0} GFLOPS is an ASSUMPTION \
         (32 FLOPs/cycle/core x {ghz} GHz x {threads})."
    );
    println!(
        "{:<20} {:>5} {:>10} {:>9} {:>7} {:>10} {}",
        "kernel", "n", "median s", "GFLOPS", "%peak", "rel.err", "check"
    );
    for &n in &[128usize, 256, 512] {
        let mut a = vec![0.0f32; n * n];
        let mut b = vec![0.0f32; n * n];
        fill_random(&mut a, 12345);
        fill_random(&mut b, 67890);
        let r = gemm::reference_f64(&a, &b, n, n, n);
            let mut c = vec![0.0f32; n * n];
        let mut kernels: Vec<(&str, GemmFn)> = vec![
            ("naive ijk", gemm::sgemm_naive),
            ("blocked scalar", gemm::sgemm_blocked_scalar),
        ];
        if has_avx2 {
            kernels.push(("blocked avx2 6x16", gemm::sgemm_blocked_avx2));
        }
        for (name, f) in kernels {
            c.fill(f32::NAN);
            let reps = if n >= 512 { 3 } else { 5 };
            let t = bench(reps, || f(&a, &b, &mut c, n, n, n, threads));
            let e = gemm::max_rel_err(&c, &r);
            let gf = 2.0 * (n as f64).powi(3) / t / 1e9;
            let good = e < 1e-4;
            all_ok &= good;
            println!(
                "{:<20} {:>5} {:>10.5} {:>9.2} {:>6.1}% {:>10.1e} {}",
                name,
                n,
                t,
                gf,
                100.0 * gf / peak,
                e,
                if good { "OK" } else { "FAIL" }
            );
        }
    }

    // ---------------- Q4 ----------------
    println!();
    let mut w = vec![0.0f32; 4096];
    fill_random(&mut w, 4242);
    let blocks = q4::quantize(&w);
    let deq = q4::dequantize(&blocks);
    let mut max_abs = 0.0f64;
    let mut sq = 0.0f64;
    let mut amax = 0.0f64;
    for (x, y) in w.iter().zip(&deq) {
        let d = (*x as f64 - *y as f64).abs();
        max_abs = max_abs.max(d);
        sq += d * d;
        amax = amax.max((*x as f64).abs());
    }
    let rms = (sq / w.len() as f64).sqrt();
    println!(
        "Q4 round-trip, 4096 weights: {} blocks, {} bytes ({:.2} bits/weight)",
        blocks.len(),
        blocks.len() * q4::Q4_BLOCK_BYTES,
        8.0 * (blocks.len() * q4::Q4_BLOCK_BYTES) as f64 / w.len() as f64
    );
    println!(
        "  weight range +-{amax:.3}, max abs err {max_abs:.2e}, rms err {rms:.2e} (4-bit: err <= max/14 per block by construction)"
    );

    let x = {
        let mut v = vec![0.0f32; 4096];
        fill_random(&mut v, 777);
        v
    };
    println!();
    println!("Q4 dot product, 4096 weights (one row of a quantized matrix):");
    let d_scalar = q4::dot_scalar(&blocks, &x);
    let reps = 200;
    let ts = bench(reps, || {
        std::hint::black_box(q4::dot_scalar(&blocks, &x));
    });
    let bytes = (blocks.len() * q4::Q4_BLOCK_BYTES + x.len() * 4) as f64;
    println!("  scalar    {:>10.2} us/dot  {:>7.2} GB/s", ts * 1e6, bytes / ts / 1e9);
    if has_avx2 {
        let d_avx = q4::dot_avx2(&blocks, &x);
        let ta = bench(reps, || {
            std::hint::black_box(q4::dot_avx2(&blocks, &x));
        });
        println!("  avx2      {:>10.2} us/dot  {:>7.2} GB/s", ta * 1e6, bytes / ta / 1e9);
        let rel = (d_scalar - d_avx).abs() as f64 / d_scalar.abs().max(1e-9) as f64;
        println!("  scalar vs avx2: {d_scalar:.6} vs {d_avx:.6} (rel diff {rel:.1e})");
        if !(rel < 1e-4) {
            all_ok = false;
        }
    }

    // quantized matvec, the decode-time shape: rows x 4096 columns
    let (rows, ncols) = (1024usize, 4096usize);
    let bpr = q4::blocks_per_row(ncols);
    let mut wq = Vec::with_capacity(rows * bpr);
    for r in 0..rows {
        let mut row = vec![0.0f32; ncols];
        fill_random(&mut row, 1000 + r as u64);
        wq.extend_from_slice(&q4::quantize(&row));
    }
    let mut out = vec![0.0f32; rows];
    let qbytes = (wq.len() * q4::Q4_BLOCK_BYTES) as f64;
    println!();
    println!(
        "Q4 matvec, {rows} rows x {ncols} cols = {:.1} MB of weights, {threads} thread(s):",
        qbytes / 1e6
    );
    let tms = bench(5, || q4::matvec_scalar(&wq, ncols, &x, &mut out, threads));
    println!(
        "  scalar    {:>8.2} ms/op  {:>6.2} GFLOPS  {:>6.2} GB/s",
        tms * 1e3,
        2.0 * (rows * ncols) as f64 / tms / 1e9,
        qbytes / tms / 1e9
    );
    if has_avx2 {
        let tma = bench(5, || q4::matvec_avx2(&wq, ncols, &x, &mut out, threads));
        println!(
            "  avx2      {:>8.2} ms/op  {:>6.2} GFLOPS  {:>6.2} GB/s",
            tma * 1e3,
            2.0 * (rows * ncols) as f64 / tma / 1e9,
            qbytes / tma / 1e9
        );
    }

    // persistent pool vs spawn-per-call, same matrix (hypothesis check, not a conclusion)
    {
        let pool = rutrix::pool::Pool::new(threads);
        let mut out_p = vec![0.0f32; rows];
        let tp = bench(5, || q4::matvec_pool(&pool, &wq, ncols, &x, &mut out_p));
        println!(
            "  pool      {:>8.2} ms/op  {:>6.2} GFLOPS  {:>6.2} GB/s   (persistent threads)",
            tp * 1e3,
            2.0 * (rows * ncols) as f64 / tp / 1e9,
            qbytes / tp / 1e9
        );
        let mut out_s = vec![0.0f32; rows];
        // the reference kernel has to be one this CPU can run: calling matvec_avx2
        // unconditionally panicked on a machine without AVX2+FMA
        if has_avx2 {
            q4::matvec_avx2(&wq, ncols, &x, &mut out_s, threads);
        } else {
            q4::matvec_scalar(&wq, ncols, &x, &mut out_s, threads);
        }
        let ok = out_p.iter().zip(&out_s).all(|(a, b)| (a - b).abs() <= 1e-4 * b.abs().max(1.0));
        println!("  pool vs spawn-per-call output match: {}", if ok { "ok" } else { "FAIL" });
        if !ok {
            all_ok = false;
        }
    }

    // large matvec: weight-streaming bandwidth. Sizes of real model layers; the last one is
    // meant to exceed typical L3 caches so the number reflects RAM, not cache.
    println!();
    println!("Large Q4 matvec (memory bandwidth), persistent pool, {threads} thread(s):");
    println!("  shape            weights MB   ms/op    GB/s");
    for (rows, ncols) in [(4096usize, 4096usize), (11008, 4096), (32768, 4096)] {
        let bpr = q4::blocks_per_row(ncols);
        let mut wq = Vec::with_capacity(rows * bpr);
        let mut row = vec![0.0f32; ncols];
        for r in 0..rows {
            fill_random(&mut row, 5000 + (r % 64) as u64); // 64 distinct rows, repeated: fast to build
            wq.extend_from_slice(&q4::quantize(&row));
        }
        let mut xl = vec![0.0f32; ncols];
        fill_random(&mut xl, 77);
        let mut out = vec![0.0f32; rows];
        let pool = rutrix::pool::Pool::new(threads);
        let t = bench(5, || q4::matvec_pool(&pool, &wq, ncols, &xl, &mut out));
        let bytes = (wq.len() * q4::Q4_BLOCK_BYTES) as f64;
        println!("  {rows:>5} x {ncols:<5}  {:>9.1}  {:>7.2}  {:>6.2}", bytes / 1e6, t * 1e3, bytes / t / 1e9);
    }
    println!("  (single-run medians; compare with your RAM's rated bandwidth before drawing conclusions)");

    // ---------------- RAM ceiling vs Q4 matvec ----------------
    // Read and copy buffers are 256 MB (far above any desktop L3). The matvec uses the
    // 32768 x 4096 Q4 matrix (84 MB), same pool and thread count in each row.
    {
        let words = 32 * 1024 * 1024; // 256 MB of u64
        println!();
        println!("RAM ceiling vs Q4 matvec (read buf 256 MB, copy 256 MB -> 256 MB, matvec 84 MB):");
        let src = rutrix::membw::make_buf(words);
        let mut dst = vec![0u64; words];
        let (rows, ncols) = (32768usize, 4096usize);
        let bpr = q4::blocks_per_row(ncols);
        let mut wq = Vec::with_capacity(rows * bpr);
        let mut row = vec![0.0f32; ncols];
        for r in 0..rows {
            fill_random(&mut row, 5000 + (r % 64) as u64);
            wq.extend_from_slice(&q4::quantize(&row));
        }
        let mut xl = vec![0.0f32; ncols];
        fill_random(&mut xl, 77);
        let mut out = vec![0.0f32; rows];
        let wbytes = (wq.len() * q4::Q4_BLOCK_BYTES) as f64;
        println!("  threads   read GB/s   copy GB/s (r+w)   Q4 matvec f32   Q4xQ8 int   int / read");
        for th in [1usize, 2, 4] {
            let pool = rutrix::pool::Pool::new(th);
            let rd = rutrix::membw::bench_read(&pool, &src, 5);
            let cp = rutrix::membw::bench_copy(&pool, &src, &mut dst, 5);
            let t = bench(5, || q4::matvec_pool(&pool, &wq, ncols, &xl, &mut out));
            let mv = wbytes / t / 1e9;
            let ti = bench(5, || q4::matvec_pool_int(&pool, &wq, ncols, &xl, &mut out));
            let mvi = wbytes / ti / 1e9;
            println!("  {th:>7}   {rd:>9.2}   {cp:>15.2}   {mv:>13.2}   {mvi:>9.2}   {:>9.0}%", 100.0 * mvi / rd);
        }
        println!("  read = streaming sum over 256 MB (practical ceiling for a weight-streaming matvec).");
        println!("  copy counts read+write traffic. 'matvec / read' near 100% = RAM-bound, so only");
        println!("  smaller weights (Q4 -> lower bits) or more bandwidth help; far below = compute/overhead-bound.");
        println!("  Needs ~0.6 GB RAM. Threads above your core count will not scale.");
    }

    println!();
    println!("Note: a sandbox with one core measures one core, whatever THREADS says.");
    } // SKIP_KERNELS

    // ---------------- transformer: a real model through the same kernels ----------------
    if !env_on("SKIP_MODEL") {
        all_ok &= rutrix::model::run_demo(threads);
    }

    // ---------------- speculative decoding: draft + target ----------------
    // Opt-in (SPEC=1): with a 3:1 target:draft size ratio the 0.5B/1.5B pair measured
    // slower than the target alone on the user's PC at every thread count (0.88x at
    // best), so a plain `cargo run --release` skips it. The code stays: it pays when the
    // target is much bigger than the draft. Runs last so only one model is in RAM at a time.
    if env_on("SPEC") {
        all_ok &= rutrix::spec::run_spec(threads);
    }

    if !all_ok {
        println!("SOME CHECKS FAILED");
        std::process::exit(1);
    }
    println!("all checks passed");
}
