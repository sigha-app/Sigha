//! The Qwen2-VL vision tower (the `clip` GGUF with `qwen2vl_merger`), run through
//! rutrix's own kernels: patch conv as one GEMM, 32 full-attention blocks (LayerNorm,
//! vision M-RoPE, GELU-quick FFN), then the x2 merger (LayerNorm -> 4x concat ->
//! GELU MLP) producing one 1536-d embedding per 28x28 pixel block.
//!
//! Every step mirrors llama.cpp's `mtmd_graph_qwen2vl` (see the comments), because the
//! end-to-end check is a text comparison against `llama-mtmd-cli` with the same weights.
//! Qwen2-VL (unlike 2.5-VL) uses FULL attention on every layer (llama.cpp sets
//! `n_wa_pattern = 0`), LayerNorm (not RMSNorm), and `gelu_quick` in the FFN (no
//! `clip.use_gelu` key in the mmproj), `gelu` (tanh) in the merger.

use crate::f16::f16_from_le;
use crate::gemm;
use crate::gguf::Gguf;
use crate::pool::Pool;
use crate::quant::QTensor;

const D: usize = 1280; // vision embedding width
const HEADS: usize = 16;
const HD: usize = 80; // head dim
const PATCH: usize = 14;
const MERGE: usize = 2;
const LN_EPS: f32 = 1e-6;

struct VitLayer {
    ln1w: Vec<f32>,
    ln1b: Vec<f32>,
    wq: QTensor,
    bq: Vec<f32>,
    wk: QTensor,
    bk: Vec<f32>,
    wv: QTensor,
    bv: Vec<f32>,
    wo: QTensor,
    bo: Vec<f32>,
    ln2w: Vec<f32>,
    ln2b: Vec<f32>,
    ffn_up: QTensor,
    b_up: Vec<f32>,
    ffn_down: QTensor,
    b_down: Vec<f32>,
}

pub struct Vit {
    /// Summed temporal-merge patch kernels as an F32 matrix (1280 rows x 588 cols):
    /// conv2d(k0, img) + conv2d(k1, img) == conv2d(k0+k1, img) because both kernels see
    /// the same image (llama.cpp `build_inp_temporal_merge` uses the same pixels twice).
    patch_k: QTensor,
    layers: Vec<VitLayer>,
    post_ln_w: Vec<f32>,
    post_ln_b: Vec<f32>,
    mm0: QTensor,
    b0: Vec<f32>,
    mm2: QTensor,
    b2: Vec<f32>,
    pub out_dim: usize,
}

fn read_f32(g: &mut Gguf, name: &str) -> Result<Vec<f32>, String> {
    let raw = g.read_raw(name)?;
    if raw.len() % 4 != 0 {
        return Err(format!("{name}: F32 payload size {}", raw.len()));
    }
    Ok(raw
        .as_chunks::<4>().0.iter()
        .map(|b| f32::from_le_bytes([b[0], b[1], b[2], b[3]]))
        .collect())
}

fn read_q(g: &mut Gguf, name: &str) -> Result<QTensor, String> {
    let info = g
        .tensor(name)
        .ok_or_else(|| format!("missing tensor {name}"))?;
    let (ty, cols, rows) = (info.ty, info.cols(), info.rows());
    let raw = g.read_raw(name)?;
    Ok(QTensor::from_gguf(ty, &raw, cols, rows))
}

impl Vit {
    pub fn load(g: &mut Gguf) -> Result<Vit, String> {
        // patch kernels: F16, layout (dx, dy, c, o) with index dx + 14*dy + 196*c + 588*o.
        let read_kernel = |g: &mut Gguf, name: &str| -> Result<Vec<f32>, String> {
            let raw = g.read_raw(name)?;
            let want = PATCH * PATCH * 3 * D * 2;
            if raw.len() != want {
                return Err(format!("{name}: F16 payload {} != {want}", raw.len()));
            }
            Ok(raw.as_chunks::<2>().0.iter().map(|b| f16_from_le(b)).collect())
        };
        let k0 = read_kernel(g, "v.patch_embd.weight")?;
        let k1 = read_kernel(g, "v.patch_embd.weight.1")?;
        let mut kdata = vec![0.0f32; D * PATCH * PATCH * 3];
        for o in 0..D {
            for k in 0..PATCH * PATCH * 3 {
                kdata[o * 588 + k] = k0[k + 588 * o] + k1[k + 588 * o];
            }
        }
        let patch_k = QTensor::F32 { data: kdata, cols: 588 };

        let n_layers = g
            .u32_of("clip.vision.block_count")
            .ok_or("missing clip.vision.block_count")? as usize;
        let mut layers = Vec::with_capacity(n_layers);
        for i in 0..n_layers {
            let p = format!("v.blk.{i}");
            layers.push(VitLayer {
                ln1w: read_f32(g, &format!("{p}.ln1.weight"))?,
                ln1b: read_f32(g, &format!("{p}.ln1.bias"))?,
                wq: read_q(g, &format!("{p}.attn_q.weight"))?,
                bq: read_f32(g, &format!("{p}.attn_q.bias"))?,
                wk: read_q(g, &format!("{p}.attn_k.weight"))?,
                bk: read_f32(g, &format!("{p}.attn_k.bias"))?,
                wv: read_q(g, &format!("{p}.attn_v.weight"))?,
                bv: read_f32(g, &format!("{p}.attn_v.bias"))?,
                wo: read_q(g, &format!("{p}.attn_out.weight"))?,
                bo: read_f32(g, &format!("{p}.attn_out.bias"))?,
                ln2w: read_f32(g, &format!("{p}.ln2.weight"))?,
                ln2b: read_f32(g, &format!("{p}.ln2.bias"))?,
                ffn_up: read_q(g, &format!("{p}.ffn_up.weight"))?,
                b_up: read_f32(g, &format!("{p}.ffn_up.bias"))?,
                ffn_down: read_q(g, &format!("{p}.ffn_down.weight"))?,
                b_down: read_f32(g, &format!("{p}.ffn_down.bias"))?,
            });
        }
        let mm0 = read_q(g, "mm.0.weight")?;
        let b0 = read_f32(g, "mm.0.bias")?;
        let mm2 = read_q(g, "mm.2.weight")?;
        let b2 = read_f32(g, "mm.2.bias")?;
        let out_dim = mm2.rows();
        Ok(Vit {
            patch_k,
            layers,
            post_ln_w: read_f32(g, "v.post_ln.weight")?,
            post_ln_b: read_f32(g, "v.post_ln.bias")?,
            mm0,
            b0,
            mm2,
            b2,
            out_dim,
        })
    }

    /// `img` is the normalized channel-planar image (`c*w*h + y*w + x`), `w`/`h` its
    /// smart-resized dimensions (multiples of 28). Returns the image embeddings
    /// (`(w/28)*(h/28)` rows x `out_dim`) in merged-raster order plus the merged grid.
    pub fn forward(
        &self,
        img: &[f32],
        w: usize,
        h: usize,
        pool: &Pool,
    ) -> Result<(Vec<f32>, usize, usize), String> {
        assert!(w % (PATCH * MERGE) == 0 && h % (PATCH * MERGE) == 0);
        let pw = w / PATCH;
        let ph = h / PATCH;
        let n = pw * ph;
        let plane = w * h;
        let d = D;

        // patch embedding: gather A (n x 588), one GEMM with the summed kernels.
        let mut a = vec![0.0f32; n * 588];
        for py in 0..ph {
            for px in 0..pw {
                let p = py * pw + px;
                let row = &mut a[p * 588..(p + 1) * 588];
                for c in 0..3 {
                    let base = c * plane + py * PATCH * w + px * PATCH;
                    for dy in 0..PATCH {
                        for dx in 0..PATCH {
                            row[dx + PATCH * dy + PATCH * PATCH * c] =
                                img[base + dy * w + dx];
                        }
                    }
                }
            }
        }
        let mut x = vec![0.0f32; n * d];
        self.patch_k.matmul_into_pool(&a, n, &mut x, pool);
        drop(a);

        // Reorder into 2x2-block order (llama.cpp arranges both the embeddings and the
        // position ids this way; the merger then just groups 4 consecutive rows).
        let nx = pw / MERGE; // merged grid
        let ny = ph / MERGE;
        let mut perm = vec![0usize; n];
        let mut pos_y = vec![0i32; n];
        let mut pos_x = vec![0i32; n];
        for ty in 0..ny {
            for tx in 0..nx {
                for (sub, &(dy, dx)) in [(0usize, 0usize), (0, 1), (1, 0), (1, 1)].iter().enumerate() {
                    let i = (ty * nx + tx) * 4 + sub;
                    let (py, px) = (2 * ty + dy, 2 * tx + dx);
                    perm[i] = py * pw + px;
                    pos_y[i] = py as i32;
                    pos_x[i] = px as i32;
                }
            }
        }
        let mut xr = vec![0.0f32; n * d];
        for i in 0..n {
            xr[i * d..(i + 1) * d].copy_from_slice(&x[perm[i] * d..(perm[i] + 1) * d]);
        }
        let mut x = xr;

        // vision M-RoPE inverse frequencies: theta_j = 10000^(-2j/40), j global 0..39;
        // pairs (j, j+40); sections {20,20,20,20}: j < 20 -> y, j >= 20 -> x.
        let inv40: Vec<f32> = (0..40).map(|j| 10000f32.powf(-2.0 * j as f32 / 40.0)).collect();

        let mut hbuf = vec![0.0f32; n * d];
        let mut q = vec![0.0f32; n * d];
        let mut kbuf = vec![0.0f32; n * d];
        let mut vbuf = vec![0.0f32; n * d];
        let mut attn = vec![0.0f32; n * d];
        let mut obuf = vec![0.0f32; n * d];
        let n_ff = self.layers[0].ffn_up.rows();
        let mut gbuf = vec![0.0f32; n * n_ff];

        for layer in &self.layers {
            ln_rows(&x, n, d, &layer.ln1w, &layer.ln1b, &mut hbuf, pool);
            layer.wq.matmul_into_pool(&hbuf, n, &mut q, pool);
            layer.wk.matmul_into_pool(&hbuf, n, &mut kbuf, pool);
            layer.wv.matmul_into_pool(&hbuf, n, &mut vbuf, pool);
            add_bias_rows(&mut q, &layer.bq, pool);
            add_bias_rows(&mut kbuf, &layer.bk, pool);
            add_bias_rows(&mut vbuf, &layer.bv, pool);
            vision_rope(&mut q, &pos_y, &pos_x, &inv40, pool);
            vision_rope(&mut kbuf, &pos_y, &pos_x, &inv40, pool);
            attention(&q, &kbuf, &vbuf, n, &mut attn, pool);
            layer.wo.matmul_into_pool(&attn, n, &mut obuf, pool);
            add_bias_rows(&mut obuf, &layer.bo, pool);
            add_rows(&mut x, &obuf, pool);

            ln_rows(&x, n, d, &layer.ln2w, &layer.ln2b, &mut hbuf, pool);
            layer.ffn_up.matmul_into_pool(&hbuf, n, &mut gbuf, pool);
            add_bias_rows(&mut gbuf, &layer.b_up, pool);
            for v in gbuf.iter_mut() {
                // gelu_quick: x * sigmoid(1.702 x)  (mmproj has no clip.use_gelu key)
                *v = *v / (1.0 + (-1.702f32 * *v).exp());
            }
            layer.ffn_down.matmul_into_pool(&gbuf, n, &mut obuf, pool);
            add_bias_rows(&mut obuf, &layer.b_down, pool);
            add_rows(&mut x, &obuf, pool);
        }

        ln_rows(&x, n, d, &self.post_ln_w, &self.post_ln_b, &mut hbuf, pool);

        // merger: group 4 consecutive (2x2 block) rows -> mm.0 -> gelu(tanh) -> mm.2
        let nm = n / 4;
        let mut xm = vec![0.0f32; nm * 4 * d];
        xm.copy_from_slice(&hbuf[..nm * 4 * d]); // block order already groups the four
        let hidden = self.mm0.rows();
        let mut h1 = vec![0.0f32; nm * hidden];
        self.mm0.matmul_into_pool(&xm, nm, &mut h1, pool);
        add_bias_rows(&mut h1, &self.b0, pool);
        for v in h1.iter_mut() {
            let x = *v;
            // ggml GELU (tanh approximation)
            *v = 0.5 * x * (1.0 + (0.7978845608028654f32 * x * (1.0 + 0.044715 * x * x)).tanh());
        }
        let mut out = vec![0.0f32; nm * self.out_dim];
        self.mm2.matmul_into_pool(&h1, nm, &mut out, pool);
        add_bias_rows(&mut out, &self.b2, pool);
        Ok((out, nx, ny))
    }
}

/// LayerNorm (mean/variance, biased) row-wise, threaded over rows.
fn ln_rows(x: &[f32], n: usize, d: usize, w: &[f32], b: &[f32], out: &mut [f32], pool: &Pool) {
    let xp = x.as_ptr() as usize;
    let op = out.as_mut_ptr() as usize;
    par_rows(pool, n, |r0, r1| {
        for i in r0..r1 {
            // SAFETY: disjoint rows.
            let (xr, orow) = unsafe {
                (
                    std::slice::from_raw_parts((xp as *const f32).add(i * d), d),
                    std::slice::from_raw_parts_mut((op as *mut f32).add(i * d), d),
                )
            };
            let mean = xr.iter().sum::<f32>() / d as f32;
            let var = xr.iter().map(|v| (v - mean) * (v - mean)).sum::<f32>() / d as f32;
            let inv = 1.0 / (var + LN_EPS).sqrt();
            for j in 0..d {
                orow[j] = (xr[j] - mean) * inv * w[j] + b[j];
            }
        }
    });
}

fn add_bias_rows(x: &mut [f32], b: &[f32], pool: &Pool) {
    let d = b.len();
    let n = x.len() / d;
    let xp = x.as_mut_ptr() as usize;
    par_rows(pool, n, |r0, r1| {
        for i in r0..r1 {
            // SAFETY: disjoint rows.
            let xr = unsafe { std::slice::from_raw_parts_mut((xp as *mut f32).add(i * d), d) };
            for j in 0..d {
                xr[j] += b[j];
            }
        }
    });
}

fn add_rows(x: &mut [f32], o: &[f32], pool: &Pool) {
    let len = x.len();
    let d = 8192;
    let xp = x.as_mut_ptr() as usize;
    let op = o.as_ptr() as usize;
    par_rows(pool, len.div_ceil(d), |r0, r1| {
        let a = r0 * d;
        let b = (r1 * d).min(len);
        // SAFETY: disjoint element ranges.
        let (xs, os) = unsafe {
            (
                std::slice::from_raw_parts_mut((xp as *mut f32).add(a), b - a),
                std::slice::from_raw_parts((op as *const f32).add(a), b - a),
            )
        };
        for i in 0..xs.len() {
            xs[i] += os[i];
        }
    });
}

fn par_rows(pool: &Pool, n: usize, f: impl Fn(usize, usize) + Sync) {
    let nt = pool.threads().min(n).max(1);
    pool.run(&|t| {
        if t >= nt {
            return;
        }
        let chunk = n.div_ceil(nt);
        let r0 = t * chunk;
        let r1 = ((t + 1) * chunk).min(n);
        if r0 < r1 {
            f(r0, r1);
        }
    });
}

/// Vision M-RoPE on q or k (n rows x 16 heads x 80): pairs (j, j+40), j global,
/// angle = pos * 10000^(-2j/40), pos = y for j < 20, x for j >= 20.
fn vision_rope(v: &mut [f32], pos_y: &[i32], pos_x: &[i32], inv40: &[f32], pool: &Pool) {
    let n = pos_y.len();
    let vp = v.as_mut_ptr() as usize;
    par_rows(pool, n, |r0, r1| {
        for i in r0..r1 {
            // SAFETY: disjoint rows.
            let row = unsafe { std::slice::from_raw_parts_mut((vp as *mut f32).add(i * D), D) };
            let (py, px) = (pos_y[i] as f32, pos_x[i] as f32);
            for hd in 0..HEADS {
                let base = hd * HD;
                for j in 0..40 {
                    let pos = if j < 20 { py } else { px };
                    let ang = pos * inv40[j];
                    let (s, c) = ang.sin_cos();
                    let a = row[base + j];
                    let b = row[base + j + 40];
                    row[base + j] = a * c - b * s;
                    row[base + j + 40] = a * s + b * c;
                }
            }
        }
    });
}

/// Full (non-causal) attention for all 16 heads, exact softmax per query row, queries
/// processed in chunks so the score matrix stays bounded. ggml materializes the whole
/// scores tensor and applies `soft_max` with the same max-subtract normalization, so the
/// values match to GEMM rounding.
fn attention(q: &[f32], k: &[f32], v: &[f32], n: usize, out: &mut [f32], pool: &Pool) {
    const QC: usize = 512; // query rows per chunk (512 x 16384 scores = 32 MB worst case)
    let inv_sqrt_hd = 1.0 / (HD as f32).sqrt();
    let qp = q.as_ptr() as usize;
    let kp = k.as_ptr() as usize;
    let vp = v.as_ptr() as usize;
    let op = out.as_mut_ptr() as usize;
    let nt = pool.threads().min(HEADS).max(1);
    pool.run(&|t| {
        if t >= nt {
            return;
        }
        // per-head contiguous copies: q (n x 80), k transposed (80 x n), v (n x 80)
        let mut qh = vec![0.0f32; n * HD];
        let mut kht = vec![0.0f32; n * HD];
        let mut vh = vec![0.0f32; n * HD];
        let mut scores = vec![0.0f32; QC * n];
        let mut oc = vec![0.0f32; QC * HD];
        let mut hd = t;
        while hd < HEADS {
            // SAFETY: sources are read-only; each head writes a disjoint column slice of
            // every output row, and a head is owned by exactly one participant.
            let (qs, ks, vs) = unsafe {
                (
                    std::slice::from_raw_parts(qp as *const f32, n * D),
                    std::slice::from_raw_parts(kp as *const f32, n * D),
                    std::slice::from_raw_parts(vp as *const f32, n * D),
                )
            };
            for i in 0..n {
                let src = i * D + hd * HD;
                qh[i * HD..(i + 1) * HD].copy_from_slice(&qs[src..src + HD]);
                vh[i * HD..(i + 1) * HD].copy_from_slice(&vs[src..src + HD]);
                for j in 0..HD {
                    kht[j * n + i] = ks[src + j];
                }
            }
            let mut r0 = 0;
            while r0 < n {
                let m = QC.min(n - r0);
                gemm::sgemm_blocked_avx2(
                    &qh[r0 * HD..(r0 + m) * HD],
                    &kht,
                    &mut scores[..m * n],
                    m,
                    HD,
                    n,
                    1,
                );
                for r in 0..m {
                    let row = &mut scores[r * n..(r + 1) * n];
                    let mut mx = f32::NEG_INFINITY;
                    for &s in row.iter() {
                        let s = s * inv_sqrt_hd;
                        if s > mx {
                            mx = s;
                        }
                    }
                    let mut sum = 0.0f32;
                    for s in row.iter_mut() {
                        *s = (*s * inv_sqrt_hd - mx).exp();
                        sum += *s;
                    }
                    for s in row.iter_mut() {
                        *s /= sum;
                    }
                }
                gemm::sgemm_blocked_avx2(&scores[..m * n], &vh, &mut oc[..m * HD], m, n, HD, 1);
                for r in 0..m {
                    // SAFETY: this head's 80-wide slice of row r0+r is ours alone.
                    let orow = unsafe {
                        std::slice::from_raw_parts_mut((op as *mut f32).add((r0 + r) * D + hd * HD), HD)
                    };
                    orow.copy_from_slice(&oc[r * HD..(r + 1) * HD]);
                }
                r0 += m;
            }
            hd += nt;
        }
    });
}
