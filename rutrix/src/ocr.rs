//! `rutrix ocr`: one page image in, text out, through the Qwen2-VL vision tower
//! (`vit.rs`) feeding a qwen2vl-arch LLM (e.g. Qari-OCR) with M-RoPE. The flow mirrors
//! `llama-mtmd-cli`: smart-resize + bicubic (llama.cpp's Pillow port), vision tower,
//! embeddings spliced over the `<|image_pad|>` run, greedy decode.

use crate::gguf::Gguf;
use crate::model::{argmax, Model};
use crate::pool::Pool;
use crate::vit::Vit;
use crate::vlimg;

/// Qari-OCR's instruction (from the model card).
pub const DEFAULT_PROMPT: &str = "Below is the image of one page of a document, as well as some raw textual content that was previously extracted for it. Just return the plain text representation of this document as if you were reading it naturally. Do not hallucinate.";

// llama.cpp's default image-token limits (mtmd_context_params: 8 min / 4096 max merged
// tokens) when the mmproj carries no explicit pixel limits, times 28*28 pixels.
const MIN_PIXELS: i64 = 8 * 28 * 28;
const MAX_PIXELS: i64 = 4096 * 28 * 28;

fn f32_arr(g: &Gguf, key: &str) -> Option<Vec<f32>> {
    g.arr_of(key)
        .map(|a| a.iter().filter_map(|v| v.as_f32()).collect())
}

pub struct OcrArgs<'a> {
    pub model: &'a str,
    pub mmproj: &'a str,
    pub image: &'a str,
    pub prompt: &'a str,
    pub max_tokens: usize,
    pub threads: usize,
    pub ctx: usize,
}

pub fn run(args: &OcrArgs) -> Result<String, String> {
    // ---- image -> normalized f32 -------------------------------------------------
    let img = vlimg::load_ppm(args.image)?;
    let mut mg = Gguf::open(args.mmproj)?;
    let mean: [f32; 3] = f32_arr(&mg, "clip.vision.image_mean")
        .and_then(|v| <[f32; 3]>::try_from(v.as_slice()).ok())
        .unwrap_or([0.48145466, 0.4578275, 0.40821073]);
    let std: [f32; 3] = f32_arr(&mg, "clip.vision.image_std")
        .and_then(|v| <[f32; 3]>::try_from(v.as_slice()).ok())
        .unwrap_or([0.26862955, 0.2613026, 0.2757771]);
    let min_px = mg.u32_of("clip.vision.image_min_pixels").unwrap_or(MIN_PIXELS as u32) as i64;
    let max_px = mg.u32_of("clip.vision.image_max_pixels").unwrap_or(MAX_PIXELS as u32) as i64;
    let (rw, rh) = vlimg::smart_resize(img.w, img.h, 28, min_px, max_px);
    eprintln!(
        "image       : {}x{} -> {}x{} ({} merged tokens)",
        img.w,
        img.h,
        rw,
        rh,
        (rw / 28) * (rh / 28)
    );
    let resized = if (rw, rh) == (img.w, img.h) { img } else { vlimg::resize_bicubic(&img, rw, rh) };
    let norm = vlimg::to_f32_norm(&resized, mean, std);

    // ---- vision tower (its weights are dropped before the LLM loads: on a 16 GB
    // machine both fit, but there is no reason to hold 700 MB of mmproj during decode)
    let t0 = std::time::Instant::now();
    let (embs, nx, ny, out_dim) = {
        let vit = Vit::load(&mut mg)?;
        let vpool = Pool::new(args.threads);
        let (embs, nx, ny) = vit.forward(&norm, rw, rh, &vpool)?;
        (embs, nx, ny, vit.out_dim)
    };
    drop(mg);
    drop(norm);
    drop(resized);
    let n_img = nx * ny;
    eprintln!(
        "vision      : {}x{} merged grid, {n_img} embeddings x {out_dim} in {:.1} s",
        nx,
        ny,
        t0.elapsed().as_secs_f64()
    );

    // ---- prompt with image embeddings ------------------------------------------
    let mut model = Model::load(args.model, args.threads, args.ctx)?;
    if model.cfg.n_embd != out_dim {
        return Err(format!(
            "mmproj output width {out_dim} != model embedding width {}",
            model.cfg.n_embd
        ));
    }
    let pad_id = model
        .tok
        .id_of("<|image_pad|>")
        .ok_or("tokenizer has no <|image_pad|> token")?;
    let prefix = model.tok.encode("<|im_start|>user\n<|vision_start|>");
    let suffix = model.tok.encode(&format!(
        "<|vision_end|>{}<|im_end|>\n<|im_start|>assistant\n",
        args.prompt
    ));
    let p0 = prefix.len();
    let m = p0 + n_img + suffix.len();
    if m + args.max_tokens > model.max_ctx {
        return Err(format!(
            "prompt {m} + max_tokens {} exceeds ctx {}",
            args.max_tokens, model.max_ctx
        ));
    }
    let mut ids = Vec::with_capacity(m);
    ids.extend_from_slice(&prefix);
    ids.extend(std::iter::repeat(pad_id).take(n_img));
    ids.extend_from_slice(&suffix);

    // M-RoPE positions: text runs count up; the image tokens share t = p0 and spread
    // over (h, w); text after the image continues at p0 + max(nx, ny).
    let mut pos3 = Vec::with_capacity(m);
    for i in 0..p0 {
        pos3.push((i as i64, i as i64, i as i64));
    }
    for i in 0..n_img {
        pos3.push((p0 as i64, (p0 + i / nx) as i64, (p0 + i % nx) as i64));
    }
    let after0 = p0 as i64 + nx.max(ny) as i64;
    for j in 0..suffix.len() {
        pos3.push((after0 + j as i64, after0 + j as i64, after0 + j as i64));
    }

    let emb_over: Vec<(usize, Vec<f32>)> = (0..n_img)
        .map(|i| (p0 + i, embs[i * out_dim..(i + 1) * out_dim].to_vec()))
        .collect();

    let t1 = std::time::Instant::now();
    let pre = model.prefill_vl(&ids, &emb_over, &pos3);
    // decode continues at rope position after0 + suffix.len(); KV index is m.
    model.rope_delta = after0 + suffix.len() as i64 - m as i64;
    let last = pre.hidden.len() - model.cfg.n_embd;
    let mut logits = model.hidden_logits(&pre.hidden[last..]).to_vec();
    eprintln!(
        "prefill     : {m} tokens in {:.1} s ({:.1} tok/s)",
        t1.elapsed().as_secs_f64(),
        m as f64 / t1.elapsed().as_secs_f64()
    );

    // ---- greedy decode -----------------------------------------------------------
    let eos = model.tok.eos;
    let mut text = String::new();
    let t2 = std::time::Instant::now();
    let mut n_gen = 0usize;
    let mut piece = Vec::new();
    let mut pos = m;
    for _ in 0..args.max_tokens {
        let next = argmax(&logits);
        if Some(next) == eos {
            break;
        }
        piece.clear();
        model.tok.decode_into(next, &mut piece);
        text.push_str(&String::from_utf8_lossy(&piece));
        n_gen += 1;
        if pos >= model.max_ctx {
            eprintln!("decode      : stopped at the context limit");
            break;
        }
        logits = model.forward(next, pos).to_vec();
        pos += 1;
    }
    let gs = t2.elapsed().as_secs_f64();
    eprintln!(
        "decode      : {n_gen} tokens in {gs:.1} s ({:.1} tok/s)",
        n_gen as f64 / gs
    );
    Ok(text)
}
