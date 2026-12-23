//! Checks for the transformer pieces and the tokenizer.
//!
//! The math helpers are checked against f64 references. The forward pass, the prefill path,
//! the speculative decode and the tokenizer run on a model built from a seed (`tests/common`),
//! so nothing here downloads, reads or pins a checkpoint file.

mod common;

use common::{seeded_model_with, vocab};
use rutrix::f16::{f16_from_f32, f16_to_f32};
use rutrix::model::{self, argmax, logsumexp, rmsnorm_into, rope_inplace, silu, softmax_inplace};
use rutrix::q4;
use rutrix::quant::{QTensor, Q8Block};
use rutrix::tok::Tokenizer;

fn fill(v: &mut [f32], seed: u64) {
    let mut s = seed;
    for x in v.iter_mut() {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *x = ((s >> 40) as f32 / (1u64 << 24) as f32) * 2.0 - 1.0;
    }
}

fn random_qtensor(rows: usize, cols: usize, kind: &str, seed: u64) -> QTensor {
    match kind {
        "f32" => {
            let mut d = vec![0.0f32; rows * cols];
            fill(&mut d, seed);
            QTensor::F32 { data: d, cols }
        }
        "q4" => {
            let mut blocks = Vec::with_capacity(rows * cols / 32);
            let mut row = vec![0.0f32; cols];
            for r in 0..rows {
                fill(&mut row, seed + r as u64);
                blocks.extend_from_slice(&q4::quantize(&row));
            }
            QTensor::Q4 { blocks, cols, rep: None }
        }
        "q8" => {
            let mut blocks = Vec::with_capacity(rows * cols / 32);
            let mut row = vec![0.0f32; cols];
            for r in 0..rows {
                fill(&mut row, seed + r as u64);
                for b in 0..cols / 32 {
                    let blk = &row[b * 32..(b + 1) * 32];
                    let amax = blk.iter().map(|v| v.abs()).fold(0.0f32, f32::max);
                    // same as production: the stored scale is f16, quantize against it
                    let scale_h = f16_from_f32(amax / 127.0);
                    let scale = f16_to_f32(scale_h);
                    let mut qs = [0i8; 32];
                    for j in 0..32 {
                        qs[j] = (blk[j] / scale).round().clamp(-127.0, 127.0) as i8;
                    }
                    blocks.push(Q8Block { scale: scale_h, qs });
                }
            }
            QTensor::Q8 { blocks, cols, rep: None }
        }
        other => panic!("unknown kind {other}"),
    }
}

#[test]
fn dequant_rows_t_matches_row_f32_transposed() {
    for kind in ["f32", "q4", "q8"] {
        let (rows, cols) = (37usize, 128usize);
        let t = random_qtensor(rows, cols, kind, 500);
        // whole matrix and a tail chunk with an odd row count, both must be exact
        for (row0, nrows) in [(0usize, rows), (5, 17), (36, 1)] {
            let mut got = vec![0.0f32; cols * nrows];
            t.dequant_rows_t_into(row0, nrows, &mut got);
            for j in 0..nrows {
                let want = t.row_f32(row0 + j);
                for p in 0..cols {
                    assert_eq!(got[p * nrows + j], want[p], "{kind} row {} col {p}", row0 + j);
                }
            }
        }
    }
}

#[test]
fn matmul_into_matches_matvec_rows() {
    for kind in ["f32", "q4", "q8"] {
        for (m, rows, cols) in [(1usize, 37usize, 128usize), (5, 64, 896), (17, 131, 64), (33, 100, 256)] {
            let t = random_qtensor(rows, cols, kind, 700 + m as u64);
            let mut a = vec![0.0f32; m * cols];
            fill(&mut a, 42);
            for th in [1usize, 2, 3] {
                let mut got = vec![f32::NAN; m * rows];
                t.matmul_into(&a, m, &mut got, th);
                // oracle: the decode path, one matvec per activation row
                for i in 0..m {
                    let mut want = vec![0.0f32; rows];
                    t.matvec_st(&a[i * cols..(i + 1) * cols], &mut want);
                    for r in 0..rows {
                        let d = (got[i * rows + r] as f64 - want[r] as f64).abs();
                        let scale = (want[r] as f64).abs().max(1.0);
                        assert!(
                            d <= 1e-3 * scale,
                            "{kind} m={m} rows={rows} cols={cols} th={th}: row {i} col {r} diff {d:.3e} vs {scale:.3e}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn rmsnorm_matches_f64_reference() {
    for n in [1usize, 7, 896] {
        let mut x = vec![0.0f32; n];
        let mut w = vec![0.0f32; n];
        let mut s = 12345u64;
        for i in 0..n {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1);
            x[i] = ((s >> 40) as f32 / (1u64 << 24) as f32) * 4.0 - 2.0;
            w[i] = 1.0 + (i % 5) as f32 * 0.1;
        }
        let eps = 1e-6f32;
        let mut got = vec![0.0f32; n];
        rmsnorm_into(&x, &w, eps, &mut got);

        let ss: f64 = x.iter().map(|&v| (v as f64) * (v as f64)).sum();
        let scale = 1.0 / (ss / n as f64 + eps as f64).sqrt();
        for i in 0..n {
            let want = x[i] as f64 * scale * w[i] as f64;
            assert!((got[i] as f64 - want).abs() <= 1e-5 * want.abs().max(1.0), "n={n} i={i}");
        }
        // scaling invariance: doubling x must not change the output
        let x2: Vec<f32> = x.iter().map(|v| v * 2.0).collect();
        let mut got2 = vec![0.0f32; n];
        rmsnorm_into(&x2, &w, eps, &mut got2);
        for i in 0..n {
            assert!((got[i] - got2[i]).abs() <= 1e-5 * got[i].abs().max(1.0), "n={n} i={i}");
        }
    }
}

#[test]
fn silu_and_softmax() {
    assert_eq!(silu(0.0), 0.0);
    assert!((silu(1.0) - 0.731_058_6).abs() < 1e-6);
    assert!((silu(-1.0) + 0.268_941_4).abs() < 1e-6);
    assert!(silu(20.0) > 19.999);
    assert!(silu(-20.0) > -1e-6 && silu(-20.0) < 0.0);

    for n in [1usize, 5, 100] {
        let mut v: Vec<f32> = (0..n).map(|i| (i as f32 * 0.37).sin() * 3.0).collect();
        let orig = v.clone();
        softmax_inplace(&mut v);
        let sum: f32 = v.iter().sum();
        assert!((sum - 1.0).abs() < 1e-5, "n={n} sum={sum}");
        assert!(v.iter().all(|&x| x >= 0.0 && x <= 1.0));
        // order preserved
        for i in 1..n {
            assert!((orig[i] > orig[i - 1]) == (v[i] > v[i - 1]) || (orig[i] - orig[i - 1]).abs() < 1e-7);
        }
        // matches an f64 softmax
        let m = orig.iter().cloned().fold(f32::NEG_INFINITY, f32::max) as f64;
        let den: f64 = orig.iter().map(|&x| ((x as f64) - m).exp()).sum();
        for i in 0..n {
            let want = ((orig[i] as f64) - m).exp() / den;
            assert!((v[i] as f64 - want).abs() < 1e-6, "n={n} i={i}");
        }
    }
}

#[test]
fn rope_is_a_rotation() {
    let head_dim = 64usize;
    let n_heads = 3usize;
    let base = 1_000_000.0f32;
    let inv: Vec<f32> = (0..head_dim / 2)
        .map(|i| base.powf(-2.0 * i as f32 / head_dim as f32))
        .collect();
    let mut v = vec![0.0f32; n_heads * head_dim];
    for (i, x) in v.iter_mut().enumerate() {
        *x = ((i as f32) * 0.11).sin();
    }
    let orig = v.clone();

    // position 0 is the identity
    let mut v0 = orig.clone();
    rope_inplace(&mut v0, n_heads, head_dim, 0, &inv);
    for i in 0..v.len() {
        assert!((v0[i] - orig[i]).abs() < 1e-6);
    }

    // a rotation keeps each half-split pair's norm and matches f64 trig
    let mut v1 = orig.clone();
    rope_inplace(&mut v1, n_heads, head_dim, 7, &inv);
    let half = head_dim / 2;
    for h in 0..n_heads {
        for i in 0..half {
            let a = orig[h * head_dim + i] as f64;
            let b = orig[h * head_dim + i + half] as f64;
            let ang = 7.0 * inv[i] as f64;
            let (want_a, want_b) = (a * ang.cos() - b * ang.sin(), a * ang.sin() + b * ang.cos());
            assert!((v1[h * head_dim + i] as f64 - want_a).abs() < 1e-5);
            assert!((v1[h * head_dim + i + half] as f64 - want_b).abs() < 1e-5);
            let n0 = (a * a + b * b).sqrt();
            let n1 = ((v1[h * head_dim + i] as f64).powi(2)
                + (v1[h * head_dim + i + half] as f64).powi(2))
            .sqrt();
            assert!((n0 - n1).abs() < 1e-5, "pair norm changed");
        }
    }
}

#[test]
fn argmax_and_logsumexp() {
    assert_eq!(argmax(&[1.0, 5.0, 3.0]), 1);
    assert_eq!(argmax(&[-1.0, -5.0, -3.0]), 0);
    let v = [0.5f32, -1.0, 2.0, 0.0];
    let got = logsumexp(&v);
    let want = v.iter().map(|&x| (x as f64).exp()).sum::<f64>().ln();
    assert!((got - want).abs() < 1e-6);
    // stable with a huge offset
    let big = [1000.0f32, 1001.0, 999.0];
    let got = logsumexp(&big);
    assert!((got - (1001.0 + (1.0 + (-1.0f64).exp() + (-2.0f64).exp()).ln())).abs() < 1e-3);
}

#[test]
fn q8_dot_matches_dequantized_arithmetic() {
    // two blocks, hand-built: scale 0.5 and 0.25
    let mut blocks = Vec::new();
    for (bi, scale) in [0.5f32, 0.25].iter().enumerate() {
        let mut qs = [0i8; 32];
        for (j, q) in qs.iter_mut().enumerate() {
            *q = ((j as i32 * 7 + bi as i32 * 3) % 127 - 63) as i8;
        }
        blocks.push(Q8Block { scale: f16_from_f32(*scale), qs }); // 0.5 and 0.25 are exact in f16
    }
    let t = QTensor::Q8 { blocks: blocks.clone(), cols: 64, rep: None };
    let x: Vec<f32> = (0..64).map(|i| ((i as f32) * 0.13).sin()).collect();

    let mut want = 0.0f32;
    for (bi, b) in blocks.iter().enumerate() {
        for j in 0..32 {
            want += b.qs[j] as f32 * b.scale_f32() * x[bi * 32 + j];
        }
    }
    let got = t.row_dot(0, &x);
    assert!((got - want).abs() <= 1e-4 * want.abs().max(1.0), "got {got} want {want}");
    let scalar = t.row_dot_scalar(0, &x);
    assert!((scalar - want).abs() <= 1e-4 * want.abs().max(1.0));
}

#[test]
fn f16_scale_widening() {
    // 0x3800 = 0.5, 0x3C00 = 1.0
    assert_eq!(f16_to_f32(0x3800), 0.5);
    assert_eq!(f16_to_f32(0x3C00), 1.0);
}

#[test]
fn tokenizer_round_trips_the_bytes_it_can_name() {
    let tok = vocab();
    let text = "The capital of France is Paris, and the river runs through it.";
    let ids = tok.encode(text);
    assert_eq!(ids.len(), text.len(), "a byte vocab names one id per byte");
    assert_eq!(tok.decode(&ids), text, "round trip failed for {text:?}");

    // A merge naming an id outside the vocab is refused where the tokenizer is built, not
    // silently dropped: the same rule the GGUF reader relies on.
    let table = rutrix::tok::byte_to_char_table();
    let tokens: Vec<String> = (0..256).map(|b| table[b].to_string()).collect();
    assert!(Tokenizer::from_parts(tokens.clone(), &[(0, 300)], "", None).is_err());
    assert!(Tokenizer::from_parts(tokens, &[], "", None).is_ok());
}

/// The batched prefill must reproduce the token-by-token forward pass: same hidden states
/// up to f32 summation order, same next-token argmax, and a perplexity that agrees with
/// the decode path's NLL to well under a point.
#[test]
fn prefill_matches_token_by_token() {
    let ctx = 64usize;
    let mut m = seeded_model_with(3, 2, ctx);
    let ids: Vec<u32> = "the quick brown fox jumps over the dog".bytes().map(u32::from).collect();
    assert!(ids.len() >= 24, "test prompt should be at least 24 tokens");

    // reference: one token at a time, f32 matvec (the batched path is f32 math too)
    m.reset();
    let mut ref_logits = Vec::new();
    for (i, &id) in ids.iter().enumerate() {
        let l = m.forward_ref(id, i);
        if i + 1 == ids.len() {
            ref_logits = l.to_vec();
        }
    }

    // batched: same prompt through prefill, forced past the short-prompt dispatch
    m.reset();
    let pf = m.prefill_batched(&ids);
    assert_eq!(m.pos, ids.len());
    let n_embd = m.cfg.n_embd;
    let batched_logits = m.hidden_logits_ref(&pf.hidden[pf.hidden.len() - n_embd..]).to_vec();

    let mut max_diff = 0.0f64;
    for (a, b) in ref_logits.iter().zip(&batched_logits) {
        max_diff = max_diff.max((*a as f64 - *b as f64).abs());
    }
    assert_eq!(argmax(&ref_logits), argmax(&batched_logits), "next-token argmax differs");
    assert!(max_diff < 0.02, "max logit diff {max_diff:.2e} exceeds rounding noise");

    // integer decode path (production `forward`) vs the f32 reference: the difference is
    // Q8 activation quantization, by design. It must stay small and never flip the argmax.
    m.reset();
    let mut int_logits = Vec::new();
    for (i, &id) in ids.iter().enumerate() {
        let l = m.forward(id, i);
        if i + 1 == ids.len() {
            int_logits = l.to_vec();
        }
    }
    let mut int_diff = 0.0f64;
    for (a, b) in ref_logits.iter().zip(&int_logits) {
        int_diff = int_diff.max((*a as f64 - *b as f64).abs());
    }
    assert_eq!(argmax(&ref_logits), argmax(&int_logits), "integer path flips the next-token argmax");
    assert!(int_diff < 2.0, "integer path max logit diff {int_diff:.2e} exceeds Q8-activation noise");

    // perplexity: batched windows vs the same NLL accumulated token by token
    let text = "the river runs through the city, under the bridge, and the boats go up and down \
                all day while the people on the bank watch them pass";
    let tids = m.tok.encode(text);
    let ctxw = 16usize;
    let nw = tids.len() / ctxw;
    assert!(nw >= 1, "need at least one full window");
    let ppl_batched = m.perplexity(text, ctxw);
    let mut total_nll = 0.0f64;
    let mut scored = 0usize;
    for w in 0..nw {
        let start = w * ctxw;
        m.reset();
        for i in 0..ctxw {
            if i >= ctxw / 2 && i + 1 < ctxw {
                let logits = m.forward_ref(tids[start + i], i);
                total_nll += logsumexp(logits) - logits[tids[start + i + 1] as usize] as f64;
                scored += 1;
            } else {
                m.forward_ref_hidden(tids[start + i], i);
            }
        }
    }
    let ppl_ref = (total_nll / scored as f64).exp();
    assert_eq!(scored, ppl_batched.scored, "scored token count differs");
    let rel = (ppl_batched.ppl - ppl_ref).abs() / ppl_ref;
    assert!(rel < 1e-3, "ppl batched {:.4} vs token-by-token {:.4} (rel {rel:.2e})", ppl_batched.ppl, ppl_ref);
}

#[test]
fn the_same_seed_generates_the_same_ids() {
    let prompt = "the quick brown fox";
    let mut a = seeded_model_with(7, 1, 32);
    let mut b = seeded_model_with(7, 1, 32);
    let first = a.generate(prompt, 16, &[]);
    let second = b.generate(prompt, 16, &[]);
    assert_eq!(first.ids, second.ids, "two models from seed 7 produced different ids");
    assert_eq!(first.text, second.text, "two models from seed 7 produced different text");

    // A seed that does not reach the weights would pass the test above: the scores have to
    // move when the seed does, or the comparison is between two copies of one thing. The ids
    // are not the place to look - greedy decode on weights this small collapses to one token
    // whatever the seed - so the check is on the scores themselves.
    let mut c = seeded_model_with(8, 1, 32);
    let mut s7 = vec![0.0f32; a.cfg.vocab];
    let mut s8 = vec![0.0f32; c.cfg.vocab];
    a.reset();
    a.scores_into(1, 0, &mut s7);
    c.reset();
    c.scores_into(1, 0, &mut s8);
    assert_ne!(s7, s8, "seed 8 gave the same scores as seed 7: the seed is not reaching the weights");
}

/// Speculative decoding's bookkeeping: with the same model as draft and target every
/// proposal must be accepted, every round must produce more than one token, and the output
/// must equal plain greedy decode. This exercises the KV-cache rollback, the draft's
/// catch-up step (which only happens when a whole round is accepted) and the stop-token
/// cut, on the model the other tests already need.
#[test]
fn spec_accepts_everything_when_draft_is_the_target() {
    let mut target = seeded_model_with(5, 1, 64);
    let mut draft = seeded_model_with(5, 1, 64);
    let prompt = "the quick brown fox jumps";
    let k = 4usize;

    let plain = target.generate(prompt, 8, &[]);
    let spec = rutrix::spec::spec_generate(&mut target, &mut draft, prompt, 8, &[], k);

    assert_eq!(spec.ids, plain.ids, "speculative output differs from greedy decode");
    assert_eq!(spec.accepted, spec.drafted, "a model must accept all of its own proposals");
    assert!(spec.rounds <= 8, "rounds {} for {} tokens", spec.rounds, spec.decode_tokens);
    assert!(spec.tokens_per_round() > 1.5, "tokens per round {}", spec.tokens_per_round());
}

/// A prompt longer than the window: `Model::generate` cuts it to the last `max_ctx`
/// tokens, and the speculative path has to cut it the same way.
///
/// It did not: the prompt went to `prefill` whole and the kernel refused it - "prefill:
/// 281 tokens at position 0 exceed the kv cache (128)" - so a paragraph of text panicked
/// the speculative run that the plain run answered.
#[test]
fn spec_cuts_a_prompt_longer_than_the_window_like_generate_does() {
    let mut target = seeded_model_with(6, 1, 64);
    let mut draft = seeded_model_with(6, 1, 64);
    let prompt = "the river runs through the city and under the bridge all day long";
    let window = target.max_ctx;
    assert!(
        target.tok.encode(prompt).len() > window,
        "the prompt has to be longer than the window of {window} tokens"
    );

    let plain = target.generate(prompt, 4, &[]);
    let spec = rutrix::spec::spec_generate(&mut target, &mut draft, prompt, 4, &[], 4);
    assert_eq!(
        spec.ids, plain.ids,
        "speculative output differs from greedy decode on a prompt past the window"
    );
}

/// The repacked copy is a second copy of the weights, not a view of them.
///
/// A 4-row group of one block column is four rows' 18-byte blocks (72 bytes) and the repacked
/// line plus its scales is 64 + 8 (72 bytes), for both kinds. So the copy costs exactly what the
/// blocks cost, and a memory total that leaves it out reports half the memory.
#[test]
fn the_repacked_copy_costs_what_the_blocks_cost() {
    for kind in ["q4", "q8"] {
        let plain = random_qtensor(8, 128, kind, 3);
        assert_eq!(plain.rep_nbytes(), 0, "{kind}: no repack was asked for");
        let repacked = match plain {
            QTensor::Q4 { blocks, cols, .. } => {
                let rep = rutrix::q4::repack4(&blocks, cols / 32);
                QTensor::Q4 { blocks, cols, rep: Some(std::sync::Arc::new(rep)) }
            }
            QTensor::Q8 { blocks, cols, .. } => {
                let rep = rutrix::q4::repack4_q8(&blocks, cols / 32);
                QTensor::Q8 { blocks, cols, rep: Some(std::sync::Arc::new(rep)) }
            }
            _ => unreachable!(),
        };
        assert_eq!(
            repacked.rep_nbytes(),
            repacked.nbytes(),
            "{kind}: the repacked copy and the blocks are the same number of bytes"
        );
    }
}

/// The KV cache is stored at f16: half the bytes of the f32 it used to be.
///
/// The law is `2 * n_layer * n_kv * head_dim * 2` bytes per token, and the config below is a
/// shape to read it on: 24 layers, 2 kv heads of 64, so 12 KiB per token where f32 would be
/// 24 KiB. Nothing here reads a file.
#[test]
fn kv_cache_is_half_precision_per_token() {
    let cfg = model::Config {
        arch: "qwen2".to_string(),
        n_layer: 24,
        n_embd: 896,
        n_ff: 4864,
        n_head: 14,
        n_kv: 2,
        head_dim: 64,
        eps: 1e-5,
        rope_base: 1_000_000.0,
        n_ctx_train: 32768,
        vocab: 151936,
        rope_sections: [0; 4],
    };
    assert_eq!(model::kv_bytes_per_token(&cfg), 2 * 24 * 2 * 64 * 2);
    assert_eq!(model::kv_bytes_per_token(&cfg), 12_288, "12 KiB per token, not 24");
    assert_eq!(model::kv_bytes_per_token(&cfg), 2 * 24 * 2 * 64 * 2, "the law the number is read off");
}

/// A value stored in the cache and read back is the same f32 up to the f16 grid:
/// the error is at most half an ulp of f16, which is |x| * 2^-11 for a normal.
#[test]
fn kv_cache_values_round_trip_within_half_ulp() {
    let mut v = vec![0.0f32; 4096];
    fill(&mut v, 7);
    for &x in &v {
        let back = f16_to_f32(f16_from_f32(x));
        let tol = x.abs() * (2.0f32).powi(-11) + f32::MIN_POSITIVE;
        assert!(
            (back - x).abs() <= tol,
            "stored {x} came back {back}, error {} > {tol}",
            (back - x).abs()
        );
    }
}

/// The token-by-token and the batched path write the same cache, and the batched path
/// writes the same cache on one thread as on four.
///
/// This is the test the `*mut f32` -> `*mut u16` change in the prefill path needs: a
/// mistake there is a data race that corrupts rows silently rather than a build error,
/// so the rows themselves are compared byte for byte.
#[test]
fn prefill_single_and_multi_thread_write_the_same_cache() {
    let ctx = 64usize;
    let ids: Vec<u32> = "the quick brown fox jumps over the lazy dog".bytes().map(u32::from).collect();
    assert!(ids.len() >= 24, "test prompt is {} tokens, and the comparison needs at least 24", ids.len());
    assert!(ids.len() <= ctx, "test prompt is {} tokens and the window is {ctx}", ids.len());

    let snapshot = |threads: usize| -> Vec<(Vec<u16>, Vec<u16>)> {
        let mut m = seeded_model_with(9, threads, ctx);
        m.reset();
        let _ = m.prefill_batched(&ids);
        let n = m.cfg.n_layer;
        (0..n).map(|li| { let (k, v) = m.kv_rows_raw(li); (k.to_vec(), v.to_vec()) }).collect()
    };

    let one = snapshot(1);
    let four = snapshot(4);
    assert_eq!(one.len(), four.len());
    for (li, (a, b)) in one.iter().zip(four.iter()).enumerate() {
        assert_eq!(a.0, b.0, "layer {li}: K rows differ between 1 thread and 4");
        assert_eq!(a.1, b.1, "layer {li}: V rows differ between 1 thread and 4");
    }
}

