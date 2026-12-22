//! Speculative decoding: a small draft model proposes tokens, a bigger target model
//! checks them all in one batched pass.
//!
//! Why it can pay: decode is weight-read bound, so one target step costs one read of the
//! target's weights no matter how many tokens come out. The draft reads fewer weights per
//! token, and one batched verification pass over `k` candidate rows also costs about one
//! read of the target's weights. A round that accepts `j` draft tokens therefore produces
//! `1 + j` tokens for the price of `k - 1` draft steps plus one verification pass.
//!
//! The tokens stay exact. The check compares the target's own argmax at every position and
//! takes the target's token wherever the draft disagreed, so the output is the target's
//! greedy output, not an approximation. `run_spec` proves it against `Model::generate` on
//! real prompts, and `tests/model.rs` checks it again on every `cargo test`.
//!
//! Layout of a round (`n_past` = committed tokens already in both KV caches):
//!
//! * the target's pick for position `n_past` is already known (`next`), so it is free;
//! * the draft runs `k - 1` steps to propose `cand[1..k]` after it;
//! * the target runs the whole `cand[0..k]` as one batched prefill, giving `k` logit rows;
//! * row `j` is the target's prediction for position `n_past + j + 1`, so the accepted
//!   prefix is the longest run where it equals `cand[j + 1]`; row `j`'s own argmax becomes
//!   the next token (the correction, or the bonus token when every draft token was right);
//! * both KV caches are rolled back to the accepted length.

use std::time::Instant;

use crate::model::{argmax, chatml_prompt, peak_rss_mb, GenResult, Model};
use crate::tok_vectors::VECTORS;

const DRAFT_FILE: &str = "models/qwen2.5-0.5b-instruct-q4_0.gguf";
const DRAFT_URL: &str =
    "https://huggingface.co/Qwen/Qwen2.5-0.5B-Instruct-GGUF/resolve/main/qwen2.5-0.5b-instruct-q4_0.gguf";
const TARGET_FILE: &str = "models/qwen2.5-1.5b-instruct-q4_0.gguf";
const TARGET_URL: &str =
    "https://huggingface.co/Qwen/Qwen2.5-1.5B-Instruct-GGUF/resolve/main/qwen2.5-1.5b-instruct-q4_0.gguf";

pub struct SpecResult {
    pub text: String,
    pub ids: Vec<u32>,
    pub prefill_tokens: usize,
    pub prefill_s: f64,
    pub decode_tokens: usize,
    pub decode_s: f64,
    /// Verification rounds (one draft phase + one batched target pass each).
    pub rounds: usize,
    /// Draft tokens that could have been accepted (k - 1 per round).
    pub drafted: usize,
    /// Draft tokens the target agreed with.
    pub accepted: usize,
    /// Time inside the draft model, and inside the target's verification passes.
    pub draft_s: f64,
    pub verify_s: f64,
}

/// One verification round's bookkeeping, separated from the loop so it can be checked
/// without a model.
///
/// `proposed` draft tokens were shown to the target, it agreed with `agreed` of them, and
/// `kept` of those fit into the answer before it ended (a stop token, or `max_new`).
/// `dropped` is the difference: tokens the target agreed with that the answer had no room
/// for. A dropped token was not a rejected proposal, so it stays in `accepted` and out of
/// nothing - the rate is the target's, not the answer's.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RoundTally {
    pub drafted: usize,
    pub accepted: usize,
    pub dropped: usize,
}

pub fn tally_round(proposed: usize, agreed: usize, kept: usize) -> RoundTally {
    let agreed = agreed.min(proposed);
    RoundTally { drafted: proposed, accepted: agreed, dropped: agreed.saturating_sub(kept) }
}

impl SpecResult {
    pub fn acceptance(&self) -> f64 {
        if self.drafted == 0 {
            0.0
        } else {
            self.accepted as f64 / self.drafted as f64
        }
    }
    pub fn tokens_per_round(&self) -> f64 {
        if self.rounds == 0 {
            0.0
        } else {
            self.decode_tokens as f64 / self.rounds as f64
        }
    }
}

/// Greedy speculative decode. `draft` and `target` must share a tokenizer and vocabulary
/// (checked by the caller and at runtime below), and both must be reset.
pub fn spec_generate(
    target: &mut Model,
    draft: &mut Model,
    prompt: &str,
    max_new: usize,
    stop: &[u32],
    k: usize,
) -> SpecResult {
    assert!(target.cfg.vocab == draft.cfg.vocab, "spec_generate: vocab sizes differ");
    // Same vocabulary size is not enough: the same ids have to mean the same tokens, or
    // the draft proposes ids the target reads as different text.
    assert_eq!(
        vocab_hash(&target.tok),
        vocab_hash(&draft.tok),
        "spec_generate: the two tokenizers are not the same (same vocab size, different tokens)"
    );
    assert!(k >= 2, "spec_generate: k must be at least 2 (k - 1 draft tokens per round)");
    assert!(draft.max_ctx >= 2, "spec_generate: the draft's context must be at least 2");
    let ids = target.tok.encode(prompt);
    // The window holds the tokens a model reads last, so a prompt longer than it is cut
    // the way `Model::generate` cuts it - to the last `max_ctx` tokens, the part the model
    // can condition on - and to the smaller of the two windows, because the draft prefills
    // the same ids. Without this a prompt of 281 tokens against a 128-token window panicked
    // inside `prefill` ("281 tokens at position 0 exceed the kv cache"), where the plain
    // path generated from the same prompt.
    let room = target.max_ctx.min(draft.max_ctx);
    let ids: &[u32] = if ids.len() > room { &ids[ids.len() - room..] } else { &ids[..] };
    let mut res = SpecResult {
        text: String::new(),
        ids: Vec::new(),
        prefill_tokens: ids.len(),
        prefill_s: 0.0,
        decode_tokens: 0,
        decode_s: 0.0,
        rounds: 0,
        drafted: 0,
        accepted: 0,
        draft_s: 0.0,
        verify_s: 0.0,
    };
    if ids.is_empty() {
        return res;
    }

    // ---- prompt: both models see the same tokens; the target's first pick is free ----
    target.reset();
    draft.reset();
    let t0 = Instant::now();
    let pf = target.prefill(ids);
    let n_embd = target.cfg.n_embd;
    let mut next = argmax(target.hidden_logits(&pf.hidden[pf.hidden.len() - n_embd..]));
    let _ = draft.prefill(ids);
    res.prefill_s = t0.elapsed().as_secs_f64();

    let vocab = target.cfg.vocab;
    let mut committed: Vec<u32> = ids.to_vec(); // every token the models have seen, in order
    let mut out: Vec<u32> = Vec::new();
    let mut cand: Vec<u32> = Vec::with_capacity(k);
    let mut logits: Vec<f32> = Vec::new();

    let t1 = Instant::now();
    loop {
        if out.len() >= max_new || stop.contains(&next) {
            break;
        }
        out.push(next);
        committed.push(next);
        if out.len() >= max_new {
            break;
        }
        // `next` sits at this position; the KV caches hold everything before it.
        let n_past = committed.len() - 1;
        if n_past >= target.max_ctx {
            // The target's context is full: stop, the way `Model::generate` does. Without
            // this the plain-target fallback below forwarded at position == max_ctx and
            // panicked ("position N exceeds the kv cache").
            break;
        }
        // Room for a verification batch in *both* models. The draft's context was never
        // checked, so a draft trained for fewer positions panicked inside the draft.
        let kk = k
            .min(target.max_ctx - n_past)
            .min(draft.max_ctx.saturating_sub(n_past));

        if kk < 2 {
            // no room for a verification batch: one plain target step
            next = argmax(target.forward(next, n_past));
            continue;
        }

        // keep the draft in step with the committed prefix (it can lag by one token when
        // the target accepted every proposal: the bonus token was never fed to it)
        // The catch-up forwards are draft work too: they used to sit outside the timer,
        // so draft ms/token was understated.
        let td = Instant::now();
        if draft.pos > n_past {
            draft.rollback_to(n_past);
        } else {
            let mut p = draft.pos;
            while p < n_past {
                let _ = draft.forward(committed[p], p);
                p += 1;
            }
            draft.pos = p;
        }

        // ---- draft: k - 1 steps, cand[0] is the target's own pick ----
        cand.clear();
        cand.push(next);
        let mut t = next;
        for i in 0..kk - 1 {
            t = argmax(draft.forward(t, n_past + i));
            cand.push(t);
        }
        draft.pos = n_past + kk - 1;
        res.draft_s += td.elapsed().as_secs_f64();

        // ---- target: one batched pass over the k candidates ----
        let tv = Instant::now();
        target.rollback_to(n_past);
        let vf = target.prefill_batched_int(&cand);
        logits.clear();
        logits.extend_from_slice(&target.hidden_logits_rows_opt(&vf.hidden, kk, true));
        let mut j = 0usize;
        while j + 1 < kk && argmax(&logits[j * vocab..(j + 1) * vocab]) == cand[j + 1] {
            j += 1;
        }
        let extra = argmax(&logits[j * vocab..(j + 1) * vocab]);
        res.verify_s += tv.elapsed().as_secs_f64();

        // ---- commit the accepted prefix, keep the target's token as the next pick ----
        // A stop token can be inside the accepted run (the draft proposed it and the target
        // agreed), so the run is cut there exactly as `Model::generate` cuts it: the stop
        // token itself is not part of the answer.
        let mut hit_stop = false;
        let mut pushed = 0usize;
        for &c in &cand[1..=j] {
            if stop.contains(&c) || out.len() >= max_new {
                hit_stop = true;
                break;
            }
            out.push(c);
            committed.push(c);
            pushed += 1;
        }
        target.rollback_to(n_past + j + 1);
        draft.rollback_to((n_past + j + 1).min(n_past + kk - 1));
        res.rounds += 1;
        let t = tally_round(kk - 1, j, pushed);
        res.drafted += t.drafted;
        res.accepted += t.accepted;
        if hit_stop {
            break;
        }
        next = extra;
    }
    res.decode_s = t1.elapsed().as_secs_f64();
    res.decode_tokens = out.len();
    res.ids = out.clone();
    res.text = target.tok.decode(&out);
    res
}

// ---------------------------------------------------------------- the run section

fn model_path(env: &str, file: &str, url: &str) -> Option<String> {
    if let Ok(p) = std::env::var(env) {
        return Some(p);
    }
    for cand in [file.to_string(), format!("../{file}")] {
        if std::path::Path::new(&cand).exists() {
            return Some(cand);
        }
    }
    if std::env::var("RUTRIX_NO_DOWNLOAD").is_ok() {
        return None;
    }
    if let Some(dir) = std::path::Path::new(file).parent() {
        let _ = std::fs::create_dir_all(dir);
    }
    println!("  model file not found, downloading it with curl (once):");
    println!("    {url}");
    let st = std::process::Command::new("curl")
        .args(["-L", "--fail", "--progress-bar", "-o", file, url])
        .status();
    match st {
        Ok(s) if s.success() && std::path::Path::new(file).exists() => Some(file.to_string()),
        _ => None,
    }
}

/// FNV-1a over every vocabulary entry: two GGUFs from the same tokenizer hash the same.
fn vocab_hash(t: &crate::tok::Tokenizer) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for tok in &t.tokens {
        for b in tok.as_bytes() {
            h ^= *b as u64;
            h = h.wrapping_mul(0x100_0000_01b3);
        }
        h ^= 0xff;
        h = h.wrapping_mul(0x100_0000_01b3);
    }
    h
}

fn ms(x: f64) -> f64 {
    x * 1e3
}

/// The speculative-decoding section of `cargo run --release`. Returns false if a check
/// failed. Runs after the single-model demo, so only one model is in RAM at a time.
pub fn run_spec(threads: usize) -> bool {
    if std::env::var("SKIP_SPEC").is_ok() {
        return true;
    }
    println!();
    println!("==============================================================================");
    println!("speculative decoding: draft Qwen2.5-0.5B + target Qwen2.5-1.5B, both Q4_0 GGUF");
    println!("==============================================================================");

    let (target_path, draft_path) = match (
        model_path("TARGET", TARGET_FILE, TARGET_URL),
        model_path("DRAFT", DRAFT_FILE, DRAFT_URL),
    ) {
        (Some(t), Some(d)) => (t, d),
        _ => {
            println!("  no model files and no download. Get them with:");
            println!("    curl -L --fail -o {TARGET_FILE} \\\n      {TARGET_URL}");
            println!("    curl -L --fail -o {DRAFT_FILE} \\\n      {DRAFT_URL}");
            println!("  then run again, or set TARGET=/path/to/1.5b.gguf DRAFT=/path/to/0.5b.gguf.");
            println!("  Skipping the speculative-decoding section.");
            return true;
        }
    };
    let ctx: usize = std::env::var("CTX").ok().and_then(|s| s.parse().ok()).unwrap_or(512);
    let k: usize = match std::env::var("K") {
        Ok(raw) => match raw.parse::<usize>() {
            Ok(v) if v >= 2 => v,
            _ => {
                println!("  K={raw:?} is not a whole number >= 2; using k=4");
                4
            }
        },
        Err(_) => 4,
    };

    // Target first, then the draft: the draft's load is the smaller peak on top of it.
    println!("  loading the target (the 1.5B, about 0.97 GB of weights):");
    let mut target = match Model::load(&target_path, threads, ctx) {
        Ok(m) => m,
        Err(e) => {
            println!("  TARGET LOAD FAILED: {e}");
            return false;
        }
    };
    println!("  loading the draft (the 0.5B, about 0.46 GB of weights):");
    let mut draft = match Model::load(&draft_path, threads, ctx) {
        Ok(m) => m,
        Err(e) => {
            println!("  DRAFT LOAD FAILED: {e}");
            return false;
        }
    };
    if let Some(mb) = peak_rss_mb() {
        println!("  peak RSS    : {:.0} MB with both models in RAM", mb);
    }
    println!();

    // ---- the gate: one tokenizer, one vocabulary ----
    let (vh_t, vh_d) = (vocab_hash(&target.tok), vocab_hash(&draft.tok));
    let mut tok_same = 0usize;
    for (text, _) in VECTORS {
        if target.tok.encode(text) == draft.tok.encode(text) {
            tok_same += 1;
        }
    }
    let same_vocab = target.tok.vocab_len() == draft.tok.vocab_len()
        && vh_t == vh_d
        && target.tok.merge_count() == draft.tok.merge_count()
        && target.tok.pre == draft.tok.pre
        && target.tok.eos == draft.tok.eos;
    println!("tokenizer check:");
    println!(
        "  vocab      : {} vs {} tokens, hash {:016x} vs {:016x}, {} vs {} merges, pre {:?} vs {:?}, eos {:?} vs {:?}",
        target.tok.vocab_len(),
        draft.tok.vocab_len(),
        vh_t,
        vh_d,
        target.tok.merge_count(),
        draft.tok.merge_count(),
        target.tok.pre,
        draft.tok.pre,
        target.tok.eos,
        draft.tok.eos
    );
    println!(
        "  strings    : {}/{} reference strings tokenize to the same ids on both models",
        tok_same,
        VECTORS.len()
    );
    if same_vocab && tok_same == VECTORS.len() {
        println!("  result     : identical tokenizer and vocabulary - draft tokens can be checked against target logits");
    } else {
        println!("  FAIL: the two models do not share a tokenizer/vocabulary; speculative decoding is invalid");
        return false;
    }
    println!();

    let stop: Vec<u32> = target.tok.id_of("<|im_end|>").into_iter().collect();
    let mut ok = true;

    // ---- exactness: spec output == target-alone output, on the same prompt ----
    println!("exactness check (greedy, k={k}, {} threads): spec vs target alone, both decode paths:", threads);
    let check_prompts = [
        "What is 2+2? Answer in one short sentence.",
        "Name the capital of Egypt and one famous thing there.",
    ];
    for p in check_prompts {
        let prompt = chatml_prompt(p);
        let a = target.generate(&prompt, 24, &stop);
        let b = target.generate_ref(&prompt, 24, &stop);
        let c = spec_generate(&mut target, &mut draft, &prompt, 24, &stop, k);
        let ab = a.ids == b.ids;
        let ac = a.ids == c.ids;
        println!("  user      : {p}");
        println!("  target    : {}", a.text.replace('\n', " ").trim());
        println!("  spec      : {}", c.text.replace('\n', " ").trim());
        println!(
            "  tokens    : {} target / {} spec, integer vs f32 target {} , spec vs target {} , acceptance {:.2} over {} rounds",
            a.ids.len(),
            c.ids.len(),
            if ab { "identical" } else { "DIFFER" },
            if ac { "identical" } else { "DIFFER" },
            c.acceptance(),
            c.rounds
        );
        if !ab || !ac {
            println!("  FAIL: speculative decoding did not reproduce the target's greedy output");
            ok = false;
        }
    }

    // ---- speed: target alone vs spec, at 1, 2 and 4 threads ----
    println!();
    let speed_prompt = {
        let t = include_str!("../data/ppl.txt");
        let ids = target.tok.encode(t);
        target.tok.decode(&ids[..40.min(ids.len())])
    };
    let speed_prompt = chatml_prompt(speed_prompt.trim());
    let quick = std::env::var("SPEC_QUICK").is_ok();
    let max_new = if quick { 16 } else { 32 };
    println!("speed, {max_new} greedy tokens per run, k={k}, weights already in RAM:");
    println!("  threads   target alone   spec       speedup   acceptance   tok/round   draft ms/tok   verify ms/round");
    let mut rates: Vec<(usize, f64, f64)> = Vec::new();
    for th in [1usize, 2, 4] {
        target.set_threads(th);
        draft.set_threads(th);
        let a = target.generate(&speed_prompt, max_new, &stop);
        let ta = a.decode_tokens as f64 / a.decode_s.max(1e-9);
        let c = spec_generate(&mut target, &mut draft, &speed_prompt, max_new, &stop, k);
        let tc = c.decode_tokens as f64 / c.decode_s.max(1e-9);
        rates.push((th, ta, tc));
        let draft_per_tok = if c.drafted > 0 { ms(c.draft_s) / c.drafted as f64 } else { 0.0 };
        let verify_per_round = if c.rounds > 0 { ms(c.verify_s) / c.rounds as f64 } else { 0.0 };
        println!(
            "  {:>7}   {:>7.1} tok/s   {:>5.1} tok/s   {:>5.2}x   {:>9.2}   {:>8.2}   {:>12.1}   {:>14.1}",
            th,
            ta,
            tc,
            tc / ta.max(1e-9),
            c.acceptance(),
            c.tokens_per_round(),
            draft_per_tok,
            verify_per_round
        );
    }
    let (_, base_t, base_s) = rates[0];
    if base_t > 0.0 && base_s > 0.0 {
        println!(
            "  spec vs target alone at 1 thread: {:.2}x; the draft is {:.0}% of the target's weights, so it",
            base_s / base_t,
            100.0 * draft.weight_bytes as f64 / target.weight_bytes as f64
        );
        println!("  only pays when one verification pass costs less than the draft steps it replaces.");
    }

    // ---- how k trades draft work against tokens per round ----
    // The thread loop above leaves both models on its last thread count, not on
    // `threads`, so the sweep has to restore it or it measures something else than the
    // count it prints.
    target.set_threads(threads);
    draft.set_threads(threads);
    println!();
    println!("k sweep at {threads} thread(s), {max_new} greedy tokens, same prompt:");
    println!("  k   tok/s   speedup   acceptance   tok/round   drafted   accepted   verify ms/round");
    let mut best = (k, 0.0f64);
    let a = target.generate(&speed_prompt, max_new, &stop);
    let ta = a.decode_tokens as f64 / a.decode_s.max(1e-9);
    for kk in [2usize, 4, 6] {
        if quick && kk != 2 && kk != 4 {
            continue;
        }
        let c = spec_generate(&mut target, &mut draft, &speed_prompt, max_new, &stop, kk);
        let tc = c.decode_tokens as f64 / c.decode_s.max(1e-9);
        if tc > best.1 {
            best = (kk, tc);
        }
        println!(
            "  {:>1}   {:>5.1}   {:>6.2}x   {:>9.2}   {:>8.2}   {:>7}   {:>8}   {:>14.1}",
            kk,
            tc,
            tc / ta.max(1e-9),
            c.acceptance(),
            c.tokens_per_round(),
            c.drafted,
            c.accepted,
            if c.rounds > 0 { ms(c.verify_s) / c.rounds as f64 } else { 0.0 }
        );
    }
    println!("  best k here: {} ({:.1} tok/s)", best.0, best.1);
    println!();
    println!("  Acceptance is a property of the model pair and the text, not of the machine: the same");
    println!("  rate applies on your PC, while the speedup depends on cores (draft and verify both scale).");
    if let Some(mb) = peak_rss_mb() {
        println!("  peak RSS    : {:.0} MB", mb);
    }
    ok
}

/// Greedy generation through the target alone, for comparison in tests.
pub fn target_only(target: &mut Model, prompt: &str, max_new: usize, stop: &[u32]) -> GenResult {
    target.generate(prompt, max_new, stop)
}
