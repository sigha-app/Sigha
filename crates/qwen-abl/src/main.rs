//! Run a GGUF model on burhan goals and measure what the kernel does with the
//! steps it writes.
//!
//! One binary, three modes:
//!
//! - `gold` walks every goal's own steps through the kernel. It is the control:
//!   if a gold script is refused, the goal is not usable and the run says so
//!   instead of counting the model wrong for it.
//! - `demo` prints the prompt, the token count, the raw generation, the steps
//!   read out of it and the verdict for one goal. It is how the harness is
//!   checked before any number is reported.
//! - `run` is the measurement: for each ablation spec, for each goal, generate
//!   with the same prompt and greedy decoding (so the same output every time),
//!   read the steps out, and ask the kernel. Results append to a TSV, and a
//!   finished (spec, goal) pair is skipped on the next start, so a run that
//!   outlives the time it is given resumes instead of starting over.
//!
//! The ablations themselves are flags on the loaded model (`Model::ablate_*`),
//! so one load serves every spec and a spec that is cleared leaves the model
//! exactly as it was.

use std::collections::HashSet;
use std::fs::OpenOptions;
use std::io::Write;
use std::time::Instant;

use sigha_codecs::ocr::model::{logsumexp, Model};

/// The three examples the prompt carries when no `--fewshot` file is given.
/// They are library entries, so they are kept out of the goal set: a goal whose
/// answer is in the prompt measures the prompt, not the model.
const FEWSHOT: &str = "\
goal: 3*(1*1 + 2*1) = 3*3
steps:
  identity

goal: exists k. 512 + k = 2401
steps:
  exists 1889
  identity

goal: forall p. forall q. p + q = q + p
steps:
  intros
  identity

";

struct Goal {
    id: String,
    stratum: String,
    text: String,
}

struct Spec {
    id: String,
    kind: String,
    layer: usize,
    head: usize,
    /// Field 3 of the line, kept as text: a `mask` or `prune` spec names a file
    /// there, and the numeric readers leave it alone.
    mask_path: String,
}

impl Spec {
    /// The file a `mask` or `prune` spec names: field 3 of the line, which the
    /// two numeric readers leave alone.
    fn kind_path(&self) -> String {
        self.mask_path.clone()
    }
}

fn usage() -> ! {
    eprintln!(
        "usage: qwen-abl <gold|demo|run> --goals FILE [--gold-dir DIR] [--specs FILE] [--out FILE]\n\
         \x20      [--model FILE] [--budget SECS] [--max-new N] [--threads N] [--ctx N] [--goal-id ID] [--quiet]"
    );
    std::process::exit(2);
}

fn arg(args: &[String], name: &str) -> Option<String> {
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned()
}

fn read_goals(path: &str) -> Vec<Goal> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("qwen-abl: {path}: {e}");
        std::process::exit(2);
    });
    let mut out = Vec::new();
    for line in text.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() != 3 {
            eprintln!("qwen-abl: {path}: a goal line needs 3 fields, got {}", f.len());
            std::process::exit(2);
        }
        out.push(Goal { id: f[0].to_string(), stratum: f[1].to_string(), text: f[2].to_string() });
    }
    out
}

fn read_specs(path: &str) -> Vec<Spec> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("qwen-abl: {path}: {e}");
        std::process::exit(2);
    });
    let mut out = Vec::new();
    for line in text.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() != 4 {
            eprintln!("qwen-abl: {path}: a spec line needs 4 fields, got {}", f.len());
            std::process::exit(2);
        }
        out.push(Spec {
            id: f[0].to_string(),
            kind: f[1].to_string(),
            layer: f[2].parse().unwrap_or(0),
            head: f[3].parse().unwrap_or(0),
            mask_path: f[2].to_string(),
        });
    }
    out
}

fn prompt(fewshot: &str, goal: &str) -> String {
    format!("{fewshot}goal: {goal}\nsteps:\n")
}

fn script_text(goal: &str, block: &str) -> String {
    format!("script 1\ngoal: {goal}\nsteps:\n{block}")
}

/// The steps the model wrote, as the lines of a `steps:` block.
///
/// The generation continues the prompt, so what is wanted is the block under
/// `steps:`: lines until the next `goal:` (the model starting a new example), a
/// blank line once a step has been seen, or twelve lines. The model's own
/// nesting is kept: the first step's indentation becomes the block's base, and a
/// deeper line stays deeper, because a sub-proof is written by indenting it.
/// Nothing here repairs a step: a line the parser refuses is the model's line,
/// and rewriting it would measure the rewrite.
fn extract_block(text: &str) -> Option<String> {
    let mut lines: Vec<String> = Vec::new();
    for line in text.lines() {
        let t = line.trim();
        if t.is_empty() {
            if lines.is_empty() {
                continue;
            }
            break;
        }
        if t.starts_with("goal:") || t.starts_with("script ") || t.starts_with("===") {
            break;
        }
        if t == "steps:" {
            continue;
        }
        lines.push(line.trim_end().to_string());
        if lines.len() >= 12 {
            break;
        }
    }
    if lines.is_empty() {
        return None;
    }
    let base = lines[0].len() - lines[0].trim_start().len();
    let mut out = String::new();
    for l in &lines {
        let indent = l.len() - l.trim_start().len();
        let depth = indent.saturating_sub(base);
        for _ in 0..(2 + depth) {
            out.push(' ');
        }
        out.push_str(l.trim_start());
        out.push('\n');
    }
    Some(out)
}

fn classify(message: &str) -> &'static str {
    if message.contains("goal open") || message.contains("still open") {
        "open"
    } else if message.contains("not a proposition") {
        "bad_goal"
    } else if message.contains("not a tactic") || message.contains("no tactic") {
        "unknown_tactic"
    } else if message.starts_with("line ") {
        "syntax"
    } else {
        "step_refused"
    }
}

/// Did the kernel accept these steps as a proof of this goal?
fn check(goal: &str, block: &str) -> (bool, String) {
    let text = script_text(goal, block);
    match burhan::script::parse_text(&text) {
        Err(e) => (false, classify(&e.to_string()).to_string()),
        Ok(_) => {
            let env = burhan::kernel::Env::nat();
            match burhan::kernel::run_script(&env, &text) {
                Ok(_) => (true, String::new()),
                Err(m) => (false, classify(&m).to_string()),
            }
        }
    }
}

/// Did the first step run on the goal at all? A step that leaves the goal open
/// did run; a step the kernel refuses did not.
fn first_applies(goal: &str, block: &str) -> bool {
    let first = match block.lines().next() {
        Some(l) => l,
        None => return false,
    };
    let text = script_text(goal, &format!("{first}\n"));
    if burhan::script::parse_text(&text).is_err() {
        return false;
    }
    let env = burhan::kernel::Env::nat();
    match burhan::kernel::run_script(&env, &text) {
        Ok(_) => true,
        Err(m) => m.contains("goal open") || m.contains("still open"),
    }
}

fn apply_spec(model: &mut Model, spec: &Spec) {
    model.ablate_clear();
    match spec.kind.as_str() {
        "base" => {}
        "layer" => model.ablate_layer(spec.layer),
        "attn" => model.ablate_attn(spec.layer),
        "mlp" => model.ablate_mlp(spec.layer),
        "head" => model.ablate_head(spec.layer, spec.head),
        "mask" => {
            // Field 3 names a file of `layer head` lines: the heads this run
            // zeroes. One file per configuration, so the configuration a number
            // was measured with is a file and not a list inside a shell command.
            for (l, h) in read_mask(&spec.kind_path()) {
                model.ablate_head(l, h);
            }
        }
        "mlpnorm" | "mlprand" => {
            // Field 3 is the rate: the share of the feed-forward width this run
            // drops, as whole 32-neuron blocks, either by weight or by a seeded
            // draw. The rate is in the spec file, so the configuration a number
            // was measured with is a file and not an argument in a shell history.
            let rate: f64 = spec.mask_path.parse().unwrap_or_else(|_| {
                eprintln!("qwen-abl: {}: rate {:?} is not a number", spec.id, spec.mask_path);
                std::process::exit(2);
            });
            model.prune_mlp_frac(rate, spec.kind == "mlpnorm", 7);
        }
        "prune" => {
            // Field 3 names a file of `layer head` lines: the heads that are
            // GONE. The model is rebuilt without them, so the time it takes is
            // the time of what is left.
            let gone = read_mask(&spec.kind_path());
            let mut keep = vec![vec![true; model.cfg.n_head]; model.cfg.n_layer];
            for (l, h) in gone {
                keep[l][h] = false;
            }
            model.prune_heads(&keep);
        }
        other => {
            eprintln!("qwen-abl: unknown ablation kind {other:?}");
            std::process::exit(2);
        }
    }
}

fn read_mask(path: &str) -> Vec<(usize, usize)> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("qwen-abl: {path}: {e}");
        std::process::exit(2);
    });
    let mut out = Vec::new();
    for line in text.lines() {
        let t = line.trim();
        if t.is_empty() || t.starts_with('#') {
            continue;
        }
        let f: Vec<&str> = t.split_whitespace().collect();
        if f.len() != 2 {
            eprintln!("qwen-abl: {path}: a mask line is `layer head`, got {t:?}");
            std::process::exit(2);
        }
        out.push((f[0].parse().unwrap(), f[1].parse().unwrap()));
    }
    out
}

fn one_line(block: &str) -> String {
    block
        .lines()
        .map(|l| l.trim().to_string())
        .collect::<Vec<_>>()
        .join(" ; ")
        .replace('\t', " ")
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mode = args.first().cloned().unwrap_or_default();
    let goals_path = arg(&args, "--goals").unwrap_or_else(|| usage());
    let goals = read_goals(&goals_path);
    let budget: u64 = arg(&args, "--budget").and_then(|s| s.parse().ok()).unwrap_or(100);
    let max_new: usize = arg(&args, "--max-new").and_then(|s| s.parse().ok()).unwrap_or(48);
    let threads: usize = arg(&args, "--threads").and_then(|s| s.parse().ok()).unwrap_or(1);
    let ctx: usize = arg(&args, "--ctx").and_then(|s| s.parse().ok()).unwrap_or(512);
    let quiet = args.iter().any(|a| a == "--quiet");
    // The examples are data, not code: a run states the prompt it measured, and
    // two runs with different files are two different experiments.
    let fewshot: String = match arg(&args, "--fewshot") {
        Some(p) => std::fs::read_to_string(&p).unwrap_or_else(|e| {
            eprintln!("qwen-abl: {p}: {e}");
            std::process::exit(2);
        }),
        None => FEWSHOT.to_string(),
    };

    match mode.as_str() {
        "nll" => {
            // The graded metric: how much probability the model puts on the steps
            // that actually close the goal. One forward pass over the prompt and
            // the gold block; no sampling, so two runs of the same spec are the
            // same number. `accepted` is a threshold on a much richer signal and
            // this is that signal.
            let model_path = arg(&args, "--model").unwrap_or_else(|| usage());
            let specs_path = arg(&args, "--specs").unwrap_or_else(|| usage());
            let out_path = arg(&args, "--out").unwrap_or_else(|| usage());
            let gold_dir = arg(&args, "--gold-dir").unwrap_or_else(|| usage());
            let specs = read_specs(&specs_path);

            let mut done: HashSet<String> = HashSet::new();
            if let Ok(text) = std::fs::read_to_string(&out_path) {
                for line in text.lines() {
                    let f: Vec<&str> = line.split('\t').collect();
                    if f.len() >= 2 {
                        done.insert(format!("{}\t{}", f[0], f[1]));
                    }
                }
            }
            let mut out = OpenOptions::new()
                .append(true)
                .create(true)
                .open(&out_path)
                .unwrap_or_else(|e| {
                    eprintln!("qwen-abl: {out_path}: {e}");
                    std::process::exit(2);
                });

            let mut model = Model::load(&model_path, threads, ctx).unwrap_or_else(|e| {
                eprintln!("qwen-abl: load: {e}");
                std::process::exit(1);
            });
            let n_embd = model.cfg.n_embd;
            let vocab = model.cfg.vocab;
            let t0 = Instant::now();
            let mut n = 0usize;
            for spec in &specs {
                if spec.kind == "prune" || spec.kind == "mlpnorm" || spec.kind == "mlprand" {
                    model = Model::load(&model_path, threads, ctx).unwrap_or_else(|e| {
                        eprintln!("qwen-abl: load: {e}");
                        std::process::exit(1);
                    });
                }
                apply_spec(&mut model, spec);
                for g in &goals {
                    let key = format!("{}\t{}", spec.id, g.id);
                    if done.contains(&key) {
                        continue;
                    }
                    let gold_path = format!("{gold_dir}/{}.proof", g.id);
                    let gold = std::fs::read_to_string(&gold_path).unwrap_or_default();
                    let p = prompt(&fewshot, &g.text);
                    let p_ids = model.tok.encode(&p);
                    let ids = model.tok.encode(&format!("{p}{gold}"));
                    if ids.len() <= p_ids.len() || ids.len() > ctx {
                        eprintln!("qwen-abl: {}: {} tokens does not fit {ctx}", g.id, ids.len());
                        continue;
                    }
                    let start = p_ids.len() - 1;
                    let rows = ids.len() - p_ids.len();
                    model.reset();
                    let pf = model.prefill(&ids);
                    let hidden = &pf.hidden[start * n_embd..(start + rows) * n_embd];
                    let logits = model.hidden_logits_rows(hidden, rows);
                    let mut total = 0.0f64;
                    let mut first_lp = 0.0f64;
                    let mut first_match = 0u8;
                    for j in 0..rows {
                        let row = &logits[j * vocab..(j + 1) * vocab];
                        let target = ids[p_ids.len() + j];
                        let lp = logits[j * vocab + target as usize] as f64 - logsumexp(row);
                        total += -lp;
                        if j == 0 {
                            first_lp = lp;
                            let mut best = 0usize;
                            for (k, &v) in row.iter().enumerate() {
                                if v > row[best] {
                                    best = k;
                                }
                            }
                            first_match = (best == target as usize) as u8;
                        }
                    }
                    writeln!(
                        out,
                        "{}\t{}\t{:.6}\t{:.6}\t{}\t{}",
                        spec.id,
                        g.id,
                        total / rows as f64,
                        first_lp,
                        first_match,
                        rows
                    )
                    .unwrap_or_else(|e| {
                        eprintln!("qwen-abl: write: {e}");
                        std::process::exit(1);
                    });
                    out.flush().ok();
                    n += 1;
                    if !quiet && n.is_multiple_of(5) {
                        eprintln!("  {} items, {:.1}s elapsed", n, t0.elapsed().as_secs_f64());
                    }
                    if t0.elapsed().as_secs() >= budget {
                        eprintln!("  budget reached after {n} items");
                        return;
                    }
                }
            }
            eprintln!("  done: {n} items in {:.1}s", t0.elapsed().as_secs_f64());
        }
        "bench" => {
            // Time, not accuracy: the same prompt, the same number of decoded
            // tokens, the same one core, once per configuration. The median of
            // `--reps` runs, because one run on a shared machine is a sample and
            // not a rate. A pruned configuration is a fresh model with fewer
            // rows in `wq` and fewer columns in `wo`; the base is loaded the same
            // way and runs the same sequential prefill, so the two differ in the
            // heads and in nothing else.
            let model_path = arg(&args, "--model").unwrap_or_else(|| usage());
            let specs_path = arg(&args, "--specs").unwrap_or_else(|| usage());
            let out_path = arg(&args, "--out").unwrap_or_else(|| usage());
            let reps: usize = arg(&args, "--reps").and_then(|s| s.parse().ok()).unwrap_or(3);
            let decode: usize = arg(&args, "--decode").and_then(|s| s.parse().ok()).unwrap_or(32);
            let specs = read_specs(&specs_path);
            let goal = &goals[0];
            let p = prompt(&fewshot, &goal.text);
            let mut out = std::fs::File::create(&out_path).unwrap_or_else(|e| {
                eprintln!("qwen-abl: {out_path}: {e}");
                std::process::exit(2);
            });
            writeln!(out, "# spec\theads\tprefill_tok_s\tdecode_tok_s\tprefill_tokens\tdecode_tokens").ok();
            for spec in &specs {
                let mut model = Model::load(&model_path, threads, ctx).unwrap_or_else(|e| {
                    eprintln!("qwen-abl: load: {e}");
                    std::process::exit(1);
                });
                apply_spec(&mut model, spec);
                if model.pruned.is_none() {
                    model.force_seq = true;
                }
                let heads: usize = match &model.pruned {
                    Some(p) => p.iter().map(|v| v.len()).sum(),
                    None => model.cfg.n_layer * model.cfg.n_head,
                };
                let mut pref: Vec<f64> = Vec::new();
                let mut dec: Vec<f64> = Vec::new();
                let (mut pt, mut dt) = (0usize, 0usize);
                for _ in 0..reps {
                    let g = model.generate(&p, decode, &[]);
                    pref.push(g.prefill_tokens as f64 / g.prefill_s);
                    dec.push(g.decode_tokens as f64 / g.decode_s);
                    pt = g.prefill_tokens;
                    dt = g.decode_tokens;
                }
                pref.sort_by(|a, b| a.partial_cmp(b).unwrap());
                dec.sort_by(|a, b| a.partial_cmp(b).unwrap());
                writeln!(
                    out,
                    "{}\t{}\t{:.1}\t{:.1}\t{}\t{}",
                    spec.id,
                    heads,
                    pref[pref.len() / 2],
                    dec[dec.len() / 2],
                    pt,
                    dt
                )
                .ok();
                out.flush().ok();
                eprintln!("  {}: {} heads, {:.1} prefill tok/s, {:.1} decode tok/s", spec.id, heads, pref[pref.len() / 2], dec[dec.len() / 2]);
            }
        }
        "recheck" => {
            // Recompute the verdicts of a finished results file from the steps it
            // stored. The kernel changed (or the reader did) and the generations
            // are still here; regenerating them would answer a different question.
            let path = arg(&args, "--out").unwrap_or_else(|| usage());
            let text = std::fs::read_to_string(&path).unwrap_or_else(|e| {
                eprintln!("qwen-abl: {path}: {e}");
                std::process::exit(2);
            });
            let mut out = String::new();
            let mut acc = 0usize;
            let mut n = 0usize;
            for line in text.lines() {
                let f: Vec<&str> = line.split('\t').collect();
                if f.len() < 8 {
                    out.push_str(line);
                    out.push('\n');
                    continue;
                }
                let goal = goals.iter().find(|g| g.id == f[1]).unwrap_or_else(|| {
                    eprintln!("qwen-abl: no goal {}", f[1]);
                    std::process::exit(2);
                });
                let block = if f[6].trim().is_empty() {
                    None
                } else {
                    let mut b = String::new();
                    for st in f[6].split(" ; ") {
                        b.push_str("  ");
                        b.push_str(st.trim());
                        b.push('\n');
                    }
                    Some(b)
                };
                let (accepted, verdict) = match &block {
                    Some(b) => check(&goal.text, b),
                    None => (false, "empty".to_string()),
                };
                let first = block.as_ref().map(|b| first_applies(&goal.text, b)).unwrap_or(false);
                acc += accepted as usize;
                n += 1;
                out.push_str(&format!(
                    "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
                    f[0], f[1], accepted as u8, verdict, first as u8, f[5], f[6], f[7]
                ));
            }
            std::fs::write(&path, out).unwrap_or_else(|e| {
                eprintln!("qwen-abl: {path}: {e}");
                std::process::exit(1);
            });
            eprintln!("recheck: {acc}/{n} accepted");
        }
        "gold" => {
            let dir = arg(&args, "--gold-dir").unwrap_or_else(|| usage());
            let mut ok = 0usize;
            for g in &goals {
                let path = format!("{dir}/{}.proof", g.id);
                let block = std::fs::read_to_string(&path).unwrap_or_default();
                let (accepted, verdict) = check(&g.text, &block);
                if accepted {
                    ok += 1;
                }
                println!("{}\t{}\t{}\t{}", g.id, g.stratum, accepted as u8, verdict);
            }
            eprintln!("gold: {ok}/{} accepted", goals.len());
        }
        "demo" => {
            let model_path = arg(&args, "--model").unwrap_or_else(|| usage());
            let want = arg(&args, "--goal-id");
            let goal = match &want {
                Some(id) => goals.iter().find(|g| &g.id == id).unwrap_or_else(|| {
                    eprintln!("qwen-abl: no goal with id {id}");
                    std::process::exit(2);
                }),
                None => &goals[0],
            };
            let mut model = Model::load(&model_path, threads, ctx).unwrap_or_else(|e| {
                eprintln!("qwen-abl: load: {e}");
                std::process::exit(1);
            });
            let p = prompt(&fewshot, &goal.text);
            let ids = model.tok.encode(&p);
            println!("--- prompt ({} chars, {} tokens) ---", p.len(), ids.len());
            print!("{p}");
            println!("--- generation ---");
            let t0 = Instant::now();
            let genout = model.generate(&p, max_new, &[]);
            let dt = t0.elapsed().as_secs_f64();
            println!("{}", genout.text);
            let block = extract_block(&genout.text);
            let (accepted, verdict) = match &block {
                Some(b) => check(&goal.text, b),
                None => (false, "empty".to_string()),
            };
            println!("--- read ---");
            println!("block: {block:?}");
            println!(
                "accepted: {accepted} verdict: {verdict:?} first_applies: {}",
                block.as_ref().map(|b| first_applies(&goal.text, b)).unwrap_or(false)
            );
            println!(
                "prefill {} tok in {:.2}s, decode {} tok in {:.2}s, wall {:.2}s",
                genout.prefill_tokens, genout.prefill_s, genout.decode_tokens, genout.decode_s, dt
            );
        }
        "run" => {
            let model_path = arg(&args, "--model").unwrap_or_else(|| usage());
            let specs_path = arg(&args, "--specs").unwrap_or_else(|| usage());
            let out_path = arg(&args, "--out").unwrap_or_else(|| usage());
            let specs = read_specs(&specs_path);

            let mut done: HashSet<String> = HashSet::new();
            if let Ok(text) = std::fs::read_to_string(&out_path) {
                for line in text.lines() {
                    let f: Vec<&str> = line.split('\t').collect();
                    if f.len() >= 2 {
                        done.insert(format!("{}\t{}", f[0], f[1]));
                    }
                }
            }
            let mut out = OpenOptions::new()
                .append(true)
                .create(true)
                .open(&out_path)
                .unwrap_or_else(|e| {
                    eprintln!("qwen-abl: {out_path}: {e}");
                    std::process::exit(2);
                });

            let mut model = Model::load(&model_path, threads, ctx).unwrap_or_else(|e| {
                eprintln!("qwen-abl: load: {e}");
                std::process::exit(1);
            });
            let t0 = Instant::now();
            let mut n = 0usize;
            for spec in &specs {
                if spec.kind == "prune" || spec.kind == "mlpnorm" || spec.kind == "mlprand" {
                    model = Model::load(&model_path, threads, ctx).unwrap_or_else(|e| {
                        eprintln!("qwen-abl: load: {e}");
                        std::process::exit(1);
                    });
                }
                apply_spec(&mut model, spec);
                for g in &goals {
                    let key = format!("{}\t{}", spec.id, g.id);
                    if done.contains(&key) {
                        continue;
                    }
                    let p = prompt(&fewshot, &g.text);
                    let genout = model.generate(&p, max_new, &[]);
                    let block = extract_block(&genout.text);
                    let (accepted, verdict) = match &block {
                        Some(b) => check(&g.text, b),
                        None => (false, "empty".to_string()),
                    };
                    let first = block.as_ref().map(|b| first_applies(&g.text, b)).unwrap_or(false);
                    let steps_field = block.as_ref().map(|b| one_line(b)).unwrap_or_default();
                    let raw = genout.text.replace('\n', "\\n").replace('\t', " ");
                    writeln!(
                        out,
                        "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                        spec.id,
                        g.id,
                        accepted as u8,
                        verdict,
                        first as u8,
                        genout.decode_tokens,
                        steps_field,
                        raw
                    )
                    .unwrap_or_else(|e| {
                        eprintln!("qwen-abl: write: {e}");
                        std::process::exit(1);
                    });
                    out.flush().ok();
                    n += 1;
                    if !quiet && n.is_multiple_of(5) {
                        eprintln!(
                            "  {} items, {:.1}s elapsed, {:.1} tok/s decode",
                            n,
                            t0.elapsed().as_secs_f64(),
                            if genout.decode_s > 0.0 {
                                genout.decode_tokens as f64 / genout.decode_s
                            } else {
                                0.0
                            }
                        );
                    }
                    if t0.elapsed().as_secs() >= budget {
                        eprintln!("  budget reached after {n} items");
                        return;
                    }
                }
            }
            eprintln!("  done: {n} items in {:.1}s", t0.elapsed().as_secs_f64());
        }
        _ => usage(),
    }
}
