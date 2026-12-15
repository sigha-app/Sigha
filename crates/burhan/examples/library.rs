//! `cargo run -p burhan --example library -- <out.tsv>`: the index as one line a theorem.
//!
//! The page itself is `cargo xtask library --write`; this binary is the thin wrapper the docs
//! name, so a reader can see the rows without the renderer.

fn main() {
    let path = std::env::args().nth(1).unwrap_or_else(|| "/tmp/library-rows.tsv".into());
    let rows = match burhan::library::rows() {
        Ok(r) => r,
        Err(e) => { eprintln!("library: {e}"); std::process::exit(1); }
    };
    let mut out = String::new();
    for r in rows.iter() {
        out.push_str(&format!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
            r.module, r.name, r.occ, r.steps, r.gs, r.hyps, r.deriv,
            if r.prover_backed { "true" } else { "false" },
            if r.divmod { "1" } else { "0" },
            r.stmt, r.under, r.deps.join(", "), r.used.join(", ")));
    }
    if let Err(e) = std::fs::write(&path, out) {
        eprintln!("library: {path}: {e}");
        std::process::exit(1);
    }
    eprintln!("wrote {} rows to {path}", rows.len());
}
