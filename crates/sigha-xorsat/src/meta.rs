//! The `.meta` sidecar: what an instance is, in one text file.
//!
//! A DIMACS file says which clauses there are. It does not say which of them
//! are message bits, what the target is, or which round configuration produced
//! it - and the bench harness needs all three to verify a model by re-hashing
//! the message rather than by trusting the encoding. The format is one
//! `key value` pair per line and unknown keys are ignored, so a sidecar written
//! by an older run still parses.

use crate::sha;

pub struct Meta { pub rounds: usize, pub target: [u32; 8], pub msgvars: Vec<u32>, pub msg: [u32; 16], pub config: String }

pub fn meta_write(path: &std::path::Path, e: &sha::Enc, msg: &[u32; 16], cfg: &str) -> std::io::Result<()> {
    use std::io::Write;
    let mut f = std::fs::File::create(path)?;
    writeln!(f, "rounds {}", e.rounds)?;
    writeln!(f, "config {}", cfg)?;
    writeln!(f, "target {}", e.target.iter().map(|x| format!("{:08x}", x)).collect::<Vec<_>>().join(","))?;
    writeln!(f, "msgvars {}", e.msg_vars.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","))?;
    writeln!(f, "msg {}", msg.iter().map(|x| format!("{:08x}", x)).collect::<Vec<_>>().join(","))?;
    Ok(())
}

pub fn meta_read(path: &str) -> Result<Meta, String> {
    let s = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let mut m = Meta { rounds: 0, target: [0; 8], msgvars: Vec::new(), msg: [0; 16], config: String::new() };
    for line in s.lines() {
        let mut it = line.splitn(2, ' ');
        let k = it.next().unwrap_or("");
        let v = it.next().unwrap_or("");
        match k {
            "rounds" => m.rounds = v.parse().map_err(|_| "bad rounds")?,
            "config" => m.config = v.to_string(),
            "target" => {
                for (i, x) in v.split(',').enumerate() { m.target[i] = u32::from_str_radix(x, 16).map_err(|_| "bad target")?; }
            }
            "msgvars" => { for x in v.split(',') { m.msgvars.push(x.parse().map_err(|_| "bad msgvar")?); } }
            "msg" => {
                for (i, x) in v.split(',').enumerate() { m.msg[i] = u32::from_str_radix(x, 16).map_err(|_| "bad msg")?; }
            }
            _ => {}
        }
    }
    Ok(m)
}

pub fn config_from_name(name: &str) -> (sha::Hyb, String) {
    if name == "base" { return (sha::Hyb::base(), "base".to_string()); }
    if name == "linear" { return (sha::Hyb::linear(), "linear".to_string()); }
    if let Some(rest) = name.strip_prefix("std:") {
        let mask: u64 = rest.parse().unwrap_or(0);
        return (sha::Hyb::std_rounds(mask, name), name.to_string());
    }
    (sha::Hyb::base(), "base".to_string())
}
