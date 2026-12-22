//! The readers this harness drives, and the canaries that prove it can see a break.
//!
//! A target is one entry point: bytes in, a result out, and nothing else. No target takes a
//! path or reads the filesystem, so every finding is replayable from the saved bytes alone.
//!
//! WHAT IS HERE, and what is not: the two block formats this tree added (`Q4_K` and `Q5_0`,
//! `rutrix::kquant`) and the JSON reader (`rutrix-json::parse`). Those are the readers that
//! take bytes and nothing else. `gguf` is not a target because `Gguf::open` takes a path -
//! it would have to be given a file per input, and a finding from it would not replay from
//! the saved bytes; that is a change to the reader and not to this list. `rutrix-axml` has
//! an encoder here and no decoder, so there is nothing to feed.

pub enum Outcome {
    /// The reader accepted the bytes and produced this much output.
    Ok(usize),
    /// The reader refused the bytes, by name. A refusal is a pass, not a break.
    Refused(String),
}

pub struct Target {
    pub name: &'static str,
    pub seeds: fn() -> Vec<Vec<u8>>,
    pub run: fn(&[u8], usize) -> Outcome,
}

pub static TARGETS: &[Target] = &[
    Target { name: "q4k", seeds: q4k_seeds, run: q4k_run },
    Target { name: "q5", seeds: q5_seeds, run: q5_run },
    Target { name: "json", seeds: json_seeds, run: json_run },
    Target { name: "canary-panic", seeds: canary_panic_seeds, run: canary_panic_run },
    Target { name: "canary-hang", seeds: canary_hang_seeds, run: canary_hang_run },
    Target { name: "canary-clean", seeds: canary_clean_seeds, run: canary_clean_run },
];

pub fn find(name: &str) -> Option<&'static Target> {
    TARGETS.iter().find(|t| t.name == name)
}

/// The patterns the canaries break on. Each seed corpus holds the pattern one
/// bit away from matching, so a single bit flip in the mutator reaches it.
pub const CANARY_PANIC_MAGIC: &[u8] = b"\xde\xad\xbe\xef";
pub const CANARY_HANG_MAGIC: &[u8] = b"\xca\xfe\xba\xbe";

fn contains(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

// ---- the block formats ------------------------------------------------------

use rutrix::kquant::{q4k_dequant_into, q5_dequant_into, Q4KBlock, Q5Block, Q4K_BLOCK_BYTES, Q5_BLOCK_BYTES};

/// One `Q4_K` super-block per 144 bytes: the reader takes whatever it is given and the tail
/// that does not fill a block is a refusal, not a silent truncation.
fn q4k_run(bytes: &[u8], _limit: usize) -> Outcome {
    if bytes.len() % Q4K_BLOCK_BYTES != 0 {
        return Outcome::Refused(format!("{} bytes is not a whole number of blocks", bytes.len()));
    }
    let blocks: Vec<Q4KBlock> = bytes
        .chunks_exact(Q4K_BLOCK_BYTES)
        .map(|c| Q4KBlock::from_bytes(c.try_into().expect("144 bytes")))
        .collect();
    let mut out = vec![0.0f32; blocks.len() * 256];
    q4k_dequant_into(&blocks, &mut out);
    Outcome::Ok(out.len())
}

fn q5_run(bytes: &[u8], _limit: usize) -> Outcome {
    if bytes.len() % Q5_BLOCK_BYTES != 0 {
        return Outcome::Refused(format!("{} bytes is not a whole number of blocks", bytes.len()));
    }
    let blocks: Vec<Q5Block> = bytes
        .chunks_exact(Q5_BLOCK_BYTES)
        .map(|c| Q5Block::from_bytes(c.try_into().expect("22 bytes")))
        .collect();
    let mut out = vec![0.0f32; blocks.len() * 32];
    q5_dequant_into(&blocks, &mut out);
    Outcome::Ok(out.len())
}

fn q4k_seeds() -> Vec<Vec<u8>> {
    let mut s: Vec<Vec<u8>> = Vec::new();
    s.push(vec![0u8; Q4K_BLOCK_BYTES]);
    s.push(vec![0xFFu8; Q4K_BLOCK_BYTES]);
    // A block with a real scale and a real min, so the arithmetic is not all zeros.
    let mut b = vec![0u8; Q4K_BLOCK_BYTES];
    b[0..2].copy_from_slice(&0x3C00u16.to_le_bytes());
    b[2..4].copy_from_slice(&0x3C00u16.to_le_bytes());
    for i in 4..16 {
        b[i] = (i as u8).wrapping_mul(17);
    }
    for i in 16..144 {
        b[i] = (i as u8).wrapping_mul(31);
    }
    s.push(b);
    s
}

fn q5_seeds() -> Vec<Vec<u8>> {
    let mut s: Vec<Vec<u8>> = Vec::new();
    s.push(vec![0u8; Q5_BLOCK_BYTES]);
    s.push(vec![0xFFu8; Q5_BLOCK_BYTES]);
    let mut b = vec![0u8; Q5_BLOCK_BYTES];
    b[0..2].copy_from_slice(&0x3C00u16.to_le_bytes());
    for i in 2..22 {
        b[i] = (i as u8).wrapping_mul(23);
    }
    s.push(b);
    s
}

// ---- the JSON reader --------------------------------------------------------

fn json_run(bytes: &[u8], _limit: usize) -> Outcome {
    let Ok(text) = std::str::from_utf8(bytes) else {
        return Outcome::Refused("not utf8".to_string());
    };
    match rutrix_json::parse(text) {
        Ok(_) => Outcome::Ok(text.len()),
        Err(e) => Outcome::Refused(e),
    }
}

fn json_seeds() -> Vec<Vec<u8>> {
    let mut s: Vec<Vec<u8>> = vec![
        b"{}".to_vec(),
        b"[]".to_vec(),
        b"{\"a\":[1,2,3],\"b\":{\"c\":null}}".to_vec(),
        b"[[[[[[[[[[[[[[[[[[[[1]]]]]]]]]]]]]]]]]]]]".to_vec(),
        "\"\\u00e9\\ud83d\\ude00\"".as_bytes().to_vec(),
        b"-0.0e-0".to_vec(),
    ];
    // Noise that stays inside the grammar's alphabet, so the mutator reaches the parser's
    // own decisions instead of stopping at the first character it does not know.
    let mut lcg: u64 = 9_911;
    for _ in 0..4 {
        let mut v = Vec::with_capacity(256);
        for _ in 0..256 {
            lcg = lcg.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let alphabet: &[u8] = b"{}[],:\"0123456789.eE+-truefalsn \\u";
            v.push(alphabet[((lcg >> 33) as usize) % alphabet.len()]);
        }
        s.push(v);
    }
    s
}

// ---- the canaries -----------------------------------------------------------

fn canary_panic_run(bytes: &[u8], _limit: usize) -> Outcome {
    if contains(bytes, CANARY_PANIC_MAGIC) {
        panic!("the harness was asked to break and it broke");
    }
    Outcome::Ok(bytes.len())
}

fn canary_panic_seeds() -> Vec<Vec<u8>> {
    let mut s = Vec::new();
    let mut one_bit_away = CANARY_PANIC_MAGIC.to_vec();
    one_bit_away[3] ^= 1;
    s.push(one_bit_away);
    s
}

fn canary_hang_run(bytes: &[u8], _limit: usize) -> Outcome {
    if contains(bytes, CANARY_HANG_MAGIC) {
        loop {
            std::hint::spin_loop();
        }
    }
    Outcome::Ok(bytes.len())
}

fn canary_hang_seeds() -> Vec<Vec<u8>> {
    let mut s = Vec::new();
    let mut one_bit_away = CANARY_HANG_MAGIC.to_vec();
    one_bit_away[0] ^= 1;
    s.push(one_bit_away);
    s
}

fn canary_clean_run(bytes: &[u8], _limit: usize) -> Outcome {
    Outcome::Ok(bytes.len())
}

fn canary_clean_seeds() -> Vec<Vec<u8>> {
    vec![vec![0u8; 8], vec![0xAAu8; 32]]
}
