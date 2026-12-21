//! A byte-level corpus and the batches a language model trains on.
//!
//! Bytes and not tokens on purpose: a byte vocabulary needs no training, no vocabulary
//! file and no tokenizer in the tree, and 256 classes is small enough that the tied
//! head costs little. Every number measured on this module is therefore reproducible
//! from the text file alone.

use std::io;

/// The bytes of a text file, split once into a training part and a validation part.
///
/// The split is by position and not by seed: the last `val_percent` of the file is the
/// validation set for every seed, so two runs with different seeds still measure the
/// same held-out text. The seed only decides the order of the training batches.
pub struct Corpus {
    bytes: Vec<u8>,
    train_end: usize,
}

impl Corpus {
    pub fn load(path: &str, val_percent: usize) -> io::Result<Corpus> {
        let bytes = std::fs::read(path)?;
        assert!(bytes.len() > 1024, "corpus too small: {} bytes", bytes.len());
        let val = bytes.len() * val_percent / 100;
        Ok(Corpus { train_end: bytes.len() - val, bytes })
    }

    pub fn train_len(&self) -> usize {
        self.train_end
    }

    pub fn val_len(&self) -> usize {
        self.bytes.len() - self.train_end
    }

    /// The byte at an absolute offset, for a caller that wants a slice of its own.
    pub fn byte_at(&self, at: usize) -> u8 {
        self.bytes[at]
    }

    pub fn vocab(&self) -> usize {
        256
    }

    /// A batch of `batch` windows of `ctx` bytes, and the byte that follows each one.
    ///
    /// `x[i*ctx + t]` is the byte at `start + i + t` and `y[i*ctx + t]` is the byte at
    /// `start + i + t + 1`, so one window predicts every position and not just the
    /// last: a batch of `batch` windows teaches `batch * ctx` predictions.
    pub fn batch(&self, start: usize, batch: usize, ctx: usize) -> Option<(Vec<u32>, Vec<u32>)> {
        let end = start + batch + ctx;
        if end > self.train_end {
            return None;
        }
        let mut x = Vec::with_capacity(batch * ctx);
        let mut y = Vec::with_capacity(batch * ctx);
        for i in 0..batch {
            for t in 0..ctx {
                x.push(self.bytes[start + i + t] as u32);
                y.push(self.bytes[start + i + t + 1] as u32);
            }
        }
        Some((x, y))
    }

    /// A fixed validation batch: the first `batch * ctx` bytes of the held-out part.
    pub fn val_batch(&self, batch: usize, ctx: usize) -> (Vec<u32>, Vec<u32>) {
        let start = self.train_end;
        assert!(self.val_len() > batch + ctx + 1, "validation split too small");
        let mut x = Vec::with_capacity(batch * ctx);
        let mut y = Vec::with_capacity(batch * ctx);
        for i in 0..batch {
            for t in 0..ctx {
                x.push(self.bytes[start + i + t] as u32);
                y.push(self.bytes[start + i + t + 1] as u32);
            }
        }
        (x, y)
    }
}
