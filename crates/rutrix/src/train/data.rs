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
    tokens: Vec<u32>,
    train_end: usize,
    vocab: usize,
}

impl Corpus {
    pub fn load(path: &str, val_percent: usize) -> io::Result<Corpus> {
        // Reads the whole corpus. The largest this takes is `corpus-big.txt`, 54,893,549
        // bytes from 87 pinned books; a corpus bigger than the machine's memory would have to
        // be windowed, and this is the path that would have to change.
        let bytes = std::fs::read(path)?;
        assert!(bytes.len() > 1024, "corpus too small: {} bytes", bytes.len());
        let val = bytes.len() * val_percent / 100;
        let tokens: Vec<u32> = bytes.into_iter().map(|b| b as u32).collect();
        Ok(Corpus { train_end: tokens.len() - val, tokens, vocab: 256 })
    }

    /// The same split over a `u32` token stream: the byte-plus-names vocabulary is 512
    /// codes and a byte file cannot carry them, so the stream is written as `u32` and
    /// read here. `val_percent` keeps the same meaning it has for bytes.
    pub fn load_ids(path: &str, val_percent: usize, vocab: usize) -> io::Result<Corpus> {
        // Reads the whole file: the largest this takes is a token stream, 29.8M `u32`s
        // (119 MB) for `mixed-big.ids`.
        let raw = std::fs::read(path)?;
        assert!(raw.len() % 4 == 0, "token stream is not a whole number of u32");
        let tokens: Vec<u32> = raw
            .chunks_exact(4)
            .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
            .collect();
        assert!(tokens.len() > 1024, "corpus too small: {} tokens", tokens.len());
        assert!(
            tokens.iter().all(|t| (*t as usize) < vocab),
            "a token is outside the vocabulary of {vocab}"
        );
        let val = tokens.len() * val_percent / 100;
        Ok(Corpus { train_end: tokens.len() - val, tokens, vocab })
    }

    pub fn train_len(&self) -> usize {
        self.train_end
    }

    pub fn val_len(&self) -> usize {
        self.tokens.len() - self.train_end
    }

    pub fn vocab(&self) -> usize {
        self.vocab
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
                x.push(self.tokens[start + i + t]);
                y.push(self.tokens[start + i + t + 1]);
            }
        }
        Some((x, y))
    }

    /// `count` windows spread over the whole corpus, training part included.
    ///
    /// This is the second validation number and it answers a different question from
    /// the held-out one: it says how well the model fits text from every book it was
    /// built from, so a run is not judged by the eight books that happen to sit at the
    /// end of the concatenation. It is not a substitute for `val_windows` and the two
    /// are never comparable with each other.
    pub fn mixed_windows(&self, batch: usize, ctx: usize, count: usize) -> Vec<(Vec<u32>, Vec<u32>)> {
        let span = batch + ctx + 1;
        assert!(self.tokens.len() > span * 2, "corpus too small for a window");
        let stride = ((self.tokens.len() - span) / count.max(1)).max(1);
        let mut out = Vec::with_capacity(count);
        for k in 0..count {
            let start = k * stride;
            let mut x = Vec::with_capacity(batch * ctx);
            let mut y = Vec::with_capacity(batch * ctx);
            for i in 0..batch {
                for t in 0..ctx {
                    x.push(self.tokens[start + i + t]);
                    y.push(self.tokens[start + i + t + 1]);
                }
            }
            out.push((x, y));
        }
        out
    }

    /// `count` windows spread over the held-out part, starting `from` bytes into it.
    ///
    /// Spread and not stacked: a validation loss is a mean over held-out text, and a
    /// run of windows that all start at the same byte measures one window over and
    /// over. The stride walks the whole part, so `count` windows cover `count * stride`
    /// bytes of it and two of them never read the same offset.
    pub fn val_windows(
        &self,
        batch: usize,
        ctx: usize,
        count: usize,
        from: usize,
    ) -> Vec<(Vec<u32>, Vec<u32>)> {
        let span = batch + ctx + 1;
        assert!(self.val_len() > span + 1, "validation split too small");
        // `from` comes from a caller and the subtraction would wrap rather than refuse:
        // the assert below is the refusal, so the difference saturates at zero.
        let usable = self.val_len().saturating_sub(from + span);
        assert!(usable > 0, "the validation window starts past the split");
        let stride = (usable / count.max(1)).max(1);
        let mut out = Vec::with_capacity(count);
        for k in 0..count {
            let start = self.train_end + from + k * stride;
            let mut x = Vec::with_capacity(batch * ctx);
            let mut y = Vec::with_capacity(batch * ctx);
            for i in 0..batch {
                for t in 0..ctx {
                    x.push(self.tokens[start + i + t]);
                    y.push(self.tokens[start + i + t + 1]);
                }
            }
            out.push((x, y));
        }
        out
    }
}
