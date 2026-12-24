//! A reader that learns as it reads: one pass, no gradient, integer state only.
//!
//! For every position the model forms a key from the window it just read and adds that key to the
//! column of the byte that came next. Reading is the same key against every column: the byte whose
//! column agrees with the window is the answer.

/// The state, and the keys it is fed.
pub struct Stream {
    width: usize,
    dimension: usize,
    key: Vec<i8>,
    state: Vec<i32>,
    total: Vec<i64>,
    keys: Vec<i64>,
    steps: i64,
}

/// How far each position in the window turns its byte's code.
const TURN: usize = 8;

fn mix(seed: u64) -> u64 {
    let mut z = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

impl Stream {
    /// A reader with an empty state.
    pub fn new(width: usize) -> Self {
        let dimension = 256;
        let mut key = vec![0i8; 256 * dimension];
        for byte in 0..256 {
            for slot in 0..dimension {
                let bit = mix((byte as u64) << 32 | slot as u64) & 1;
                key[byte * dimension + slot] = if bit == 0 { -1 } else { 1 };
            }
        }
        Self {
            width,
            dimension,
            key,
            state: vec![0i32; dimension * 256],
            total: vec![0i64; 256],
            keys: vec![0i64; dimension],
            steps: 0,
        }
    }

    /// The width of the window it reads.
    pub fn width(&self) -> usize {
        self.width
    }

    /// The cells of state.
    pub fn cells(&self) -> usize {
        self.state.len()
    }

    /// The key of a window: each byte's code, turned by its position, added.
    fn key_of(&self, window: &[u8]) -> Vec<i32> {
        let d = self.dimension;
        let mut out = vec![0i32; d];
        for (position, byte) in window.iter().enumerate() {
            let turn = (position * TURN) % d;
            let base = usize::from(*byte) * d;
            for slot in 0..d {
                out[slot] += i32::from(self.key[base + (slot + turn) % d]);
            }
        }
        out
    }

    /// One byte read: the window's key added to the column of the byte that followed it.
    pub fn learn(&mut self, window: &[u8], next: u8) {
        let d = self.dimension;
        let key = self.key_of(window);
        let column = usize::from(next);
        for row in 0..d {
            self.state[row * 256 + column] += key[row];
            self.keys[row] += i64::from(key[row]);
        }
        self.total[column] += 1;
        self.steps += 1;
    }

    /// One pass over a text: the learning, and nothing else.
    pub fn read_through(&mut self, text: &[u8]) {
        if text.len() <= self.width {
            return;
        }
        for position in self.width..text.len() {
            self.learn(&text[position - self.width..position], text[position]);
        }
    }

    /// The agreement of the window with every byte's column.
    pub fn scores(&self, window: &[u8]) -> Vec<i64> {
        let d = self.dimension;
        let key = self.key_of(window);
        let mut scores = vec![0i64; 256];
        for byte in 0..256 {
            let mut sum = 0i64;
            for row in 0..d {
                sum += i64::from(key[row]) * i64::from(self.state[row * 256 + byte]);
            }
            scores[byte] = sum;
        }
        scores
    }

    /// The byte the state votes for.
    ///
    /// The agreement is taken against what the window would score on any byte: the part of the key
    /// the whole corpus already carries is subtracted, so a byte wins on how much more it agrees
    /// than the corpus does, not on how often it was written. Everything stays integer.
    pub fn read(&self, window: &[u8]) -> u8 {
        let scores = self.scores(window);
        let key = self.key_of(window);
        let mut against = 0i64;
        for slot in 0..self.dimension {
            against += i64::from(key[slot]) * self.keys[slot];
        }
        let steps = i128::from(self.steps);
        let mut best = 0usize;
        let mut best_score = i128::MIN;
        for byte in 0..256usize {
            let score = steps * i128::from(scores[byte]) - i128::from(against) * i128::from(self.total[byte]);
            if score > best_score {
                best_score = score;
                best = byte;
            }
        }
        best as u8
    }
}
