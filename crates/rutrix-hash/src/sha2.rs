const K256: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

const K512: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];

fn pad_message(data: &[u8], block: usize, length_bytes: usize) -> Vec<u8> {
    // Room for the data, the 0x80, the zeros and the length, in one allocation.
    let mut message = Vec::with_capacity((data.len() + 1 + length_bytes).div_ceil(block) * block);
    message.extend_from_slice(data);
    message.push(0x80);
    while message.len() % block != block - length_bytes {
        message.push(0);
    }
    let bits = (data.len() as u128) * 8;
    let bytes = bits.to_be_bytes();
    // `length_bytes` is eight or sixteen, so the length is the tail of the sixteen.
    let (_, length) = bytes.split_at(16 - length_bytes);
    message.extend_from_slice(length);
    message
}

const IV256: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

/// One word of a schedule the loop has already written.
///
/// Every read here is behind the write that put the word there - `w[i - 16]` with
/// `i` from sixteen up, and the round loop reads the schedule once it is complete -
/// so a `get` and a reason is how this file stays out of the indexing the crate
/// denies without pretending the word can be missing.
fn at<T: Copy>(schedule: &[T], k: usize) -> T {
    match schedule.get(k) {
        Some(word) => *word,
        None => unreachable!("the schedule reads a word it has already written"),
    }
}

/// One 64-byte block into the state: the compression function, on its own so the streaming
/// hasher and the one-shot `sha256` are the same code and cannot drift apart.
fn compress256(state: &mut [u32; 8], block: &[u8]) {
    let mut w = [0u32; 64];
    for (slot, word) in w.iter_mut().zip(block.chunks(4)) {
        *slot = match word {
            [a, b, c, d] => u32::from_be_bytes([*a, *b, *c, *d]),
            _ => unreachable!("a block of sixty-four bytes is sixteen words"),
        };
    }
    for i in 16..64 {
        let w15 = at(&w, i - 15);
        let w2 = at(&w, i - 2);
        let s0 = w15.rotate_right(7) ^ w15.rotate_right(18) ^ (w15 >> 3);
        let s1 = w2.rotate_right(17) ^ w2.rotate_right(19) ^ (w2 >> 10);
        let next = at(&w, i - 16)
            .wrapping_add(s0)
            .wrapping_add(at(&w, i - 7))
            .wrapping_add(s1);
        match w.get_mut(i) {
            Some(slot) => *slot = next,
            None => unreachable!("the schedule has sixty-four words"),
        }
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for (i, &k) in K256.iter().enumerate() {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ (!e & g);
        let t1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(k)
            .wrapping_add(at(&w, i));
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    for (slot, word) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
        *slot = slot.wrapping_add(word);
    }
}

/// A SHA-256 that takes the message in pieces.
///
/// `sha256` reads its whole input at once, which is fine for a string and not fine for a file:
/// it needs the message in memory, and its own padding step makes a second copy of it. A
/// 1.07 GB model file hashed that way needs more than the 1.9 GB this project's review box has,
/// and the process is killed - measured, not supposed. This keeps 64 bytes of state and 64
/// bytes of buffer instead, so the memory it needs does not grow with the file.
#[derive(Clone)]
pub struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total: u64,
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256 {
    pub fn new() -> Self {
        Sha256 { state: IV256, buf: [0u8; 64], buf_len: 0, total: 0 }
    }

    /// Absorb bytes. The total length is tracked here because the padding needs it.
    pub fn update(&mut self, data: &[u8]) {
        self.total = self.total.wrapping_add(data.len() as u64);
        self.feed(data);
    }

    fn feed(&mut self, mut data: &[u8]) {
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            let (taken, rest) = data.split_at(take);
            for (slot, byte) in self.buf.iter_mut().skip(self.buf_len).zip(taken) {
                *slot = *byte;
            }
            self.buf_len += take;
            data = rest;
            if self.buf_len == 64 {
                let block = self.buf;
                compress256(&mut self.state, &block);
                self.buf_len = 0;
            }
        }
        // The buffer was partly filled and the input ran out before it filled: those bytes stay
        // where they are, and resetting `buf_len` below would lose them.
        if data.is_empty() {
            return;
        }
        let (blocks, rest) = data.as_chunks::<64>();
        for block in blocks {
            compress256(&mut self.state, block);
        }
        for (slot, byte) in self.buf.iter_mut().zip(rest) {
            *slot = *byte;
        }
        self.buf_len = rest.len();
    }

    /// Pad and return the digest. Consumes the hasher: a digest taken twice from one state is
    /// a number nobody means.
    pub fn finish(mut self) -> [u8; 32] {
        let bits = self.total.wrapping_mul(8);
        let pad_len = if self.buf_len < 56 { 56 - self.buf_len } else { 120 - self.buf_len };
        let mut tail = [0u8; 128];
        match tail.first_mut() {
            Some(first) => *first = 0x80,
            None => unreachable!("a tail of a hundred and twenty-eight bytes has a first"),
        }
        let (_, room) = tail.split_at_mut(pad_len);
        let (length, _) = room.split_at_mut(8);
        length.copy_from_slice(&bits.to_be_bytes());
        let (body, _) = tail.split_at(pad_len + 8);
        self.feed(body);
        let mut out = [0u8; 32];
        for (word, bytes) in self.state.iter().zip(out.chunks_mut(4)) {
            bytes.copy_from_slice(&word.to_be_bytes());
        }
        out
    }
}

pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(data);
    h.finish()
}

/// One 128-byte block into the state: SHA-512's compression function, shared by the
/// two digests that use it so they cannot drift apart.
fn compress512(state: &mut [u64; 8], block: &[u8]) {
    let mut w = [0u64; 80];
    for (slot, word) in w.iter_mut().zip(block.chunks(8)) {
        *slot = match word {
            [a, b, c, d, e, f, g, h] => u64::from_be_bytes([*a, *b, *c, *d, *e, *f, *g, *h]),
            _ => unreachable!("a block of a hundred and twenty-eight bytes is sixteen words"),
        };
    }
    for i in 16..80 {
        let w15 = at(&w, i - 15);
        let w2 = at(&w, i - 2);
        let s0 = w15.rotate_right(1) ^ w15.rotate_right(8) ^ (w15 >> 7);
        let s1 = w2.rotate_right(19) ^ w2.rotate_right(61) ^ (w2 >> 6);
        let next = at(&w, i - 16)
            .wrapping_add(s0)
            .wrapping_add(at(&w, i - 7))
            .wrapping_add(s1);
        match w.get_mut(i) {
            Some(slot) => *slot = next,
            None => unreachable!("the schedule has eighty words"),
        }
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for (i, &k) in K512.iter().enumerate() {
        let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
        let ch = (e & f) ^ (!e & g);
        let t1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(k)
            .wrapping_add(at(&w, i));
        let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    for (slot, word) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
        *slot = slot.wrapping_add(word);
    }
}

fn sha512_core(data: &[u8]) -> [u64; 8] {
    let mut state: [u64; 8] = [
        0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
        0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
    ];
    for block in pad_message(data, 128, 16).chunks(128) {
        compress512(&mut state, block);
    }
    state
}

pub fn sha512(data: &[u8]) -> [u8; 64] {
    let mut out = [0u8; 64];
    for (word, bytes) in sha512_core(data).iter().zip(out.chunks_mut(8)) {
        bytes.copy_from_slice(&word.to_be_bytes());
    }
    out
}

pub fn sha384(data: &[u8]) -> [u8; 48] {
    let mut state: [u64; 8] = [
        0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
        0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4,
    ];
    for block in pad_message(data, 128, 16).chunks(128) {
        compress512(&mut state, block);
    }
    let mut out = [0u8; 48];
    for (word, bytes) in state.iter().take(6).zip(out.chunks_mut(8)) {
        bytes.copy_from_slice(&word.to_be_bytes());
    }
    out
}

#[cfg(test)]
mod streaming_tests {
    use super::*;

    fn hex(d: [u8; 32]) -> String {
        d.iter().map(|b| format!("{b:02x}")).collect()
    }

    /// The two published vectors, through the streaming path.
    #[test]
    fn the_streaming_hasher_matches_the_published_digests() {
        let mut h = Sha256::new();
        h.update(b"");
        assert_eq!(
            hex(h.finish()),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        let mut h = Sha256::new();
        h.update(b"abc");
        assert_eq!(
            hex(h.finish()),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn streaming_matches_coreutils_at_block_and_padding_edges() {
        // Regenerate for each N below:
        // N=56; python3 -c 'import sys; sys.stdout.buffer.write(bytes(i*37%251 for i in range(int(sys.argv[1]))))' "$N" | sha256sum
        for (n, want) in [
            (55, "a13c858b570400e454c8915c7aa258d9ffbe3aec836687c10d6d6ae4b30957f2"),
            (56, "928e47b7ec93b2357b1dedf2f5f4fa86151cdf7b05f5d0a73cef7a2de1ee02c0"),
            (63, "7989bf1deea3f3d2efe86fb39f04ccd64e246f3a967f719c64028a39fc0247b3"),
            (64, "d5ca0cb341f27c6a39546a42e40491105ffbf9f0eee321e908ebe1d7522fee5d"),
            (65, "8bd5de2fde70235af1c20aba46d26e6547acd939d0297ed5ec74a2b672089e24"),
            (119, "2707633558db2d37ef2d35da3e40e1c3fde810097ada9e74237183ba8462a83a"),
            (120, "3b59591d17d11c34645be4192d806fc2e15c20c3eb8b671d6da633c72c8a73b3"),
            (128, "2fb2dfaa7be7a5a948304751f524b776408ade31bd8e5d297e3ec6d9949f5b4c"),
            (1048576, "52628e4e79d5cca7c19cadaccc6a62f0f27730596a2002d2083d09b94e6eef64"),
        ] {
            // A remainder of a division by 251 is below 251, so it is a byte and the cast
            // cannot truncate. This was the crate's one `try_from(..).unwrap()`, and the
            // crate denies `unwrap_used`: clippy refused to compile the test.
            let data: Vec<u8> = (0..n).map(|i| (i * 37 % 251) as u8).collect();
            assert_eq!(hex(sha256(&data)), want, "one shot, {n} bytes");
            for width in [1, 63, 64, 65, 4093] {
                let mut h = Sha256::new();
                for chunk in data.chunks(width) {
                    h.update(chunk);
                }
                assert_eq!(hex(h.finish()), want, "{n} bytes in chunks of {width}");
            }
        }
    }

    /// Fed in pieces, it has to give what it gives in one call - at every split point that
    /// matters: inside the first block, exactly on a block boundary, at the 55/56 byte padding
    /// edge, and across several blocks. A streaming hasher that only agrees on round lengths is
    /// a hasher that fails on one file in a thousand.
    #[test]
    fn every_split_gives_the_one_shot_digest() {
        let data: Vec<u8> = (0..300u32).map(|i| (i * 37 % 251) as u8).collect();
        let want = sha256(&data);
        for split in [0usize, 1, 55, 56, 63, 64, 65, 127, 128, 200, 299, 300] {
            let mut h = Sha256::new();
            let (head, tail) = data.split_at(split);
            h.update(head);
            h.update(tail);
            assert_eq!(h.finish(), want, "split at {split}");
        }
        // and in one-byte pieces, which is the worst case for the buffer
        let (head, _) = data.split_at(130);
        let mut h = Sha256::new();
        for b in head {
            h.update(std::slice::from_ref(b));
        }
        assert_eq!(h.finish(), sha256(head), "one byte at a time");
    }
}
