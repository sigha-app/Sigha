//! The graph the search stands its states on: one node per distinct state, a parent pointer on
//! every node, and a bitmap in front of the exact table.
//!
//! A walk that keeps its states in a set knows that it has been somewhere and knows nothing
//! about how it got there: the path that reached a state is the proof, and a set that keeps the
//! key and drops the path has thrown the answer away. This keeps both - the node, its parent,
//! and the key it was keyed by - so a state that closes can be read back to the goal it started
//! from, one parent at a time.
//!
//! The bitmap is a filter and never a decision. A bit that is clear says the state is new, and
//! that is the only thing it is allowed to say; a bit that is set is a candidate and the exact
//! table decides. The other way round - a bitmap that answers "seen" on its own - would drop a
//! state because a hash collided, and a dropped state is a proof that never happens: a false
//! negative here is silent, and the whole point of the search is that a miss must be impossible.
//!
//! So the bitmap buys one thing and not two: the common case is a state that has not been seen,
//! and that case is decided by one bit instead of a string comparison.

use std::collections::HashMap;

/// What the graph did, so a comparison between two searches is a number and not an adjective.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    /// Nodes the graph holds: distinct states it was shown.
    pub nodes: u64,
    /// States it was shown that it already had, and so did not add again.
    pub repeats: u64,
    /// Times the bitmap said "maybe" and the exact table said "new": the filter's false
    /// positives, which cost one comparison each and no correctness.
    pub false_positives: u64,
    /// Bits in the bitmap.
    pub bits: u64,
    /// Bytes of state keys held, which is the part a bitmap cannot replace.
    pub key_bytes: u64,
}

/// What `visit` did with a key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visit {
    /// The state is new, at this node.
    New(usize),
    /// The state was already a node.
    Seen(usize),
}

/// The states a search has stood on, and the parent of each.
pub struct Dag {
    parents: Vec<Option<usize>>,
    keys: Vec<String>,
    index: HashMap<String, usize>,
    bits: Vec<u64>,
    stats: Stats,
}

impl Dag {
    /// A graph sized for `expect` states. Eight bits per state is the usual size for one hash:
    /// about three states in a hundred set a bit they do not own, and each of those costs one
    /// exact comparison.
    pub fn with_room_for(expect: usize) -> Dag {
        let bits = expect.max(64).saturating_mul(8).next_power_of_two();
        Dag {
            parents: Vec::new(),
            keys: Vec::new(),
            index: HashMap::new(),
            bits: vec![0; bits / 64],
            stats: Stats {
                bits: bits as u64,
                ..Stats::default()
            },
        }
    }

    /// The bit a key owns: a mix of the key's bytes, folded so the high bits land where the
    /// bitmap can address them.
    fn bit(&self, key: &str) -> usize {
        // FNV-1a in 64 bits and then a finaliser (`hash ^= hash >> 33`), which is why this is
        // not `sigha_hash::fnv::fnv1a64`: that one stops at the hash, and this one mixes the high
        // bits down before taking the low ones as a bit number. Two functions, on purpose. The
        // value has to be the same on every machine and in every build, because two runs that
        // disagree about a bit are two searches. The prime is 0x100_0000_01b3, the one FNV
        // states; this said 0x1000_0000_01b3, which is sixteen times that, so the mix was
        // FNV-shaped and not FNV.
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        for byte in key.as_bytes() {
            hash ^= *byte as u64;
            hash = hash.wrapping_mul(0x100_0000_01b3);
        }
        hash ^= hash >> 33;
        (hash as usize) & (self.bits.len() * 64 - 1)
    }

    /// Show the graph a state. `parent` is the node the search came from, and `None` is the
    /// goal it started at.
    pub fn visit(&mut self, key: &str, parent: Option<usize>) -> Visit {
        let bit = self.bit(key);
        if self.bits[bit / 64] & (1u64 << (bit % 64)) == 0 {
            // Clear: the state is new, and no comparison is needed to know it.
            return self.insert(key, parent);
        }
        match self.index.get(key) {
            Some(at) => {
                self.stats.repeats += 1;
                Visit::Seen(*at)
            }
            None => {
                self.stats.false_positives += 1;
                self.insert(key, parent)
            }
        }
    }

    fn insert(&mut self, key: &str, parent: Option<usize>) -> Visit {
        let at = self.keys.len();
        let bit = self.bit(key);
        self.bits[bit / 64] |= 1u64 << (bit % 64);
        self.keys.push(key.to_string());
        self.index.insert(key.to_string(), at);
        self.parents.push(parent);
        self.stats.nodes += 1;
        self.stats.key_bytes += key.len() as u64;
        Visit::New(at)
    }

    /// The states from the root to `at`, in the order they were reached: the path that reached a
    /// state, read back one parent at a time. This is the witness the graph exists to keep.
    pub fn path(&self, at: usize) -> Vec<usize> {
        let mut out = Vec::new();
        let mut here = Some(at);
        while let Some(node) = here {
            out.push(node);
            here = self.parents.get(node).copied().flatten();
        }
        out.reverse();
        out
    }

    /// The key a node was keyed by.
    pub fn key(&self, at: usize) -> Option<&str> {
        self.keys.get(at).map(|s| s.as_str())
    }

    pub fn stats(&self) -> Stats {
        self.stats
    }
}

#[cfg(test)]
mod tests {
    use super::{Dag, Visit};

    #[test]
    fn a_state_is_one_node_and_a_second_visit_is_a_repeat() {
        let mut dag = Dag::with_room_for(8);
        let Visit::New(root) = dag.visit("goal a", None) else { panic!("the first state is new") };
        let Visit::New(child) = dag.visit("goal b", Some(root)) else { panic!("a new state") };
        assert_eq!(dag.visit("goal a", None), Visit::Seen(root));
        assert_eq!(dag.visit("goal b", Some(root)), Visit::Seen(child));
        assert_eq!(dag.stats().nodes, 2);
        assert_eq!(dag.stats().repeats, 2);
    }

    #[test]
    fn the_path_back_to_the_goal_is_the_witness() {
        let mut dag = Dag::with_room_for(8);
        let Visit::New(a) = dag.visit("a", None) else { panic!() };
        let Visit::New(b) = dag.visit("b", Some(a)) else { panic!() };
        let Visit::New(c) = dag.visit("c", Some(b)) else { panic!() };
        assert_eq!(dag.path(c), vec![a, b, c]);
        assert_eq!(dag.path(a), vec![a]);
        assert_eq!(dag.key(c), Some("c"));
    }

    /// The property that matters: a state is never dropped because a hash collided. Two keys
    /// that own the same bit are both nodes, and the filter's answer is only ever "maybe".
    #[test]
    fn a_key_that_shares_a_bit_with_another_is_still_its_own_node() {
        let mut dag = Dag::with_room_for(2);
        let mut first_of_each_bit: std::collections::HashMap<usize, usize> = std::collections::HashMap::new();
        let mut collided = None;
        for n in 0..2000 {
            let key = format!("state {n}");
            let bit = dag.bit(&key);
            match first_of_each_bit.get(&bit) {
                Some(other) => {
                    collided = Some((*other, n));
                    break;
                }
                None => {
                    first_of_each_bit.insert(bit, n);
                }
            }
        }
        let (first_at, second_at) = collided.expect("two keys out of two thousand share a bit in a 128-bit bitmap");
        let first = format!("state {first_at}");
        let second = format!("state {second_at}");
        let Visit::New(a) = dag.visit(&first, None) else { panic!("the first key is new") };
        let Visit::New(b) = dag.visit(&second, None) else {
            panic!("`{second}` shares a bit with `{first}` and was dropped as a repeat")
        };
        assert_ne!(a, b);
        assert_eq!(dag.stats().false_positives, 1, "the collision is counted and confirmed");
        assert_eq!(dag.stats().nodes, 2);
    }
}
