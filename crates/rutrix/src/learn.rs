//! The improvement loop with burhan's verdicts: a change is proved, refuted, or unknown, and a
//! refuted change is not measured twice.
//!
//! The model's loop today has one number: the cost on a held-out text. A number that moves can
//! move because the change helped, because it hurt, or because the arithmetic could not tell the
//! two apart - and a loop that reads all three as "the number changed" takes the change and
//! learns nothing about which one it was. burhan never answers that way. `attempt` returns
//! `Proved`, `Stopped` or `Refused`; a theorem is only a theorem if the checker replays its
//! derivation; a table whose two clauses disagree is refused as a definition by a critical pair;
//! and the search keeps one node per state it has stood on, so a state it has already left is
//! never explored a second time.
//!
//! This module is that discipline on the model's own loop. The change here is one refinement: a
//! row of the counter that a leaf holds is replaced by its two children, one more bit of the
//! context. Four things follow from burhan and each is a type below.
//!
//! - THE VERDICT IS A COMPARISON AND NOT A NUMBER. [`Verdict`] is `Proved` (the held-out cost
//!   falls by more than the arithmetic's own error), `Refuted` (it rises, and a [`Witness`] names
//!   the position where it rose), `Unknown` (the two costs are inside that error, so nothing is
//!   claimed) or `Refused` (the claim is not about a row this table has). `Unknown` is a result
//!   and not a failure: burhan's simplex answers `Infeasible` the same way.
//!
//! - THE MEASURE IS EXACT. A cost is `-log2 p` summed in fixed point with [`UNIT`] units a bit,
//!   and `log2` is computed from the integers by squaring and halving, not by a library call. Two
//!   runs on two machines add the same integers, and the verdict charges the error the arithmetic
//!   can carry ([`TERM_BOUND`] a term) before it says anything.
//!
//! - A REFUTED CLAIM IS NOT MEASURED AGAIN. [`Ledger`] keeps one node per claim, keyed exactly,
//!   behind a bitmap that can only say "look" and never "seen" - the filter in `dag` is here for
//!   the same reason: a bit that answers on its own drops a state, and a dropped state here is a
//!   refutation nobody remembers. A claim that comes back costs one lookup and returns the
//!   witness it was refuted by.
//!
//! - A CHANGE MUST PAY FOR THE STATE IT ADDS. The user's counter is the number of variables, not
//!   the speed: a refinement that buys less than a bit of held-out text for every byte of state it
//!   adds is proved and not taken. That is why [`Verdict::Proved`] and [`Loop::library`] are
//!   different things, and the report counts the difference ([`Report::held`]).
//!
//! WHAT THIS IS NOT. It is not a prover and it proves nothing: a `Proved` refinement is a
//! measurement on a held-out text, and it is only as good as that text. The one thing it does
//! claim is the replay: [`Loop::replay`] rebuilds the table from the library alone and requires
//! the cost to come back bit for bit, which is the part of burhan's `artifact::check` that applies
//! to a measurement. A library that does not replay is not a library.

use std::collections::HashMap;

/// One bit in fixed point: a cost is kept to `1 / 65536` of a bit, so every comparison below is a
/// comparison of integers.
pub const UNIT: i128 = 1 << 16;

/// What one term may carry in error.
///
/// `log2_q16` is exact to under one unit and this charges two, so a verdict that clears
/// `TERM_BOUND * positions` units is a verdict the arithmetic cannot have got wrong.
pub const TERM_BOUND: i128 = 2;

/// The symbols a row answers with: one byte's worth, so the prior a row starts from is one count
/// for every symbol.
const SYMBOLS: u64 = 256;

/// How few counts a child may have and still be a row worth reading. A child under this is one
/// the corpus has barely seen, and splitting a row into one it can answer from and one it cannot
/// is how a table memorises a position instead of learning a context.
const EVIDENCE: u32 = 8;

/// `floor(log2(num / den) * UNIT)`, from the integers.
///
/// The integer part is the number of halvings of `den` that still leave it under `num`. The
/// fraction is sixteen squarings: `y` starts in `[1, 2)` as `n / d`, and `y * y` is in `[1, 4)`, so
/// the next bit is one exactly when `n * n` reaches `2 * d * d`, and `y` becomes `y * y / 2` when
/// it does. Both sides are renormalised after each step, which costs under `2^-50` of relative
/// value a step and keeps `n` and `d` inside a `u128`. The answer is a floor and the error is
/// under one unit.
fn log2_q16(num: u64, den: u64) -> i128 {
    assert!(num > 0 && den > 0, "a logarithm of a positive ratio");
    if num == den {
        return 0;
    }
    if num < den {
        return -log2_q16(den, num);
    }
    let mut n = u128::from(num);
    let mut d = u128::from(den);
    let mut whole: i128 = 0;
    while n >= d * 2 {
        d *= 2;
        whole += 1;
    }
    let mut fraction: i128 = 0;
    for _ in 0..16 {
        n *= n;
        d *= d;
        fraction <<= 1;
        if n >= 2 * d {
            d *= 2;
            fraction |= 1;
        }
        while d > (1u128 << 50) {
            n >>= 1;
            d >>= 1;
        }
    }
    whole * UNIT + fraction
}

/// What one symbol costs a row: `-log2((count + 1) / (total + 256))`.
///
/// One count is added to every symbol and one to every symbol's worth of the total, so a symbol
/// the row has never seen still has a price and no answer is ever infinite. With no counts at all
/// the price is eight bits, which is the uniform byte, and that is what a row that has seen
/// nothing should say.
pub fn symbol_cost(count: u64, total: u64) -> i128 {
    log2_q16(total + SYMBOLS, count + 1)
}

/// A row's address: the top `depth` bits of a context's hash.
///
/// `depth` is how much of the context the row is allowed to see, and it is in the address rather
/// than in a side table because two rows at two depths are two different rows. The children of a
/// row at `depth` are `bits * 2` and `bits * 2 + 1` at `depth + 1`, which is the same thing as
/// reading one more bit of the context.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Key {
    pub depth: u16,
    pub bits: u64,
}

impl Key {
    /// The row a context belongs to at `depth`. Depth zero is the one row every context shares.
    pub fn of(context: u64, depth: u16) -> Key {
        let bits = if depth == 0 {
            0
        } else {
            context >> (64 - depth)
        };
        Key { depth, bits }
    }

    /// Which child of this row the context falls in: `false` is the left one.
    fn goes_right(self, context: u64) -> bool {
        self.depth < 64 && (context >> (63 - self.depth)) & 1 == 1
    }
}

/// The counts one row holds: how often each symbol followed the contexts it covers.
#[derive(Clone, Debug, Default)]
pub struct Row {
    counts: HashMap<u8, u32>,
    total: u32,
}

impl Row {
    /// One more sighting of `symbol`.
    fn add(&mut self, symbol: u8) {
        *self.counts.entry(symbol).or_insert(0) += 1;
        self.total += 1;
    }

    /// How often the row saw `symbol`.
    pub fn count(&self, symbol: u8) -> u32 {
        self.counts.get(&symbol).copied().unwrap_or(0)
    }

    /// How many sightings the row holds.
    pub fn total(&self) -> u32 {
        self.total
    }

    /// How many distinct symbols it holds, which is what its state costs beyond the fixed part.
    pub fn types(&self) -> usize {
        self.counts.len()
    }

    /// The bytes this row costs in the table: the depth, the address, the number of symbols, and
    /// a symbol and a count for each.
    fn bytes(&self) -> usize {
        1 + 8 + 2 + self.types() * 5
    }
}

/// How much better the two children explain the same sightings than the row they were merged
/// into.
///
/// This is the split's information gain, exactly: for every symbol a child counted, the price of
/// that symbol under the child's own distribution against its price under the merged one, weighted
/// by the child's count. Gibbs' inequality makes it non-negative, and it is zero exactly when the
/// two children have the same distribution, which is burhan's critical pair meeting: a row whose
/// children agree is a row that was already one row, and splitting it would be a variable bought
/// for nothing.
///
/// It is a justification and not a verdict. The gain is measured on the counts that proposed the
/// split, so a corpus with no structure in it still proposes, and the held-out text is what says
/// whether the proposal was a property of the language or of the sample.
fn disagreement(merged: &Row, left: &Row, right: &Row) -> i128 {
    let total = u64::from(merged.total());
    if total == 0 {
        return 0;
    }
    let mut sum = 0;
    for (child, child_total) in [
        (left, u64::from(left.total())),
        (right, u64::from(right.total())),
    ] {
        if child_total == 0 {
            continue;
        }
        for (symbol, count) in &child.counts {
            let seen = u64::from(*count);
            let together = u64::from(merged.count(*symbol));
            if together == 0 {
                continue;
            }
            // The price of the symbol under the child's own distribution less its price under
            // the merged one: log2(seen / child_total) - log2(together / total), which is the
            // same as log2(seen * total / (together * child_total)). Weighted by the count and
            // summed, this is the child's mass times its divergence from the row, and the
            // divergence is what a merge costs.
            sum += i128::from(seen) * log2_q16(seen * total, together * child_total);
        }
    }
    sum
}

/// The counter: rows addressed by the top bits of a hashed context, and a leaf per address.
///
/// Every context starts at `base` bits, and a leaf that the loop refines is replaced by its two
/// children at one bit more. A read walks from the deepest depth the table could hold down to
/// zero and takes the first row it finds, so a context under a refined row is answered by the
/// child it belongs to and a context under no refined row is answered where it always was.
#[derive(Clone)]
pub struct Table {
    width: usize,
    base: u16,
    ceiling: u16,
    rows: HashMap<Key, Row>,
}

/// The context's hash: FNV-1a over the window and then a finaliser, the same bytes on every
/// machine.
///
/// The finaliser is not decoration. FNV's own top bits carry almost nothing of the second byte of
/// a two-byte window: measured on the generated corpus, the top four bits took one value, so a
/// row at depth four was the row at depth zero and the loop had nothing to propose. Mixing the
/// high bits down is what makes the top bits a key that a depth can cut.
fn context_of(window: &[u8]) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in window {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x100_0000_01b3);
    }
    hash ^= hash >> 33;
    hash = hash.wrapping_mul(0xff51_afd7_ed55_8ccd);
    hash ^= hash >> 29;
    hash
}

impl Table {
    /// Count the corpus at `base` bits a context, with the one row every context shares on top.
    pub fn build(train: &[u8], width: usize, base: u16) -> Table {
        let base = base.min(56);
        let mut rows: HashMap<Key, Row> = HashMap::new();
        rows.insert(Key { depth: 0, bits: 0 }, Row::default());
        for position in width..train.len() {
            let context = context_of(&train[position - width..position]);
            let symbol = train[position];
            rows.entry(Key::of(context, base)).or_default().add(symbol);
            if let Some(root) = rows.get_mut(&Key { depth: 0, bits: 0 }) {
                root.add(symbol);
            }
        }
        Table {
            width,
            base,
            ceiling: base + 8,
            rows,
        }
    }

    /// The width of the context it reads.
    pub fn width(&self) -> usize {
        self.width
    }

    /// The row a context is answered by: the deepest row on its path.
    fn leaf(&self, context: u64) -> Key {
        for depth in (0..=self.ceiling).rev() {
            let key = Key::of(context, depth);
            if self.rows.contains_key(&key) {
                return key;
            }
        }
        Key { depth: 0, bits: 0 }
    }

    /// The two rows a leaf would become, counted from the corpus. `None` when the leaf is at the
    /// ceiling: a table that refines for ever is a table that memorises the corpus.
    pub fn children(&self, train: &[u8], key: Key) -> Option<(Row, Row)> {
        if key.depth >= self.ceiling {
            return None;
        }
        let mut left = Row::default();
        let mut right = Row::default();
        for position in self.width..train.len() {
            let context = context_of(&train[position - self.width..position]);
            if Key::of(context, key.depth) != key {
                continue;
            }
            if key.goes_right(context) {
                right.add(train[position]);
            } else {
                left.add(train[position]);
            }
        }
        Some((left, right))
    }

    /// The same table with one leaf replaced by its two children.
    pub fn refine(&self, key: Key, left: Row, right: Row) -> Table {
        let mut next = self.clone();
        next.rows.remove(&key);
        next.rows.insert(
            Key {
                depth: key.depth + 1,
                bits: key.bits * 2,
            },
            left,
        );
        next.rows.insert(
            Key {
                depth: key.depth + 1,
                bits: key.bits * 2 + 1,
            },
            right,
        );
        next
    }

    /// The row a key names.
    pub fn row(&self, key: Key) -> Option<&Row> {
        self.rows.get(&key)
    }

    /// Every leaf the table holds, which is what the loop proposes against.
    pub fn leaves(&self) -> usize {
        self.rows.len()
    }

    /// What the table costs the text, exactly: one price a position, summed.
    pub fn cost(&self, text: &[u8]) -> i128 {
        let mut total = 0;
        for position in self.width..text.len() {
            let context = context_of(&text[position - self.width..position]);
            let Some(row) = self.rows.get(&self.leaf(context)) else {
                continue;
            };
            total += symbol_cost(u64::from(row.count(text[position])), u64::from(row.total()));
        }
        total
    }

    /// One position's price, so a witness can name where a change went wrong.
    fn cost_at(&self, text: &[u8], position: usize) -> i128 {
        let context = context_of(&text[position - self.width..position]);
        match self.rows.get(&self.leaf(context)) {
            Some(row) => symbol_cost(u64::from(row.count(text[position])), u64::from(row.total())),
            None => symbol_cost(0, 0),
        }
    }

    /// The bytes the whole table costs.
    pub fn bytes(&self) -> usize {
        self.rows.values().map(Row::bytes).sum()
    }
}

/// What a claim is: one leaf that says it is too coarse.
///
/// The claim carries the two rows it would become, because they were counted to justify it and
/// counting them again to apply it would be the same work twice.
#[derive(Clone)]
pub struct Proposal {
    pub key: Key,
    pub left: Row,
    pub right: Row,
    /// How much better the two children explain the same sightings than the row they were merged
    /// into: each child's mass times its divergence from the row, in bits times a count.
    /// Non-negative by Gibbs' inequality, and zero exactly when the two children have the same
    /// distribution. A positive number says the row is one row for two contexts, and that the
    /// corpus rather than the order of the table is what put them together.
    pub justification: i128,
}

/// The position where a refinement cost more than it bought.
#[derive(Clone, Debug)]
pub struct Witness {
    /// The held-out position, counted from the start of the text.
    pub position: usize,
    /// The row the claim was about.
    pub key: Key,
    /// The symbol that came there.
    pub symbol: u8,
    /// What the position cost before the change, and after.
    pub before: i128,
    pub after: i128,
}

/// What the measurement said about one claim.
#[derive(Clone, Debug)]
pub enum Verdict {
    /// The held-out cost fell by more than the arithmetic's error.
    Proved { gain: i128 },
    /// The held-out cost rose, and this is where.
    Refuted { witness: Witness },
    /// The two costs are inside the arithmetic's error, so nothing is claimed either way.
    Unknown { reason: &'static str },
    /// The claim is not about a row this table has, or not about a row it may refine.
    Refused { why: &'static str },
}

/// Whether a claim has been seen before.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visit {
    /// Nothing in the ledger holds it.
    New,
    /// The ledger holds it, and its verdict comes back with it.
    Seen,
}

/// One node per claim ever measured, behind a bitmap that can only say "look".
///
/// The bitmap is the filter `dag` uses and for the same reason: a bit that is set is a candidate
/// and the exact map decides, because a claim dropped on a collided bit is a refutation the loop
/// would pay for twice. `repeats` counts the claims that came back, which is the number the whole
/// ledger exists for.
pub struct Ledger {
    exact: HashMap<Key, Verdict>,
    bits: Vec<u64>,
    pub repeats: u64,
    pub false_positives: u64,
}

impl Ledger {
    /// A ledger with room for `expect` claims.
    pub fn with_room_for(expect: usize) -> Ledger {
        let bits = expect.max(64).saturating_mul(8).next_power_of_two();
        Ledger {
            exact: HashMap::new(),
            bits: vec![0; bits / 64],
            repeats: 0,
            false_positives: 0,
        }
    }

    /// The bit a key owns.
    fn bit(&self, key: &Key) -> usize {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        for byte in key
            .depth
            .to_le_bytes()
            .iter()
            .chain(key.bits.to_le_bytes().iter())
        {
            hash ^= u64::from(*byte);
            hash = hash.wrapping_mul(0x100_0000_01b3);
        }
        hash ^= hash >> 33;
        (hash as usize) & (self.bits.len() * 64 - 1)
    }

    /// Ask whether the ledger holds this claim, and say so without deciding on the bit alone.
    pub fn visit(&mut self, key: &Key) -> Visit {
        let bit = self.bit(key);
        let word = bit / 64;
        let mask = 1u64 << (bit % 64);
        let maybe = self.bits[word] & mask != 0;
        if maybe && !self.exact.contains_key(key) {
            self.false_positives += 1;
        }
        if self.exact.contains_key(key) {
            Visit::Seen
        } else {
            self.bits[word] |= mask;
            Visit::New
        }
    }

    /// What the ledger said about a claim it holds.
    pub fn recall(&self, key: &Key) -> Option<&Verdict> {
        self.exact.get(key)
    }

    /// Write a verdict down. A claim is written once: the first measurement is the one kept.
    fn record(&mut self, key: Key, verdict: Verdict) {
        self.exact.entry(key).or_insert(verdict);
    }

    /// How many claims the ledger holds.
    pub fn len(&self) -> usize {
        self.exact.len()
    }

    /// Whether it holds nothing.
    pub fn is_empty(&self) -> bool {
        self.exact.is_empty()
    }
}

/// A refinement the loop took: what it was, what it bought, and what the table cost when it was
/// taken. The `born` fields are burhan's `born` and `cost_at_birth` lines, and they are what makes
/// the library replayable in order.
#[derive(Clone, Debug)]
pub struct Accepted {
    pub key: Key,
    pub gain: i128,
    pub born_cost: i128,
    pub born_bytes: usize,
}

/// What one run of the loop did, as numbers.
#[derive(Clone, Debug, Default)]
pub struct Report {
    pub positions: usize,
    pub base_cost: i128,
    pub final_cost: i128,
    pub claims: u64,
    pub proved: u64,
    /// Proved, and not taken, because the gain did not pay for the state it added.
    pub held: u64,
    pub refuted: u64,
    pub unknown: u64,
    pub refused: u64,
    pub repeats: u64,
    pub rounds: usize,
    pub leaves: usize,
    pub bytes: usize,
    pub replay: bool,
}

impl Report {
    /// The cost before the loop, in bits a position. Reporting only: the verdicts are the integers.
    pub fn base_bits(&self) -> f64 {
        self.base_cost as f64 / (UNIT as f64 * self.positions.max(1) as f64)
    }

    /// The cost after it, the same way.
    pub fn final_bits(&self) -> f64 {
        self.final_cost as f64 / (UNIT as f64 * self.positions.max(1) as f64)
    }
}

/// The loop: a table, a ledger of what was tried, and a library of what was taken.
pub struct Loop {
    train: Vec<u8>,
    test: Vec<u8>,
    table: Table,
    ledger: Ledger,
    library: Vec<Accepted>,
    budget: usize,
}

impl Loop {
    /// A loop over a corpus, starting at `base` bits a context and measuring on `test`.
    pub fn new(train: &[u8], test: &[u8], width: usize, base: u16, budget: usize) -> Loop {
        Loop {
            train: train.to_vec(),
            test: test.to_vec(),
            table: Table::build(train, width, base),
            ledger: Ledger::with_room_for(budget.max(64)),
            library: Vec::new(),
            budget,
        }
    }

    /// The table as it stands.
    pub fn table(&self) -> &Table {
        &self.table
    }

    /// What the loop has taken, in the order it took it.
    pub fn library(&self) -> &[Accepted] {
        &self.library
    }

    /// Every leaf the corpus justifies splitting, worst first.
    ///
    /// One pass over the training text sorts the sightings under each leaf into the two children
    /// that leaf would become, and a leaf whose children disagree is a leaf the corpus says is
    /// two rows. This is burhan's critical pair: `mod2`'s two clauses matched the same term and
    /// disagreed, and the order of the table was the definition. Here the merge is the order, and
    /// the disagreement is measured in the counts, before anything is claimed about held-out text.
    pub fn proposals(&self) -> Vec<Proposal> {
        let mut children: HashMap<Key, (Row, Row)> = HashMap::new();
        for position in self.table.width()..self.train.len() {
            let context = context_of(&self.train[position - self.table.width()..position]);
            let leaf = self.table.leaf(context);
            if leaf.depth >= self.table.ceiling {
                continue;
            }
            let slot = children.entry(leaf).or_default();
            if leaf.goes_right(context) {
                slot.1.add(self.train[position]);
            } else {
                slot.0.add(self.train[position]);
            }
        }
        let mut out: Vec<Proposal> = Vec::new();
        for (key, (left, right)) in children {
            if left.total() < EVIDENCE || right.total() < EVIDENCE {
                continue;
            }
            let Some(merged) = self.table.row(key) else {
                continue;
            };
            let justification = disagreement(merged, &left, &right);
            if justification <= 0 {
                continue;
            }
            out.push(Proposal {
                key,
                left,
                right,
                justification,
            });
        }
        out.sort_by(|a, b| {
            b.justification
                .cmp(&a.justification)
                .then(a.key.cmp(&b.key))
        });
        out
    }

    /// Measure one claim and write it down.
    ///
    /// The order is the one burhan's layer keeps: ask the ledger first, because a claim that was
    /// refuted is refuted until the corpus changes and re-measuring it is the repetition the
    /// ledger exists to stop. Only a new claim is applied and measured.
    pub fn consider(&mut self, proposal: &Proposal) -> Verdict {
        if self.ledger.visit(&proposal.key) == Visit::Seen {
            self.ledger.repeats += 1;
            if let Some(verdict) = self.ledger.recall(&proposal.key) {
                return verdict.clone();
            }
        }
        let verdict = self.measure(proposal);
        self.ledger.record(proposal.key, verdict.clone());
        if let Verdict::Proved { gain } = verdict {
            let candidate =
                self.table
                    .refine(proposal.key, proposal.left.clone(), proposal.right.clone());
            let added = candidate.bytes().saturating_sub(self.table.bytes());
            // The trust counter: a byte of state has to buy a bit of held-out text. The tree's
            // whole state is 1,512 bytes today, so state is the scarce side of that trade.
            if gain >= i128::from(added as u64) * UNIT {
                self.library.push(Accepted {
                    key: proposal.key,
                    gain,
                    born_cost: self.table.cost(&self.test),
                    born_bytes: candidate.bytes(),
                });
                self.table = candidate;
            }
        }
        verdict
    }

    /// The measurement itself: the same positions, twice, and the error the arithmetic carries.
    fn measure(&self, proposal: &Proposal) -> Verdict {
        if proposal.key.depth >= self.table.ceiling {
            return Verdict::Refused {
                why: "the row is at the ceiling: refining it is memorising",
            };
        }
        if self.table.row(proposal.key).is_none() {
            return Verdict::Refused {
                why: "the row is not in this table",
            };
        }
        let positions = self.test.len().saturating_sub(self.table.width());
        if positions == 0 {
            return Verdict::Unknown {
                reason: "the held-out text is shorter than the context",
            };
        }
        let before = self.table.cost(&self.test);
        let candidate =
            self.table
                .refine(proposal.key, proposal.left.clone(), proposal.right.clone());
        let after = candidate.cost(&self.test);
        let bound = TERM_BOUND * positions as i128 + TERM_BOUND;
        if after < before - bound {
            return Verdict::Proved {
                gain: before - after,
            };
        }
        if after > before + bound
            && let Some(witness) = self.witness(&candidate, proposal.key)
        {
            return Verdict::Refuted { witness };
        }
        Verdict::Unknown {
            reason: "the two costs are inside the arithmetic's own error",
        }
    }

    /// The first held-out position the change made more expensive.
    ///
    /// A witness and not an average: the loop's answer to "is this wrong" is a position, the
    /// symbol that came there, and the two prices, so the refutation can be read and checked
    /// instead of believed.
    fn witness(&self, candidate: &Table, key: Key) -> Option<Witness> {
        for position in self.table.width()..self.test.len() {
            let before = self.table.cost_at(&self.test, position);
            let after = candidate.cost_at(&self.test, position);
            if after > before + 2 * TERM_BOUND {
                return Some(Witness {
                    position,
                    key,
                    symbol: self.test[position],
                    before,
                    after,
                });
            }
        }
        None
    }

    /// Run the loop: propose, measure, keep what pays, and stop when nothing pays.
    ///
    /// A round is one pass over the training text. Everything the corpus justifies in that round
    /// is measured, so the pass is paid once for all of them, and a round that takes nothing ends
    /// the run: the next round would propose the same leaves, and every one of them is in the
    /// ledger.
    pub fn run(&mut self) -> Report {
        let positions = self.test.len().saturating_sub(self.table.width());
        let base_cost = self.table.cost(&self.test);
        let mut report = Report {
            positions,
            base_cost,
            final_cost: base_cost,
            ..Report::default()
        };
        while report.claims < self.budget as u64 {
            let proposals = self.proposals();
            if proposals.is_empty() {
                break;
            }
            let taken_before = self.library.len();
            for proposal in proposals {
                if report.claims >= self.budget as u64 {
                    break;
                }
                let known = self.ledger.len();
                let kept = self.library.len();
                let verdict = self.consider(&proposal);
                if self.ledger.len() == known {
                    // A claim the ledger already held: answered from the node it was given, and
                    // counted as the repetition it is rather than as a second measurement.
                    continue;
                }
                report.claims += 1;
                match verdict {
                    Verdict::Proved { .. } => {
                        report.proved += 1;
                        if self.library.len() == kept {
                            report.held += 1;
                        }
                    }
                    Verdict::Refuted { .. } => report.refuted += 1,
                    Verdict::Unknown { .. } => report.unknown += 1,
                    Verdict::Refused { .. } => report.refused += 1,
                }
            }
            report.rounds += 1;
            if self.library.len() == taken_before || report.rounds >= 16 {
                break;
            }
        }
        report.final_cost = self.table.cost(&self.test);
        report.repeats = self.ledger.repeats;
        report.leaves = self.table.leaves();
        report.bytes = self.table.bytes();
        report.replay = self.replay();
        report
    }

    /// Rebuild the table from the library alone and require the cost to come back.
    ///
    /// This is the part of burhan's `artifact::check` a measurement has: the number the loop
    /// reports is a number the library produces, in order, from the corpus, and not a number the
    /// run happened to leave behind. A library that does not replay is not a library.
    pub fn replay(&self) -> bool {
        let mut table = Table::build(&self.train, self.table.width(), self.table.base);
        for entry in &self.library {
            let Some((left, right)) = table.children(&self.train, entry.key) else {
                return false;
            };
            table = table.refine(entry.key, left, right);
        }
        table.cost(&self.test) == self.table.cost(&self.test) && table.bytes() == self.table.bytes()
    }
}
