//! `memory.bin` measured: the resident set at two very different store sizes, and what a cell read
//! costs. The question is whether the disk is used as memory or only as storage, and the answer is
//! two numbers - the resident set does not follow the store, and a read is a read from the mapping.

#[cfg(unix)]
use rutrix::store::{ROW, Store};

#[cfg(unix)]
fn probe(cells: usize, touches: usize) -> (f64, f64, u64) {
    let path = format!("/tmp/memory-{}.bin", cells);
    let _ = std::fs::remove_file(&path);
    let before = Store::resident_kb();
    let mut store = Store::open(&path, cells).expect("a store");
    // one cell in ten written, so the file has content without every page being resident
    for index in (0..cells).step_by(10) {
        let mut row = [0u8; ROW];
        row[0] = (index % 251) as u8;
        store.put(index, &row);
    }
    store.flush();
    let after_write = Store::resident_kb();
    let started = std::time::Instant::now();
    let mut sum = 0u64;
    for step in 0..touches {
        let index = (step.wrapping_mul(2_654_435_761)) % cells;
        sum = sum.wrapping_add(u64::from(store.cell(index)[0]));
    }
    let took = started.elapsed().as_secs_f64();
    let after_read = Store::resident_kb();
    store.release();
    let after_release = Store::resident_kb();
    let bytes = store.len();
    println!(
        "STORE|{cells} cells|{} bytes|resident {before} -> {after_write} KiB after writing -> {after_read} KiB after {touches} reads -> {after_release} KiB after release|{:.1} ns a cell read|{sum}|measured",
        bytes,
        took * 1e9 / touches as f64
    );
    let _ = std::fs::remove_file(&path);
    (took * 1e9 / touches as f64, after_release as f64 - before as f64, bytes as u64)
}

#[cfg(unix)]
fn main() {
    tiers();
    let step_ms: f64 = std::env::var("STEP_MS").ok().and_then(|value| value.parse().ok()).unwrap_or(25.0);
    rate(step_ms);
    let touches: usize = std::env::var("TOUCHES").ok().and_then(|value| value.parse().ok()).unwrap_or(200_000);
    // 1 MiB and 4 GiB: four thousand times the size, and the resident set is the question
    let small = probe(1 << 14, touches);
    let large = probe(1 << 26, touches);
    println!(
        "STORE|small {:.1} ns a read, {:.0} KiB resident|large {:.1} ns a read, {:.0} KiB resident|{:.0}x the bytes for {:.2}x the resident|measured",
        small.0,
        small.1,
        large.0,
        large.1,
        large.2 as f64 / small.2 as f64,
        if small.1 > 0.0 { large.1 / small.1 } else { 0.0 }
    );
}

/// The two tiers: what is younger than three days stays short, and at expiry a cell is promoted to
/// the long tier when it earned it or dropped when it did not. The stamps are in the file, so the
/// sweep is a function of the file and not of what the process remembers.
#[cfg(unix)]
fn tiers() {
    let path = "/tmp/memory-tiers.bin";
    let _ = std::fs::remove_file(path);
    let cells = 4096usize;
    let mut store = Store::open(path, cells).expect("a store");
    let day = 24 * 60 * 60u64;
    let now = 1_800_000_000u64;
    let mut rows = [0u8; 48];
    for index in 0..cells {
        // a third of the cells are one to five days old, the rest are hours old
        let age = if index % 3 == 0 { (index % 5) as u64 * day + day } else { (index % 20) as u64 * 3600 };
        rows[0] = (index % 251) as u8;
        store.put(index, &rows);
        store.note(index, now - age, index % 7 == 0);
        // one cell in four is read enough to earn the long tier
        if index % 4 == 0 {
            for _ in 0..4 {
                let _ = store.reads(index);
            }
            for _ in 0..3 {
                store.note(index, now - age, false);
            }
        }
    }
    let before = store.long_rows();
    let (promoted, dropped) = store.expire(now);
    println!(
        "TIERS|{cells} cells|{before} long before the sweep|{promoted} promoted|{dropped} dropped|{} long after|{} KiB the file|measured",
        store.long_rows(),
        store.len() / 1024
    );
    store.flush();
    let _ = std::fs::remove_file(path);
}

/// What the code actually writes a day, from the measured step cost and the rows a step writes.
#[cfg(unix)]
fn rate(step_ms: f64) {
    let steps = 86_400_000.0 / step_ms;
    let bytes = steps * ROW as f64;
    println!(
        "RATE|{step_ms:.1} ms a step|{steps:.0} steps a day|{} cells a day|{:.2} GB a day|{:.2} TB a year|measured",
        steps as u64,
        bytes / 1e9,
        bytes * 365.0 / 1e12
    );
}

/// The store is a mapping through the platform's C library, so there is no Windows path yet.
#[cfg(not(unix))]
fn main() {
    println!("STORE|the cell store is unix only|not measured");
}
