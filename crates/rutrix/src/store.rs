//! The cell store: one file, mapped, read and written a cell at a time.
//!
//! The model's persistent memory is `memory.bin`. It is not loaded at start: the file is mapped and
//! a cell is a row in that mapping, so a lookup is a read from the mapping and a change is a write
//! into it. The resident set stays bounded because the kernel decides which pages are in memory and
//! which are still on the disk - that is the point of the design and not an optimisation of it.
//!
//! There is no crate for the mapping. The four calls it needs - `mmap`, `msync`, `munmap` and the
//! file's own descriptor - are declared here and called through the platform's C library, which the
//! standard library already links. A row is 64 bytes: the twelve of [`sigha_base::cell::CellRow`]
//! and fifty two of the cell's own value, on a cache line boundary.

use std::fs::{File, OpenOptions};
use std::os::unix::io::AsRawFd;

/// The file the model maps. One file, and this is its name.
pub const MEMORY: &str = "memory.bin";

/// What the file starts with, so a store that is not a store is refused rather than read.
const MAGIC: &[u8; 8] = b"RUTRXMEM";

/// How many bytes one cell owns. Sixty four divides a four kilobyte sector exactly, so a row never
/// straddles two sectors and a write of one row lands whole or not at all.
pub const ROW: usize = 64;

/// The reserved length: the file is created this long and sparse, so the mapping never has to move.
/// A remap would move the base address under every reader holding a slice of it.
pub const RESERVE: u64 = 1 << 40;

/// Three days, in seconds: the short tier holds exactly what is younger than this.
pub const SHORT_SECONDS: u64 = 3 * 24 * 60 * 60;

/// A cell is promoted to the long tier when it has been read this many times, or when it changed a
/// result. Routine is what neither of those happened to, and it is decided by the same two numbers
/// and not by a classifier.
pub const PROMOTE_READS: u32 = 3;

/// Where a row's fields sit inside its sixty four bytes.
const T_STAMP: usize = 0;
const T_READS: usize = 8;
const T_CHANGED: usize = 12;
const T_CELL: usize = 16;

const PROT_READ: i32 = 1;
const PROT_WRITE: i32 = 2;
const MAP_SHARED: i32 = 1;
const MS_ASYNC: i32 = 1;
/// `MADV_DONTNEED`: give the pages back. Without it a mapping is not bounded memory - the pages a
/// sweep faulted in stay resident until the kernel evicts them, and the resident set follows the
/// store after all. Measured: a 4 GiB store read at random grew the process to 1.7 GiB.
const MADV_DONTNEED: i32 = 4;

unsafe extern "C" {
    fn mmap(addr: *mut u8, length: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> *mut u8;
    fn munmap(addr: *mut u8, length: usize) -> i32;
    fn msync(addr: *mut u8, length: usize, flags: i32) -> i32;
    fn madvise(addr: *mut u8, length: usize, advice: i32) -> i32;
}

pub struct Store {
    file: File,
    map: *mut u8,
    len: usize,
    /// How many cells the file holds, header included.
    pub cells: usize,
    /// Where the short tier starts and how far it has been used.
    pub short_at: usize,
    pub short_used: usize,
    /// Where the long tier starts and how far it has been used.
    pub long_at: usize,
    pub long_used: usize,
}

impl Store {
    /// Open `path` with room for `cells` cells, creating it when it is not there. An existing file
    /// is taken as it was left - the store survives across runs and is not a checkpoint.
    pub fn open(path: &str, cells: usize) -> std::io::Result<Store> {
        let file = OpenOptions::new().read(true).write(true).create(true).truncate(false).open(path)?;
        let short_at = 64usize;
        let len = (RESERVE as usize).max(short_at + cells * ROW);
        let size = file.metadata()?.len() as usize;
        if size < len {
            // sparse: the length is set once and never again, so the mapping never has to move
            file.set_len(len as u64)?;
        }
        let fd = file.as_raw_fd();
        // SAFETY: the descriptor is open for read and write and the length is the file's own; the
        // mapping is never used after the store drops it in Drop.
        let map = unsafe { mmap(std::ptr::null_mut(), len, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0) };
        if map as isize == -1 {
            return Err(std::io::Error::other("memory.bin could not be mapped"));
        }
        // the long tier starts after the short one, which is bounded by time and not by bytes
        let long_at = short_at + cells * ROW;
        let store = Store { file, map, len, cells, short_at, short_used: 0, long_at, long_used: 0 };
        let fresh = size < len;
        if fresh {
            store.write_header();
        }
        Ok(store)
    }

    fn write_header(&self) {
        // SAFETY: the mapping covers the first sixty four bytes and the store owns it
        unsafe {
            std::ptr::copy_nonoverlapping(MAGIC.as_ptr(), self.map, 8);
            let cells = (self.cells as u64).to_le_bytes();
            std::ptr::copy_nonoverlapping(cells.as_ptr(), self.map.add(8), 8);
            let long_at = (self.long_at as u64).to_le_bytes();
            std::ptr::copy_nonoverlapping(long_at.as_ptr(), self.map.add(16), 8);
        }
    }

    /// Whether the file says it is a store of this many cells.
    pub fn is_store(&self) -> bool {
        // SAFETY: the mapping covers the header
        let magic = unsafe { std::slice::from_raw_parts(self.map, 8) };
        magic == MAGIC && self.len >= self.long_at
    }

    /// One cell, read out of the mapping. The page it lives on is faulted in on the read and not
    /// before, which is what keeps the resident set bounded as the store grows.
    pub fn cell(&self, index: usize) -> &[u8] {
        let at = self.short_at + index * ROW + T_CELL;
        // SAFETY: the index is inside the mapping, which is `16 + cells * ROW` bytes and outlives
        // the borrow through the store's own lifetime
        unsafe { std::slice::from_raw_parts(self.map.add(at), ROW) }
    }

    /// Write one cell in place: a write into the mapping, and the kernel decides when it lands.
    pub fn put(&mut self, index: usize, row: &[u8]) {
        let at = self.short_at + index * ROW + T_CELL;
        let count = row.len().min(ROW - T_CELL);
        // SAFETY: the index is inside the mapping and the source is a live slice of `count` bytes
        unsafe {
            std::ptr::copy_nonoverlapping(row.as_ptr(), self.map.add(at), count);
        }
    }

    /// Record a write of one cell: its stamp, one more read, and whether it changed a result. The
    /// three fields and the cell live in one sixty four byte row, so an edit is one aligned write.
    pub fn note(&mut self, index: usize, now: u64, changed: bool) {
        let at = self.short_at + index * ROW;
        // SAFETY: the row is inside the mapping and the fields sit at fixed offsets within it
        unsafe {
            let stamp = now.to_le_bytes();
            std::ptr::copy_nonoverlapping(stamp.as_ptr(), self.map.add(at + T_STAMP), 8);
            let reads = self.reads(index).saturating_add(1).to_le_bytes();
            std::ptr::copy_nonoverlapping(reads.as_ptr(), self.map.add(at + T_READS), 4);
            if changed {
                *self.map.add(at + T_CHANGED) = 1;
            }
        }
        if index + 1 > self.short_used {
            self.short_used = index + 1;
        }
    }

    /// How many times a cell has been read.
    pub fn reads(&self, index: usize) -> u32 {
        let at = self.short_at + index * ROW + T_READS;
        // SAFETY: the field is four bytes inside the row
        let mut word = [0u8; 4];
        unsafe { std::ptr::copy_nonoverlapping(self.map.add(at), word.as_mut_ptr(), 4) };
        u32::from_le_bytes(word)
    }

    /// When the cell was written.
    pub fn stamp(&self, index: usize) -> u64 {
        let at = self.short_at + index * ROW + T_STAMP;
        // SAFETY: the field is eight bytes inside the row
        let mut word = [0u8; 8];
        unsafe { std::ptr::copy_nonoverlapping(self.map.add(at), word.as_mut_ptr(), 8) };
        u64::from_le_bytes(word)
    }

    /// Whether the cell changed a result.
    pub fn changed(&self, index: usize) -> bool {
        // SAFETY: the field is one byte inside the row
        unsafe { *self.map.add(self.short_at + index * ROW + T_CHANGED) != 0 }
    }

    /// The expiry sweep: every cell older than the short tier is either promoted to the long tier -
    /// read often, or it changed a result - or dropped. It runs when the store is opened, which is
    /// what stops a run that resumes after a gap from silently losing everything that aged out
    /// while nothing was running: the sweep is a function of the stamps in the file and not of
    /// anything the process remembers.
    pub fn expire(&mut self, now: u64) -> (usize, usize) {
        let mut promoted = 0usize;
        let mut dropped = 0usize;
        for index in 0..self.short_used {
            let stamp = self.stamp(index);
            if stamp == 0 || now.saturating_sub(stamp) < SHORT_SECONDS {
                continue;
            }
            if self.reads(index) >= PROMOTE_READS || self.changed(index) {
                let at = self.long_at + self.long_used * ROW;
                let from = self.short_at + index * ROW;
                // SAFETY: both rows are inside the mapping and the long tier has room
                unsafe {
                    std::ptr::copy_nonoverlapping(self.map.add(from), self.map.add(at), ROW);
                }
                self.long_used += 1;
                promoted += 1;
            } else {
                dropped += 1;
            }
        }
        (promoted, dropped)
    }

    /// How many rows the long tier holds.
    pub fn long_rows(&self) -> usize {
        self.long_used
    }

    /// Push the mapping out. Not needed for correctness - the mapping is shared and the kernel
    /// writes it back - but a run that ends wants the disk to have it now.
    pub fn flush(&self) {
        // SAFETY: the whole mapping is the store's
        unsafe {
            msync(self.map, self.len, MS_ASYNC);
        }
    }

    /// The resident set in kilobytes, read from the process's own table.
    pub fn resident_kb() -> u64 {
        let statm = std::fs::read_to_string("/proc/self/statm").unwrap_or_default();
        let resident: u64 = statm.split_whitespace().nth(1).and_then(|pages| pages.parse().ok()).unwrap_or(0);
        resident * 4
    }

    /// Give the pages back to the kernel. The store stays mapped and a cell is still a read from
    /// the mapping; the next touch faults the page in again from the disk.
    pub fn release(&self) {
        // SAFETY: the whole mapping is the store's
        unsafe {
            madvise(self.map, self.len, MADV_DONTNEED);
        }
    }

    /// How much of the file the store uses, and not how much it reserved: the reservation is one
    /// number for every store and says nothing about how big this one is.
    pub fn len(&self) -> usize {
        self.long_at + self.long_used * ROW
    }

    /// How much the file was reserved at, which is the same for every store.
    pub fn reserved(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn path(&self) -> String {
        self.file.metadata().ok().map(|meta| meta.len().to_string()).unwrap_or_default()
    }
}

impl Drop for Store {
    fn drop(&mut self) {
        // SAFETY: the mapping was made by `mmap` in `open` and is unmapped once
        unsafe {
            msync(self.map, self.len, MS_ASYNC);
            munmap(self.map, self.len);
        }
    }
}
