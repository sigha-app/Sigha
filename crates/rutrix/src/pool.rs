//! A persistent thread pool for the decode-time matvec.
//!
//! `std::thread::scope` spawns fresh OS threads on every call. For a matvec that takes
//! about a millisecond, that spawn cost is a plausible reason the measured bandwidth was
//! low (hypothesis, see README). This pool starts its workers once and reuses them.
//!
//! Two properties this type enforces, because the shared state below is what makes it
//! fast and what made it fragile:
//! * `run` is not reentrant and not callable from two threads at once (a `busy` flag
//!   turns that from silent state corruption into a panic);
//! * a panicking job cannot hang the caller and cannot leave the borrowed closure
//!   dangling: the job runs inside `catch_unwind`, `pending` is decremented either way,
//!   and the panic is re-raised on the calling thread after every worker is done.

use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::JoinHandle;

/// One job, as a raw trait-object pointer.
///
/// The pool borrows the closure for the length of a single `run` call. The pre-fix code
/// transmuted the borrow into `&'static`, which put a lifetime in the type that was not
/// true; a raw pointer carries no lifetime at all, so the borrow is stated by the
/// invariant instead: `run` does not return until every worker has decremented `pending`,
/// and no worker reads the pointer after that.
type Job = *const (dyn Fn(usize) + Sync);

/// `State` reaches the workers inside an `Arc<Mutex<..>>`, so the job has to be `Send`.
/// Raw pointers are `!Send` by default; this one is sound to send for the reason above -
/// the pointee outlives every use and `run` waits for the workers before returning.
#[derive(Clone, Copy)]
struct SendJob(Job);
unsafe impl Send for SendJob {}

struct State {
    generation: u64,
    job: Option<SendJob>,
    pending: usize,
    shutdown: bool,
    /// Set by a worker whose job panicked; the caller re-raises after waiting.
    panicked: bool,
}

struct Shared {
    st: Mutex<State>,
    start: Condvar,
    done: Condvar,
}

pub struct Pool {
    shared: Arc<Shared>,
    handles: Vec<JoinHandle<()>>,
    n: usize,
    busy: AtomicBool,
}

impl Pool {
    /// `n` total participants: the calling thread plus `n - 1` workers.
    pub fn new(n: usize) -> Pool {
        let n = n.max(1);
        let shared = Arc::new(Shared {
            st: Mutex::new(State { generation: 0, job: None, pending: 0, shutdown: false, panicked: false }),
            start: Condvar::new(),
            done: Condvar::new(),
        });
        let mut handles = Vec::new();
        for id in 1..n {
            let sh = Arc::clone(&shared);
            handles.push(std::thread::spawn(move || {
                let mut seen = 0u64;
                loop {
                    let job = {
                        let mut g = sh.st.lock().unwrap();
                        while g.generation == seen && !g.shutdown {
                            g = sh.start.wait(g).unwrap();
                        }
                        if g.shutdown {
                            return;
                        }
                        seen = g.generation;
                        g.job.unwrap().0
                    };
                    // SAFETY: the pointer came from a borrow that `run` keeps alive until
                    // `pending` reaches 0, and this worker is inside that window.
                    let job: &(dyn Fn(usize) + Sync) = unsafe { &*job };
                    // A panic in the job must not skip `pending -= 1`: the caller waits on
                    // that counter, so the old code hung forever in an unwind build.
                    let res = catch_unwind(AssertUnwindSafe(|| job(id)));
                    let mut g = sh.st.lock().unwrap();
                    if res.is_err() {
                        g.panicked = true;
                    }
                    g.pending -= 1;
                    if g.pending == 0 {
                        sh.done.notify_one();
                    }
                }
            }));
        }
        Pool { shared, handles, n, busy: AtomicBool::new(false) }
    }

    pub fn threads(&self) -> usize {
        self.n
    }

    /// Run `f(i)` for i in 0..threads, once each, and wait for all of them.
    pub fn run(&self, f: &(dyn Fn(usize) + Sync)) {
        if self.n == 1 {
            f(0);
            return;
        }
        // The state below is one shared job/counter triple: a second overlapping call
        // would overwrite the job while the first still reads it. `&self` made that look
        // safe, so refuse it loudly instead.
        assert!(
            !self.busy.swap(true, Ordering::AcqRel),
            "Pool::run is not reentrant and not safe to call from two threads at once"
        );
        struct Clear<'a>(&'a AtomicBool);
        impl Drop for Clear<'_> {
            fn drop(&mut self) {
                self.0.store(false, Ordering::Release);
            }
        }
        let _clear = Clear(&self.busy);

        // The borrow `f` is handed to the workers as a raw pointer: the reference is only
        // converted, never read through a `'static` type, and the invariant that makes it
        // sound is the `pending` wait below (see `Job`).
        // SAFETY: same layout (a fat reference and a fat raw pointer); the pointee outlives
        // every use because `run` waits for all workers before returning.
        let job: Job = unsafe { std::mem::transmute::<&(dyn Fn(usize) + Sync), Job>(f) };
        {
            let mut g = self.shared.st.lock().unwrap();
            g.job = Some(SendJob(job));
            g.pending = self.n - 1;
            g.panicked = false;
            g.generation += 1;
        }
        self.shared.start.notify_all();
        let mine = catch_unwind(AssertUnwindSafe(|| f(0)));
        let mut g = self.shared.st.lock().unwrap();
        while g.pending > 0 {
            g = self.shared.done.wait(g).unwrap();
        }
        g.job = None;
        let worker_panicked = g.panicked;
        drop(g);
        if let Err(e) = mine {
            std::panic::resume_unwind(e);
        }
        assert!(!worker_panicked, "Pool::run: a worker job panicked");
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        self.shared.st.lock().unwrap().shutdown = true;
        self.shared.start.notify_all();
        for h in self.handles.drain(..) {
            let _ = h.join();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;

    #[test]
    fn every_participant_runs_once() {
        let pool = Pool::new(4);
        let seen: Vec<AtomicUsize> = (0..4).map(|_| AtomicUsize::new(0)).collect();
        pool.run(&|i| {
            seen[i].fetch_add(1, Ordering::Relaxed);
        });
        for s in &seen {
            assert_eq!(s.load(Ordering::Relaxed), 1);
        }
    }

    #[test]
    fn a_panicking_job_does_not_hang_the_caller() {
        let pool = Pool::new(4);
        let r = catch_unwind(AssertUnwindSafe(|| {
            pool.run(&|i| {
                if i == 2 {
                    panic!("job {i} failed");
                }
            })
        }));
        assert!(r.is_err(), "the worker's panic must reach the caller");
    }

    #[test]
    fn a_panicking_caller_does_not_leave_workers_using_the_closure() {
        let pool = Pool::new(3);
        let hits = AtomicUsize::new(0);
        let r = catch_unwind(AssertUnwindSafe(|| {
            pool.run(&|_i| {
                hits.fetch_add(1, Ordering::Relaxed);
                std::thread::sleep(std::time::Duration::from_millis(20));
            });
            panic!("caller failed");
        }));
        assert!(r.is_err());
        // The point is that we get here at all: `run` waited for the workers before the
        // caller's panic was re-raised, so the borrowed closure was never left behind.
        assert!(hits.load(Ordering::Relaxed) >= 3);
        // and the pool is usable again afterwards
        let ok = AtomicUsize::new(0);
        pool.run(&|_i| {
            ok.fetch_add(1, Ordering::Relaxed);
        });
        assert_eq!(ok.load(Ordering::Relaxed), 3);
    }

    #[test]
    #[should_panic(expected = "not reentrant")]
    fn reentrant_run_is_refused() {
        let pool = Pool::new(2);
        pool.run(&|_i| {
            // a nested call from inside a job would corrupt the shared job/counter
            let inner: &(dyn Fn(usize) + Sync) = &|_j| {};
            pool.run(inner);
        });
    }
}
