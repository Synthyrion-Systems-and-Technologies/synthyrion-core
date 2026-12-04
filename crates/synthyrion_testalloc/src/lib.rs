// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `synthyrion_testalloc` — **a counting allocator engine, so "this path does not allocate" can go red.**
//!
//! # The problem
//!
//! Allocation behaviour is unmeasurable in this tree's tests. "This path does not allocate" is written
//! in doc comments in several crates and checked in none of them. An assertion nobody can check is not
//! a weak test, it is a *claim wearing a test's clothes* — and the way it fails is silent, because code
//! that starts allocating produces exactly the same green as code that never did.
//!
//! # THE THREAD PROBLEM, AND WHAT IS DONE ABOUT IT
//!
//! A `#[global_allocator]` is process-wide. `cargo test` runs `#[test]` functions **concurrently on a
//! thread pool by default**. Those two facts together mean a naive counting allocator — one `AtomicU64`
//! incremented per allocation — measures *whatever every other test thread happened to be allocating
//! while your assertion ran*. Such a counter:
//!
//! * fires when an unrelated test allocates, so the failure names the wrong code; and
//! * passes when the code under test allocates and no other thread was busy, so the measurement cannot
//!   reliably fail.
//!
//! Both directions are wrong, and the second is the fatal one.
//!
//! **So every counter that an assertion reads is thread-local.** [`record_alloc`] updates a `Cell` in
//! this thread's storage; [`assert_no_alloc`] reads this thread's storage and nothing else. Two tests
//! running side by side on different threads cannot see each other's allocations, in either direction.
//! `tests/threads.rs` proves it: a spawned thread allocates in a hard loop while the main thread holds
//! an `assert_no_alloc` scope open, and the scope stays green — with a differential control on the
//! process counter, so "the other thread really did allocate" is established rather than assumed.
//!
//! A process-wide total is still kept and exposed by [`process_counts`], **as a disclosure and never as
//! the basis of an assertion**. Its doc says so, and no assertion in this crate reads it.
//!
//! ## The three blind spots, named
//!
//! 1. **Allocations on a thread your scope spawns are not counted by that scope.** They land on the
//!    spawned thread's counters. This is the unavoidable other side of the isolation above: a counter
//!    cannot both ignore the neighbouring test's thread and follow your own. If you need them, join the
//!    thread and have *it* assert, or run under `--test-threads=1` and read [`process_counts`].
//! 2. **Allocations made after thread-local storage has begun tearing down are dropped.** The counters
//!    use `try_with`, which fails during teardown; the alternative is a panic inside the allocator,
//!    which is unrecoverable. Affects destructors running at thread exit only.
//! 3. **Reallocation is whatever the shim reports it as.** `GlobalAlloc::realloc` may grow in place or
//!    move; the shim in this crate's docs reports it as one deallocation plus one allocation, which is
//!    the conservative reading. A path measured as "1 allocation" that in fact grew a buffer in place
//!    is reported as 2, never as 0.
//!
//! # NOT INSTALLED IS "DID NOT RUN", NEVER ZERO
//!
//! The counters are fed by a shim. If no shim is feeding them, every counter is legitimately zero — and
//! zero allocations is exactly what a passing `assert_no_alloc` looks like. **A crate that forgot to
//! install the shim would therefore prove that every path in the program is allocation-free**, which is
//! this project's recurring defect in its purest form: a measurement whose failing case is
//! indistinguishable from its passing one.
//!
//! So [`declare_installed`] must be called by whatever feeds the counters, and every assertion in this
//! crate **panics with `NOT INSTALLED`** until it has been. `tests/not_installed.rs` is a whole test
//! binary — its own process, its own statics — that never installs anything, and proves that a scope
//! which genuinely allocates and a scope which genuinely does not *both* report DID NOT RUN.
//!
//! # WHY THE `GlobalAlloc` SHIM IS NOT IN THIS CRATE
//!
//! `GlobalAlloc` is an **unsafe trait**: implementing it requires `unsafe impl` and `unsafe fn`, which
//! `#![forbid(unsafe_code)]` rejects and which this tree's `unsafe` check reports as `not-confined` for
//! any crate outside the declared `UNSAFE_ALLOWED` list. There is no safe stable Rust that installs a
//! global allocator; the trait's unsafety is the whole point of it.
//!
//! Rather than silently add `unsafe` here or silently weaken the check, **the engine is separated from
//! the shim**. Everything above — counting, per-thread isolation, scoping, nesting, the assertions and
//! the not-installed guard — is safe code, lives here, and is fully tested. The ~15 lines that must be
//! `unsafe` are reproduced below and belong wherever the tree decides to declare them.
//!
//! ## The exact declaration this needs
//!
//! In `tools/synthyrion_suitectl/src/main.rs`, the `UNSAFE_ALLOWED` constant currently reads:
//!
//! ```text
//! const UNSAFE_ALLOWED: &[&str] = &["synthyrion_hal", "kernel_legacy", "boot_uefi", "synthyrion_watchctl"];
//! ```
//!
//! and would become:
//!
//! ```text
//! const UNSAFE_ALLOWED: &[&str] = &["synthyrion_hal", "kernel_legacy", "boot_uefi", "synthyrion_watchctl", "synthyrion_testalloc"];
//! ```
//!
//! **This crate does not make that edit, and it does not compile any `unsafe` today.** The decision is
//! the owner's, and the argument for it is short: three crates in this tree
//! (`synthyrion_fs_fat/tests/allocation_bound.rs`, `synthyrion_netboot/tests/allocation_bound.rs`,
//! `synthyrion_storage/tests/allocation_bound.rs`) already contain a **byte-for-byte identical copy** of the
//! shim below, in crates that are *not* declared, producing 15 of the 21 NEW blocking findings the
//! `unsafe` check reports as of 2026-08-16. One declared crate with one audited shim is strictly fewer
//! unsafe sites in strictly fewer places than three undeclared copies. The reversal is equally short:
//! delete the entry, and the three copies come back.
//!
//! ## The shim itself
//!
//! Kept as `text` rather than a compiled example on purpose — a doctest would install a global
//! allocator into rustdoc's own test process.
//!
//! ```text
//! use std::alloc::{GlobalAlloc, Layout, System};
//!
//! struct Counting;
//!
//! // SAFETY: every method forwards to `System` unchanged and returns exactly the pointer `System`
//! // returned, so the allocator contract this type must uphold is `System`'s own, established by the
//! // standard library. The added bookkeeping is `Cell<u64>` writes in const-initialised thread-local
//! // storage plus relaxed atomic adds: neither allocates, so neither can re-enter this allocator.
//! unsafe impl GlobalAlloc for Counting {
//!     unsafe fn alloc(&self, l: Layout) -> *mut u8 {
//!         let p = unsafe { System.alloc(l) };
//!         if !p.is_null() { synthyrion_testalloc::record_alloc(l.size()); }
//!         p
//!     }
//!     unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
//!         synthyrion_testalloc::record_dealloc(l.size());
//!         unsafe { System.dealloc(p, l) }
//!     }
//!     unsafe fn realloc(&self, p: *mut u8, l: Layout, new: usize) -> *mut u8 {
//!         let q = unsafe { System.realloc(p, l, new) };
//!         if !q.is_null() {
//!             synthyrion_testalloc::record_dealloc(l.size());
//!             synthyrion_testalloc::record_alloc(new);
//!         }
//!         q
//!     }
//! }
//!
//! #[global_allocator]
//! static ALLOC: Counting = Counting;
//!
//! // Without this line every assertion in the crate reports DID NOT RUN.
//! // Call it once, first thing, in each test that measures.
//! // synthyrion_testalloc::declare_installed();
//! ```
//!
//! # Usage
//!
//! ```
//! // The engine is driven directly here, which is exactly what the shim does for real allocations.
//! synthyrion_testalloc::declare_installed();
//!
//! let n = synthyrion_testalloc::assert_no_alloc(|| 2 + 2);
//! assert_eq!(n, 4);
//!
//! let (v, counts) = synthyrion_testalloc::measure(|| {
//!     synthyrion_testalloc::record_alloc(64);
//!     "done"
//! });
//! assert_eq!(v, "done");
//! assert_eq!(counts.allocs, 1);
//! assert_eq!(counts.bytes_allocated, 64);
//! ```
//!
//! `std`, zero external dependencies. The engine below compiles **no `unsafe` at all**; the only
//! `unsafe` in the crate is the `GlobalAlloc` shim in [`shim`], five sites in one file.
//!
//! ---
//!
//! # WHAT CHANGED WHEN THE RULING LANDED (Q13, 2026-08-17)
//!
//! Everything above this line was written *before* the shim question was ruled on, and two of its
//! claims are now wrong in ways worth leaving visible rather than quietly editing away:
//!
//! * **"The ~15-line shim is NOT in this crate"** — it is now, in [`shim`]. `UNSAFE_ALLOWED` in
//!   `tools/synthyrion_suitectl/src/main.rs` gained `"synthyrion_testalloc"`, exactly as the section below
//!   proposed, and `synthyrion_fs_fat`, `synthyrion_netboot` and `synthyrion_storage` moved onto it. Their three local
//!   copies are gone.
//! * **"a byte-for-byte identical copy"** — **MEASURED FALSE on 2026-08-17.** The three copies had
//!   three different digests and `synthyrion_netboot`'s carried a third counter the other two did not. The
//!   full measurement, and two further divergences the migration turned up, are recorded in the
//!   [`shim`] module docs under FINDING 1, FINDING 2 and FINDING 3. Read those before assuming the
//!   shim below is the shim that shipped: **it is not** — the shipped one deliberately omits the
//!   `realloc` override, and FINDING 2 says why.
//!
//! The crate root is `#![deny(unsafe_code)]` rather than `forbid` for the reason `synthyrion_watchctl`
//! records at its own root: `forbid` cannot be overridden by any `allow`, so a crate holding one
//! declared boundary site cannot use it and still compile. `deny` plus a single visible
//! `#[allow(unsafe_code)]` on [`shim`] is the tighter arrangement — denied by default, opted in once,
//! and the opt-in shows up in a diff.

// See the note directly above: `deny`, not `forbid`, because this crate is now a DECLARED
// unsafe-boundary crate (`UNSAFE_ALLOWED`) holding exactly one `unsafe` module.
#![deny(unsafe_code)]

#[allow(unsafe_code)]
pub mod shim;

pub use shim::CountingAlloc;

use std::cell::Cell;
use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

// ── the counters ─────────────────────────────────────────────────────────────────────────────────

// `const { Cell::new(0) }` is load-bearing, not style. A `thread_local!` with a non-const initialiser
// is lazily initialised on first access, and that initialisation can allocate — inside an allocator
// hook, that is unbounded recursion on the first allocation of every thread. A `const` initialiser is
// placed directly in thread-local storage with no lazy path at all.
thread_local! {
    static ALLOCS: Cell<u64> = const { Cell::new(0) };
    static DEALLOCS: Cell<u64> = const { Cell::new(0) };
    static BYTES_ALLOC: Cell<u64> = const { Cell::new(0) };
    static BYTES_DEALLOC: Cell<u64> = const { Cell::new(0) };
    static LIVE: Cell<u64> = const { Cell::new(0) };
    static PEAK: Cell<u64> = const { Cell::new(0) };
}

/// `pub(crate)` rather than private because [`shim::CountingAlloc`] sets it from inside `alloc`, so
/// that "installed" records that a shim genuinely RAN rather than that somebody typed
/// [`declare_installed`]. See the [`shim`] module docs, FINDING 3.
pub(crate) static INSTALLED: AtomicBool = AtomicBool::new(false);

static P_ALLOCS: AtomicU64 = AtomicU64::new(0);
static P_DEALLOCS: AtomicU64 = AtomicU64::new(0);
static P_BYTES_ALLOC: AtomicU64 = AtomicU64::new(0);
static P_BYTES_DEALLOC: AtomicU64 = AtomicU64::new(0);

/// Read a thread-local counter, yielding 0 if thread-local storage is gone.
///
/// See blind spot 2 in the crate docs: during thread teardown `try_with` fails, and the alternative —
/// panicking inside an allocator hook — is unrecoverable.
fn get(k: &'static std::thread::LocalKey<Cell<u64>>) -> u64 {
    k.try_with(Cell::get).unwrap_or(0)
}

fn set(k: &'static std::thread::LocalKey<Cell<u64>>, v: u64) {
    let _ = k.try_with(|c| c.set(v));
}

fn bump(k: &'static std::thread::LocalKey<Cell<u64>>, by: u64) {
    // `saturating_add` rather than `+`: this workspace turns on `overflow-checks` in release, so a
    // plain add would panic INSIDE THE ALLOCATOR on a long-running fuzz target that crossed 2^64
    // allocations. Saturation is the right failure here — a stuck counter is visibly wrong, a panic
    // in an allocator hook is a process nobody can debug.
    let _ = k.try_with(|c| c.set(c.get().saturating_add(by)));
}

/// Record one allocation of `bytes` bytes. Called by the shim; safe to call directly in tests.
///
/// # This must never allocate
///
/// It writes `Cell<u64>` values in const-initialised thread-local storage and performs relaxed atomic
/// adds. Neither allocates, so this cannot re-enter the allocator that called it. Any future change
/// here that allocates — a `String` in an error path, a `Vec` for a backtrace, a `format!` — turns every
/// allocation in the process into infinite recursion.
#[inline]
pub fn record_alloc(bytes: usize) {
    let b = bytes as u64;
    bump(&ALLOCS, 1);
    bump(&BYTES_ALLOC, b);

    let live = get(&LIVE).saturating_add(b);
    set(&LIVE, live);
    if live > get(&PEAK) {
        set(&PEAK, live);
    }

    P_ALLOCS.fetch_add(1, Ordering::Relaxed);
    P_BYTES_ALLOC.fetch_add(b, Ordering::Relaxed);
}

/// Record one deallocation of `bytes` bytes. Same non-allocation requirement as [`record_alloc`].
#[inline]
pub fn record_dealloc(bytes: usize) {
    let b = bytes as u64;
    bump(&DEALLOCS, 1);
    bump(&BYTES_DEALLOC, b);

    // `saturating_sub`: memory allocated on one thread can be freed on another, so a thread's live
    // figure can legitimately go negative. Saturating at zero is the honest floor; wrapping would
    // produce a live figure near `u64::MAX` and a peak that never recovers.
    set(&LIVE, get(&LIVE).saturating_sub(b));

    P_DEALLOCS.fetch_add(1, Ordering::Relaxed);
    P_BYTES_DEALLOC.fetch_add(b, Ordering::Relaxed);
}

// ── installation ─────────────────────────────────────────────────────────────────────────────────

/// Declare that something is feeding [`record_alloc`] and [`record_dealloc`] in this process.
///
/// Until this is called, every assertion in this crate panics with `NOT INSTALLED` rather than passing
/// on counters that are zero because nothing is counting. Idempotent.
///
/// The honest reading is *"a source is feeding the counters"* — normally the `GlobalAlloc` shim from
/// the crate docs, and in this crate's own tests the test itself, which drives the engine directly.
pub fn declare_installed() {
    INSTALLED.store(true, Ordering::SeqCst);
}

/// Whether [`declare_installed`] has been called in this process.
pub fn is_installed() -> bool {
    INSTALLED.load(Ordering::SeqCst)
}

/// The message every assertion panics with when nothing is feeding the counters.
///
/// A public constant so tests can match on it exactly, rather than on a substring that a reworded
/// message would silently stop matching.
pub const NOT_INSTALLED: &str =
    "synthyrion_testalloc: NOT INSTALLED — nothing is feeding the counters, so zero allocations is DID NOT \
     RUN, not proof of a non-allocating path. Install the GlobalAlloc shim from the crate docs and \
     call synthyrion_testalloc::declare_installed().";

fn require_installed() {
    assert!(is_installed(), "{NOT_INSTALLED}");
}

// ── what a scope measures ────────────────────────────────────────────────────────────────────────

/// Allocation activity **on the calling thread** over one scope.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Counts {
    /// Number of allocations.
    pub allocs: u64,
    /// Number of deallocations.
    pub deallocs: u64,
    /// Bytes requested by allocations.
    pub bytes_allocated: u64,
    /// Bytes released by deallocations.
    pub bytes_deallocated: u64,
    /// High-water mark of live bytes reached during the scope, measured from the live figure at scope
    /// entry. Zero for a scope that allocated nothing, and unaffected by memory that was already live
    /// when the scope opened.
    pub peak_live_bytes: u64,
}

impl Counts {
    /// True when nothing was allocated.
    pub fn is_allocation_free(&self) -> bool {
        self.allocs == 0
    }
}

impl fmt::Display for Counts {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} alloc(s)/{} B, {} dealloc(s)/{} B, peak {} B live",
            self.allocs, self.bytes_allocated, self.deallocs, self.bytes_deallocated, self.peak_live_bytes
        )
    }
}

/// Process-wide totals since the program started.
///
/// # A DISCLOSURE, NOT A BASIS FOR AN ASSERTION
///
/// Under `cargo test`'s default thread pool these numbers include every other test running at the same
/// time. They are useful for answering *"did anything at all allocate?"* — which is how
/// `tests/threads.rs` establishes that its noisy thread was genuinely noisy — and they are useless for
/// answering *"did this path allocate?"*. No assertion in this crate reads them, and none should.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct ProcessCounts {
    /// Allocations across every thread.
    pub allocs: u64,
    /// Deallocations across every thread.
    pub deallocs: u64,
    /// Bytes allocated across every thread.
    pub bytes_allocated: u64,
    /// Bytes deallocated across every thread.
    pub bytes_deallocated: u64,
}

/// Read the process-wide totals. See [`ProcessCounts`] for why these cannot carry an assertion.
pub fn process_counts() -> ProcessCounts {
    ProcessCounts {
        allocs: P_ALLOCS.load(Ordering::Relaxed),
        deallocs: P_DEALLOCS.load(Ordering::Relaxed),
        bytes_allocated: P_BYTES_ALLOC.load(Ordering::Relaxed),
        bytes_deallocated: P_BYTES_DEALLOC.load(Ordering::Relaxed),
    }
}

/// Cumulative totals for the calling thread since it started.
pub fn thread_counts() -> Counts {
    Counts {
        allocs: get(&ALLOCS),
        deallocs: get(&DEALLOCS),
        bytes_allocated: get(&BYTES_ALLOC),
        bytes_deallocated: get(&BYTES_DEALLOC),
        peak_live_bytes: get(&PEAK),
    }
}

// ── scoping ──────────────────────────────────────────────────────────────────────────────────────

/// Run `f` and report what it allocated on this thread.
///
/// # Nesting composes
///
/// The scope takes a snapshot at entry and subtracts, rather than zeroing the counters. An inner
/// `measure` therefore neither loses the outer scope's totals nor is polluted by them, and an inner
/// `assert_no_alloc` inside an outer `measure` behaves the same whether or not the outer one is there.
/// Zeroing would have been simpler and would make a nested scope silently reset its parent to zero —
/// a parent that then reports "0 allocations" for a body that allocated plenty.
///
/// # Panics
///
/// If nothing has called [`declare_installed`]. A count of zero from an uninstalled process is not a
/// measurement.
pub fn measure<T>(f: impl FnOnce() -> T) -> (T, Counts) {
    require_installed();

    let a0 = get(&ALLOCS);
    let d0 = get(&DEALLOCS);
    let ba0 = get(&BYTES_ALLOC);
    let bd0 = get(&BYTES_DEALLOC);
    let live0 = get(&LIVE);

    // Rebase the high-water mark on the live figure at entry, remembering the outer scope's mark so it
    // can be restored — otherwise an inner scope would permanently lower its parent's peak.
    let peak_outer = get(&PEAK);
    set(&PEAK, live0);

    let value = f();

    let peak_inner = get(&PEAK);
    set(&PEAK, peak_outer.max(peak_inner));

    let counts = Counts {
        allocs: get(&ALLOCS).saturating_sub(a0),
        deallocs: get(&DEALLOCS).saturating_sub(d0),
        bytes_allocated: get(&BYTES_ALLOC).saturating_sub(ba0),
        bytes_deallocated: get(&BYTES_DEALLOC).saturating_sub(bd0),
        peak_live_bytes: peak_inner.saturating_sub(live0),
    };
    (value, counts)
}

/// Assert `f` performs **no** allocation on this thread.
///
/// # Panics
///
/// If `f` allocates, with the full [`Counts`] in the message; or if nothing has called
/// [`declare_installed`].
pub fn assert_no_alloc<T>(f: impl FnOnce() -> T) -> T {
    assert_max_allocs(0, f)
}

/// Assert `f` performs at most `max` allocations on this thread.
///
/// # Panics
///
/// If `f` exceeds `max`, or if nothing has called [`declare_installed`].
pub fn assert_max_allocs<T>(max: u64, f: impl FnOnce() -> T) -> T {
    let (value, counts) = measure(f);
    assert!(
        counts.allocs <= max,
        "synthyrion_testalloc: ALLOCATION BOUND EXCEEDED — at most {max} allocation(s) permitted on this \
         thread, observed {}. Scope: {counts}.",
        counts.allocs
    );
    value
}

/// Assert `f` allocates at most `max` bytes on this thread.
///
/// Distinct from [`assert_max_allocs`] because they catch different regressions: a path that replaces
/// one 8 MB allocation with a thousand 8 KB ones is better by bytes and much worse by count, and a path
/// that grows a single buffer is the reverse.
///
/// # Panics
///
/// If `f` exceeds `max` bytes, or if nothing has called [`declare_installed`].
pub fn assert_max_bytes<T>(max: u64, f: impl FnOnce() -> T) -> T {
    let (value, counts) = measure(f);
    assert!(
        counts.bytes_allocated <= max,
        "synthyrion_testalloc: ALLOCATION BOUND EXCEEDED — at most {max} byte(s) permitted on this thread, \
         observed {}. Scope: {counts}.",
        counts.bytes_allocated
    );
    value
}

/// Assert the live bytes `f` holds at once never exceed `max`.
///
/// The bound a streaming path actually cares about: reading a 2 GB file in 64 KB chunks allocates
/// gigabytes in total and should still hold only kilobytes at a time.
///
/// # Panics
///
/// If the high-water mark exceeds `max`, or if nothing has called [`declare_installed`].
pub fn assert_max_peak_bytes<T>(max: u64, f: impl FnOnce() -> T) -> T {
    let (value, counts) = measure(f);
    assert!(
        counts.peak_live_bytes <= max,
        "synthyrion_testalloc: PEAK BOUND EXCEEDED — at most {max} byte(s) may be live at once on this \
         thread, observed {}. Scope: {counts}.",
        counts.peak_live_bytes
    );
    value
}
