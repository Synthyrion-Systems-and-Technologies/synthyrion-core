// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE ONE DECLARED `GlobalAlloc` SHIM** — the ~15 lines that must be `unsafe`, in the one crate
//! that is declared to hold them.
//!
//! # Why this file exists (Q13, ruled 2026-08-17)
//!
//! The choice was never *"add `unsafe` or don't"*. Three crates already carried a hand-rolled copy of
//! this shim — `synthyrion_fs_fat`, `synthyrion_netboot` and `synthyrion_storage`, all three of them on the storage and
//! boot path — **undeclared**, producing 15 of the 21 NEW blocking `not-confined` findings the
//! `unsafe` check reported. The choice was **one declared shim against three undeclared copies**.
//! The ruling took the one. `UNSAFE_ALLOWED` in `tools/synthyrion_suitectl/src/main.rs` gained
//! `synthyrion_testalloc`; the three moved onto this file.
//!
//! Reversal is one line: delete `"synthyrion_testalloc"` from `UNSAFE_ALLOWED` and this file goes red.
//!
//! # FINDING 1 — THE THREE COPIES WERE NEVER BYTE-FOR-BYTE IDENTICAL
//!
//! The `synthyrion_testalloc` crate docs, this crate's `Cargo.toml` description and the workspace
//! `Cargo.toml` comment all asserted the three were a *"byte-for-byte identical copy"*. **Measured on
//! 2026-08-17, they were not.** Extracting each file's region from `use std::alloc::{GlobalAlloc,` to
//! `static ALLOC: Counting = Counting;` gives three different lengths and three different digests:
//!
//! | crate          | lines | sha256 (first 16) |
//! |----------------|-------|-------------------|
//! | `synthyrion_fs_fat`  |    67 | `a05c723c94a57dd2` |
//! | `synthyrion_netboot` |    50 | `a6c88aae8939ac6b` |
//! | `synthyrion_storage` |    50 | `edccabde60011cd5` |
//!
//! The substantive divergence — not just prose — is that **`synthyrion_netboot` carried a THIRD counter**,
//! `TOTAL`, a cumulative bytes-allocated figure the other two did not have, because a bump allocator
//! never frees and so cares about the cumulative total rather than the high-water mark. So the
//! "duplicate" was **two behaviours, not one**: a two-counter peak-only instrument and a
//! three-counter peak-plus-cumulative one. A migration that had assumed identity would have silently
//! deleted `synthyrion_netboot`'s cumulative figure, which is the only number its headroom assertion reads.
//!
//! This engine already exposes both, so nothing was lost: [`Counts::peak_live_bytes`] is the two
//! crates' `PEAK`, and [`Counts::bytes_allocated`] is `synthyrion_netboot`'s `TOTAL`.
//!
//! # FINDING 2 — THIS SHIM DELIBERATELY DOES **NOT** OVERRIDE `realloc`, AND THE CRATE DOCS DID
//!
//! The shim reproduced in the crate-level docs of `lib.rs` (written before the ruling, as a proposal)
//! overrode `realloc` to forward to `System.realloc` and report it as one deallocation plus one
//! allocation. **This file does not, and that divergence is deliberate and load-bearing.** Adopting
//! the documented three-method form would have changed behaviour in the storage and boot path in two
//! ways at once:
//!
//! 1. **It changes what the program actually does, not merely what is counted.** `GlobalAlloc`'s
//!    default `realloc` is *allocate-new, copy, free-old*. `System.realloc` may instead **grow the
//!    block in place**. Whether it does is a property of the system allocator's heap state at that
//!    moment, not of the code under test.
//! 2. **It therefore makes the peak figure non-deterministic across fixtures.** Both migrated FAT
//!    tests assert `assert_eq!(peaks[0], peaks[1])` and `assert_eq!(peaks[1], peaks[2])` across three
//!    fixture sizes — *exact equality*, chosen over a threshold on purpose, because a threshold would
//!    "report the defect as a property of the fixture rather than of the code". An in-place growth
//!    that succeeds on one fixture and fails on the next makes that equality flaky, and
//!    `synthyrion_fs_fat`'s own header records what happens next: *"a flaky test gets its tolerance widened
//!    until it cannot fail."*
//!
//! The default `realloc` is also the **more honest** instrument for a high-water mark: during
//! allocate-copy-free both buffers genuinely are live at once, and that is what the counters then
//! report. `System.realloc`'s in-place case would report a peak lower than the memory the process
//! actually held at some point.
//!
//! Nothing escapes counting as a result. `GlobalAlloc`'s provided `realloc` and `alloc_zeroed` are
//! both defined in terms of `self.alloc` / `self.dealloc`, so overriding neither means **every**
//! allocation and free in the process passes through the two methods below. Omitting `realloc` widens
//! what is counted; it cannot narrow it.
//!
//! # FINDING 3 — "INSTALLED" IS NOW MEASURED, NOT MERELY DECLARED
//!
//! [`crate::declare_installed`] was a hand-written call. That left one door open: a crate could call
//! it **without** installing any shim, and every counter would then read a legitimate zero while the
//! assertions treated the process as instrumented — the silent-zero the whole
//! `NOT INSTALLED IS DID-NOT-RUN` guard exists to close, re-entering by the front door.
//!
//! This shim closes it by declaring installation **from inside `alloc`**, so the flag records that
//! the shim genuinely ran rather than that somebody typed a line. The steady-state cost is one
//! `Relaxed` load; the `SeqCst` store happens once per process. `declare_installed` stays public
//! because this crate's own engine-driven tests drive [`crate::record_alloc`] directly with no shim
//! present, and `tests/not_installed.rs` — a separate binary with no `#[global_allocator]` at all —
//! still observes the uninstalled state, because nothing in it allocates *through this type*.
//!
//! # Installing it
//!
//! One line in a `tests/*.rs`, containing no `unsafe` token:
//!
//! ```text
//! #[global_allocator]
//! static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;
//! ```
//!
//! A `#[global_allocator]` is process-wide and each `tests/*.rs` is its own binary, so the line
//! instruments that whole test binary and nothing else.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::Ordering;

use crate::{record_alloc, record_dealloc, INSTALLED};

/// The counting allocator itself: forwards every request to [`System`] unchanged and records it in
/// this crate's **thread-local** counters on the way past.
///
/// Zero-sized and `const`-constructible, so it can be a `static` with no initialiser that runs.
///
/// See the module docs for the three findings the migration produced, in particular why `realloc` is
/// **not** overridden.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CountingAlloc;

impl CountingAlloc {
    /// A `CountingAlloc`. Present so `CountingAlloc::new()` reads as a constructor at a call site that
    /// wants one; the unit struct literal is equally valid.
    pub const fn new() -> Self {
        CountingAlloc
    }
}

/// Record that a real shim is feeding the counters.
///
/// Called from the allocator hook, so it must not allocate: a `Relaxed` load and, at most once per
/// process, a `SeqCst` store. Neither touches the heap, so neither can re-enter the allocator that
/// called it.
#[inline]
fn note_installed() {
    if !INSTALLED.load(Ordering::Relaxed) {
        INSTALLED.store(true, Ordering::SeqCst);
    }
}

// SAFETY: the obligation `GlobalAlloc` imposes is that every method behave as a correct allocator —
// return a live block of the requested layout, and free only blocks this allocator returned. Both
// methods below FORWARD UNCHANGED to `System` and return exactly the pointer `System` returned, so
// the contract upheld here is `System`'s own, established by the standard library and not restated.
// What is added is bookkeeping that provably cannot disturb it: `Cell<u64>` writes in
// const-initialised thread-local storage plus relaxed atomic adds, neither of which allocates, so the
// bookkeeping cannot re-enter this allocator, and neither of which can influence which pointer is
// returned. The remaining obligation — that a pointer handed to `dealloc` came from this allocator
// with that layout — is the CALLER'S OBLIGATION, and the caller here is the Rust runtime itself.
// `realloc` and `alloc_zeroed` are deliberately left to `GlobalAlloc`'s provided implementations,
// which are defined in terms of these two methods; see the module docs, FINDING 2.
unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        // SAFETY: `System.alloc` requires a non-zero-sized layout, and that is the CALLER'S
        // OBLIGATION — it is `GlobalAlloc::alloc`'s own documented precondition, propagated unchanged
        // by this `unsafe fn`'s signature and discharged by the Rust runtime, which is the only
        // caller a `#[global_allocator]` has. `l` is forwarded untouched, so the obligation the
        // caller met for `Self` is exactly the one `System` needs; nothing is added and nothing is
        // absorbed here.
        let p = unsafe { System.alloc(l) };
        // Ordered after the call and gated on success, so a null return is not counted as memory the
        // process holds. `note_installed` is deliberately here rather than in `dealloc`: a process
        // that has freed something has necessarily allocated something first.
        if !p.is_null() {
            note_installed();
            record_alloc(l.size());
        }
        p
    }

    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        // Counted BEFORE the free, so the counters never describe a window in which the block is
        // already gone but still recorded as live. Order matters only for a concurrent reader of
        // `process_counts`; the thread-local figures an assertion reads are single-threaded by
        // construction.
        record_dealloc(l.size());
        // SAFETY: that `p` was returned by this same allocator for exactly this `l` is the CALLER'S
        // OBLIGATION — it is `GlobalAlloc::dealloc`'s documented precondition, propagated by this
        // `unsafe fn`'s own signature and discharged by the Rust runtime, which is the only caller a
        // `#[global_allocator]` has. `alloc` above returns `System`'s pointer unchanged and this
        // method forwards it unchanged, so a pointer that satisfies that obligation for `Self`
        // satisfies it for `System`.
        unsafe { System.dealloc(p, l) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The type is a zero-cost unit: a `static` of it runs no initialiser and occupies nothing.
    #[test]
    fn the_allocator_is_zero_sized_and_const_constructible() {
        const A: CountingAlloc = CountingAlloc::new();
        assert_eq!(std::mem::size_of_val(&A), 0);
        assert_eq!(A, CountingAlloc);
    }

    /// `note_installed` is idempotent and does not allocate — it is called from inside the allocator,
    /// where an allocation would be unbounded recursion.
    #[test]
    fn note_installed_is_idempotent() {
        note_installed();
        assert!(crate::is_installed());
        note_installed();
        assert!(crate::is_installed());
    }
}
