// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! **THE SHIM, INSTALLED FOR REAL — the counting must survive being adopted.**
//!
//! Every other test binary in this crate drives the engine directly by calling
//! [`synthyrion_testalloc::record_alloc`], which proves the arithmetic and proves nothing about whether a
//! `#[global_allocator]` ever reaches it. This binary installs
//! [`synthyrion_testalloc::CountingAlloc`] and allocates on the **real heap**, so what is measured here is
//! the seam the three migrated crates now depend on.
//!
//! Written as part of the Q13 migration (2026-08-17), which moved `synthyrion_fs_fat`, `synthyrion_netboot` and
//! `synthyrion_storage` off three local copies of this shim and onto this one. Its job is the question that
//! migration raises: *does the instrument still work now that it is shared?*
//!
//! # The four things this binary establishes
//!
//! 1. **`is_installed()` is true here and NOTHING IN THIS FILE CALLS `declare_installed`.** That is
//!    the only way to observe that the shim itself declared installation, which is what makes
//!    "installed" a measured fact rather than a typed one (`shim` module docs, FINDING 3).
//! 2. **A real heap allocation inside `assert_no_alloc` goes RED, and the identical scope without it
//!    goes GREEN.** Both directions, on the same closure shape, so neither is a property of the
//!    fixture.
//! 3. **The thread property still holds under the real shim.** `tests/threads.rs` proves it against
//!    the engine; a neighbour hammering `record_alloc` and a neighbour hammering `malloc` are not the
//!    same experiment, and the migrated crates' tests run concurrently.
//! 4. **`realloc` is counted, because it is not overridden.** `shim` FINDING 2 explains why the
//!    provided `GlobalAlloc::realloc` is deliberately left in place; this asserts the consequence —
//!    that a growing `Vec` cannot slip past the counters — rather than trusting the reasoning.
//!
//! `tests/not_installed.rs` remains the other half of the pair: its own binary, no shim, and the
//! verdict there is DID NOT RUN for allocating and non-allocating blocks alike.

use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;

use synthyrion_testalloc::{assert_no_alloc, is_installed, measure, process_counts, CountingAlloc};

/// The whole point of the file. No `unsafe` token appears in this line, which is the migration's
/// deliverable: the three crates install the shim without holding any `unsafe` of their own.
#[global_allocator]
static ALLOC: CountingAlloc = CountingAlloc;

/// Run `f`, returning its panic message if it panicked.
fn red(f: impl FnOnce()) -> Option<String> {
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let outcome = catch_unwind(AssertUnwindSafe(f));
    std::panic::set_hook(prev);
    match outcome {
        Ok(()) => None,
        Err(e) => Some(
            e.downcast_ref::<String>()
                .cloned()
                .or_else(|| e.downcast_ref::<&str>().map(|s| (*s).to_string()))
                .unwrap_or_else(|| "<panic payload was not a string>".to_string()),
        ),
    }
}

/// **NOTHING IN THIS FILE CALLS `declare_installed`.**
///
/// If that call were the only thing that could set the flag, every assertion in this binary would
/// report DID NOT RUN. They do not, and the reason is that the shim declares installation from inside
/// `alloc` — so the flag records a shim that genuinely ran.
///
/// The inverse is held by `tests/not_installed.rs`, a binary with no `#[global_allocator]`, where the
/// flag stays false and every assertion refuses.
#[test]
fn installation_is_declared_by_the_shim_and_not_by_a_hand_written_call() {
    assert!(
        is_installed(),
        "the shim is installed as this binary's #[global_allocator] and the test harness has \
         allocated long before this line, so the flag must be set WITHOUT anything in this file \
         calling declare_installed()"
    );
}

/// **THE RED/GREEN PAIR, ON A REAL HEAP ALLOCATION.**
///
/// The same closure shape twice. One allocates a `Vec` and must go red; one does arithmetic and must
/// go green. A test that only had the green half would pass against a shim wired to nothing.
#[test]
fn a_real_heap_allocation_goes_red_and_the_same_scope_without_it_goes_green() {
    let message = red(|| {
        assert_no_alloc(|| {
            let v: Vec<u8> = Vec::with_capacity(4096);
            std::hint::black_box(v)
        });
    })
    .expect("a real heap allocation inside assert_no_alloc MUST panic");

    assert!(
        message.contains("ALLOCATION BOUND EXCEEDED"),
        "the panic must be the allocation-bound one, not something incidental: {message}"
    );
    assert!(
        message.contains("observed 1"),
        "one Vec::with_capacity is exactly one allocation, and the message must say which: {message}"
    );

    // GREEN, with the allocation removed and nothing else changed.
    let n = assert_no_alloc(|| std::hint::black_box(4096u32) / 2);
    assert_eq!(n, 2048);
}

/// The counters see real bytes, not just real calls.
#[test]
fn the_shim_reports_the_bytes_the_program_actually_asked_for() {
    let (v, counts) = measure(|| {
        let v: Vec<u8> = Vec::with_capacity(8192);
        std::hint::black_box(v)
    });
    assert_eq!(v.capacity(), 8192);
    assert_eq!(counts.allocs, 1, "one with_capacity is one allocation: {counts}");
    assert_eq!(counts.bytes_allocated, 8192, "and the size is the one asked for: {counts}");
    assert_eq!(counts.peak_live_bytes, 8192, "held for the whole scope: {counts}");
}

/// **`realloc` DOES NOT ESCAPE THE COUNTERS.**
///
/// `shim` FINDING 2 records that `realloc` is deliberately NOT overridden, so it falls to
/// `GlobalAlloc`'s provided implementation, which is defined in terms of `alloc` + `dealloc`. That is
/// an argument; this is the measurement. A `Vec` grown from empty reallocates several times, and
/// every one of those must appear.
///
/// It also pins the peak: during allocate-copy-free **both** buffers are live, so the high-water mark
/// exceeds the final capacity. An in-place `System.realloc` would not show that, which is the second
/// half of why the override was refused.
#[test]
fn a_growing_vec_cannot_slip_past_the_counters() {
    let (v, counts) = measure(|| {
        let mut v: Vec<u64> = Vec::new();
        for i in 0..4096u64 {
            v.push(i);
        }
        std::hint::black_box(v)
    });
    assert_eq!(v.len(), 4096);
    assert!(
        counts.allocs > 1,
        "a Vec grown from empty to 4096 elements reallocates repeatedly; every growth must be \
         counted, not just the first: {counts}"
    );
    assert!(
        counts.deallocs > 0,
        "each growth frees the block it grew out of, and that free must be counted too: {counts}"
    );
    let final_bytes = 4096u64 * 8;
    assert!(
        counts.peak_live_bytes > final_bytes,
        "during allocate-copy-free both buffers are live at once, so the peak must EXCEED the final \
         {final_bytes} bytes; a peak equal to it would mean growth happened in place and was not \
         being measured: {counts}"
    );
}

/// **THE THREAD PROPERTY, UNDER THE REAL SHIM.**
///
/// `tests/threads.rs` proves this against the engine, with a neighbour calling `record_alloc`. This
/// is the stronger version: the neighbour calls `malloc`, through the same `#[global_allocator]` this
/// thread's assertion reads. If the counters were process-global, the loop below would turn the
/// assertion red within microseconds.
///
/// The differential control matters as much as the assertion: the process counter is read before and
/// after and asserted to have MOVED, so "the neighbour really did allocate" is established rather
/// than hoped for. Without it the test would pass equally well if the thread had never started.
#[test]
fn a_neighbour_thread_allocating_on_the_real_heap_cannot_turn_this_threads_assertion_red() {
    let running = Arc::new(AtomicBool::new(false));
    let stop = Arc::new(AtomicBool::new(false));
    let done = Arc::new(AtomicU64::new(0));

    let neighbour = {
        let (running, stop, done) = (Arc::clone(&running), Arc::clone(&stop), Arc::clone(&done));
        std::thread::spawn(move || {
            running.store(true, Ordering::SeqCst);
            while !stop.load(Ordering::Relaxed) {
                let v: Vec<u8> = Vec::with_capacity(4096);
                std::hint::black_box(&v);
                drop(v);
                done.fetch_add(1, Ordering::Relaxed);
            }
        })
    };
    while !running.load(Ordering::SeqCst) {
        std::thread::yield_now();
    }
    // `running` flips on the neighbour's very first instruction, before it has allocated
    // anything. Waiting for it alone let the measurement window below start and finish inside
    // one scheduler quantum with the neighbour never once scheduled -- a fast machine passing
    // this test for having proven nothing, not for being immune. Wait for actual progress.
    while done.load(Ordering::Relaxed) == 0 {
        std::thread::yield_now();
    }

    let before = process_counts();
    let done_before = done.load(Ordering::Relaxed);
    // 200 assertions, each of which the neighbour has every opportunity to spoil. In release mode
    // this batch can run in well under a scheduler quantum, so one pass is not sufficient
    // evidence that the neighbour ever got a chance to interleave DURING it -- only that it did
    // at some point before or after. Repeat the batch until `done` has moved past `done_before`
    // WHILE we were asserting, bounded so a genuinely stalled neighbour still fails loudly rather
    // than spinning forever.
    let mut after = before;
    let mut interleaved = false;
    for _ in 0..10_000u32 {
        for i in 0..200u64 {
            let got = assert_no_alloc(|| std::hint::black_box(i) * 3);
            assert_eq!(got, i * 3);
        }
        after = process_counts();
        if done.load(Ordering::Relaxed) > done_before {
            interleaved = true;
            break;
        }
    }

    stop.store(true, Ordering::Relaxed);
    neighbour.join().expect("neighbour thread panicked");

    // THE CONTROL. Without these two the test above proves nothing at all.
    assert!(
        done.load(Ordering::Relaxed) > 0,
        "the neighbour must actually have allocated, or there was no noise to be immune to"
    );
    assert!(
        interleaved,
        "the neighbour never advanced `done` across 10,000 batches of 200 assertions each; the \
         scheduler never interleaved it with this thread's measurement window, so this run \
         proves nothing about immunity"
    );
    assert!(
        after.allocs > before.allocs,
        "the PROCESS counter must have moved while those assertions ran ({} -> {}); if it did \
         not, the neighbour's allocations never reached the shim and this test is vacuous",
        before.allocs,
        after.allocs
    );
}
