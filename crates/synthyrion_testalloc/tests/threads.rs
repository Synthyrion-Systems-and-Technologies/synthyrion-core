// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! **THE THREAD PROPERTY — a counter that silently mixes threads is a measurement that cannot fail.**
//!
//! A `#[global_allocator]` is process-wide and `cargo test` runs `#[test]` functions concurrently. A
//! naive counting allocator — one `AtomicU64` bumped per allocation — therefore measures whatever every
//! *other* test happened to be doing. It fires for allocations that are not yours (the failure names
//! the wrong code) and, far worse, it passes for allocations that *are* yours whenever no neighbour was
//! busy. The second direction is the one that matters: it makes the measurement unreliable in the
//! passing direction, which is the only direction anyone trusts.
//!
//! This crate's answer is that every counter an assertion reads is thread-local. This file is the proof,
//! and it is built as a differential: a neighbouring thread allocates *hard* while the assertion runs,
//! and the assertion must stay green — **with the process counter asserted to have moved**, so that
//! "the neighbour was noisy" is established rather than hoped for. Without that control the test would
//! pass just as well if the neighbour thread had never started.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;

use synthyrion_testalloc::{
    assert_no_alloc, declare_installed, measure, process_counts, record_alloc, record_dealloc,
    thread_counts,
};

/// **The central thread proof.**
#[test]
fn a_noisy_neighbour_thread_cannot_turn_this_threads_assertion_red() {
    declare_installed();

    let running = Arc::new(AtomicBool::new(false));
    let stop = Arc::new(AtomicBool::new(false));
    let neighbour_allocs = Arc::new(AtomicU64::new(0));

    let neighbour = {
        let running = Arc::clone(&running);
        let stop = Arc::clone(&stop);
        let counted = Arc::clone(&neighbour_allocs);
        std::thread::spawn(move || {
            running.store(true, Ordering::SeqCst);
            while !stop.load(Ordering::Relaxed) {
                // Hammering the SAME engine the assertion below reads. If the counters were
                // process-global rather than thread-local, this loop would turn that assertion red
                // within microseconds.
                record_alloc(4096);
                record_dealloc(4096);
                counted.fetch_add(1, Ordering::Relaxed);
            }
        })
    };

    // Do not start measuring until the neighbour is genuinely running, or the "noise" might all land
    // after the scope closed.
    while !running.load(Ordering::SeqCst) {
        std::hint::spin_loop();
    }
    let process_before = process_counts().allocs;
    while neighbour_allocs.load(Ordering::Relaxed) < 1000 {
        std::hint::spin_loop();
    }

    // THE PROPERTY — many assertions, all green, while the neighbour allocates continuously.
    for _ in 0..200 {
        assert_no_alloc(|| {
            let mut acc = 0u64;
            for i in 0..100u64 {
                acc = acc.wrapping_add(i);
            }
            std::hint::black_box(acc);
        });
    }

    let process_after = process_counts().allocs;
    stop.store(true, Ordering::SeqCst);
    neighbour.join().expect("the neighbour thread finished");

    // THE CONTROL — the neighbour really was allocating throughout. Without this, every green above is
    // satisfied by a thread that never started, and the test proves nothing at all.
    assert!(
        neighbour_allocs.load(Ordering::Relaxed) >= 1000,
        "the neighbour thread barely ran, so its silence — not the thread-local design — is what kept \
         the assertions green"
    );
    assert!(
        process_after > process_before,
        "the PROCESS-WIDE counter did not move across 200 assertions while another thread allocated \
         in a hard loop ({process_before} -> {process_after}) — the noise was not real, so the \
         isolation was never tested"
    );
}

/// Two threads measuring at once each see only their own work.
#[test]
fn each_thread_measures_itself_and_only_itself() {
    declare_installed();

    let handles: Vec<_> = [(3u64, 100usize), (7, 1000), (11, 10)]
        .into_iter()
        .map(|(n, size)| {
            std::thread::spawn(move || {
                let (_, counts) = measure(|| {
                    for _ in 0..n {
                        record_alloc(size);
                    }
                });
                (n, size as u64, counts)
            })
        })
        .collect();

    for h in handles {
        let (n, size, counts) = h.join().expect("thread finished");
        assert_eq!(counts.allocs, n, "a thread saw {} allocations instead of its own {n}", counts.allocs);
        assert_eq!(counts.bytes_allocated, n * size);
        assert_eq!(counts.peak_live_bytes, n * size);
    }
}

/// A fresh thread starts from zero. Cumulative thread counters would otherwise carry the harness's own
/// startup work into the first measurement on that thread.
#[test]
fn a_new_thread_starts_with_empty_counters() {
    declare_installed();

    // Make this thread's counters visibly non-zero first, so "the child is at zero" is a fact about the
    // child rather than about a process that has not allocated yet.
    record_alloc(123_456);
    assert!(thread_counts().allocs > 0, "this thread has recorded something");

    let child = std::thread::spawn(thread_counts).join().expect("thread finished");
    assert_eq!(child.allocs, 0, "a new thread inherited allocation counts from its parent");
    assert_eq!(child.bytes_allocated, 0);
    assert_eq!(child.peak_live_bytes, 0);
}

/// The blind spot from the crate docs, asserted rather than merely written down.
///
/// A scope that spawns a thread does **not** see that thread's allocations — the unavoidable other side
/// of the isolation proved above. Pinning it in a test means the day someone changes the counters to be
/// process-wide, this test goes red and names the trade-off they just reversed.
#[test]
fn allocations_on_a_spawned_thread_are_invisible_to_the_spawning_scope_as_documented() {
    declare_installed();

    let process_before = process_counts().allocs;

    let (_, counts) = measure(|| {
        std::thread::spawn(|| {
            for _ in 0..50 {
                record_alloc(1024);
            }
        })
        .join()
        .expect("child finished");
    });

    assert_eq!(
        counts.allocs, 0,
        "the spawning scope counted the child thread's allocations — the counters are no longer \
         thread-local, and every concurrent test in this workspace is now measuring its neighbours"
    );

    // THE CONTROL — the child's 50 allocations really happened and really were recorded, just not
    // where this scope can see them. Without this, `counts.allocs == 0` is satisfied by a child that
    // never ran.
    assert!(
        process_counts().allocs >= process_before + 50,
        "the child thread's allocations never reached the process counter either, so this test did \
         not exercise the blind spot it claims to pin"
    );
}
