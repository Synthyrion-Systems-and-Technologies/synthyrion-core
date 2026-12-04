// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! **PROVING THE MEASUREMENT CAN FAIL.**
//!
//! The whole value of this crate is that `assert_no_alloc` goes RED when the block allocates. A test
//! suite that only ever shows it green has established nothing — a function whose body is `()` passes
//! every one of those tests. So each assertion here is a **pair**: the same scope with the allocation
//! and without it, one red and one green, differing in exactly one line.
//!
//! The panics are caught and their messages asserted, rather than left to `#[should_panic]`. Two
//! reasons. First, `#[should_panic(expected = "...")]` matches a substring, so a test that panics for a
//! completely different reason — a bounds error, a lock poisoning, the not-installed guard — passes as
//! long as the message happens to contain the fragment. Second, catching the panic lets a single test
//! hold both halves of the pair, so the red and the green are visibly the same code.
//!
//! This binary drives the engine directly through [`record_alloc`], which is exactly what the
//! `GlobalAlloc` shim does for real allocations. See `tests/not_installed.rs` for the other half of the
//! honesty argument, and the crate docs for why the shim itself is not in this crate.

use std::panic::{catch_unwind, AssertUnwindSafe};

use synthyrion_testalloc::{
    assert_max_allocs, assert_max_bytes, assert_max_peak_bytes, assert_no_alloc, declare_installed,
    measure, record_alloc, record_dealloc, Counts,
};

/// Run `f`, returning its panic message if it panicked, or `None` if it did not.
///
/// The default panic hook is silenced for the duration so a deliberately-red probe does not print a
/// backtrace that looks like a real failure in the test log.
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

/// Every test in this binary needs the engine live. Idempotent, so calling it per test is fine.
fn installed() {
    declare_installed();
}

// ── THE CENTRAL PROOF ────────────────────────────────────────────────────────────────────────────

/// **The measurement can fail.** Same scope, one line different, opposite verdicts.
#[test]
fn a_scope_that_allocates_goes_red_and_the_identical_scope_without_it_goes_green() {
    installed();

    // GREEN — the block does arithmetic and nothing else.
    let green = red(|| {
        assert_no_alloc(|| {
            let mut acc = 0u64;
            for i in 0..1000u64 {
                acc = acc.wrapping_add(i);
            }
            std::hint::black_box(acc);
        });
    });
    assert_eq!(green, None, "a scope that allocates nothing must pass; instead: {green:?}");

    // RED — the identical block, plus one allocation. If this returns `None`, `assert_no_alloc` is a
    // measurement that cannot fail and every green above is worthless.
    let message = red(|| {
        assert_no_alloc(|| {
            let mut acc = 0u64;
            for i in 0..1000u64 {
                acc = acc.wrapping_add(i);
            }
            record_alloc(48); // <-- THE ONLY DIFFERENCE
            std::hint::black_box(acc);
        });
    })
    .expect("an allocation inside assert_no_alloc MUST panic — the measurement cannot fail otherwise");

    // ...and the failure has to be actionable, which means naming the bound and what was seen.
    assert!(
        message.contains("ALLOCATION BOUND EXCEEDED"),
        "the panic is not the allocation bound's: {message}"
    );
    assert!(message.contains("observed 1"), "the message does not say how many were observed: {message}");
    assert!(message.contains("48 B"), "the message does not say how many bytes: {message}");
}

/// The bound is a bound, not a suggestion: `max` passes, `max + 1` does not.
#[test]
fn the_boundary_of_assert_max_allocs_is_exactly_where_it_says_it_is() {
    installed();

    // Exactly at the bound — green.
    let at = red(|| {
        assert_max_allocs(3, || {
            record_alloc(8);
            record_alloc(8);
            record_alloc(8);
        });
    });
    assert_eq!(at, None, "three allocations under a bound of three must pass: {at:?}");

    // One over — red.
    let over = red(|| {
        assert_max_allocs(3, || {
            record_alloc(8);
            record_alloc(8);
            record_alloc(8);
            record_alloc(8);
        });
    })
    .expect("four allocations under a bound of three must fail");
    assert!(over.contains("at most 3 allocation(s)"), "{over}");
    assert!(over.contains("observed 4"), "{over}");
}

// ── the counts themselves ────────────────────────────────────────────────────────────────────────

#[test]
fn the_counts_are_exact_rather_than_approximate() {
    installed();

    let (value, counts) = measure(|| {
        record_alloc(100);
        record_alloc(250);
        record_dealloc(100);
        "returned"
    });

    assert_eq!(value, "returned", "the scope must hand back the closure's value untouched");
    assert_eq!(
        counts,
        Counts {
            allocs: 2,
            deallocs: 1,
            bytes_allocated: 350,
            bytes_deallocated: 100,
            peak_live_bytes: 350,
        }
    );
    assert!(!counts.is_allocation_free());
}

/// Peak is a high-water mark, not a total — the distinction a streaming path lives or dies by.
#[test]
fn peak_live_bytes_is_the_high_water_mark_and_not_the_sum() {
    installed();

    // Ten allocations of 1000 bytes each, every one freed before the next: 10,000 bytes allocated in
    // total, but never more than 1,000 live at once.
    let (_, streaming) = measure(|| {
        for _ in 0..10 {
            record_alloc(1000);
            record_dealloc(1000);
        }
    });
    assert_eq!(streaming.bytes_allocated, 10_000, "the total is the total");
    assert_eq!(streaming.peak_live_bytes, 1000, "but only one buffer was ever live");

    // The same total, held all at once. Identical `bytes_allocated`, five times the peak — which is
    // exactly the regression `assert_max_peak_bytes` exists to catch and `assert_max_bytes` cannot.
    let (_, hoarding) = measure(|| {
        for _ in 0..10 {
            record_alloc(1000);
        }
        for _ in 0..10 {
            record_dealloc(1000);
        }
    });
    assert_eq!(hoarding.bytes_allocated, streaming.bytes_allocated, "the totals are indistinguishable");
    assert_eq!(hoarding.peak_live_bytes, 10_000, "...and the peaks are not");

    // And the assertion built on it separates them, in both directions.
    assert_eq!(red(|| assert_max_peak_bytes(1500, || { for _ in 0..10 { record_alloc(1000); record_dealloc(1000); } })), None);
    assert!(
        red(|| assert_max_peak_bytes(1500, || { for _ in 0..10 { record_alloc(1000); } })).is_some(),
        "holding 10 KB at once must breach a 1.5 KB peak bound"
    );
}

/// Bytes and counts are separate bounds because they catch opposite regressions.
#[test]
fn the_byte_bound_and_the_count_bound_catch_different_things() {
    installed();

    // Many small allocations: fine by bytes, terrible by count.
    let many_small = || {
        for _ in 0..100 {
            record_alloc(16);
        }
    };
    assert_eq!(red(|| assert_max_bytes(4096, many_small)), None, "1,600 bytes is under a 4 KB bound");
    assert!(
        red(|| assert_max_allocs(10, many_small)).is_some(),
        "...and 100 allocations is over a bound of 10"
    );

    // One large allocation: fine by count, terrible by bytes.
    let one_large = || record_alloc(1_000_000);
    assert_eq!(red(|| assert_max_allocs(10, one_large)), None, "one allocation is under a bound of 10");
    assert!(
        red(|| assert_max_bytes(4096, one_large)).is_some(),
        "...and a megabyte is over a 4 KB bound"
    );
}

// ── nesting ──────────────────────────────────────────────────────────────────────────────────────

/// A nested scope must not reset its parent. Zeroing the counters would have been simpler and would
/// make the outer scope report zero for a body that allocated plenty.
#[test]
fn an_inner_scope_neither_loses_nor_pollutes_the_outer_one() {
    installed();

    let (inner_counts, outer) = measure(|| {
        record_alloc(10); // outer only, before the inner scope

        let (_, inner) = measure(|| {
            record_alloc(20);
            record_alloc(30);
        });

        record_alloc(40); // outer only, after
        inner
    });

    assert_eq!(inner_counts.allocs, 2, "the inner scope sees only its own two allocations");
    assert_eq!(inner_counts.bytes_allocated, 50);

    assert_eq!(outer.allocs, 4, "the outer scope sees all four, the inner scope's included");
    assert_eq!(outer.bytes_allocated, 100);
}

/// An inner peak must not permanently lower the outer scope's high-water mark.
#[test]
fn an_inner_scope_restores_the_outer_high_water_mark() {
    installed();

    let (_, outer) = measure(|| {
        record_alloc(5000); // outer peak: 5,000 live

        // A nested scope whose own peak is much smaller. If the inner scope left the mark rebased at
        // its own level, the outer peak would come back as 5,000 - already-live rather than 5,000.
        let (_, inner) = measure(|| {
            record_alloc(100);
            record_dealloc(100);
        });
        assert_eq!(inner.peak_live_bytes, 100, "the inner scope measures from its own entry point");
    });

    assert_eq!(outer.peak_live_bytes, 5100, "the outer high-water mark survived the nested scope");
}

/// An inner `assert_no_alloc` behaves identically whether or not an outer scope is open.
#[test]
fn an_assertion_reads_the_same_inside_a_scope_as_outside_one() {
    installed();

    let bare = red(|| assert_no_alloc(|| record_alloc(1)));
    let nested = red(|| {
        measure(|| {
            record_alloc(999); // outer noise the inner assertion must not see
            assert_no_alloc(|| record_alloc(1));
        });
    });

    assert!(bare.is_some(), "the bare assertion must be red");
    assert!(nested.is_some(), "the nested assertion must be red for the same reason");

    // And the green direction: the outer scope's own allocation must not turn an inner
    // `assert_no_alloc` red, or every assertion inside a measured region would be unusable.
    let nested_green = red(|| {
        measure(|| {
            record_alloc(999);
            assert_no_alloc(|| std::hint::black_box(1 + 1));
        });
    });
    assert_eq!(nested_green, None, "the outer scope's allocation leaked into the inner assertion");
}

// ── the arithmetic edges ─────────────────────────────────────────────────────────────────────────

/// Memory allocated on one thread can be freed on another, so a thread's live figure can go negative.
/// Saturating at zero is the honest floor; wrapping would produce a live figure near `u64::MAX`.
#[test]
fn freeing_more_than_this_thread_allocated_saturates_rather_than_wrapping() {
    installed();

    let (_, counts) = measure(|| {
        record_dealloc(1_000_000); // as if freeing a buffer another thread allocated
        record_alloc(64);
    });

    assert_eq!(counts.deallocs, 1);
    assert_eq!(counts.bytes_deallocated, 1_000_000);
    assert_eq!(counts.allocs, 1);
    // The peak is the 64 bytes, not something astronomically close to u64::MAX.
    assert_eq!(counts.peak_live_bytes, 64, "the live figure saturated at zero rather than wrapping");
}

/// A scope that does nothing measures nothing — the floor case, asserted so a future change that adds
/// bookkeeping allocations of its own is caught.
#[test]
fn an_empty_scope_measures_exactly_zero() {
    installed();
    let (_, counts) = measure(|| {});
    assert_eq!(counts, Counts::default());
    assert!(counts.is_allocation_free());
}
