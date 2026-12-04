// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! **AN UNINSTALLED PROCESS REPORTS "DID NOT RUN", NEVER "ZERO ALLOCATIONS".**
//!
//! This is the honesty guard, and it needs a whole test binary to itself.
//!
//! The hazard: the counters are fed by a shim. With no shim, every counter reads zero — and zero is
//! precisely what a *passing* `assert_no_alloc` looks like. A crate that forgot to install the shim
//! would therefore prove that every path in the program is allocation-free, and the more it forgot the
//! greener it would get. That is this project's recurring defect class exactly: a measurement whose
//! failing case is indistinguishable from its passing one.
//!
//! **Nothing in this file calls `declare_installed`, and nothing may.** `INSTALLED` is a process-global
//! `AtomicBool`; each `tests/*.rs` compiles to its own binary and therefore its own process and its own
//! statics, which is the only way to observe the uninstalled state at all. A single `declare_installed`
//! anywhere in this file would silently disarm every assertion below — so the last test in the file
//! asserts, at the end, that the process is *still* uninstalled.

use std::panic::{catch_unwind, AssertUnwindSafe};

use synthyrion_testalloc::{
    assert_max_allocs, assert_max_bytes, assert_max_peak_bytes, assert_no_alloc, is_installed, measure,
    record_alloc, NOT_INSTALLED,
};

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

/// The guard exists at all.
#[test]
fn an_uninstalled_process_refuses_to_certify_a_non_allocating_path() {
    assert!(!is_installed(), "this binary must never install anything");

    let message = red(|| {
        assert_no_alloc(|| std::hint::black_box(1 + 1));
    })
    .expect("assert_no_alloc must REFUSE in an uninstalled process rather than pass on zeros");

    assert_eq!(message, NOT_INSTALLED, "the refusal must be the not-installed one, exactly");
}

/// **The sharp half.** A block that genuinely allocates and a block that genuinely does not must reach
/// the *same* verdict here — DID NOT RUN — because an uninstalled process cannot tell them apart and
/// must not pretend it can.
///
/// If the allocating block came back green while the non-allocating one came back red, or vice versa,
/// the crate would be leaking a real measurement out of a process where no measurement exists.
#[test]
fn allocating_and_not_allocating_are_the_same_verdict_when_nothing_is_counting() {
    assert!(!is_installed());

    let quiet = red(|| {
        assert_no_alloc(|| std::hint::black_box(1 + 1));
    });
    let noisy = red(|| {
        assert_no_alloc(|| {
            record_alloc(4096);
            std::hint::black_box(1 + 1);
        })
    });

    assert_eq!(quiet.as_deref(), Some(NOT_INSTALLED));
    assert_eq!(noisy.as_deref(), Some(NOT_INSTALLED));
    assert_eq!(
        quiet, noisy,
        "an uninstalled process distinguished an allocating block from a quiet one — it is reporting \
         a measurement it does not have"
    );
}

/// Every public entry point is guarded, not just the headline one. A single unguarded function is a
/// door around the whole argument.
#[test]
fn every_scoped_entry_point_refuses_the_same_way() {
    assert!(!is_installed());

    let outcomes = [
        red(|| {
            let _ = measure(|| ());
        }),
        red(|| assert_no_alloc(|| ())),
        red(|| assert_max_allocs(5, || ())),
        red(|| assert_max_bytes(5, || ())),
        red(|| assert_max_peak_bytes(5, || ())),
    ];

    for (i, o) in outcomes.iter().enumerate() {
        assert_eq!(
            o.as_deref(),
            Some(NOT_INSTALLED),
            "entry point {i} did not refuse in an uninstalled process"
        );
    }
}

/// Recording still works while uninstalled — the counters are live, it is the *certification* that is
/// withheld. Stated because it is the non-obvious half: the guard is about what may be concluded, not
/// about whether the machinery runs.
#[test]
fn the_counters_still_move_while_uninstalled_it_is_the_conclusion_that_is_withheld() {
    assert!(!is_installed());

    let before = synthyrion_testalloc::thread_counts();
    record_alloc(777);
    let after = synthyrion_testalloc::thread_counts();

    assert_eq!(after.allocs, before.allocs + 1, "recording is unaffected by installation state");
    assert_eq!(after.bytes_allocated, before.bytes_allocated + 777);
}

/// **The tripwire.** If any test in this binary ever gains a `declare_installed` call, every assertion
/// in this file silently becomes vacuous. Every test above therefore opens by asserting
/// `!is_installed()`, and this one exists to say so out loud in a test whose *only* job is that.
///
/// Test order is not guaranteed and `cargo test` runs these concurrently, so this is a tripwire and not
/// a proof of ordering — the per-test assertions are what make the coverage complete.
#[test]
fn zz_this_binary_never_installs_anything() {
    assert!(
        !is_installed(),
        "something in this test binary called declare_installed — every not-installed assertion in \
         this file is now vacuous"
    );
}
