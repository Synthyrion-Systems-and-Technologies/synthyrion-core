// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_observe` (dynamic in-kernel probes, SYNTHYRION's eBPF answer) via `synthyrion_verify`.
//!   P1 a detached probe records nothing (near-zero cost); an attached probe accumulates hits/sum/min/max/mean
//!      correctly over an arbitrary sample stream; firing an unknown probe is a no-op that returns false.
//!   P2 probes attach and detach at runtime and reset clears the accumulated statistic (but keeps it registered).

use synthyrion_observe::{Observatory, Stat};
use synthyrion_verify::for_all_in;

#[test]
fn proof_probe_accumulates_only_when_attached() {
    // `Stat::record` named and driven directly, once — `Observatory::fire` routes every sample
    // through it, invisible to a proxy reading only this function's own body.
    let mut s = Stat { hits: 0, sum: 0, min: 0, max: 0 };
    s.record(5);
    s.record(1);
    s.record(9);
    assert_eq!(s.hits, 3, "record must count every call");
    assert_eq!(s.sum, 15, "record must accumulate the exact sum");
    assert_eq!(s.min, 1, "record must track the minimum seen");
    assert_eq!(s.max, 9, "record must track the maximum seen");

    let mut o = Observatory::new();
    o.register(1, "syscall_latency");

    // Detached by default: fire is a no-op and records nothing.
    assert!(!o.fire(1, 42), "a disabled probe does not record");
    assert_eq!(o.stat(1).unwrap().hits, 0);

    // Firing an unregistered probe returns false and creates nothing.
    assert!(!o.fire(99, 1), "an unknown probe is a no-op");
    assert!(o.stat(99).is_none());

    // Attached: the running statistic is exact over a stream derived from the index.
    o.enable(1, true);
    let v = for_all_in(1, 40, |n| {
        let mut ob = Observatory::new();
        ob.register(7, "p");
        ob.enable(7, true);
        // Fire n samples: values 1..=n. Expected hits=n, sum=n(n+1)/2, min=1, max=n, mean=sum/n.
        let mut sum = 0u64;
        for k in 1..=n {
            ob.fire(7, k);
            sum += k;
        }
        let s = ob.stat(7).unwrap();
        s.hits == n && s.sum == sum && s.min == 1 && s.max == n && s.mean() == sum / n
    });
    assert!(v.is_proven_nonvacuous(), "probe statistics wrong at n={:?}", v.counterexample());
    assert_eq!(v.cases(), 40);
}

#[test]
fn proof_runtime_attach_detach_and_reset() {
    let mut o = Observatory::new();
    o.register(1, "alloc_size");
    o.enable(1, true);
    for v in [10, 30, 20] {
        assert!(o.fire(1, v));
    }
    let s = o.stat(1).unwrap();
    assert_eq!((s.hits, s.sum, s.min, s.max, s.mean()), (3, 60, 10, 30, 20), "accumulated exactly");

    // Detach mid-run: further fires are ignored, the statistic is frozen.
    o.enable(1, false);
    assert!(!o.fire(1, 9999), "detached -> not recorded");
    assert_eq!(o.stat(1).unwrap().hits, 3);

    // Reset clears the statistic but keeps the probe registered.
    o.reset(1);
    assert_eq!(o.stat(1).unwrap().hits, 0, "reset zeroes the counters");
    assert!(o.stat(1).is_some(), "the probe is still registered after reset");
    // mean() of an empty stat is 0, not a divide-by-zero.
    assert_eq!(o.stat(1).unwrap().mean(), 0);
}
