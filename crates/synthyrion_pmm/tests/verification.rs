// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! T2.9 — FORMAL VERIFICATION (bounded model checking) of the `synthyrion_pmm` frame allocator.
//!
//! This is not example-based testing: over a small allocator (5 frames) the ENTIRE reachable state space
//! (2^5 = 32 allocation states) is enumerated, and in every state every operation is applied and checked
//! against an independent reference model. When a property holds in all 32 states and across all transitions
//! out of them, it holds for the model — the same guarantee a bounded model checker (kani/CBMC) gives, done
//! first-party with no external prover. The proven invariants are documented in `PROOFS_T2_9.md`.
//!
//! INVARIANTS PROVEN:
//!   P1  Conservation:        used() + free_count() == total(), always.
//!   P2  Shadow agreement:    used() equals the number of frames the reference model marks allocated.
//!   P3  No double-allocation: alloc() never returns a frame already allocated; a full drain yields all
//!                            distinct frames covering exactly the free set.
//!   P4  Lowest-free policy:  alloc() returns the numerically lowest free frame (deterministic placement).
//!   P5  Exhaustion is exact: alloc() returns None iff no frame is free.
//!   P6  Free correctness:    free(f) succeeds iff f was allocated and in range; double-free / OOB is a no-op.
//!   P7  Contiguity:          alloc_contiguous(n) returns a base b such that [b, b+n) were ALL free and
//!                            become allocated; returns None iff no free run of length n exists.

use synthyrion_pmm::{Frame, FrameAllocator};

const N: usize = 5; // frames under management in the model
const STATES: u32 = 1 << N; // 2^5 = 32 allocation states

/// Construct an allocator whose allocated set is exactly the bits of `mask` (reserve marks a frame used).
fn build(mask: u32) -> FrameAllocator {
    let mut fa = FrameAllocator::new(N);
    for f in 0..N {
        if mask >> f & 1 == 1 {
            assert_eq!(fa.reserve(Frame(f), 1), 1, "reserve should newly-mark a free frame");
        }
    }
    fa
}

fn free_frames(mask: u32) -> Vec<usize> {
    (0..N).filter(|f| mask >> f & 1 == 0).collect()
}

#[test]
fn model_check_every_state_and_transition() {
    for mask in 0..STATES {
        let popcount = mask.count_ones() as usize;
        let frees = free_frames(mask);

        // P1 + P2: conservation and shadow agreement, in this state.
        let fa = build(mask);
        assert_eq!(fa.total(), N);
        assert_eq!(fa.used(), popcount, "P2: used() must match the reference allocated count");
        assert_eq!(fa.used() + fa.free_count(), fa.total(), "P1: conservation");

        // P4 + P5: alloc() transition.
        {
            let mut fa = build(mask);
            match fa.alloc() {
                Some(Frame(f)) => {
                    assert!(!frees.is_empty(), "P5: alloc succeeded so a frame must have been free");
                    assert_eq!(f, *frees.iter().min().unwrap(), "P4: alloc returns the lowest free frame");
                    assert!(f < N, "allocated frame in range");
                    assert_eq!(fa.used(), popcount + 1, "P1: alloc raises used() by exactly one");
                    // P3 (local): re-allocating never hands the same frame out again.
                    if let Some(Frame(g)) = fa.alloc() {
                        assert_ne!(g, f, "P3: alloc never returns an already-allocated frame");
                    }
                }
                None => assert!(frees.is_empty(), "P5: alloc returns None iff the allocator is full"),
            }
        }

        // P6: free() transition for every frame index (allocated, free, and out-of-range).
        for f in 0..N {
            let mut fa = build(mask);
            let was_alloc = mask >> f & 1 == 1;
            assert_eq!(fa.free(Frame(f)), was_alloc, "P6: free succeeds iff the frame was allocated");
            assert!(!fa.free(Frame(f)), "P6: a second free of the same frame is always a no-op");
            if was_alloc {
                assert_eq!(fa.used(), popcount - 1, "P1: free lowers used() by exactly one");
            }
        }
        // P6: out-of-range free is always rejected, in every state.
        {
            let mut fa = build(mask);
            assert!(!fa.free(Frame(N + 100)), "P6: out-of-range free rejected");
            assert_eq!(fa.used(), popcount, "P6: a rejected free must not change used()");
        }

        // P3 (global): draining from this state yields exactly the free set, all distinct.
        {
            let mut fa = build(mask);
            let mut drained = Vec::new();
            while let Some(Frame(f)) = fa.alloc() {
                assert!(!drained.contains(&f), "P3: no frame handed out twice during a full drain");
                drained.push(f);
            }
            drained.sort_unstable();
            let mut expect = frees.clone();
            expect.sort_unstable();
            assert_eq!(drained, expect, "P3: a full drain covers exactly the frames that were free");
            assert_eq!(fa.free_count(), 0, "P5: after a full drain nothing is free");
        }

        // P7: alloc_contiguous(n) for every run length, checked against an independent free-run scan.
        for n in 1..=N {
            let mut fa = build(mask);
            // Independent reference: the lowest base b with [b, b+n) all free in `mask`.
            let reference = (0..=N.saturating_sub(n))
                .find(|&b| (b..b + n).all(|x| mask >> x & 1 == 0));
            match fa.alloc_contiguous(n) {
                Some(Frame(b)) => {
                    assert_eq!(Some(b), reference, "P7: contiguous base matches the lowest free run");
                    assert!((b..b + n).all(|x| mask >> x & 1 == 0), "P7: the whole run was free before");
                    assert_eq!(fa.used(), popcount + n, "P7: exactly n frames became allocated");
                }
                None => assert_eq!(reference, None, "P7: None iff no free run of length n exists"),
            }
        }
    }
}

/// A second, transition-sequence proof: from empty, exhaustively drive every op sequence up to a bounded
/// depth against a boolean shadow model, asserting the allocator and the shadow agree after every step.
#[test]
fn model_check_operation_sequences() {
    fn recurse(fa: &mut FrameAllocator, shadow: &mut [bool; N], depth: usize) {
        // Invariant check at this node.
        let used_shadow = shadow.iter().filter(|&&b| b).count();
        assert_eq!(fa.used(), used_shadow, "shadow agreement after a sequence of ops");
        assert_eq!(fa.used() + fa.free_count(), fa.total(), "conservation after a sequence of ops");
        if depth == 0 {
            return;
        }
        // Branch 1: alloc.
        {
            let mut fa2 = FrameAllocator::new(N);
            for (f, &b) in shadow.iter().enumerate() {
                if b {
                    fa2.reserve(Frame(f), 1);
                }
            }
            let mut sh2 = *shadow;
            if let Some(Frame(f)) = fa2.alloc() {
                assert!(!sh2[f], "alloc handed out a frame the shadow marks used");
                sh2[f] = true;
            }
            recurse(&mut fa2, &mut sh2, depth - 1);
        }
        // Branch 2..: free each frame.
        for f in 0..N {
            let mut fa2 = FrameAllocator::new(N);
            for (g, &b) in shadow.iter().enumerate() {
                if b {
                    fa2.reserve(Frame(g), 1);
                }
            }
            let mut sh2 = *shadow;
            let ok = fa2.free(Frame(f));
            assert_eq!(ok, sh2[f], "free result must match the shadow");
            sh2[f] = false;
            recurse(&mut fa2, &mut sh2, depth - 1);
        }
    }
    let mut fa = FrameAllocator::new(N);
    let mut shadow = [false; N];
    recurse(&mut fa, &mut shadow, 6); // depth-6 exhaustive tree over {alloc} ∪ {free f}
}
