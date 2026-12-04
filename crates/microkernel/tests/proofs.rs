// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party bounded/exhaustive PROOFS of the microkernel's stride scheduler via `synthyrion_verify`.
//! Proportional-share fairness is the core promise of the best-effort tier, and the decision is pure integer
//! virtual-time math:
//!
//!   P1 STRIDE DECISION — over every small candidate configuration, stride_next returns the runnable candidate
//!      with the smallest pass (ties → lowest index), or None if nothing is runnable — checked against an
//!      independent minimum formulation.
//!   P2 STRIDE ADVANCE — pass advances by exactly STRIDE1/weight (weight clamped ≥ 1, saturating).
//!   P3 PROPORTIONAL-SHARE FAIRNESS — driving the real stride loop, tasks with weights 1:2:4 run in exactly
//!      that ratio over many rounds (a 2× weight runs twice as often). This is the emergent guarantee.

use synthyrion_verify::for_all_in;
use microkernel::{stride_advance, stride_next, STRIDE1};

/// Independent reference: among runnable candidates, the one minimizing (pass, index) lexicographically.
fn ref_stride_next(cands: &[(u64, u64, bool)]) -> Option<usize> {
    (0..cands.len()).filter(|&i| cands[i].2).min_by_key(|&i| (cands[i].0, i))
}

#[test]
fn proof_stride_next_selects_the_min_pass_runnable() {
    // 3 candidates: passes in {0,1,2} (3^3 = 27) × runnable bits (2^3 = 8) = 216 configurations.
    let v = for_all_in(0, 27 * 8 - 1, |i| {
        let passes = i % 27;
        let runs = i / 27;
        let cands = [
            (passes % 3, 1u64, runs & 1 == 1),
            (passes / 3 % 3, 1u64, runs >> 1 & 1 == 1),
            (passes / 9 % 3, 1u64, runs >> 2 & 1 == 1),
        ];
        stride_next(&cands) == ref_stride_next(&cands)
    });
    assert!(v.is_proven_nonvacuous(), "stride_next disagreed with the reference at {:?}", v.counterexample());
    assert_eq!(v.cases(), 216);

    // No runnable candidate -> None.
    assert_eq!(stride_next(&[(0, 1, false), (5, 2, false)]), None);
}

#[test]
fn proof_stride_advance_is_stride1_over_weight() {
    let v = for_all_in(1, 128, |weight| stride_advance(1000, weight) == 1000 + STRIDE1 / weight);
    assert!(v.is_proven_nonvacuous(), "stride_advance wrong at weight {:?}", v.counterexample());
    assert_eq!(v.cases(), 128);

    // Weight 0 clamps to 1 (a full stride), and the add saturates rather than wrapping.
    assert_eq!(stride_advance(0, 0), STRIDE1);
    assert_eq!(stride_advance(u64::MAX, 1), u64::MAX);
}

#[test]
fn proof_stride_scheduling_is_proportionally_fair() {
    // Three always-runnable tasks with weights 1:2:4. Drive the actual stride loop and count runs.
    let weights = [1u64, 2, 4];
    let mut passes = [0u64; 3];
    let mut runs = [0u64; 3];
    let rounds = 7000u64; // 7000 = 1000 * (1+2+4): a clean split at exact proportions
    for _ in 0..rounds {
        let cands = [
            (passes[0], weights[0], true),
            (passes[1], weights[1], true),
            (passes[2], weights[2], true),
        ];
        let pick = stride_next(&cands).unwrap();
        runs[pick] += 1;
        passes[pick] = stride_advance(passes[pick], weights[pick]);
    }
    let total: u64 = weights.iter().sum(); // 7
    for k in 0..3 {
        let expected = rounds * weights[k] / total;
        assert!(
            runs[k].abs_diff(expected) <= 1,
            "task {k} (weight {}) ran {} vs expected {} — not proportional",
            weights[k],
            runs[k],
            expected
        );
    }
    // And strictly ordered by weight: the 4× task ran more than the 2×, which ran more than the 1×.
    assert!(runs[2] > runs[1] && runs[1] > runs[0]);
}
