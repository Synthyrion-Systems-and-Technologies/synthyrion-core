// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 4 — first-party PROOFS of `synthyrion_blockio` via the `synthyrion_verify` engine.
//!
//! WHAT CHANGED AND WHY (2026-08-05). The previous file carried the TIER-4 banner "PROOFS of
//! `synthyrion_blockio` ... via `synthyrion_verify`" and never called the engine, so the census counted the
//! crate as proven on the strength of the sentence. What it held were three anecdotes on
//! hand-picked sectors (300/10/150, then 0/4/8, then 300/100/200). A block scheduler decides which
//! sectors reach the disk; the properties that matter are about ALL orderings and ALL adjacency
//! patterns, and three fixed triples say nothing about the rest.
//!
//! Every proof is engine-driven and pins `Verdict::Proven{cases}` so a vacuous proof (`cases: 0`)
//! cannot pass silently. The oracles are computed by the TEST from what it SUBMITTED — never read
//! back out of the queue's own accessors, which would let the component grade its own homework.
//!
//!   P1  SECTOR CONSERVATION — the property a merging scheduler must never break. Over a closed
//!       grid of adjacency patterns, the multiset of sectors covered after `merge_adjacent()` is
//!       EXACTLY the multiset submitted: no sector invented, none dropped, none duplicated. A merge
//!       bug that silently widens or loses a transfer is data loss on a real disk.
//!   P2  NOOP IS STRICT FIFO over every permutation of submission order (all 120 permutations of
//!       5 requests), not one hand-chosen ordering.
//!   P3  THE ELEVATOR IS MONOTONE: dispatched sectors ascend, over every permutation. Proven
//!       against the test's own sorted expectation.
//!   P4  DISPATCH LOSES NOTHING: draining the queue returns exactly the submitted sector coverage
//!       under BOTH schedulers, over every permutation — the conservation claim end to end.
//!   P5  MERGE REFUSES when it must: a closed enumeration over the three `can_merge` conditions
//!       (op differs / not contiguous / buffer run broken) proves each one ALONE blocks the merge.
//!       This is the negative half — a merge that ignores any condition corrupts a transfer.
//!   P6  IDEMPOTENCE AND EMPTINESS: merging twice absorbs nothing the second time, and empty/single
//!       queues absorb nothing and invent nothing.
//!
//! REACHABILITY (`synthyrion_reach` discipline, audited BEFORE writing). `synthyrion_reach` lists
//! `crates/synthyrion_blockio/src/lib.rs:152 — RequestQueue::next: idx derived via <expr> from
//! ["self.queue"], then used as a map key` among its 69 prime candidates. Triaged here: the derived
//! index is an INTERNAL position into the queue the caller filled, chosen by the scheduler's own
//! min-by-sector scan and immediately consumed by `remove` — it is not an attacker-supplied key
//! into shared state, so it is NOT the Defect-4 shape. What it does need is proof that the derived
//! index is always the RIGHT one, which is exactly what P3 and P4 establish over every permutation.
//! Both `Scheduler` variants and all three `can_merge` conditions are reachable through the public
//! API and each is exercised below.

use synthyrion_blockio::{BlockOp, BlockRequest, RequestQueue, Scheduler};
use synthyrion_verify::{for_all, Verdict as V};

fn rq(id: u64, sector: u64, count: u32, buf: u32) -> BlockRequest {
    BlockRequest { id, sector, count, op: BlockOp::Read, buf }
}

/// Every sector covered by a request, as the TEST understands coverage.
fn covered(r: &BlockRequest) -> Vec<u64> {
    (r.sector..r.sector + r.count as u64).collect()
}

/// The sorted multiset of sectors covered by a set of requests. This is the test's own ledger.
fn coverage(rs: &[BlockRequest]) -> Vec<u64> {
    let mut v: Vec<u64> = rs.iter().flat_map(covered).collect();
    v.sort_unstable();
    v
}

/// All permutations of `items` (n! of them) — a CLOSED enumeration of submission orders.
fn permutations<T: Clone>(items: &[T]) -> Vec<Vec<T>> {
    if items.len() <= 1 {
        return vec![items.to_vec()];
    }
    let mut out = Vec::new();
    for i in 0..items.len() {
        let mut rest = items.to_vec();
        let head = rest.remove(i);
        for mut p in permutations(&rest) {
            p.insert(0, head.clone());
            out.push(p);
        }
    }
    out
}

/// A batch of 5 requests built from a 4-bit adjacency pattern: bit k set means request k+1 begins
/// exactly where request k ends AND continues its buffer run (so it is mergeable); bit clear means
/// it starts at a far sector (so it is not).
///
/// This is a CLOSED grid over adjacency: all 16 patterns, from "nothing merges" to "everything
/// merges into one".
fn batch(pattern: u32) -> Vec<BlockRequest> {
    let mut rs = vec![rq(1, 0, 4, 0)];
    for k in 0..4u32 {
        let prev = *rs.last().unwrap();
        let (sector, buf) = if (pattern >> k) & 1 == 1 {
            (prev.end(), prev.buf.wrapping_add(prev.count)) // contiguous in BOTH sector and buffer
        } else {
            (prev.end() + 1_000 + k as u64 * 50, 900 + k * 10) // deliberately disjoint
        };
        rs.push(rq(2 + k as u64, sector, 4, buf));
    }
    rs
}

// ------------------------------------------------------------------------------- P1 ----

/// P1 — SECTOR CONSERVATION across `merge_adjacent`, over all 16 adjacency patterns.
///
/// Merging is only sound if it changes the SHAPE of the transfers without changing which sectors
/// they cover. This compares the coverage multiset before and after — so a merge that widens a
/// request past its neighbour (writing sectors nobody asked for) or drops one (losing a write) is
/// refuted by the pattern that breaks it.
#[test]
fn proof_merging_conserves_the_exact_sector_coverage() {
    let patterns: Vec<u32> = (0..16).collect();
    let v = for_all(patterns.iter(), |&&pattern| {
        let submitted = batch(pattern);
        let expected = coverage(&submitted);

        let mut q = RequestQueue::new(Scheduler::Elevator);
        for r in &submitted {
            q.submit(*r);
        }
        let before = q.pending();
        let absorbed = q.merge_adjacent();

        // Drain and total up what the queue now says it will transfer.
        let mut after: Vec<BlockRequest> = Vec::new();
        while let Some(r) = q.next() {
            after.push(r);
        }
        // Coverage identical, and the absorbed count is exactly the drop in request count.
        coverage(&after) == expected && absorbed == before - after.len()
    });
    assert_eq!(v, V::Proven { cases: 16 }, "merging must never invent, drop or duplicate a sector");

    // The fully-mergeable pattern really does collapse to ONE request — otherwise P1 could pass
    // vacuously on a queue that never merges anything at all.
    let mut q = RequestQueue::new(Scheduler::Elevator);
    for r in &batch(0b1111) {
        q.submit(*r);
    }
    assert_eq!(q.merge_adjacent(), 4, "five fully contiguous requests must collapse to one");
    assert_eq!(q.pending(), 1);
    let only = q.next().unwrap();
    assert_eq!((only.id, only.sector, only.count), (1, 0, 20), "the survivor keeps the low id and spans all 20 sectors");

    // And the fully-disjoint pattern merges NOTHING — the complement, so the test can tell the
    // difference between "merged correctly" and "never merges".
    let mut d = RequestQueue::new(Scheduler::Elevator);
    for r in &batch(0b0000) {
        d.submit(*r);
    }
    assert_eq!(d.merge_adjacent(), 0, "disjoint requests must never be coalesced");
    assert_eq!(d.pending(), 5);
}

// ------------------------------------------------------------------------------- P2 ----

/// P2 — Noop is strict FIFO over EVERY submission order, not one.
#[test]
fn proof_noop_is_strict_fifo_over_every_permutation() {
    // Deliberately disjoint sectors so no merging could ever be involved.
    let base: Vec<BlockRequest> =
        (0..5u64).map(|i| rq(i + 1, 1_000 * (i + 1), 2, (i as u32 + 1) * 100)).collect();
    let perms = permutations(&base);
    assert_eq!(perms.len(), 120, "all 5! submission orders");

    let v = for_all(perms.iter(), |perm: &&Vec<BlockRequest>| {
        let mut q = RequestQueue::new(Scheduler::Noop);
        for r in perm.iter() {
            q.submit(*r);
        }
        // FIFO means: dispatched ids equal the submitted ids in the SAME order.
        let expected: Vec<u64> = perm.iter().map(|r| r.id).collect();
        let mut got = Vec::new();
        while let Some(r) = q.next() {
            got.push(r.id);
        }
        got == expected
    });
    assert_eq!(v, V::Proven { cases: 120 }, "Noop must dispatch in submission order for every permutation");
}

// ------------------------------------------------------------------------------- P3 ----

/// P3 — the elevator dispatches in ascending sector order, over EVERY submission order.
///
/// The seek-minimizing claim. A single hand-ordered triple (the old test) cannot distinguish a real
/// sort from a lucky arrangement.
#[test]
fn proof_the_elevator_ascends_for_every_permutation() {
    let base: Vec<BlockRequest> =
        (0..5u64).map(|i| rq(i + 1, 1_000 * (i + 1), 2, (i as u32 + 1) * 100)).collect();
    let perms = permutations(&base);
    let expected: Vec<u64> = {
        let mut s: Vec<u64> = base.iter().map(|r| r.sector).collect();
        s.sort_unstable();
        s
    };

    let v = for_all(perms.iter(), |perm: &&Vec<BlockRequest>| {
        let mut q = RequestQueue::new(Scheduler::Elevator);
        for r in perm.iter() {
            q.submit(*r);
        }
        let mut got = Vec::new();
        while let Some(r) = q.next() {
            got.push(r.sector);
        }
        // Ascending, and exactly the sectors submitted — both halves, since a queue that dropped
        // requests would also be trivially "ascending".
        got == expected && got.windows(2).all(|w| w[0] < w[1])
    });
    assert_eq!(v, V::Proven { cases: 120 }, "the elevator must serve ascending sectors from any submission order");
}

// ------------------------------------------------------------------------------- P4 ----

/// P4 — DISPATCH LOSES NOTHING, under either scheduler, from any order.
///
/// End-to-end conservation: whatever the policy and whatever the arrival order, the sectors that
/// come out are exactly the sectors that went in.
#[test]
fn proof_draining_the_queue_conserves_coverage_under_both_schedulers() {
    let base: Vec<BlockRequest> = (0..4u64).map(|i| rq(i + 1, 500 * (i + 1), 3, (i as u32 + 1) * 100)).collect();
    let perms = permutations(&base);
    let expected = coverage(&base);
    let cases: Vec<(Scheduler, Vec<BlockRequest>)> = perms
        .iter()
        .flat_map(|p| [(Scheduler::Noop, p.clone()), (Scheduler::Elevator, p.clone())])
        .collect();
    let n = cases.len() as u64;
    assert_eq!(n, 48, "4! orders x 2 schedulers");

    let v = for_all(cases.iter(), |(sched, perm)| {
        let mut q = RequestQueue::new(*sched);
        for r in perm.iter() {
            q.submit(*r);
        }
        let mut out = Vec::new();
        while let Some(r) = q.next() {
            out.push(r);
        }
        coverage(&out) == expected && q.pending() == 0
    });
    assert_eq!(v, V::Proven { cases: n }, "no scheduler may lose or invent a sector while draining");
}

// ------------------------------------------------------------------------------- P5 ----

/// P5 — THE NEGATIVE HALF: merge REFUSES when any single precondition fails.
///
/// `can_merge` requires all three of: same op, `a.end() == b.sector`, and a continuous buffer run
/// (`a.buf + a.count == b.buf`). Each is enumerated here ALONE — the other two satisfied — so a
/// condition quietly dropped from the predicate is refuted by its own case. A merge that ignores
/// the op would fold a read into a write; one that ignores the buffer run would DMA into the wrong
/// memory. Neither is visible to a test that only checks the happy path.
#[test]
fn proof_each_merge_precondition_alone_blocks_the_merge() {
    // (name, second request) — the first is always rq(1, 0, 4, 0), whose end() is 4 and buf run 0+4=4.
    let cases: Vec<(&str, BlockRequest)> = vec![
        ("contiguous and same op and buffer run -> MERGES", rq(2, 4, 4, 4)),
        ("op differs", BlockRequest { id: 2, sector: 4, count: 4, op: BlockOp::Write, buf: 4 }),
        ("not contiguous (gap of one sector)", rq(2, 5, 4, 4)),
        ("not contiguous (overlaps backwards)", rq(2, 3, 4, 4)),
        ("buffer run broken", rq(2, 4, 4, 99)),
    ];
    let n = cases.len() as u64;

    let v = for_all(cases.iter(), |(name, second)| {
        let mut q = RequestQueue::new(Scheduler::Elevator);
        q.submit(rq(1, 0, 4, 0));
        q.submit(*second);
        let absorbed = q.merge_adjacent();
        // Only the first case may merge; every other must be refused.
        let should_merge = name.contains("MERGES");
        if should_merge {
            absorbed == 1 && q.pending() == 1
        } else {
            absorbed == 0 && q.pending() == 2
        }
    });
    assert_eq!(v, V::Proven { cases: n }, "every merge precondition must be load-bearing on its own");

    // Coverage is conserved in the refusing cases too — refusing to merge must not drop a request.
    for (_, second) in cases.iter().skip(1) {
        let submitted = [rq(1, 0, 4, 0), *second];
        let mut q = RequestQueue::new(Scheduler::Elevator);
        for r in &submitted {
            q.submit(*r);
        }
        q.merge_adjacent();
        let mut out = Vec::new();
        while let Some(r) = q.next() {
            out.push(r);
        }
        assert_eq!(coverage(&out), coverage(&submitted), "a refused merge must still transfer every sector");
    }
}

// ------------------------------------------------------------------------------- P6 ----

/// P6 — idempotence, and the empty/single edge cases that invent nothing.
#[test]
fn proof_merging_is_idempotent_and_trivial_queues_absorb_nothing() {
    let patterns: Vec<u32> = (0..16).collect();
    let v = for_all(patterns.iter(), |&&pattern| {
        let mut q = RequestQueue::new(Scheduler::Elevator);
        for r in &batch(pattern) {
            q.submit(*r);
        }
        q.merge_adjacent();
        let settled = q.pending();
        // A second pass has nothing left to do — the first reached a fixed point.
        q.merge_adjacent() == 0 && q.pending() == settled
    });
    assert_eq!(v, V::Proven { cases: 16 }, "merge_adjacent must reach a fixed point in one pass");

    // Empty and single-request queues.
    let mut e = RequestQueue::new(Scheduler::Elevator);
    assert_eq!(e.merge_adjacent(), 0, "an empty queue absorbs nothing");
    assert!(e.next().is_none(), "an empty queue dispatches nothing");
    assert_eq!(e.pending(), 0);

    let mut s = RequestQueue::new(Scheduler::Elevator);
    s.submit(rq(1, 42, 8, 7));
    assert_eq!(s.merge_adjacent(), 0, "a single request absorbs nothing");
    let only = s.next().unwrap();
    assert_eq!((only.id, only.sector, only.count, only.buf), (1, 42, 8, 7), "a lone request passes through unchanged");
    assert!(s.next().is_none());
}
