// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: `synthyrion_blockio` (I/O scheduler) wired to `synthyrion_storage` (a real block device). The
//! elevator reorders scrambled sector requests into ascending order to cut seeks; here each dispatched
//! request is actually served from a RamDisk, proving the scheduler drives a device correctly end to end.

use synthyrion_blockio::{BlockOp, BlockRequest, RequestQueue, Scheduler};
use synthyrion_storage::{BlockDevice, RamDisk};

fn req(id: u64, sector: u64) -> BlockRequest {
    BlockRequest { id, sector, count: 1, op: BlockOp::Read, buf: 0 }
}

#[test]
fn the_elevator_orders_requests_and_each_reads_its_sector() {
    // 8-sector disk; sector s carries the byte s at offset 0.
    let mut bytes = vec![0u8; 512 * 8];
    for s in 0..8u8 {
        bytes[s as usize * 512] = s;
    }
    let disk = RamDisk::new(bytes, 512);

    let mut q = RequestQueue::new(Scheduler::Elevator);
    for (id, s) in [(1, 5u64), (2, 1), (3, 7), (4, 3)] {
        q.submit(req(id, s));
    }

    // Elevator dispatches in ascending sector order, and each request reads its own sector.
    let mut last = 0u64;
    let mut sectors = vec![];
    while let Some(r) = q.next() {
        assert!(r.sector >= last, "elevator dispatches ascending (minimizes seek)");
        last = r.sector;
        let mut buf = [0u8; 512];
        assert!(disk.read_sector(r.sector, &mut buf), "device serves the scheduled read");
        assert_eq!(buf[0], r.sector as u8, "read the correct sector's data");
        sectors.push(r.sector);
    }
    assert_eq!(sectors, vec![1, 3, 5, 7]);
}

// ══════════════════════════════════════════════════════════════════════════════════════════════════
// TIER 2 — THE NEGATIVE HALF (WD-N5). The conjunct under test is **OBJECT**: `can_merge` refuses on
// three grounds — the direction, the sector adjacency, and WHICH BUFFER the bytes come from or go
// to. Not crypto; this crate has none.
//
// **The measure the fixture already has counts the wrong noun.**
// `tests/proofs.rs:251` (`proof_each_merge_precondition_alone_blocks_the_merge`) is a real intactness
// claim on a refusal — it drains each refusing case and asserts `coverage(&out) == coverage(&submitted)`.
// But `covered()` at `:48` is `(r.sector .. r.sector + r.count)`. It counts SECTORS. The third merge
// precondition is about BUFFERS, and no assertion anywhere in the crate reads `buf` on a request that
// was refused a merge — `:213` reads `first.buf` on the request that WAS merged, and `:319` reads it
// on a lone request that met no neighbour at all.
//
// **A RUN NARROWED THIS, and the narrowing is the finding.** The first probe written here did
// rewrite `buf` on the refusal path — and it turned `tests/grouping.rs` and two proofs red as well.
// Not because anything READ the buffer: because `can_merge` reads it, so changing it changed which
// pairs merge, and the fixed-point and coverage proofs felt that. The field is defended only as an
// INPUT to the merge decision, never as an OUTPUT of it.
//
// `id` is the field with no such accidental guard — `can_merge` never looks at it, so a refusal may
// rewrite it and `absorbed`, `pending()`, the merge fixed point and the sector coverage are all
// bit-identical. And `id` is the completion handle: the doc on `merge_adjacent` says "the survivor
// keeps its id" precisely because that is how a finished transfer is matched back to the caller who
// asked for it. A refused request that inherits its neighbour's id has its completion delivered to
// the wrong caller — the filesystem is told request 1 finished when request 2 did, and the sector
// ledger balances perfectly the entire time.
// ══════════════════════════════════════════════════════════════════════════════════════════════════

/// A refused merge leaves every request byte-identical — id, sector, count, op AND buffer.
///
/// **The candidate set, stated twice — as arithmetic and as a literal.** The four ways a merge is
/// refused (opposite direction; a one-sector gap; a backwards overlap; a broken buffer run) crossed
/// with three positions for the refused pair inside a larger queue — alone, ahead of an unrelated
/// far request, and behind one — crossed with both schedulers, since `Elevator::next` calls
/// `merge_adjacent` implicitly and `Noop` must never merge at all. `4 x 3 x 2 = 24` refusals.
///
/// **The claim compares the requests themselves, not a projection of them.** `BlockRequest` derives
/// `PartialEq`, so the drained multiset is compared field-for-field against what was submitted. A
/// sector-coverage ledger cannot make that claim, and this crate's existing one does not.
#[test]
fn a_refused_merge_leaves_every_field_of_every_request_alone() {
    fn r(id: u64, sector: u64, count: u32, op: BlockOp, buf: u32) -> BlockRequest {
        BlockRequest { id, sector, count, op, buf }
    }
    // The first of the pair is always this: sectors [0,4), buffer run 0..4, so a merge-able
    // successor is exactly `sector 4, buf 4, Read`.
    let head = r(1, 0, 4, BlockOp::Read, 0);
    const FAR: BlockRequest =
        BlockRequest { id: 9, sector: 900, count: 2, op: BlockOp::Read, buf: 77 };

    // ── PREMISE: the merge really does happen for the one successor that satisfies all three
    //    conjuncts — otherwise "no merge occurred" is true of a queue that never merges. ──
    {
        let mut q = RequestQueue::new(Scheduler::Elevator);
        q.submit(head);
        q.submit(r(2, 4, 4, BlockOp::Read, 4));
        assert_eq!(q.merge_adjacent(), 1, "PREMISE: the fully-adjacent successor IS absorbed");
        assert_eq!(q.pending(), 1);
        let merged = q.next().unwrap();
        assert_eq!((merged.id, merged.sector, merged.count, merged.buf), (1, 0, 8, 0));
    }

    // ── THE CANDIDATE SET, twice. ──
    let refused_successors: [(&str, BlockRequest); 4] = [
        ("opposite direction", r(2, 4, 4, BlockOp::Write, 4)),
        ("one-sector gap", r(2, 5, 4, BlockOp::Read, 5)),
        ("backwards overlap", r(2, 3, 4, BlockOp::Read, 3)),
        ("broken buffer run", r(2, 4, 4, BlockOp::Read, 99)),
    ];
    let positions = ["alone", "far request first", "far request last"];
    let schedulers = [Scheduler::Elevator, Scheduler::Noop];
    let mut refusals: Vec<(&str, BlockRequest, &str, Scheduler)> = Vec::new();
    for (name, second) in refused_successors {
        for pos in positions {
            for sched in schedulers {
                refusals.push((name, second, pos, sched));
            }
        }
    }
    assert_eq!(
        refusals.len(),
        refused_successors.len() * positions.len() * schedulers.len(),
        "4 refusal grounds x 3 queue positions x 2 schedulers"
    );
    assert_eq!(refusals.len(), 24, "twenty-four refusals");

    // ── EVERY REFUSAL. `merge_adjacent` returns 0 in all 24 cases — the identical value. ──
    let mut violations: Vec<(&str, &str, &'static str)> = Vec::new();
    for &(name, second, pos, sched) in &refusals {
        let submitted: Vec<BlockRequest> = match pos {
            "alone" => vec![head, second],
            "far request first" => vec![FAR, head, second],
            _ => vec![head, second, FAR],
        };
        let mut q = RequestQueue::new(sched);
        for s in &submitted {
            q.submit(*s);
        }

        if sched == Scheduler::Elevator {
            if q.merge_adjacent() != 0 {
                violations.push((name, pos, "a merge the preconditions forbid was performed"));
            }
            if q.pending() != submitted.len() {
                violations.push((name, pos, "a refused merge changed the pending count"));
            }
        }

        // Drain and compare the REQUESTS, not a projection of them.
        let mut drained: Vec<BlockRequest> = Vec::new();
        while let Some(x) = q.next() {
            drained.push(x);
        }
        let mut want = submitted.clone();
        want.sort_by_key(|x| x.id);
        drained.sort_by_key(|x| x.id);
        if drained != want {
            violations.push((name, pos, "a refused merge altered a request"));
        }
        // And say the buffer part out loud, since it is the field the sector ledger cannot see.
        for (a, b) in drained.iter().zip(want.iter()) {
            if a.buf != b.buf {
                violations.push((name, pos, "a refused merge rewrote a buffer handle"));
            }
        }
    }
    assert!(violations.is_empty(), "a refused merge disturbed a request: {violations:?}");

    // ── CONTROL: the scheduler still merges what it may, and still dispatches everything. Without
    //    this, "nothing was altered" is satisfied by a `merge_adjacent` that is a no-op. ──
    let mut q = RequestQueue::new(Scheduler::Elevator);
    for s in [head, r(2, 4, 4, BlockOp::Read, 4), r(3, 8, 2, BlockOp::Read, 8), FAR] {
        q.submit(s);
    }
    assert_eq!(q.merge_adjacent(), 2, "CONTROL: the two adjacent successors are absorbed");
    let first = q.next().unwrap();
    assert_eq!((first.id, first.sector, first.count, first.buf), (1, 0, 10, 0), "CONTROL: one wide transfer");
    assert_eq!(q.next().unwrap(), FAR, "CONTROL: and the far request passes through untouched");
    assert!(q.next().is_none());
}
