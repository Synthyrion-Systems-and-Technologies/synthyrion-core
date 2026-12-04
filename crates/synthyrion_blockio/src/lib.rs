// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — block I/O request layer (`synthyrion_blockio`).
//!
//! The layer that sits **between** the VFS/filesystem above and the concrete block-device driver below
//! (SYNTHYRION_KERNEL_BOM.md §storage / build-order). A filesystem does not talk to a disk directly: it turns
//! reads and writes into [`BlockRequest`]s — "move `count` sectors starting at `sector`, this direction,
//! to/from this buffer" — and hands them to a [`RequestQueue`]. The queue is where the kernel gets to be
//! *clever about ordering*: a spinning disk pays a huge seek penalty for jumping around, so servicing
//! requests in ascending-sector order (the classic **elevator** / C-SCAN idea) and **merging** adjacent
//! requests into one wider transfer is what turns random I/O into near-sequential I/O.
//!
//! This crate is the **model of that scheduling**, and only the model: requests carry an opaque buffer
//! *handle* ([`BlockRequest::buf`]) rather than a pointer, so there is nothing here that touches memory or
//! hardware. The `unsafe` DMA/MMIO that actually drives a virtio-blk / AHCI / NVMe device lives later in
//! `drv_blk`. Pure **safe Rust** — `#![forbid(unsafe_code)]`.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;
use alloc::boxed::Box;
use alloc::collections::VecDeque;

pub use synthyrion_caps::{AllowAll, DenyAll, GateOp, RightsGate, WriteGate};

/// Direction of a block transfer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlockOp {
    /// Read `count` sectors from the device into the buffer.
    Read,
    /// Write `count` sectors from the buffer out to the device.
    Write,
}

/// One unit of block I/O work: a contiguous run of `count` sectors starting at `sector`, in one direction,
/// backed by an opaque buffer handle.
///
/// `buf` is a *handle/id* — an index into some buffer registry the driver owns — **not** a raw pointer.
/// Keeping it an opaque `u32` is exactly what lets this crate stay `#![forbid(unsafe_code)]`: scheduling
/// never has to dereference anything.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockRequest {
    /// Caller-assigned request id — stable identity, preserved across merges (the survivor keeps its id).
    pub id: u64,
    /// First sector (LBA) of the transfer.
    pub sector: u64,
    /// Number of contiguous sectors to move.
    pub count: u32,
    /// Read or write.
    pub op: BlockOp,
    /// Opaque buffer handle (NOT a pointer) — which buffer the sectors come from / go to.
    pub buf: u32,
}

impl BlockRequest {
    /// The sector *just past* the end of this request. Two requests `a` then `b` are contiguous when
    /// `a.end() == b.sector` (and they share an op).
    pub fn end(&self) -> u64 {
        self.sector + self.count as u64
    }

    /// Can this request absorb `next` as one wider transfer? Same op, and `next` begins exactly where this
    /// one ends (`self.sector + self.count == next.sector`). Buffers must also be contiguous for a real DMA
    /// merge, so we require `next.buf` to follow `self`'s buffer run by the sector count.
    fn can_merge(&self, next: &BlockRequest) -> bool {
        self.op == next.op
            && self.end() == next.sector
            && self.buf.wrapping_add(self.count) == next.buf
    }
}

/// Which policy a [`RequestQueue`] uses to pick the next request to dispatch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scheduler {
    /// Strict FIFO: dispatch in submission order. Fair, no seek optimization — the baseline.
    Noop,
    /// Elevator (C-SCAN flavor): dispatch pending requests in ascending `sector` order to minimize seek
    /// distance, and merge adjacent contiguous requests into single wider transfers.
    Elevator,
}

/// An in-memory block-request queue. Accepts [`BlockRequest`]s via [`submit`](Self::submit) and hands them
/// back one at a time via [`next`](Self::next), ordered by the active [`Scheduler`].
pub struct RequestQueue {
    /// Pending requests in submission order. `Noop` drains the front; `Elevator` scans for the lowest sector.
    queue: VecDeque<BlockRequest>,
    scheduler: Scheduler,
    /// Consulted before a WRITE request is accepted. `None` = the unprotected queue.
    gate: Option<Box<dyn WriteGate>>,
}

impl RequestQueue {
    /// A new, empty queue running `scheduler`.
    pub fn new(scheduler: Scheduler) -> Self {
        RequestQueue { queue: VecDeque::new(), scheduler, gate: None }
    }

    /// A queue that asks `gate` before accepting any WRITE. Reads are not gated here (reading is the
    /// filesystem's capability check); there is no `submit` that skips the gate.
    pub fn with_gate(scheduler: Scheduler, gate: Box<dyn WriteGate>) -> Self {
        RequestQueue { queue: VecDeque::new(), scheduler, gate: Some(gate) }
    }

    /// The active scheduling policy.
    pub fn scheduler(&self) -> Scheduler {
        self.scheduler
    }

    /// Submit a request into the pending set. Order of submission is preserved (it *is* the dispatch order
    /// under `Noop`, and the tie-break under `Elevator`).
    ///
    /// Returns `false` (and queues nothing) when a gated queue's [`WriteGate`] refuses a write.
    pub fn submit(&mut self, req: BlockRequest) -> bool {
        if req.op == BlockOp::Write {
            if let Some(g) = &self.gate {
                if !g.permit(GateOp::BlockWrite) {
                    return false;
                }
            }
        }
        self.queue.push_back(req);
        true
    }

    /// How many requests are pending (not yet dispatched).
    pub fn pending(&self) -> usize {
        self.queue.len()
    }

    /// Merge every run of adjacent contiguous requests (same op, `a.sector + a.count == b.sector`) into single
    /// wider requests. Only meaningful for the elevator, which first sorts by sector so contiguous requests
    /// sit next to each other. Returns how many requests were absorbed (i.e. the drop in [`pending`](Self::pending)).
    ///
    /// The surviving request keeps the *earlier* (lower-sector) request's `id`, `op`, `sector` and `buf`, and
    /// grows its `count` to cover the absorbed one.
    pub fn merge_adjacent(&mut self) -> usize {
        if self.queue.len() < 2 {
            return 0;
        }
        // Work on a sector-sorted view so contiguous requests are neighbors, then fold neighbors together.
        let mut sorted: VecDeque<BlockRequest> = self.queue.clone();
        sorted.make_contiguous().sort_by_key(|r| r.sector);

        let before = sorted.len();
        let mut merged: VecDeque<BlockRequest> = VecDeque::with_capacity(before);
        for req in sorted {
            match merged.back_mut() {
                Some(last) if last.can_merge(&req) => {
                    // Widen the survivor to swallow `req`. `last` keeps its id/op/sector/buf.
                    last.count += req.count;
                }
                _ => merged.push_back(req),
            }
        }
        let absorbed = before - merged.len();
        self.queue = merged;
        absorbed
    }

    /// Take the next request to service, removing it, per the active scheduler:
    /// - `Noop`: the oldest submitted request (strict FIFO).
    /// - `Elevator`: first coalesce contiguous requests, then take the one with the lowest `sector`
    ///   (ties broken by submission order), minimizing seek distance.
    ///
    /// Returns `None` when nothing is pending.
    // Not `Iterator::next`: dispatch order depends on the scheduler and the queue mutates as requests
    // complete — this is a device-queue dequeue, deliberately named for the block-I/O domain.
    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> Option<BlockRequest> {
        match self.scheduler {
            Scheduler::Noop => self.queue.pop_front(),
            Scheduler::Elevator => {
                self.merge_adjacent();
                // Lowest sector wins; `position` scans front-to-back so equal sectors keep submission order.
                let idx = self
                    .queue
                    .iter()
                    .enumerate()
                    .min_by(|(ai, a), (bi, b)| a.sector.cmp(&b.sector).then(ai.cmp(bi)))
                    .map(|(i, _)| i)?;
                self.queue.remove(idx)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    fn req(id: u64, sector: u64, count: u32, op: BlockOp, buf: u32) -> BlockRequest {
        BlockRequest { id, sector, count, op, buf }
    }

    #[test]
    fn noop_dispatches_in_fifo_order() {
        let mut q = RequestQueue::new(Scheduler::Noop);
        // Submit out of sector order; Noop must ignore sectors and honor submission order.
        q.submit(req(1, 100, 1, BlockOp::Read, 0));
        q.submit(req(2, 5, 1, BlockOp::Read, 1));
        q.submit(req(3, 50, 1, BlockOp::Read, 2));
        assert_eq!(q.pending(), 3);
        let ids: Vec<u64> = core::iter::from_fn(|| q.next()).map(|r| r.id).collect();
        assert_eq!(ids, [1, 2, 3]);
        assert_eq!(q.pending(), 0);
    }

    #[test]
    fn elevator_dispatches_in_ascending_sector_order() {
        let mut q = RequestQueue::new(Scheduler::Elevator);
        // Non-contiguous sectors (gaps prevent merging), submitted scrambled.
        q.submit(req(1, 100, 1, BlockOp::Read, 0));
        q.submit(req(2, 5, 1, BlockOp::Read, 10));
        q.submit(req(3, 50, 1, BlockOp::Read, 20));
        q.submit(req(4, 200, 1, BlockOp::Read, 30));
        let sectors: Vec<u64> = core::iter::from_fn(|| q.next()).map(|r| r.sector).collect();
        assert_eq!(sectors, [5, 50, 100, 200]);
    }

    #[test]
    fn elevator_merges_contiguous_requests() {
        let mut q = RequestQueue::new(Scheduler::Elevator);
        // Three back-to-back read runs with contiguous buffers: [10..14), [14..18), [18..20).
        q.submit(req(1, 10, 4, BlockOp::Read, 0));
        q.submit(req(2, 14, 4, BlockOp::Read, 4));
        q.submit(req(3, 18, 2, BlockOp::Read, 8));
        // A separate, non-adjacent run that must NOT merge.
        q.submit(req(4, 100, 1, BlockOp::Read, 50));
        assert_eq!(q.pending(), 4);

        let absorbed = q.merge_adjacent();
        assert_eq!(absorbed, 2); // 3 contiguous -> 1, so 2 absorbed
        assert_eq!(q.pending(), 2);

        // First out is the coalesced [10..20) run: survivor keeps id 1, buf 0, count 10.
        let first = q.next().unwrap();
        assert_eq!(first.id, 1);
        assert_eq!(first.sector, 10);
        assert_eq!(first.count, 10);
        assert_eq!(first.buf, 0);
        assert_eq!(first.op, BlockOp::Read);
        // Then the untouched far request.
        let second = q.next().unwrap();
        assert_eq!(second.id, 4);
        assert_eq!(second.count, 1);
        assert_eq!(q.next(), None);
    }

    #[test]
    fn merge_respects_op_and_buffer_contiguity() {
        let mut q = RequestQueue::new(Scheduler::Elevator);
        // Sector-contiguous but OPPOSITE ops -> must not merge.
        q.submit(req(1, 10, 2, BlockOp::Read, 0));
        q.submit(req(2, 12, 2, BlockOp::Write, 2));
        // Sector-contiguous, same op, but buffers are NOT contiguous -> must not merge.
        q.submit(req(3, 30, 2, BlockOp::Read, 0));
        q.submit(req(4, 32, 2, BlockOp::Read, 99));
        assert_eq!(q.merge_adjacent(), 0);
        assert_eq!(q.pending(), 4);
    }

    #[test]
    fn pending_count_tracks_submit_and_next() {
        let mut q = RequestQueue::new(Scheduler::Noop);
        assert_eq!(q.pending(), 0);
        q.submit(req(1, 0, 1, BlockOp::Write, 0));
        q.submit(req(2, 1, 1, BlockOp::Write, 1));
        assert_eq!(q.pending(), 2);
        q.next();
        assert_eq!(q.pending(), 1);
        q.next();
        assert_eq!(q.pending(), 0);
    }

    #[test]
    fn next_on_empty_returns_none() {
        let mut noop = RequestQueue::new(Scheduler::Noop);
        assert_eq!(noop.next(), None);
        let mut elevator = RequestQueue::new(Scheduler::Elevator);
        assert_eq!(elevator.next(), None);
    }

    #[test]
    fn request_end_and_scheduler_accessor() {
        let r = req(7, 40, 8, BlockOp::Read, 0);
        assert_eq!(r.end(), 48);
        let q = RequestQueue::new(Scheduler::Elevator);
        assert_eq!(q.scheduler(), Scheduler::Elevator);
    }

    /// P1431: a gated queue refuses WRITE requests (queueing nothing) but still accepts reads.
    #[test]
    fn a_gated_queue_refuses_writes_and_accepts_reads() {
        let mut q = RequestQueue::with_gate(Scheduler::Noop, Box::new(DenyAll));
        assert!(!q.submit(req(1, 10, 8, BlockOp::Write, 0)));
        assert_eq!(q.pending(), 0, "a refused write was queued");
        assert!(q.submit(req(2, 10, 8, BlockOp::Read, 0)));
        assert_eq!(q.pending(), 1);
        // Control: an ungated queue and a WRITE-permitting gate both accept the same write.
        let mut open = RequestQueue::new(Scheduler::Noop);
        assert!(open.submit(req(3, 10, 8, BlockOp::Write, 0)));
        let mut w = RequestQueue::with_gate(Scheduler::Noop, Box::new(RightsGate(synthyrion_caps::Rights::WRITE)));
        assert!(w.submit(req(4, 10, 8, BlockOp::Write, 0)));
    }
}
