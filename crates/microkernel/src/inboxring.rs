// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A TASK'S INBOX AS A RING OF SEALED RECORDS** (HEAP-1 unit 1, stage 1d, lane SCHED-STATE). A task's inbox is a `VecDeque<Delivery>` in the kernel heap. This is the same queue as a ring of
//! `INBOX_SLOTS` fixed records, so it can live in the frames the task object was charged for: each slot is one `inboxcodec` delivery (35 words) sealed with `rowseal` (a check word per word bound to
//! the slot's PLACE, a parity word that rebuilds one bad word), and the ring's `head`, `len` and incoming-slot map are one more sealed record (two copies, committed by generation).
//!
//! The ring is written over an [`InboxMem`] (the slot and control blocks as the object memory will give them; named apart from `synthyrion_ring::RingMem` because the WCET analyser keys a trait by its last path segment): a `Vec` in the tests, the task object's frames in the kernel. It offers what the kernel
//! does to the heap queue: `len`, `get`, `front`, `push_back`, `pop_front`, `retain` and an iteration.
//!
//! **Crash safety by order, not by a journal.** A push writes the new slot FIRST and the control record (len + 1) SECOND: a write that stops between them leaves the old length, so the queue is the
//! old queue and the written slot is an unused one. A pop writes the control record (head + 1, len - 1) FIRST and zeroes the slot AFTER, so a stop between them is the new queue with a stale
//! unused slot. A write the memory REFUSES at any point leaves the queue as it was (a push whose control write is refused is not a push: the caller is told, and the slot it wrote is unused).
//! Nothing else is ever half-done, so no journal is needed for this record; `retain` is a sequence of pops and pushes, each of which is whole.
//!
//! **A damaged slot never reads as a delivery.** A slot that fails its check words is repaired when one word is bad (and the repair written back); one that cannot be repaired, or that decodes
//! to no delivery, is `Pop::Corrupt` when it is at the front: the slot is CONSUMED (the queue is not wedged by it) and the caller counts it, never a wrong message.
use crate::cspace::caprec::Healed;
use crate::inboxcodec::{self, DELIVERY_WORDS};
use crate::rowseal::{Block, Seal};
use crate::Delivery;
use alloc::vec::Vec;

/// Slots of one inbox ring: [`crate::INBOX_SLOTS`].
pub(crate) const RING_SLOTS: usize = crate::INBOX_SLOTS;
/// `RING_SLOTS - 1`, the step that takes a ring position back by one (`push_front`): a constant, so no overflow assertion sits in the function (the census blocks a runtime `RING_SLOTS - 1`).
const BEFORE_HEAD: usize = RING_SLOTS - 1;
/// Words of a sealed slot: the 35 delivery words, 18 check words, the parity word and the zero word.
pub(crate) const SLOT_BLOCK_WORDS: usize = 56;
const _: () = assert!(SLOT_BLOCK_WORDS == crate::rowseal::block_words(DELIVERY_WORDS), "SLOT_BLOCK_WORDS is written as a literal (the WCET loop-row binding reads it); it must equal its formula");
/// Control record: head, len, the incoming-slot map, the generation.
const CTL_DATA_WORDS: usize = 4;
pub(crate) const CTL_BLOCK_WORDS: usize = 9;
const _: () = assert!(CTL_BLOCK_WORDS == crate::rowseal::block_words(CTL_DATA_WORDS), "CTL_BLOCK_WORDS is written as a literal (the WCET loop-row binding reads it); it must equal its formula");
/// The domains of the check words ("INBX" slots, "INBC" control).
const DOM_SLOT: u64 = 0x494E_4258;
const DOM_CTL: u64 = 0x494E_4243;

pub(crate) type SlotBlock = Block<SLOT_BLOCK_WORDS>;
pub(crate) type CtlBlock = Block<CTL_BLOCK_WORDS>;

/// The memory a ring lives in: its blocks by index. A write returns `false` when the memory REFUSED it (nothing was written).
pub(crate) trait InboxMem {
    fn slot_block(&self, i: usize) -> Option<SlotBlock>;
    fn set_slot_block(&mut self, i: usize, b: &SlotBlock) -> bool;
    /// Control copy `copy` (0 or 1).
    fn ctl_block(&self, copy: usize) -> Option<CtlBlock>;
    fn set_ctl_block(&mut self, copy: usize, b: &CtlBlock) -> bool;
}

/// What a push did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Push {
    Done,
    /// `RING_SLOTS` deliveries are queued.
    Full,
    /// The memory refused a write: the queue is as it was.
    Refused,
    /// The control record does not verify (and cannot be repaired): nothing was written.
    Damaged,
}

/// What a pop found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Pop {
    Empty,
    Got(Delivery),
    /// The front slot did not verify or decoded to no delivery: it is CONSUMED and must be counted by the caller.
    Corrupt,
    /// The memory refused a write: the queue is as it was.
    Refused,
    Damaged,
}

fn slot_seal() -> Seal<DELIVERY_WORDS, SLOT_BLOCK_WORDS> {
    Seal { dom: DOM_SLOT }
}
fn ctl_seal() -> Seal<CTL_DATA_WORDS, CTL_BLOCK_WORDS> {
    Seal { dom: DOM_CTL }
}

/// The place of slot `i` of the ring at `base`; the control copies' places are `base` and `base + 1`.
fn slot_loc(base: u64, i: usize) -> u64 {
    base.wrapping_add(2).wrapping_add(i as u64)
}

/// The inbox ring at place `base` over `M`. Holds no state of its own: everything is in the memory.
#[derive(Clone, Copy, Debug)]
pub(crate) struct InboxRing {
    pub(crate) base: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ctl {
    head: usize,
    len: usize,
    /// **THE INCOMING-SLOT MAP** (IPC-INFRAME2, ruling 1a): bit `s` is set exactly when ring slot `s` holds a queued INCOMING delivery (anything but a `Bounce`). It is sealed in the control
    /// record and changed in the SAME commit as the push or pop that changes the queue, so it is atomic with it; the number of queued incoming deliveries is its population count, read in O(1)
    /// instead of a scan of the slots. A map with a bit outside the live window `[head, head + len)` does not verify (the copy is damaged, never a stale count).
    inc: u64,
    /// The generation: the copy with the highest verifying generation is the current one.
    gen: u64,
    /// Which copy this was read from (or is to be written to).
    copy: usize,
}

/// Ring position `i` after `head`: `(head + i) % RING_SLOTS` for `head < RING_SLOTS` and `i <= RING_SLOTS` (both checked by every caller), written so no overflow or division check is needed:
/// the sum is at most `2 * RING_SLOTS - 1`, so one conditional subtraction is the remainder.
fn ring_pos(head: usize, i: usize) -> usize {
    let s = head.wrapping_add(i);
    if s >= RING_SLOTS {
        s.wrapping_sub(RING_SLOTS)
    } else {
        s
    }
}

/// The bit of slot `s` in the incoming-slot map (`s < RING_SLOTS == 64`, asserted at compile time below).
fn slot_bit(s: usize) -> u64 {
    // a rotation of 1 by s < 64 is exactly bit s, with no assertion (a shift carries one) and with the cost row and twin `core::num::rotate_left` already has
    1u64.rotate_left(s as u32)
}

/// The slots of the live window `[head, head + len)` as a map (`head < 64`, `len <= 64`).
fn live_map(head: usize, len: usize) -> u64 {
    let run = if len >= 64 { u64::MAX } else { slot_bit(len).wrapping_sub(1) };
    // RING_SLOTS is 64 (asserted below): the ring of slots is the word itself, so the window is the run rotated to its head
    run.rotate_left(head as u32)
}
const _: () = assert!(RING_SLOTS == 64, "the incoming-slot map is exactly one word, one bit per slot, and live_map rotates the whole word");

/// Whether `d` counts against the receiver's incoming limit (`INBOX_CAP`): everything but a bounce, which rides in a slot its own send reserved.
pub(crate) fn is_incoming(d: &Delivery) -> bool {
    !matches!(d, Delivery::Bounce { .. })
}

impl InboxRing {
    /// A new, empty ring: its control record written. `false` when the memory refused it.
    pub(crate) fn init<M: InboxMem>(&self, m: &mut M) -> bool {
        self.put_ctl(m, Ctl { head: 0, len: 0, inc: 0, gen: 1, copy: 0 })
    }

    /// Write control record `c` into copy `c.copy`.
    fn put_ctl<M: InboxMem>(&self, m: &mut M, c: Ctl) -> bool {
        m.set_ctl_block(c.copy, &ctl_seal().seal(&[c.head as u64, c.len as u64, c.inc, c.gen], self.base.wrapping_add(c.copy as u64)))
    }

    /// **Commit a new control state: write the copy that is NOT the current one, with the next generation.** One block write, and a stop or a refusal anywhere in it leaves the CURRENT copy untouched
    /// and verifying, so the queue is the old one. PLANT (feature `plant_inboxring_control_in_place`): the current copy is overwritten in place, so a torn write loses the whole inbox.
    fn commit<M: InboxMem>(&self, m: &mut M, cur: &Ctl, head: usize, len: usize, inc: u64) -> bool {
        // copy is 0 or 1 (read_copy is only ever asked for those two), so the other copy is `copy ^ 1`: no subtraction to overflow
        #[cfg(not(feature = "plant_inboxring_control_in_place"))]
        let copy = cur.copy ^ 1;
        #[cfg(feature = "plant_inboxring_control_in_place")]
        let copy = cur.copy;
        self.put_ctl(m, Ctl { head, len, inc, gen: cur.gen.wrapping_add(1), copy })
    }

    /// Control copy `i`: `Some(Some(c))` verified (one bad word repaired, and the repair PERSISTED: a copy whose write-back the memory refuses is damaged), `Some(None)` empty, `None` damaged or unreadable.
    fn read_copy<M: InboxMem>(&self, m: &mut M, i: usize) -> Option<Option<Ctl>> {
        let Some(mut b) = m.ctl_block(i) else { return None };
        let loc = self.base.wrapping_add(i as u64);
        match ctl_seal().heal(&mut b, loc) {
            Healed::Empty => return Some(None),
            Healed::Unrepairable => return None,
            Healed::Clean => {}
            _ => {
                if !m.set_ctl_block(i, &b) {
                    return None;
                }
            }
        }
        let Some([head, len, inc, gen]) = ctl_seal().data_of(&b, loc) else { return None };
        if gen == 0 || head >= RING_SLOTS as u64 || len > RING_SLOTS as u64 {
            return None;
        }
        let (head, len) = (head as usize, len as usize);
        // the map must name only live slots: a map that disagrees with the window it was sealed with is a seal failure, never a count to trust
        if inc & !live_map(head, len) != 0 {
            return None;
        }
        Some(Some(Ctl { head, len, inc, gen, copy: i }))
    }

    /// The current control state: the verifying copy with the highest generation. A damaged copy next to a verifying one is the torn write of a commit that did not complete (the verifying copy is the
    /// old state, whole); `None` only when no copy verifies.
    fn read_ctl<M: InboxMem>(&self, m: &mut M) -> Option<Ctl> {
        match (self.read_copy(m, 0), self.read_copy(m, 1)) {
            (Some(Some(a)), Some(Some(b))) => Some(if a.gen >= b.gen { a } else { b }),
            (Some(Some(a)), _) => Some(a),
            (_, Some(Some(b))) => Some(b),
            _ => None,
        }
    }

    /// The delivery in slot `i`, repaired when one word is bad; `None` when it cannot be trusted or decodes to no delivery.
    fn read_slot<M: InboxMem>(&self, m: &mut M, i: usize) -> Option<Delivery> {
        let Some(mut b) = m.slot_block(i) else { return None };
        let loc = slot_loc(self.base, i);
        match slot_seal().heal(&mut b, loc) {
            Healed::Unrepairable | Healed::Empty => return None,
            Healed::Clean => {}
            _ => {
                let _ = m.set_slot_block(i, &b);
            }
        }
        let Some(words) = slot_seal().data_of(&b, loc) else { return None };
        inboxcodec::decode_delivery(&words)
    }

    /// The delivery in live slot `s` of `c`, only when its kind agrees with the incoming-slot map: a slot whose kind the sealed map contradicts is a seal failure and reads as damaged.
    fn read_live<M: InboxMem>(&self, m: &mut M, c: &Ctl, s: usize) -> Option<Delivery> {
        match self.read_slot(m, s) {
            Some(d) if is_incoming(&d) == (c.inc & slot_bit(s) != 0) => Some(d),
            _ => None,
        }
    }

    /// How many deliveries are queued (`None` when the control record cannot be trusted).
    pub(crate) fn len<M: InboxMem>(&self, m: &mut M) -> Option<usize> {
        match self.read_ctl(m) {
            Some(c) => Some(c.len),
            None => None,
        }
    }

    /// How many queued deliveries are INCOMING (not bounces): the population count of the sealed map, O(1), never a scan (`None` when the control record cannot be trusted).
    pub(crate) fn incoming<M: InboxMem>(&self, m: &mut M) -> Option<usize> {
        match self.read_ctl(m) {
            Some(c) => Some(c.inc.count_ones() as usize),
            None => None,
        }
    }

    /// The delivery at queue POSITION `i` (0 = the oldest), left queued; `None` past the end or when that one slot is damaged (the positions behind it stay readable by their own index).
    pub(crate) fn get<M: InboxMem>(&self, m: &mut M, i: usize) -> Option<Delivery> {
        let Some(c) = self.read_ctl(m) else { return None };
        if i >= c.len {
            return None;
        }
        self.read_live(m, &c, ring_pos(c.head, i))
    }

    /// The oldest delivery, left queued (positional: a damaged front slot reads `None`; [`InboxRing::nth_readable`] skips it).
    pub(crate) fn front<M: InboxMem>(&self, m: &mut M) -> Option<Delivery> {
        self.get(m, 0)
    }

    /// Queue `d` at the back. PLANT (feature `plant_inboxring_control_first`): the control record is written BEFORE the slot, so a stop between the two leaves a queue that ends in an unwritten slot.
    /// PLANT (feature `plant_inboxring_incoming_unmarked`): the push does not mark its slot in the incoming-slot map, so the count misses it.
    pub(crate) fn push_back<M: InboxMem>(&self, m: &mut M, d: &Delivery) -> Push {
        let Some(c) = self.read_ctl(m) else { return Push::Damaged };
        // the refusal path for the length: a full ring is `Full` (the fill-to-capacity tests reach it), so `c.len + 1 <= RING_SLOTS` below
        if c.len >= RING_SLOTS {
            return Push::Full;
        }
        let at = ring_pos(c.head, c.len);
        #[cfg(not(feature = "plant_inboxring_incoming_unmarked"))]
        let inc = if is_incoming(d) { c.inc | slot_bit(at) } else { c.inc };
        #[cfg(feature = "plant_inboxring_incoming_unmarked")]
        let inc = c.inc;
        let blk = slot_seal().seal(&inboxcodec::encode_delivery(d), slot_loc(self.base, at));
        #[cfg(not(feature = "plant_inboxring_control_first"))]
        {
            if !m.set_slot_block(at, &blk) {
                return Push::Refused;
            }
            if !self.commit(m, &c, c.head, c.len.wrapping_add(1), inc) {
                return Push::Refused;
            }
        }
        #[cfg(feature = "plant_inboxring_control_first")]
        {
            if !self.commit(m, &c, c.head, c.len.wrapping_add(1), inc) {
                return Push::Refused;
            }
            if !m.set_slot_block(at, &blk) {
                return Push::Refused;
            }
        }
        Push::Done
    }

    /// Queue `d` at the FRONT (the delivery a receive took, put back: F27A-NEXT unit A `unreceive`): the slot BEFORE the head (`head - 1`, unused while `len < RING_SLOTS`) is written FIRST and the
    /// control record (head - 1, len + 1, its incoming bit) SECOND, the mirror of [`InboxRing::push_back`]: a stop between them leaves the old queue and a written slot nobody reads. A full ring is `Full`,
    /// a refused write leaves the queue as it was. Shares the plants of `push_back` (`plant_inboxring_control_first`, `plant_inboxring_incoming_unmarked`).
    pub(crate) fn push_front<M: InboxMem>(&self, m: &mut M, d: &Delivery) -> Push {
        let Some(c) = self.read_ctl(m) else { return Push::Damaged };
        if c.len >= RING_SLOTS {
            return Push::Full;
        }
        let at = ring_pos(c.head, BEFORE_HEAD); // head - 1 modulo the ring: `c.head + BEFORE_HEAD < 2 * RING_SLOTS`
        #[cfg(not(feature = "plant_inboxring_incoming_unmarked"))]
        let inc = if is_incoming(d) { c.inc | slot_bit(at) } else { c.inc };
        #[cfg(feature = "plant_inboxring_incoming_unmarked")]
        let inc = c.inc;
        let blk = slot_seal().seal(&inboxcodec::encode_delivery(d), slot_loc(self.base, at));
        #[cfg(not(feature = "plant_inboxring_control_first"))]
        {
            if !m.set_slot_block(at, &blk) {
                return Push::Refused;
            }
            if !self.commit(m, &c, at, c.len.wrapping_add(1), inc) {
                return Push::Refused;
            }
        }
        #[cfg(feature = "plant_inboxring_control_first")]
        {
            if !self.commit(m, &c, at, c.len.wrapping_add(1), inc) {
                return Push::Refused;
            }
            if !m.set_slot_block(at, &blk) {
                return Push::Refused;
            }
        }
        Push::Done
    }

    /// Take the oldest delivery out. Its bit leaves the incoming-slot map in the same commit, whatever the slot held, so a slot that could not be read (`Corrupt`) still leaves the count exact:
    /// the map, not the damaged slot, says whether it was incoming. A slot whose kind disagrees with the map is a seal failure: consumed and reported `Corrupt`, and the commit that clears its
    /// bit heals the count.
    pub(crate) fn pop_front<M: InboxMem>(&self, m: &mut M) -> Pop {
        let Some(c) = self.read_ctl(m) else { return Pop::Damaged };
        // the refusal path for the length: an empty ring is `Empty`, so `c.len - 1` below does not wrap
        if c.len == 0 {
            return Pop::Empty;
        }
        let got = self.read_live(m, &c, c.head);
        if !self.commit(m, &c, ring_pos(c.head, 1), c.len.wrapping_sub(1), c.inc & !slot_bit(c.head)) {
            return Pop::Refused;
        }
        let _ = m.set_slot_block(c.head, &[0u64; SLOT_BLOCK_WORDS]); // after the control record: a stop here is the new queue with a stale unused slot
        match got {
            Some(d) => Pop::Got(d),
            None => Pop::Corrupt,
        }
    }

    /// Keep only the deliveries `keep` says yes to, in their order (`VecDeque::retain`). Whole pops and pushes, so a refused write leaves a consistent queue; returns `false` when one was refused or the
    /// ring could not be read, and how many were dropped is the difference of `len` before and after.
    pub(crate) fn retain<M: InboxMem>(&self, m: &mut M, keep: &mut dyn FnMut(&Delivery) -> bool) -> bool {
        let Some(n) = self.len(m) else { return false };
        for _ in 0..n {
            match self.pop_front(m) {
                Pop::Got(d) => {
                    if keep(&d) && self.push_back(m, &d) != Push::Done {
                        return false;
                    }
                }
                Pop::Corrupt => {}
                _ => return false,
            }
        }
        true
    }

    /// The `want`-th READABLE delivery, oldest first (0 = the oldest readable one), left queued: what `to_vec().get(want)` answers, with no list built. A damaged slot is skipped, exactly
    /// as [`InboxRing::to_vec`] skips it, so a damaged front slot does not hide the deliveries behind it. The control record is read ONCE, then at most `RING_SLOTS` slot reads: one pass.
    pub(crate) fn nth_readable<M: InboxMem>(&self, m: &mut M, want: usize) -> Option<Delivery> {
        let Some(c) = self.read_ctl(m) else { return None };
        let mut seen = 0usize;
        for i in 0..RING_SLOTS {
            if i >= c.len {
                break;
            }
            if let Some(d) = self.read_live(m, &c, ring_pos(c.head, i)) {
                if seen == want {
                    return Some(d);
                }
                // seen counts the readable slots of this pass: at most i < RING_SLOTS, so it cannot wrap
                seen = seen.wrapping_add(1);
            }
        }
        None
    }

    /// The queued deliveries, oldest first (a damaged slot is skipped).
    pub(crate) fn to_vec<M: InboxMem>(&self, m: &mut M) -> Vec<Delivery> {
        let mut v = Vec::new();
        let Some(c) = self.read_ctl(m) else { return v };
        // bounded by the ring's capacity, a constant (len never exceeds RING_SLOTS)
        for i in 0..RING_SLOTS {
            if i >= c.len {
                break;
            }
            if let Some(d) = self.read_live(m, &c, ring_pos(c.head, i)) {
                v.push(d);
            }
        }
        v
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ipcx::{CapList, Rich, XferCap, XferList};
    use synthyrion_capauth::CapAuthority;
    use synthyrion_caps::{ObjKind, Rights};
    use std::collections::VecDeque;

    /// A `Vec`-backed ring memory that can refuse the Nth write and stop all writes after a cut point.
    struct VecMem {
        slots: Vec<SlotBlock>,
        ctl: [CtlBlock; 2],
        writes: u64,
        refuse_at: Option<u64>,
        cut_after: Option<u64>,
    }

    impl VecMem {
        fn new() -> VecMem {
            VecMem { slots: vec![[0u64; SLOT_BLOCK_WORDS]; RING_SLOTS], ctl: [[0u64; CTL_BLOCK_WORDS]; 2], writes: 0, refuse_at: None, cut_after: None }
        }
        fn gate(&mut self) -> bool {
            self.writes += 1;
            if self.cut_after.is_some_and(|c| self.writes > c) || self.refuse_at == Some(self.writes) {
                return false;
            }
            true
        }
    }

    impl InboxMem for VecMem {
        fn slot_block(&self, i: usize) -> Option<SlotBlock> {
            self.slots.get(i).copied()
        }
        /// A block write is word by word, each word one gated write: a cut or a refusal inside the block leaves a TORN block (the words before the cut new, the rest old).
        fn set_slot_block(&mut self, i: usize, b: &SlotBlock) -> bool {
            for (k, w) in b.iter().enumerate() {
                if !self.gate() {
                    return false;
                }
                match self.slots.get_mut(i).and_then(|s| s.get_mut(k)) {
                    Some(d) => *d = *w,
                    None => return false,
                }
            }
            true
        }
        fn ctl_block(&self, copy: usize) -> Option<CtlBlock> {
            self.ctl.get(copy).copied()
        }
        fn set_ctl_block(&mut self, copy: usize, b: &CtlBlock) -> bool {
            for (k, w) in b.iter().enumerate() {
                if !self.gate() {
                    return false;
                }
                match self.ctl.get_mut(copy).and_then(|c| c.get_mut(k)) {
                    Some(d) => *d = *w,
                    None => return false,
                }
            }
            true
        }
    }

    fn next(x: &mut u64) -> u64 {
        *x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *x >> 17
    }

    fn sample(a: &CapAuthority, s: &mut u64) -> Delivery {
        match next(s) % 4 {
            0 => Delivery::Msg { from: next(s), msg: next(s) },
            1 => Delivery::Bounce { msg: next(s) },
            2 | _ => {
                let mut caps = CapList::EMPTY;
                for _ in 0..(next(s) % 4) {
                    let _ = caps.push(a.mint(ObjKind::Endpoint, next(s) | 1, Rights::READ.union(Rights::WRITE)));
                }
                let mut xfer = XferList::EMPTY;
                for _ in 0..(next(s) % 4) {
                    let _ = xfer.push(XferCap::new(next(s) | 1, Rights::READ));
                }
                let rich = if next(s) % 2 == 0 { Rich::Msg { from: next(s), msg: next(s), caps, xfer, badge: next(s) } } else { Rich::Call { from: next(s), msg: next(s), reply: next(s), caps, xfer, badge: next(s) } };
                Delivery::Rich(rich)
            }
        }
    }

    const RING: InboxRing = InboxRing { base: 0x9000 };

    /// **The ring is the `VecDeque` it replaces.** 60,000 random operations (push, pop, get, front, len, retain by reply id) against a `VecDeque<Delivery>` model, including the full ring (64 slots, `Full`
    /// and nothing changed) and the empty one; after every operation the ring's contents equal the model's. Planted fault: see the cut-point test.
    #[test]
    fn the_ring_answers_exactly_as_the_vecdeque_it_replaces() {
        let a = CapAuthority::new(*b"synt.microkernel.inbox.ring.k001");
        let mut s = 0x2545_F491_4F6C_DD1Du64;
        let mut m = VecMem::new();
        assert!(RING.init(&mut m));
        let mut model: VecDeque<Delivery> = VecDeque::new();
        let mut was_full = false;
        for step in 0..60_000u64 {
            match next(&mut s) % 10 {
                0..=4 => {
                    let d = sample(&a, &mut s);
                    let r = RING.push_back(&mut m, &d);
                    if model.len() >= RING_SLOTS {
                        assert_eq!(r, Push::Full, "step {step}");
                        was_full = true;
                    } else {
                        assert_eq!(r, Push::Done, "step {step}");
                        model.push_back(d);
                    }
                }
                5..=7 => match (RING.pop_front(&mut m), model.pop_front()) {
                    (Pop::Empty, None) => {}
                    (Pop::Got(g), Some(w)) => assert_eq!(g, w, "step {step}"),
                    (g, w) => panic!("step {step}: pop {g:?} vs model {w:?}"),
                },
                8 if step % 3 == 0 => {
                    // put a delivery back at the FRONT (unreceive): the model's push_front
                    let d = sample(&a, &mut s);
                    let r = RING.push_front(&mut m, &d);
                    if model.len() >= RING_SLOTS {
                        assert_eq!(r, Push::Full, "step {step}");
                    } else {
                        assert_eq!(r, Push::Done, "step {step}");
                        model.push_front(d);
                    }
                }
                8 => {
                    let i = (next(&mut s) % 70) as usize;
                    assert_eq!(RING.get(&mut m, i), model.get(i).cloned(), "step {step} get {i}");
                    assert_eq!(RING.front(&mut m), model.front().cloned());
                }
                _ => {
                    // drop every call whose reply id is even (the by-reply-id retain of an exiting caller)
                    let mut k = |d: &Delivery| !matches!(d, Delivery::Rich(Rich::Call { reply, .. }) if reply % 2 == 0);
                    assert!(RING.retain(&mut m, &mut k), "step {step}");
                    model.retain(|d| !matches!(d, Delivery::Rich(Rich::Call { reply, .. }) if reply % 2 == 0));
                }
            }
            assert_eq!(RING.len(&mut m), Some(model.len()), "step {step}");
            if step % 997 == 0 {
                assert_eq!(RING.to_vec(&mut m), model.iter().cloned().collect::<Vec<_>>(), "step {step}");
            }
        }
        assert!(was_full, "the full ring was exercised");
    }

    /// **A write that stops at ANY WORD leaves a whole queue.** Every block write is word by word (a TORN block when the cut falls inside it), and the push and the pop are cut after EVERY word write
    /// (0 up to all 65: the 55 words of the slot and the 10 of the control copy), including inside the control block. The ring reads as the old queue or the new one, never anything else, and its
    /// length equals what reads back; a push or pop that returned `Done` is the new queue. Planted faults: `plant_inboxring_control_first` (the control record is written before the slot) and
    /// `plant_inboxring_control_in_place` (the current control copy is overwritten, so a cut inside it loses the inbox) -> RED.
    #[test]
    fn a_push_or_pop_cut_at_any_write_reads_old_or_new() {
        let a = CapAuthority::new(*b"synt.microkernel.inbox.ring.k002");
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..200 {
            let mut m = VecMem::new();
            assert!(RING.init(&mut m));
            let before: Vec<Delivery> = (0..(next(&mut s) % 6)).map(|_| sample(&a, &mut s)).collect();
            for d in &before {
                assert_eq!(RING.push_back(&mut m, d), Push::Done);
            }
            let new = sample(&a, &mut s);
            let mut after_push = before.clone();
            after_push.push(new.clone());
            let mut probe = VecMem { slots: m.slots.clone(), ctl: m.ctl, writes: 0, refuse_at: None, cut_after: None };
            assert_eq!(RING.push_back(&mut probe, &new), Push::Done);
            let total = probe.writes;
            assert_eq!(total, (SLOT_BLOCK_WORDS + CTL_BLOCK_WORDS) as u64, "a push writes one slot and one control copy, word by word");
            for cut in 0..=total {
                let mut x = VecMem { slots: m.slots.clone(), ctl: m.ctl, writes: 0, refuse_at: None, cut_after: Some(cut) };
                let r = RING.push_back(&mut x, &new);
                x.cut_after = None;
                let got = RING.to_vec(&mut x);
                assert_eq!(RING.len(&mut x), Some(got.len()), "push cut after {cut} word writes: the length counts a slot that does not read, or the inbox was lost");
                assert!(got == before || got == after_push, "push cut after {cut} word writes read as neither the old nor the new queue: {got:?}");
                if r == Push::Done {
                    assert_eq!(got, after_push, "a push that completed is the new queue (cut {cut})");
                }
            }
            {
                let mut after_front = before.clone();
                after_front.insert(0, new.clone());
                let mut probe = VecMem { slots: m.slots.clone(), ctl: m.ctl, writes: 0, refuse_at: None, cut_after: None };
                assert_eq!(RING.push_front(&mut probe, &new), Push::Done);
                assert_eq!(probe.writes, (SLOT_BLOCK_WORDS + CTL_BLOCK_WORDS) as u64, "a push_front writes one slot and one control copy, word by word");
                for cut in 0..=probe.writes {
                    let mut x = VecMem { slots: m.slots.clone(), ctl: m.ctl, writes: 0, refuse_at: None, cut_after: Some(cut) };
                    let r = RING.push_front(&mut x, &new);
                    x.cut_after = None;
                    let got = RING.to_vec(&mut x);
                    assert_eq!(RING.len(&mut x), Some(got.len()), "push_front cut after {cut} word writes: the length counts a slot that does not read, or the inbox was lost");
                    assert!(got == before || got == after_front, "push_front cut after {cut} word writes read as neither the old nor the new queue: {got:?}");
                    if r == Push::Done {
                        assert_eq!(got, after_front, "a push_front that completed is the new queue (cut {cut})");
                    }
                }
            }
            if !before.is_empty() {
                let mut after_pop = before.clone();
                after_pop.remove(0);
                let mut probe = VecMem { slots: m.slots.clone(), ctl: m.ctl, writes: 0, refuse_at: None, cut_after: None };
                assert!(matches!(RING.pop_front(&mut probe), Pop::Got(_)));
                let total = probe.writes;
                assert_eq!(total, (SLOT_BLOCK_WORDS + CTL_BLOCK_WORDS) as u64, "a pop writes one control copy and zeroes one slot, word by word");
                for cut in 0..=total {
                    let mut x = VecMem { slots: m.slots.clone(), ctl: m.ctl, writes: 0, refuse_at: None, cut_after: Some(cut) };
                    let _ = RING.pop_front(&mut x);
                    x.cut_after = None;
                    let got = RING.to_vec(&mut x);
                    assert_eq!(RING.len(&mut x), Some(got.len()), "pop cut after {cut} word writes: the length counts a slot that does not read, or the inbox was lost");
                    assert!(got == before || got == after_pop, "pop cut after {cut} word writes read as neither: {got:?}");
                }
            }
        }
    }

    /// **A damaged slot never reads as a delivery.** Every single-bit flip of every word of a queued slot is repaired (the delivery still reads equal); two flips in one slot make the front slot
    /// `Pop::Corrupt`, which is CONSUMED (the queue moves on) and never a wrong message; a damaged control record that cannot be repaired refuses every operation instead of guessing.
    #[test]
    fn a_damaged_slot_is_repaired_or_consumed_and_never_read_as_another_delivery() {
        let a = CapAuthority::new(*b"synt.microkernel.inbox.ring.k003");
        let mut s = 0xDEAD_BEEF_1234_5678u64;
        let mut m = VecMem::new();
        assert!(RING.init(&mut m));
        let d0 = sample(&a, &mut s);
        let d1 = sample(&a, &mut s);
        assert_eq!(RING.push_back(&mut m, &d0), Push::Done);
        assert_eq!(RING.push_back(&mut m, &d1), Push::Done);
        for word in 0..SLOT_BLOCK_WORDS {
            for bit in 0..64 {
                let mut x = VecMem { slots: m.slots.clone(), ctl: m.ctl, writes: 0, refuse_at: None, cut_after: None };
                x.slots[0][word] ^= 1u64 << bit;
                assert_eq!(RING.get(&mut x, 0), Some(d0.clone()), "slot word {word} bit {bit} repaired");
                assert_eq!(x.slots[0], m.slots[0], "slot word {word} bit {bit}: the repair was written back and no bit is left unchecked");
            }
        }
        for copy in 0..2 {
            for word in 0..CTL_BLOCK_WORDS {
                for bit in 0..64 {
                    let mut x = VecMem { slots: m.slots.clone(), ctl: m.ctl, writes: 0, refuse_at: None, cut_after: None };
                    x.ctl[copy][word] ^= 1u64 << bit;
                    assert_eq!(RING.len(&mut x), Some(2), "control copy {copy} word {word} bit {bit} repaired");
                    assert_eq!(x.ctl, m.ctl, "control copy {copy} word {word} bit {bit}: the repair was written back and no bit is left unchecked");
                }
            }
        }
        // two flips in the front slot: consumed as Corrupt, then the next delivery reads
        let mut x = VecMem { slots: m.slots.clone(), ctl: m.ctl, writes: 0, refuse_at: None, cut_after: None };
        x.slots[0][1] ^= 1 << 3;
        x.slots[0][2] ^= 1 << 9;
        assert_eq!(RING.pop_front(&mut x), Pop::Corrupt);
        assert_eq!(RING.pop_front(&mut x), Pop::Got(d1.clone()));
        assert_eq!(RING.pop_front(&mut x), Pop::Empty);
        // after init (copy 0, gen 1), push d0 (copy 1, gen 2), push d1 (copy 0, gen 3): copy 0 is current. Two flips in the CURRENT copy fall back to the previous commit, whole (one push is
        // lost, the queue is the old one and nothing is guessed)
        let mut x = VecMem { slots: m.slots.clone(), ctl: m.ctl, writes: 0, refuse_at: None, cut_after: None };
        x.ctl[0][0] ^= 1 << 3;
        x.ctl[0][1] ^= 1 << 9;
        assert_eq!(RING.len(&mut x), Some(1), "the previous commit");
        assert_eq!(RING.front(&mut x), Some(d0.clone()));
        // two flips in BOTH copies: no copy verifies, every operation is refused and nothing is written
        x.ctl[1][0] ^= 1 << 3;
        x.ctl[1][1] ^= 1 << 9;
        let w0 = x.writes;
        assert_eq!(RING.push_back(&mut x, &d0), Push::Damaged);
        assert_eq!(x.writes, w0, "a damaged control record is never written over");
    }

    /// **The ring holds everything the real kernel path can queue in ONE inbox, and not one more.** The bound the kernel enforces today (`lib.rs`): `deliver` refuses once `inbox.len() >= INBOX_SLOTS`
    /// (`INBOX_CAP` = 32 at `lib.rs:52` incoming deliveries, which `inbox_has_room` counts, plus `MAX_OUTSTANDING_SENDS` = 32 at `lib.rs:55` reserved bounce slots; `INBOX_SLOTS = INBOX_CAP +
    /// MAX_OUTSTANDING_SENDS` = 64 at `lib.rs:57`), and `RING_SLOTS` is that constant. This test fills one task's inbox to its limit through the real paths: 32 word messages sent to it by another
    /// task (the incoming half; the 33rd is refused), and 32 of its OWN sends bounced back by a receiver that exits (the bounce half, `bounce_inbox_of`; its 33rd send is refused for the 32
    /// outstanding). The inbox then holds exactly 64 and every further delivery is refused. Every one of those 64 deliveries goes into a ring (all `Done`, the 65th `Full`) and reads back equal, in
    /// order, to the `VecDeque` the kernel holds.
    #[test]
    #[allow(deprecated)] // the kernel's own test spawn
    fn the_ring_holds_exactly_what_the_real_kernel_path_can_fill_one_inbox_to() {
        use crate::{Kernel, SysResult, INBOX_CAP, INBOX_SLOTS, MAX_OUTSTANDING_SENDS};
        assert_eq!((INBOX_CAP, MAX_OUTSTANDING_SENDS, INBOX_SLOTS, RING_SLOTS), (32, 32, 64, 64), "the ring is as big as the inbox limit");
        let mut k = Kernel::with_secret(*b"synt.microkernel.inbox.ring.k004synt.microkernel.inbox.ring.k004");
        let (s, r, o, o2) = (k.spawn(), k.spawn(), k.spawn(), k.spawn());
        // the incoming half: o sends 32 to s; the 33rd (from o2, which has room to send) is refused because s's inbox has no room for another incoming delivery
        for i in 0..INBOX_CAP as u64 {
            assert_eq!(k.queue_word(o, s, Delivery::Msg { from: o, msg: i }), SysResult::Ok(0), "incoming {i}");
        }
        assert_eq!(k.queue_word(o2, s, Delivery::Msg { from: o2, msg: 99 }), SysResult::WouldBlock, "the 33rd incoming is refused");
        // the bounce half: s sends 32 to r, its 33rd is refused (32 outstanding), then r exits and the 32 come back to s as bounces
        for i in 0..MAX_OUTSTANDING_SENDS as u64 {
            assert_eq!(k.queue_word(s, r, Delivery::Msg { from: s, msg: 1000 + i }), SysResult::Ok(0), "send {i}");
        }
        assert_eq!(k.queue_word(s, r, Delivery::Msg { from: s, msg: 2000 }), SysResult::WouldBlock, "the 33rd outstanding send is refused");
        k.bounce_inbox_of(r);
        let queued: Vec<Delivery> = k.tasks.get(&s).expect("s").inbox_to_vec(&k.spaces.obj_ram).iter().cloned().collect();
        assert_eq!(queued.len(), INBOX_SLOTS, "the real path filled the inbox to its limit");
        assert_eq!(queued.iter().filter(|d| matches!(d, Delivery::Bounce { .. })).count(), MAX_OUTSTANDING_SENDS);
        // nothing more can be queued, incoming or bounce
        assert!(!k.deliver(s, Delivery::Msg { from: o2, msg: 7 }));
        assert!(!k.deliver(s, Delivery::Bounce { msg: 7 }));
        // the ring takes all of them, in order, and is full at the 65th
        let mut m = VecMem::new();
        assert!(RING.init(&mut m));
        for d in &queued {
            assert_eq!(RING.push_back(&mut m, d), Push::Done);
        }
        assert_eq!(RING.push_back(&mut m, &Delivery::Bounce { msg: 7 }), Push::Full, "the ring is full exactly where the kernel's inbox is");
        assert_eq!(RING.to_vec(&mut m), queued, "the ring reads back the kernel's inbox, in order");
    }
}
