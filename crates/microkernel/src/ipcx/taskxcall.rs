// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE CAPABILITY-CARRYING PART OF A TASK'S IPC STATE AS A SEALED RECORD** (HEAP-1 unit 1, stage 1c-b, lane SCHED-STATE). Stage 1c-a (`taskxrow.rs`) took the scalars of `TaskX`. What is left
//! carries sealed capabilities, which is a security surface, so it reuses `inboxcodec`'s capability encoding (a capability is its `SEALED_CAP_WORDS` words, the inert filler in an unused place,
//! capabilities first and only fillers after): the call state (`CallState`: idle, waiting for a reply id, or done with a `CallResult` that may carry a `CapList`), `last_xfer` (the `XferList` of
//! the last receive, with its purge epoch) and the task's ONE `reply` slot (`ReplySlot`, REPLY-SLOT-ON-TASK-1).
//!
//! 40 data words sealed with `rowseal`: 0 flags (bits 0..8 the call tag: 0 idle, 1 waiting, 2 replied, 3 aborted; bit 8 a reply slot is present, 9 grant, 10 fault, 11 reported; bits 16..24 the
//! number of transfer records; bits 32..48 their purge epoch; every other bit zero), 1 the waiting reply id or the replied message word, 2..26 three capabilities of eight words (only for a replied
//! call; zero otherwise), 26..32 three `(src, rights)` transfer pairs (pairs past the count are zero), 32 `caller32 | seq << 32`, 33 receiver, 34 donated, 35..40 zero. A reply slot absent means words 32..35 are zero.
//! A word that breaks a rule, a capability that is no capability, a filler before a capability or a rights word with an unknown bit decodes to `None`: a corrupted row is refused, never ignored.
use super::{CallResult, CallState, ReplySlot, XferCap, XferList, MAX_XFER_CAPS};
use crate::rowseal::{Block, Seal};
use synthyrion_capauth::{SealedCap, SEALED_CAP_WORDS};
use synthyrion_caps::Rights;

pub(crate) const CALL_DATA_WORDS: usize = 40;
/// 40 data words, 21 check words (D + 2) / 2, the parity word and the zero word.
pub(crate) const CALL_BLOCK_WORDS: usize = 63;
/// The domain of the record's check words ("TSKC").
const DOM_TASKCALL: u64 = 0x5453_4B43;

const W_CALL: usize = 1;
const W_CAPS: usize = 2;
const W_XFER: usize = W_CAPS + MAX_XFER_CAPS * SEALED_CAP_WORDS;
const W_REPLY: usize = W_XFER + 2 * MAX_XFER_CAPS;
/// The reply slot's second and third words and the first word of the unused tail: const items, so the additions are done (and checked) at compile time.
const W_REPLY1: usize = W_REPLY + 1;
const W_REPLY2: usize = W_REPLY + 2;
// REPLIES-LINK-1: the free tail words, now: 35 the reply slot's `prev | next << 32` (task ids, 0 = none; zero when no slot), 36 the task's OWED-list head | count << 32, 37 the owed-list tail,
/// 38 and 39 reserved (the fault_handler list). All inside the block's seal; a frame written before this change has them all zero and decodes as "owes nothing".
const W_LINKS: usize = W_REPLY + 3;
const W_OWED: usize = W_REPLY + 4;
const W_OWED_TAIL: usize = W_REPLY + 5;
const W_TAIL: usize = W_REPLY + 6;

/// The data word of capability `i`'s word `k`. Every caller holds `i < MAX_XFER_CAPS` and `k < SEALED_CAP_WORDS` (the loops that call it), so the word is inside the capability area, which
/// lies inside the call block (asserted below): the wrapping forms never wrap and carry no overflow assertion (census R1).
fn cap_w(i: usize, k: usize) -> usize {
    W_CAPS.wrapping_add(i.wrapping_mul(SEALED_CAP_WORDS)).wrapping_add(k)
}
/// The data word of transfer entry `i`'s half `hi` (0 = source, 1 = rights), for `i < MAX_XFER_CAPS`, `hi < 2`: inside the transfer area (asserted below), so the wrapping forms never wrap.
fn xfer_w(i: usize, hi: usize) -> usize {
    W_XFER.wrapping_add(i.wrapping_mul(2)).wrapping_add(hi)
}

fn seal() -> Seal<CALL_DATA_WORDS, CALL_BLOCK_WORDS> {
    Seal { dom: DOM_TASKCALL }
}

/// The record sealed from its data words (the journal re-seals a piece from the words it logged).
pub(crate) fn seal_words(w: &[u64; CALL_DATA_WORDS], loc: u64) -> Block<CALL_BLOCK_WORDS> {
    seal().seal(w, loc)
}

/// The capability-carrying part of a `TaskX`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TaskXCall {
    pub(crate) call: CallState,
    pub(crate) last_xfer: XferList,
    pub(crate) reply: Option<ReplySlot>,
    /// REPLIES-LINK-1: the replies this task OWES as a receiver, a doubly linked list through the callers' slots (oldest first): the head and tail caller ids (0 = none) and the count (0 iff head == 0 iff tail == 0).
    pub(crate) owed_head: u32,
    pub(crate) owed_tail: u32,
    pub(crate) owed_count: u32,
}

/// The words the capability area of the call block holds: `MAX_XFER_CAPS` sealed capabilities.
const CAP_AREA_WORDS: usize = MAX_XFER_CAPS * SEALED_CAP_WORDS;
const _: () = assert!(W_CAPS + CAP_AREA_WORDS <= CALL_DATA_WORDS && W_REPLY + 3 <= CALL_DATA_WORDS, "the capability area and the reply slot lie inside the call block's data words (the loop rows are stated at CALL_DATA_WORDS)");

impl TaskXCall {
    /// The part of a task that never called, never transferred and holds no reply slot: `of(&TaskX::default())` as a constant (what a damaged piece of a framed row reads as; a test holds the two equal).
    pub(crate) const IDLE: TaskXCall = TaskXCall { call: CallState::Idle, last_xfer: XferList::EMPTY, reply: None, owed_head: 0, owed_tail: 0, owed_count: 0 };

    pub(crate) fn of(x: &super::TaskX) -> TaskXCall {
        TaskXCall { call: x.call, last_xfer: x.last_xfer, reply: x.reply, owed_head: x.owed_head, owed_tail: x.owed_tail, owed_count: x.owed_count }
    }

    /// Write the parts into a `TaskX` (its scalars are left as they are).
    pub(crate) fn apply(&self, x: &mut super::TaskX) {
        x.call = self.call;
        x.last_xfer = self.last_xfer;
        x.reply = self.reply;
        x.owed_head = self.owed_head;
        x.owed_tail = self.owed_tail;
        x.owed_count = self.owed_count;
    }

    /// Equality for tests: `ReplySlot` has no `PartialEq`, so it is compared field by field through `Debug`.
    #[cfg(test)]
    pub(crate) fn same(&self, o: &TaskXCall) -> bool {
        self.call == o.call && self.last_xfer == o.last_xfer && format!("{:?}", self.reply) == format!("{:?}", o.reply) && (self.owed_head, self.owed_tail, self.owed_count) == (o.owed_head, o.owed_tail, o.owed_count)
    }

    /// The 40 data words. PLANT (feature `plant_taskxcall_grant_fault_swapped`): the `grant` and `fault` bits swap.
    pub(crate) fn words(&self) -> [u64; CALL_DATA_WORDS] {
        let mut w = [0u64; CALL_DATA_WORDS];
        let mut put = |i: usize, v: u64| {
            if let Some(s) = w.get_mut(i) {
                *s = v;
            }
        };
        let mut flags = 0u64;
        match &self.call {
            CallState::Idle => {}
            CallState::Waiting(id) => {
                flags |= 1;
                put(W_CALL, *id);
            }
            CallState::Done(CallResult::Replied { msg, caps }) => {
                flags |= 2;
                put(W_CALL, *msg);
                for i in 0..MAX_XFER_CAPS {
                    let words = match caps.nth(i) {
                        Some(c) => c.to_words(),
                        None => SealedCap::FILLER.to_words(),
                    };
                    for k in 0..SEALED_CAP_WORDS {
                        put(cap_w(i, k), words.get(k).copied().unwrap_or(0));
                    }
                }
            }
            CallState::Done(CallResult::Aborted) => flags |= 3,
        }
        flags |= (self.last_xfer.len() as u64) << 16;
        flags |= (self.last_xfer.epoch() as u64) << 32;
        for i in 0..MAX_XFER_CAPS {
            if let Some(x) = self.last_xfer.as_slice().get(i) {
                put(xfer_w(i, 0), x.src());
                put(xfer_w(i, 1), u64::from(x.rights().bits()));
            }
        }
        if let Some(r) = &self.reply {
            #[cfg(not(feature = "plant_taskxcall_grant_fault_swapped"))]
            let (grant_bit, fault_bit) = (1u64 << 9, 1u64 << 10);
            #[cfg(feature = "plant_taskxcall_grant_fault_swapped")]
            let (grant_bit, fault_bit) = (1u64 << 10, 1u64 << 9);
            flags |= 1 << 8;
            if r.grant {
                flags |= grant_bit;
            }
            if r.fault {
                flags |= fault_bit;
            }
            if r.reported {
                flags |= 1 << 11;
            }
            if r.doomed {
                flags |= 1 << 12;
            }
            // PLANT (feature `plant_reply_slot_not_stored`): the reply slot's three words are left out of the layout; the flag still says one is present.
            #[cfg(not(feature = "plant_reply_slot_not_stored"))]
            {
                put(W_REPLY, u64::from(r.caller32) | (u64::from(r.seq) << 32));
                put(W_REPLY1, r.receiver);
                put(W_REPLY2, u64::from(r.donated));
                put(W_LINKS, u64::from(r.prev) | (u64::from(r.next) << 32));
            }
        }
        put(W_OWED, u64::from(self.owed_head) | (u64::from(self.owed_count) << 32));
        put(W_OWED_TAIL, u64::from(self.owed_tail));
        put(0, flags);
        w
    }

    pub(crate) fn seal_at(&self, loc: u64) -> Block<CALL_BLOCK_WORDS> {
        seal().seal(&self.words(), loc)
    }

    /// Repair what one bad word can be repaired from, in place (`rowseal`'s rules); the caller writes the block back.
    pub(crate) fn heal_block(b: &mut Block<CALL_BLOCK_WORDS>, loc: u64) -> crate::cspace::caprec::Healed {
        seal().heal(b, loc)
    }

    /// The parts of a block that verifies at `loc` and obeys the layout rules, else `None`.
    pub(crate) fn from_block(b: &Block<CALL_BLOCK_WORDS>, loc: u64) -> Option<TaskXCall> {
        let Some(w) = seal().data_of(b, loc) else { return None };
        let at = |i: usize| w.get(i).copied().unwrap_or(0);
        let flags = at(0);
        // only bits 0..13, 16..24 and 32..48 are ever set (bit 12: the reply slot is DOOMED, queued for retirement, RETIRE-QUEUE-1)
        if flags & !(0x1FFFu64 | (0xFFu64 << 16) | (0xFFFFu64 << 32)) != 0 {
            return None;
        }
        let tag = flags & 0xFF;
        let n = ((flags >> 16) & 0xFF) as usize;
        let epoch = ((flags >> 32) & 0xFFFF) as u16;
        if n > MAX_XFER_CAPS {
            return None;
        }
        // the call
        let mut caps_zero = true;
        for i in 0..CAP_AREA_WORDS {
            // i < CAP_AREA_WORDS: inside the capability area (asserted), so the wrapping form never wraps
            if at(W_CAPS.wrapping_add(i)) != 0 {
                caps_zero = false;
            }
        }
        let call = match tag {
            0 => {
                if at(W_CALL) != 0 || !caps_zero {
                    return None;
                }
                CallState::Idle
            }
            1 => {
                if !caps_zero {
                    return None;
                }
                CallState::Waiting(at(W_CALL))
            }
            2 => {
                let mut list = super::CapList::EMPTY;
                let mut seen_filler = false;
                for i in 0..MAX_XFER_CAPS {
                    let mut words = [0u64; SEALED_CAP_WORDS];
                    for k in 0..SEALED_CAP_WORDS {
                        if let Some(s) = words.get_mut(k) {
                            *s = at(cap_w(i, k));
                        }
                    }
                    let Some(cap) = SealedCap::from_words(&words) else { return None };
                    if cap.is_filler() {
                        seen_filler = true;
                    } else {
                        if seen_filler {
                            return None;
                        }
                        match list.push(cap) {
                            Ok(()) => {}
                            Err(_) => return None,
                        }
                    }
                }
                CallState::Done(CallResult::Replied { msg: at(W_CALL), caps: list })
            }
            3 => {
                if at(W_CALL) != 0 || !caps_zero {
                    return None;
                }
                CallState::Done(CallResult::Aborted)
            }
            _ => return None,
        };
        // the last transfer list
        let mut last_xfer = XferList::EMPTY;
        for i in 0..MAX_XFER_CAPS {
            let (src, rw) = (at(xfer_w(i, 0)), at(xfer_w(i, 1)));
            if i < n {
                if rw > 0xFFFF_FFFF {
                    return None;
                }
                let bits = rw as u32;
                let rights = Rights::from_bits_truncate(bits);
                if rights.bits() != bits || !last_xfer.push(XferCap::new(src, rights)) {
                    return None;
                }
            } else if src != 0 || rw != 0 {
                return None;
            }
        }
        last_xfer.set_epoch(epoch);
        // the reply slot
        let reply = if flags & (1 << 8) != 0 {
            let head = at(W_REPLY);
            if at(W_REPLY2) > 0xFFFF_FFFF {
                return None;
            }
            let donated = at(W_REPLY2) as u32;
            let links = at(W_LINKS);
            Some(ReplySlot { caller32: head as u32, seq: (head >> 32) as u32, receiver: at(W_REPLY1), grant: flags & (1 << 9) != 0, fault: flags & (1 << 10) != 0, reported: flags & (1 << 11) != 0, donated, prev: links as u32, next: (links >> 32) as u32, doomed: flags & (1 << 12) != 0 })
        } else {
            if flags & ((7 << 9) | (1 << 12)) != 0 || at(W_REPLY) != 0 || at(W_REPLY1) != 0 || at(W_REPLY2) != 0 || at(W_LINKS) != 0 {
                return None;
            }
            None
        };
        // the owed list (REPLIES-LINK-1): head and count are both zero or both not, the tail is zero exactly then, and a list of one has the same head and tail
        let (owed, tail) = (at(W_OWED), at(W_OWED_TAIL));
        let (owed_head, owed_count) = (owed as u32, (owed >> 32) as u32);
        if tail > 0xFFFF_FFFF || (owed_head == 0) != (owed_count == 0) || (tail == 0) != (owed_count == 0) || (owed_count == 1 && owed_head != tail as u32) {
            return None;
        }
        // the unused tail
        for i in W_TAIL..CALL_DATA_WORDS {
            if at(i) != 0 {
                return None;
            }
        }
        Some(TaskXCall { call, last_xfer, reply, owed_head, owed_tail: tail as u32, owed_count })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cspace::caprec::Healed;
    use synthyrion_capauth::CapAuthority;
    use synthyrion_caps::ObjKind;

    fn next(x: &mut u64) -> u64 {
        *x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *x >> 17
    }

    fn caps(a: &CapAuthority, n: usize, seed: &mut u64) -> super::super::CapList {
        let kinds = [ObjKind::Memory, ObjKind::Endpoint, ObjKind::Device, ObjKind::Vault, ObjKind::Task, ObjKind::Notification];
        let mut l = super::super::CapList::EMPTY;
        for _ in 0..n {
            let k = kinds[(next(seed) % 6) as usize];
            let max = Rights::from_bits_truncate(next(seed) as u32 | 1);
            let c = a.mint(k, next(seed) | 1, max).attenuate(Rights::from_bits_truncate(next(seed) as u32));
            let _ = l.push(c);
        }
        l
    }

    fn random_call(a: &CapAuthority, s: &mut u64) -> TaskXCall {
        let call = match next(s) % 4 {
            0 => CallState::Idle,
            1 => CallState::Waiting(next(s) | 1),
            2 => CallState::Done(CallResult::Replied { msg: next(s), caps: caps(a, (next(s) % 4) as usize, s) }),
            _ => CallState::Done(CallResult::Aborted),
        };
        let mut last_xfer = XferList::EMPTY;
        for _ in 0..(next(s) % 4) {
            let _ = last_xfer.push(XferCap::new(next(s) | 1, Rights::from_bits_truncate(next(s) as u32)));
        }
        last_xfer.set_epoch(next(s) as u16);
        let reply = if next(s) % 2 == 0 {
            Some(ReplySlot { caller32: next(s) as u32, seq: next(s) as u32, receiver: next(s), grant: next(s) % 2 == 0, fault: next(s) % 2 == 0, reported: next(s) % 2 == 0, donated: next(s) as u32, prev: next(s) as u32, next: next(s) as u32, doomed: next(s) % 2 == 0 })
        } else {
            None
        };
        // an owed list is either empty or a head, a tail and a count that agree (a list of one has one id)
        let (owed_head, owed_tail, owed_count) = match next(s) % 3 {
            0 => (0, 0, 0),
            1 => {
                let h = (next(s) as u32) | 1;
                (h, h, 1)
            }
            _ => ((next(s) as u32) | 1, (next(s) as u32) | 1, 2 + (next(s) % 50) as u32),
        };
        TaskXCall { call, last_xfer, reply, owed_head, owed_tail, owed_count }
    }

    /// **Round trip.** 6,000 random parts (every call state, 0 to 3 genuinely sealed capabilities, 0 to 3 transfer records with their epoch, a reply slot present and absent with every flag
    /// combination) seal and come back equal, and the block verifies only at its own place. A forged capability MAC survives as a capability `CapAuthority::verify` refuses (the codec rebuilds what
    /// was stored). Planted fault (feature `plant_taskxcall_grant_fault_swapped`): `grant` and `fault` swap bits -> RED.
    #[test]
    fn the_capability_carrying_parts_round_trip_and_only_at_their_own_place() {
        let a = CapAuthority::new(*b"synt.microkernel.taskx.call.k001");
        let mut s = 0x2545_F491_4F6C_DD1Du64;
        for i in 0..6_000u64 {
            let c = random_call(&a, &mut s);
            let b = c.seal_at(0x100 + i);
            let back = TaskXCall::from_block(&b, 0x100 + i).unwrap_or_else(|| panic!("case {i} did not decode"));
            assert!(back.same(&c), "case {i}: {back:?} vs {c:?}");
            assert!(TaskXCall::from_block(&b, 0x101 + i).is_none());
        }
    }

    /// **Differential against the real `TaskX`.** `of` then `apply` onto a `TaskX` that holds scalars leaves every scalar as it was and makes the three parts equal to the source's.
    #[test]
    fn apply_sets_the_three_parts_and_leaves_every_scalar_alone() {
        let a = CapAuthority::new(*b"synt.microkernel.taskx.call.k002");
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..1_000 {
            let c = random_call(&a, &mut s);
            let mut x = super::super::TaskX::default();
            x.bound = Some(5);
            x.mcp = 9;
            x.restarts = 4;
            c.apply(&mut x);
            assert!(TaskXCall::of(&x).same(&c));
            assert_eq!((x.bound, x.mcp, x.restarts), (Some(5), 9, 4), "scalars untouched");
        }
    }

    /// **Guarded like a capability record, and strict about the layout.** Every single-bit flip of every word of 3 random blocks (64 words) is repaired to the ORIGINAL parts; a filler before a
    /// capability, capability words on an idle call, a transfer pair past its count, an unknown flag bit and a reply flag without a slot are each refused when correctly sealed.
    #[test]
    fn every_single_flip_is_repaired_and_a_malformed_layout_is_refused() {
        let a = CapAuthority::new(*b"synt.microkernel.taskx.call.k003");
        let mut s = 0xDEAD_BEEF_1234_5678u64;
        for _ in 0..3 {
            let c = random_call(&a, &mut s);
            let loc = next(&mut s) & 0xFFFF;
            let good = c.seal_at(loc);
            for word in 0..CALL_BLOCK_WORDS {
                for bit in 0..64 {
                    let mut x = good;
                    x[word] ^= 1u64 << bit;
                    let how = seal().heal(&mut x, loc);
                    assert!(!matches!(how, Healed::Unrepairable | Healed::Empty), "word {word} bit {bit}: {how:?}");
                    let back = TaskXCall::from_block(&x, loc).unwrap_or_else(|| panic!("word {word} bit {bit}: not readable after repair"));
                    assert!(back.same(&c), "word {word} bit {bit}");
                }
            }
        }
        let idle = TaskXCall::IDLE;
        let base = idle.words();
        let try_w = |w: [u64; CALL_DATA_WORDS]| TaskXCall::from_block(&seal().seal(&w, 5), 5);
        assert!(try_w(base).is_some());
        let mut w = base;
        w[W_CAPS] = 7;
        assert!(try_w(w).is_none(), "capability words on an idle call");
        let mut w = base;
        w[W_XFER + 4] = 1;
        assert!(try_w(w).is_none(), "a transfer pair past its count");
        let mut w = base;
        w[0] |= 1 << 13;
        assert!(try_w(w).is_none(), "an unknown flag bit");
        let mut w = base;
        w[0] |= 1 << 9;
        assert!(try_w(w).is_none(), "a reply flag with no reply slot");
        // a filler before a capability on a replied call
        let c = caps(&a, 1, &mut s);
        let mut w = TaskXCall { call: CallState::Done(CallResult::Replied { msg: 1, caps: c }), ..TaskXCall::IDLE }.words();
        let cap0: Vec<u64> = (0..SEALED_CAP_WORDS).map(|k| w[W_CAPS + k]).collect();
        let fill = SealedCap::FILLER.to_words();
        for k in 0..SEALED_CAP_WORDS {
            w[W_CAPS + SEALED_CAP_WORDS + k] = cap0[k]; // the capability moved to place 1
            w[W_CAPS + k] = fill[k]; // a filler in place 0
        }
        assert!(try_w(w).is_none(), "a filler before a capability");
    }

    /// **REPLIES-LINK-1 (a): a frame written under the OLD rule (every tail word zero) still decodes, as "owes nothing" with a slot whose links are zero: no migration.** And the new decode rules refuse
    /// what no writer produces: a head without a count, a tail without a list, a list of one whose head is not its tail, links with no reply slot.
    #[test]
    fn a_frame_written_before_the_owed_list_decodes_as_owing_nothing_and_the_new_rules_refuse_what_no_writer_makes() {
        let a = CapAuthority::new(*b"synt.microkernel.taskx.call.k003");
        let mut s = 0x0F0F_u64;
        // an old frame: a random part with no owed list and a slot whose links are zero, tail words all zero, sealed as the old writer sealed it
        let mut c = random_call(&a, &mut s);
        c.owed_head = 0;
        c.owed_tail = 0;
        c.owed_count = 0;
        if let Some(r) = c.reply.as_mut() {
            r.prev = 0;
            r.next = 0;
        }
        let mut w = c.words();
        for i in W_LINKS..CALL_DATA_WORDS {
            w[i] = 0; // exactly the old layout: nothing in the tail
        }
        let back = TaskXCall::from_block(&seal().seal(&w, 9), 9).expect("an old frame decodes");
        assert!(back.same(&c), "the old frame reads back unchanged");
        assert_eq!((back.owed_head, back.owed_tail, back.owed_count), (0, 0, 0), "and owes nothing");
        // the refusals
        let base = TaskXCall::IDLE.words();
        let try_w = |w: [u64; CALL_DATA_WORDS]| TaskXCall::from_block(&seal().seal(&w, 5), 5);
        let mut x = base;
        x[W_OWED] = 7; // head 7, count 0
        assert!(try_w(x).is_none(), "a head without a count");
        let mut x = base;
        x[W_OWED] = 1u64 << 32; // count 1, head 0
        assert!(try_w(x).is_none(), "a count without a head");
        let mut x = base;
        x[W_OWED_TAIL] = 3; // tail with no list
        assert!(try_w(x).is_none(), "a tail without a list");
        let mut x = base;
        x[W_OWED] = 5 | (1u64 << 32);
        x[W_OWED_TAIL] = 6; // a list of one with two ends
        assert!(try_w(x).is_none(), "a list of one whose head is not its tail");
        let mut x = base;
        x[W_OWED] = 5 | (1u64 << 32);
        x[W_OWED_TAIL] = 5;
        assert!(try_w(x).is_some(), "a well formed list of one");
        let mut x = base;
        x[W_LINKS] = 9; // links with no reply slot
        assert!(try_w(x).is_none(), "slot links with no slot");
        let mut x = base;
        x[W_TAIL] = 1; // the reserved words stay zero
        assert!(try_w(x).is_none(), "a reserved word that is not zero");
    }
}
