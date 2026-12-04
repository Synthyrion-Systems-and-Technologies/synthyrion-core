// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE IPC GATE STATE OF A TASK AS A SEALED RECORD** (F6/F7 IPC-GATE-STATE-1). Four per-task facts of the gate used to be four kernel `BTreeMap`s keyed by task id (`KernelX.call_recv`, `gate_reply`,
//! `gate_wait`, `reply_xfer`): where a gate call asked the reply's capabilities to land, the one-shot reply capability a task last received a call with, the mark of a task blocked in a gate wait (and
//! the word a signal handed it), and the capabilities a reply carries to a caller blocked in `call`. Each is at most one value per task and dies with the task, so they are one more sealed piece of the
//! task's own frame (piece 4, journal tag 4), read and written through `taskframe.rs` like the three before it; a boot task homed on the heap keeps the same four fields in its `TaskX`.
//!
//! 17 data words sealed with `rowseal`: 0 flags (bit 0 a reply capability is present, bit 1 a call-receive spec is present, bits 2..4 the gate-wait tag: 0 none, 1 blocked, 2 handed a word;
//! bits 8..16 the number of transfer records of `reply_xfer`; bits 16..32 the spec's first slot; bits 32..48 the transfer list's purge epoch; bits 48..56 the spec's depth; every other bit zero),
//! 1 the spec's CNode pointer, 2 the word a signal handed a waiting task, 3..9 three `(src, rights)` transfer pairs (pairs past the count are zero), 9..17 the reply capability (`SEALED_CAP_WORDS`
//! words; all zero when absent). A word that breaks a rule, a capability that is no capability or is the inert filler, a rights word with an unknown bit decodes to `None`: a corrupted row is
//! refused, never ignored.
use super::{XferCap, XferList, MAX_XFER_CAPS};
use crate::rowseal::{block_words, Block, Seal};
use synthyrion_capauth::{SealedCap, SEALED_CAP_WORDS};
use synthyrion_caps::Rights;

pub(crate) const GATE_DATA_WORDS: usize = 17;
/// 17 data words, 10 check words, the parity word and the block check: `rowseal::block_words(17)`.
pub(crate) const GATE_BLOCK_WORDS: usize = 29;
const _: () = assert!(GATE_BLOCK_WORDS == block_words(GATE_DATA_WORDS), "the gate block's width is rowseal::block_words of its data words");
/// The domain of the record's check words ("TSKG").
const DOM_TASKGATE: u64 = 0x5453_4B47;

const W_CPTR: usize = 1;
const W_WAIT: usize = 2;
const W_XFER: usize = 3;
const W_CAP: usize = W_XFER + 2 * MAX_XFER_CAPS;
const _: () = assert!(W_CAP + SEALED_CAP_WORDS == GATE_DATA_WORDS, "the layout fills the record exactly: flags, cptr, wait word, three transfer pairs, one capability");

/// Flag bits and fields (const items: no shift by a named constant is done at run time).
const F_REPLY: u64 = 1;
const F_RECV: u64 = 2;
const WAIT_BLOCKED: u64 = 1 << 2;
const WAIT_WORD: u64 = 2 << 2;
const WAIT_MASK: u64 = 3 << 2;
/// The bits ever set: 0..1, 2..3, 8..15, 16..31, 32..47, 48..55.
const FLAGS_OK: u64 = 0xF | (0xFF << 8) | (0xFFFF << 16) | (0xFFFF << 32) | (0xFF << 48);

/// The data word of capability word `k` (`k < SEALED_CAP_WORDS`: inside the capability area, asserted above, so the wrapping form never wraps).
fn cap_w(k: usize) -> usize {
    W_CAP.wrapping_add(k)
}
/// The data word of transfer entry `i`'s half `hi` (0 = source, 1 = rights), for `i < MAX_XFER_CAPS`, `hi < 2`: inside the transfer area (asserted above).
fn xfer_w(i: usize, hi: usize) -> usize {
    W_XFER.wrapping_add(i.wrapping_mul(2)).wrapping_add(hi)
}

fn seal() -> Seal<GATE_DATA_WORDS, GATE_BLOCK_WORDS> {
    Seal { dom: DOM_TASKGATE }
}

/// The record sealed from its data words (the journal re-seals a piece from the words it logged).
pub(crate) fn seal_words(w: &[u64; GATE_DATA_WORDS], loc: u64) -> Block<GATE_BLOCK_WORDS> {
    seal().seal(w, loc)
}

/// The gate state of a task.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TaskXGate {
    /// The one-shot reply capability the task last received a call with, kept until it replies.
    pub(crate) gate_reply: Option<SealedCap>,
    /// The capabilities a reply carries to this task, a caller blocked in `call`, held until the gate resumes it.
    pub(crate) reply_xfer: XferList,
    /// Where this task's gate call asked the reply's capabilities to land: (CNode pointer, first slot, depth).
    pub(crate) call_recv: Option<(u64, usize, u8)>,
    /// `Some(None)`: blocked in a gate wait; `Some(Some(w))`: a signal handed it the word `w`; `None`: not waiting.
    pub(crate) gate_wait: Option<Option<u64>>,
}

impl TaskXGate {
    /// A task that holds none of the four: `of(&TaskX::default())` as a constant (what a damaged piece of a framed row reads as; a test holds the two equal).
    pub(crate) const IDLE: TaskXGate = TaskXGate { gate_reply: None, reply_xfer: XferList::EMPTY, call_recv: None, gate_wait: None };

    pub(crate) fn of(x: &super::TaskX) -> TaskXGate {
        TaskXGate { gate_reply: x.gate_reply, reply_xfer: x.reply_xfer, call_recv: x.call_recv, gate_wait: x.gate_wait }
    }

    /// Write the four into a `TaskX` (its other fields are left as they are).
    pub(crate) fn apply(&self, x: &mut super::TaskX) {
        x.gate_reply = self.gate_reply;
        x.reply_xfer = self.reply_xfer;
        x.call_recv = self.call_recv;
        x.gate_wait = self.gate_wait;
    }

    /// Equality for tests (`SealedCap` is compared through its words).
    #[cfg(test)]
    pub(crate) fn same(&self, o: &TaskXGate) -> bool {
        let cap = |c: &Option<SealedCap>| c.map(|c| c.to_words());
        cap(&self.gate_reply) == cap(&o.gate_reply) && self.reply_xfer == o.reply_xfer && self.call_recv == o.call_recv && self.gate_wait == o.gate_wait
    }

    /// The 17 data words. PLANT (feature `plant_taskxgate_wait_word_dropped`): the word a signal handed a waiting task is left out of the layout (the tag still says one was handed).
    pub(crate) fn words(&self) -> [u64; GATE_DATA_WORDS] {
        let mut w = [0u64; GATE_DATA_WORDS];
        let mut put = |i: usize, v: u64| {
            if let Some(s) = w.get_mut(i) {
                *s = v;
            }
        };
        let mut flags = 0u64;
        if let Some(c) = &self.gate_reply {
            flags |= F_REPLY;
            let cw = c.to_words();
            for k in 0..SEALED_CAP_WORDS {
                put(cap_w(k), cw.get(k).copied().unwrap_or(0));
            }
        }
        if let Some((cptr, first, depth)) = self.call_recv {
            flags |= F_RECV;
            flags |= ((first as u64) & 0xFFFF) << 16;
            flags |= u64::from(depth) << 48;
            put(W_CPTR, cptr);
        }
        match self.gate_wait {
            None => {}
            Some(None) => flags |= WAIT_BLOCKED,
            Some(Some(x)) => {
                flags |= WAIT_WORD;
                #[cfg(not(feature = "plant_taskxgate_wait_word_dropped"))]
                put(W_WAIT, x);
                #[cfg(feature = "plant_taskxgate_wait_word_dropped")]
                let _ = x;
            }
        }
        flags |= (self.reply_xfer.len() as u64) << 8;
        flags |= (self.reply_xfer.epoch() as u64) << 32;
        for i in 0..MAX_XFER_CAPS {
            if let Some(x) = self.reply_xfer.as_slice().get(i) {
                put(xfer_w(i, 0), x.src());
                put(xfer_w(i, 1), u64::from(x.rights().bits()));
            }
        }
        put(0, flags);
        w
    }

    pub(crate) fn seal_at(&self, loc: u64) -> Block<GATE_BLOCK_WORDS> {
        seal().seal(&self.words(), loc)
    }

    /// Repair what one bad word can be repaired from, in place (`rowseal`'s rules); the caller writes the block back.
    pub(crate) fn heal_block(b: &mut Block<GATE_BLOCK_WORDS>, loc: u64) -> crate::cspace::caprec::Healed {
        seal().heal(b, loc)
    }

    /// The four facts of a block that verifies at `loc` and obeys the layout rules, else `None`.
    pub(crate) fn from_block(b: &Block<GATE_BLOCK_WORDS>, loc: u64) -> Option<TaskXGate> {
        let Some(w) = seal().data_of(b, loc) else { return None };
        let at = |i: usize| w.get(i).copied().unwrap_or(0);
        let flags = at(0);
        if flags & !FLAGS_OK != 0 {
            return None;
        }
        let n = ((flags >> 8) & 0xFF) as usize;
        let epoch = ((flags >> 32) & 0xFFFF) as u16;
        if n > MAX_XFER_CAPS {
            return None;
        }
        // the reply capability: eight words that describe a real capability when the flag says one is present, all zero when it is not
        let mut words = [0u64; SEALED_CAP_WORDS];
        let mut all_zero = true;
        for k in 0..SEALED_CAP_WORDS {
            let v = at(cap_w(k));
            if v != 0 {
                all_zero = false;
            }
            if let Some(s) = words.get_mut(k) {
                *s = v;
            }
        }
        let gate_reply = if flags & F_REPLY != 0 {
            match SealedCap::from_words(&words) {
                Some(c) if !c.is_filler() => Some(c),
                _ => return None,
            }
        } else {
            if !all_zero {
                return None;
            }
            None
        };
        // the call-receive spec
        let call_recv = if flags & F_RECV != 0 {
            Some((at(W_CPTR), ((flags >> 16) & 0xFFFF) as usize, ((flags >> 48) & 0xFF) as u8))
        } else {
            if flags & ((0xFFFFu64 << 16) | (0xFFu64 << 48)) != 0 || at(W_CPTR) != 0 {
                return None;
            }
            None
        };
        // the gate wait
        let gate_wait = match flags & WAIT_MASK {
            0 => {
                if at(W_WAIT) != 0 {
                    return None;
                }
                None
            }
            WAIT_BLOCKED => {
                if at(W_WAIT) != 0 {
                    return None;
                }
                Some(None)
            }
            WAIT_WORD => Some(Some(at(W_WAIT))),
            _ => return None,
        };
        // the transfer list a reply carries
        let mut reply_xfer = XferList::EMPTY;
        for i in 0..MAX_XFER_CAPS {
            let (src, rw) = (at(xfer_w(i, 0)), at(xfer_w(i, 1)));
            if i < n {
                if rw > 0xFFFF_FFFF {
                    return None;
                }
                let bits = rw as u32;
                let rights = Rights::from_bits_truncate(bits);
                if rights.bits() != bits || !reply_xfer.push(XferCap::new(src, rights)) {
                    return None;
                }
            } else if src != 0 || rw != 0 {
                return None;
            }
        }
        reply_xfer.set_epoch(epoch);
        Some(TaskXGate { gate_reply, reply_xfer, call_recv, gate_wait })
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

    fn random_gate(a: &CapAuthority, s: &mut u64) -> TaskXGate {
        let gate_reply = if next(s) % 2 == 0 {
            let kinds = [ObjKind::Memory, ObjKind::Endpoint, ObjKind::Device, ObjKind::Vault, ObjKind::Task, ObjKind::Notification];
            let k = kinds[(next(s) % 6) as usize];
            let max = Rights::from_bits_truncate(next(s) as u32 | 1);
            Some(a.mint(k, next(s) | 1, max).attenuate(Rights::from_bits_truncate(next(s) as u32)))
        } else {
            None
        };
        let mut reply_xfer = XferList::EMPTY;
        for _ in 0..(next(s) % 4) {
            let _ = reply_xfer.push(XferCap::new(next(s) | 1, Rights::from_bits_truncate(next(s) as u32)));
        }
        reply_xfer.set_epoch(next(s) as u16);
        let call_recv = if next(s) % 2 == 0 { Some((next(s) | 1, (next(s) & 0xFFFF) as usize, next(s) as u8)) } else { None };
        let gate_wait = match next(s) % 3 {
            0 => None,
            1 => Some(None),
            _ => Some(Some(next(s))),
        };
        TaskXGate { gate_reply, reply_xfer, call_recv, gate_wait }
    }

    /// **Round trip.** 6,000 random states (a reply capability present and absent, 0 to 3 transfer records with their epoch, a call-receive spec present and absent with any slot and depth, every
    /// gate-wait state) seal and come back equal, and the block verifies only at its own place. Planted fault (feature `plant_taskxgate_wait_word_dropped`): the handed word is not stored -> RED.
    #[test]
    fn the_gate_state_round_trips_and_only_at_its_own_place() {
        let a = CapAuthority::new(*b"synt.microkernel.taskx.gate.k001");
        let mut s = 0x2545_F491_4F6C_DD1Du64;
        for i in 0..6_000u64 {
            let g = random_gate(&a, &mut s);
            let b = g.seal_at(0x100 + i);
            let back = TaskXGate::from_block(&b, 0x100 + i).unwrap_or_else(|| panic!("case {i} did not decode"));
            assert!(back.same(&g), "case {i}: {back:?} vs {g:?}");
            assert!(TaskXGate::from_block(&b, 0x101 + i).is_none());
        }
    }

    /// **Differential against the real `TaskX`.** `of` then `apply` onto a `TaskX` that holds other state leaves every other field as it was and makes the four equal to the source's.
    #[test]
    fn apply_sets_the_four_and_leaves_every_other_field_alone() {
        let a = CapAuthority::new(*b"synt.microkernel.taskx.gate.k002");
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..1_000 {
            let g = random_gate(&a, &mut s);
            let mut x = super::super::TaskX::default();
            x.bound = Some(5);
            x.mcp = 9;
            x.restarts = 4;
            g.apply(&mut x);
            assert!(TaskXGate::of(&x).same(&g));
            assert_eq!((x.bound, x.mcp, x.restarts), (Some(5), 9, 4), "other fields untouched");
        }
        assert!(TaskXGate::of(&super::super::TaskX::default()).same(&TaskXGate::IDLE), "IDLE is the gate state of a default task");
    }

    /// **Guarded like a capability record, and strict about the layout.** Every single-bit flip of every word of 3 random blocks is repaired to the ORIGINAL state; capability words with no flag, a
    /// transfer pair past its count, an unknown flag bit, a wait word without its tag, spec bits with no spec, the inert filler as a reply capability and a wait tag 3 are each refused when correctly sealed.
    #[test]
    fn every_single_flip_is_repaired_and_a_malformed_layout_is_refused() {
        let a = CapAuthority::new(*b"synt.microkernel.taskx.gate.k003");
        let mut s = 0xDEAD_BEEF_1234_5678u64;
        for _ in 0..3 {
            let g = random_gate(&a, &mut s);
            let loc = next(&mut s) & 0xFFFF;
            let good = g.seal_at(loc);
            for word in 0..GATE_BLOCK_WORDS {
                for bit in 0..64 {
                    let mut x = good;
                    x[word] ^= 1u64 << bit;
                    let how = seal().heal(&mut x, loc);
                    assert!(!matches!(how, Healed::Unrepairable | Healed::Empty), "word {word} bit {bit}: {how:?}");
                    let back = TaskXGate::from_block(&x, loc).unwrap_or_else(|| panic!("word {word} bit {bit}: not readable after repair"));
                    assert!(back.same(&g), "word {word} bit {bit}");
                }
            }
        }
        let base = TaskXGate::IDLE.words();
        let try_w = |w: [u64; GATE_DATA_WORDS]| TaskXGate::from_block(&seal().seal(&w, 5), 5);
        assert!(try_w(base).is_some());
        let mut w = base;
        w[W_CAP] = 7;
        assert!(try_w(w).is_none(), "capability words with no reply flag");
        let mut w = base;
        w[W_XFER + 4] = 1;
        assert!(try_w(w).is_none(), "a transfer pair past its count");
        let mut w = base;
        w[0] |= 1 << 20 | 1 << 60;
        assert!(try_w(w).is_none(), "spec bits with no spec, and an unknown bit");
        let mut w = base;
        w[W_WAIT] = 9;
        assert!(try_w(w).is_none(), "a handed word with no wait tag");
        let mut w = base;
        w[0] |= WAIT_MASK;
        assert!(try_w(w).is_none(), "the unused wait tag 3");
        let mut w = base;
        w[0] |= F_REPLY;
        let fill = SealedCap::FILLER.to_words();
        for k in 0..SEALED_CAP_WORDS {
            w[W_CAP + k] = fill[k];
        }
        assert!(try_w(w).is_none(), "the inert filler is no reply capability");
    }
}
