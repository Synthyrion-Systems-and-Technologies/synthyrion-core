// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE SCALAR PART OF A TASK'S IPC-EXTENSION STATE AS A SEALED RECORD** (HEAP-1 unit 1, stage 1c-a, lane SCHED-STATE). `TaskX` (`ipcx.rs`) holds what a task needs besides its core row: the
//! bound and waited-on notifications and their queue links, the fault and timeout handlers, the strict priority and its ceiling, the partition, the fault it is suspended by, the resume word, the
//! restart count, the TCB-suspension state with its 18-word register context, the IPC buffer and the outstanding-send count. All of that is plain words and small options; this module lays
//! them out as 32 data words sealed with `rowseal` (a check word per word bound to the row's place, a parity word that rebuilds one bad word).
//!
//! NOT in this record, and why: `call` (`CallState`, whose `Done` carries a `CallResult` with a capability list), `last_xfer` (the `XferList` of the last receive) and `reply` (the ONE
//! `ReplySlot`): those carry sealed capabilities and are stage 1c-b, on top of `inboxcodec`'s capability encoding, because they are a security surface.
//!
//! Layout (data words): 0 flags: bit 0 bound, 1 waiting_notif, 2 fault_handler, 3 timeout_handler, 4 prio, 5 sched_partition, 6 fault, 7 resume, 8 suspended, 9 suspended.0 (was_runnable),
//! 10 suspended.1 (was_held), 11 ctx; bits 16..24 the priority, bits 24..32 mcp, bits 32..64 outstanding. 1 bound, 2 waiting_notif, 3 nq_prev, 4 nq_next, 5 fault_handler, 6 timeout_handler,
//! 7 sched_partition, 8 fault.addr, 9 fault.ip, 10 fault.kind code, 11 resume, 12 restarts, 13 ipc_buffer, 14..32 the register context. A value whose presence flag is clear must be ZERO, a flag
//! bit that is not listed must be zero, and a fault kind code must be 1..=8 when a fault is present: a word that breaks a rule decodes to `None`, a corrupted row is refused, never ignored.
use super::{Fault, FaultKind, TaskX};
use crate::rowseal::{Block, Seal};

pub(crate) const X_DATA_WORDS: usize = 32;
/// 32 data words, 17 check words (D + 2) / 2, the parity word and the zero word.
pub(crate) const X_BLOCK_WORDS: usize = 51;
/// The domain of the record's check words ("TSKX").
const DOM_TASKX: u64 = 0x5453_4B58;


fn seal() -> Seal<X_DATA_WORDS, X_BLOCK_WORDS> {
    Seal { dom: DOM_TASKX }
}

/// The record sealed from its data words (the journal re-seals a piece from the words it logged).
pub(crate) fn seal_words(w: &[u64; X_DATA_WORDS], loc: u64) -> Block<X_BLOCK_WORDS> {
    seal().seal(w, loc)
}

/// The scalar part of a `TaskX`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct TaskXCore {
    pub(crate) bound: Option<u64>,
    pub(crate) waiting_notif: Option<u64>,
    pub(crate) nq_prev: u64,
    pub(crate) nq_next: u64,
    pub(crate) fault_handler: Option<u64>,
    pub(crate) timeout_handler: Option<u64>,
    pub(crate) mcp: u8,
    pub(crate) sched_partition: Option<u64>,
    pub(crate) fault: Option<Fault>,
    pub(crate) resume: Option<u64>,
    pub(crate) restarts: u64,
    pub(crate) suspended: Option<(bool, bool)>,
    pub(crate) ctx: Option<[u64; 18]>,
    pub(crate) ipc_buffer: u64,
    pub(crate) outstanding: u32,
}

fn kind_of(code: u64) -> Option<FaultKind> {
    Some(match code {
        1 => FaultKind::PageRead,
        2 => FaultKind::PageWrite,
        3 => FaultKind::PageExec,
        4 => FaultKind::UnknownSyscall,
        5 => FaultKind::UndefinedInstruction,
        6 => FaultKind::CpuException,
        7 => FaultKind::VmExit,
        8 => FaultKind::Timeout,
        _ => return None,
    })
}

/// The words of a saved register context (`TaskX::ctx`, `[u64; 18]`): data words 14..32 of the block.
const CTX_WORDS: usize = 18;
const _: () = assert!(14 + CTX_WORDS == X_DATA_WORDS, "the context is the last 18 data words of the scalar block");
/// The data word of context word `i` (`i < CTX_WORDS`, every caller's loop): at most `X_DATA_WORDS - 1` (asserted above), so the wrapping form never wraps (census R1).
fn ctx_w(i: usize) -> usize {
    i.wrapping_add(14)
}

/// An optional word of a piece: present -> `Some(Some(v))`; absent and zero -> `Some(None)`; absent and NOT zero -> `None` (an absent value is zero: the layout rule is broken).
fn opt_word(present: bool, v: u64) -> Option<Option<u64>> {
    if present {
        Some(Some(v))
    } else if v != 0 {
        None
    } else {
        Some(None)
    }
}

impl TaskXCore {
    /// The scalar IPC state of a task nothing has happened to: `of(&TaskX::default())` as a constant (what a damaged piece of a framed row reads as; a test holds the two equal).
    pub(crate) const IDLE: TaskXCore = TaskXCore {
        bound: None,
        waiting_notif: None,
        nq_prev: 0,
        nq_next: 0,
        fault_handler: None,
        timeout_handler: None,
        mcp: 0,
        sched_partition: None,
        fault: None,
        resume: None,
        restarts: 0,
        suspended: None,
        ctx: None,
        ipc_buffer: 0,
        outstanding: 0,
    };

    /// The scalar part of a task's IPC state as it stands in the heap.
    pub(crate) fn of(x: &TaskX) -> TaskXCore {
        TaskXCore {
            bound: x.bound,
            waiting_notif: x.waiting_notif,
            nq_prev: x.nq_prev,
            nq_next: x.nq_next,
            fault_handler: x.fault_handler,
            timeout_handler: x.timeout_handler,
            mcp: x.mcp,
            sched_partition: x.sched_partition,
            fault: x.fault,
            resume: x.resume,
            restarts: x.restarts,
            suspended: x.suspended,
            ctx: x.ctx,
            ipc_buffer: x.ipc_buffer,
            outstanding: x.outstanding,
        }
    }

    /// Write the scalars into a `TaskX` (`call`, `last_xfer` and `reply` are left as they are).
    pub(crate) fn apply(&self, x: &mut TaskX) {
        x.bound = self.bound;
        x.waiting_notif = self.waiting_notif;
        x.nq_prev = self.nq_prev;
        x.nq_next = self.nq_next;
        x.fault_handler = self.fault_handler;
        x.timeout_handler = self.timeout_handler;
        x.mcp = self.mcp;
        x.sched_partition = self.sched_partition;
        x.fault = self.fault;
        x.resume = self.resume;
        x.restarts = self.restarts;
        x.suspended = self.suspended;
        x.ctx = self.ctx;
        x.ipc_buffer = self.ipc_buffer;
        x.outstanding = self.outstanding;
    }

    /// The 32 data words. PLANT (feature `plant_taskx_handlers_swapped`): the fault handler and the timeout handler swap words.
    pub(crate) fn words(&self) -> [u64; X_DATA_WORDS] {
        let mut w = [0u64; X_DATA_WORDS];
        let mut flags = 0u64;
        let mut put = |i: usize, v: u64| {
            if let Some(s) = w.get_mut(i) {
                *s = v;
            }
        };
        if let Some(v) = self.bound {
            flags |= 1 << 0;
            put(1, v);
        }
        if let Some(v) = self.waiting_notif {
            flags |= 1 << 1;
            put(2, v);
        }
        put(3, self.nq_prev);
        put(4, self.nq_next);
        #[cfg(not(feature = "plant_taskx_handlers_swapped"))]
        let (fh, th) = (5usize, 6usize);
        #[cfg(feature = "plant_taskx_handlers_swapped")]
        let (fh, th) = (6usize, 5usize);
        if let Some(v) = self.fault_handler {
            flags |= 1 << 2;
            put(fh, v);
        }
        if let Some(v) = self.timeout_handler {
            flags |= 1 << 3;
            put(th, v);
        }
        flags |= u64::from(self.mcp) << 24;
        if let Some(v) = self.sched_partition {
            flags |= 1 << 5;
            put(7, v);
        }
        if let Some(f) = self.fault {
            flags |= 1 << 6;
            put(8, f.addr);
            put(9, f.ip);
            put(10, f.kind.code());
        }
        if let Some(v) = self.resume {
            flags |= 1 << 7;
            put(11, v);
        }
        put(12, self.restarts);
        if let Some((was_runnable, was_held)) = self.suspended {
            flags |= 1 << 8;
            if was_runnable {
                flags |= 1 << 9;
            }
            if was_held {
                flags |= 1 << 10;
            }
        }
        if let Some(c) = self.ctx {
            flags |= 1 << 11;
            for i in 0..CTX_WORDS {
                if let Some(v) = c.get(i) {
                    put(ctx_w(i), *v);
                }
            }
        }
        put(13, self.ipc_buffer);
        flags |= u64::from(self.outstanding) << 32;
        put(0, flags);
        w
    }

    /// The record sealed at `loc` (the task's place).
    pub(crate) fn seal_at(&self, loc: u64) -> Block<X_BLOCK_WORDS> {
        seal().seal(&self.words(), loc)
    }

    /// Repair what one bad word can be repaired from, in place (`rowseal`'s rules); the caller writes the block back.
    pub(crate) fn heal_block(b: &mut Block<X_BLOCK_WORDS>, loc: u64) -> crate::cspace::caprec::Healed {
        seal().heal(b, loc)
    }

    /// The scalars of a block that verifies at `loc` and obeys the layout rules, else `None`.
    pub(crate) fn from_block(b: &Block<X_BLOCK_WORDS>, loc: u64) -> Option<TaskXCore> {
        let Some(w) = seal().data_of(b, loc) else { return None };
        let at = |i: usize| w.get(i).copied().unwrap_or(0);
        let flags = at(0);
        // the listed flag bits (0..12), the priority byte, the mcp byte and the outstanding count; nothing else
        if flags & 0xF000 != 0 {
            return None;
        }
        // every bit asked for is a literal below 64: rotating 1 by it is exactly that bit, with no assertion (a shift carries one, census R1) and with the cost row `core::num::rotate_left` has
        let has = |bit: u32| flags & 1u64.rotate_left(bit) != 0;
        // an absent value is zero (`opt_word`)
        let Some(bound) = opt_word(has(0), at(1)) else { return None };
        let Some(waiting_notif) = opt_word(has(1), at(2)) else { return None };
        let (fh, th) = (5usize, 6usize); // the decoder is never planted: the plant is in the ENCODER only, so the round trip catches it
        let Some(fault_handler) = opt_word(has(2), at(fh)) else { return None };
        let Some(timeout_handler) = opt_word(has(3), at(th)) else { return None };
        // SCHED-FRAME-SCAN-1 D: the priority lives in the core piece now; the old places (bit 4, bits 16..24) must be zero here, so a block in the OLD layout is refused, never misread
        if has(4) || (flags >> 16) & 0xFF != 0 {
            return None;
        }
        let mcp = ((flags >> 24) & 0xFF) as u8;
        let Some(sched_partition) = opt_word(has(5), at(7)) else { return None };
        let fault = if has(6) {
            let Some(kind) = kind_of(at(10)) else { return None };
            Some(Fault { kind, addr: at(8), ip: at(9) })
        } else if at(8) != 0 || at(9) != 0 || at(10) != 0 {
            return None;
        } else {
            None
        };
        let Some(resume) = opt_word(has(7), at(11)) else { return None };
        let suspended = if has(8) {
            Some((has(9), has(10)))
        } else if has(9) || has(10) {
            return None;
        } else {
            None
        };
        let ctx = if has(11) {
            let mut c = [0u64; CTX_WORDS];
            for i in 0..CTX_WORDS {
                if let Some(s) = c.get_mut(i) {
                    *s = at(ctx_w(i));
                }
            }
            Some(c)
        } else {
            for i in 14..X_DATA_WORDS {
                if at(i) != 0 {
                    return None;
                }
            }
            None
        };
        Some(TaskXCore {
            bound,
            waiting_notif,
            nq_prev: at(3),
            nq_next: at(4),
            fault_handler,
            timeout_handler,
            mcp,
            sched_partition,
            fault,
            resume,
            restarts: at(12),
            suspended,
            ctx,
            ipc_buffer: at(13),
            outstanding: (flags >> 32) as u32,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::CallState;
    use super::*;
    use crate::cspace::caprec::Healed;

    fn xs(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }

    fn random_x(r: &mut u64) -> TaskXCore {
        let k = xs(r);
        let some = |bit: u32, v: u64| if k & (1 << bit) != 0 { Some(v) } else { None };
        let kinds = [FaultKind::PageRead, FaultKind::PageWrite, FaultKind::PageExec, FaultKind::UnknownSyscall, FaultKind::UndefinedInstruction, FaultKind::CpuException, FaultKind::VmExit, FaultKind::Timeout];
        let mut ctx = [0u64; 18];
        for c in ctx.iter_mut() {
            *c = xs(r);
        }
        TaskXCore {
            bound: some(0, xs(r)),
            waiting_notif: some(1, xs(r)),
            nq_prev: xs(r),
            nq_next: xs(r),
            fault_handler: some(2, xs(r)),
            timeout_handler: some(3, xs(r)),
            mcp: (xs(r) & 0xFF) as u8,
            sched_partition: some(5, xs(r)),
            fault: if k & (1 << 6) != 0 { Some(Fault { kind: kinds[(xs(r) % 8) as usize], addr: xs(r), ip: xs(r) }) } else { None },
            resume: some(7, xs(r)),
            restarts: xs(r),
            suspended: if k & (1 << 8) != 0 { Some((k & (1 << 9) != 0, k & (1 << 10) != 0)) } else { None },
            ctx: if k & (1 << 11) != 0 { Some(ctx) } else { None },
            ipc_buffer: xs(r),
            outstanding: xs(r) as u32,
        }
    }

    /// **Round trip.** 20,000 random scalar parts (every option present and absent in every combination, all eight fault kinds, extreme values, the 18-word context) seal and come back equal, and
    /// the block verifies only at its own place. Planted fault (feature `plant_taskx_handlers_swapped`): the fault and timeout handlers swap words -> RED.
    #[test]
    fn the_scalars_of_a_taskx_round_trip_through_their_sealed_block_and_only_at_their_own_place() {
        let mut r = 0x2545_F491_4F6C_DD1Du64;
        for i in 0..20_000u64 {
            let c = random_x(&mut r);
            let b = c.seal_at(0x80 + i);
            assert_eq!(TaskXCore::from_block(&b, 0x80 + i), Some(c), "case {i}");
            assert_eq!(TaskXCore::from_block(&b, 0x81 + i), None);
        }
    }

    /// **Differential against the real `TaskX`.** `of` then `apply` onto a `TaskX` that holds a call in flight leaves `call`, `last_xfer` and `reply` as they were and makes every scalar equal to
    /// the source's; a default `TaskX` encodes to the all-default core.
    #[test]
    fn apply_sets_every_scalar_and_leaves_call_last_xfer_and_reply_alone() {
        let mut r = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..2_000 {
            let c = random_x(&mut r);
            let mut x = TaskX::default();
            x.call = CallState::Waiting(77);
            x.reply = None;
            c.apply(&mut x);
            assert_eq!(TaskXCore::of(&x), c);
            assert_eq!(x.call, CallState::Waiting(77), "call untouched");
        }
        let d = TaskXCore::of(&TaskX::default());
        assert_eq!(TaskXCore::IDLE, d, "IDLE is the default task's scalar state, field for field");
        assert_eq!(TaskXCore::from_block(&d.seal_at(3), 3), Some(d));
        assert!(d.bound.is_none() && d.ctx.is_none() && d.suspended.is_none() && d.fault.is_none());
    }

    /// **Guarded like a capability record, and strict about the layout.** Every single-bit flip of every word of 6 random blocks (51 words) is repaired to the ORIGINAL scalars; a value with a clear
    /// presence flag, a stray flag bit and a bad fault-kind code are each refused when correctly sealed.
    #[test]
    fn every_single_flip_is_repaired_and_a_malformed_layout_is_refused() {
        let mut r = 0xDEAD_BEEF_1234_5678u64;
        for _ in 0..6 {
            let c = random_x(&mut r);
            let loc = xs(&mut r) & 0xFFFF;
            let good = c.seal_at(loc);
            for word in 0..X_BLOCK_WORDS {
                for bit in 0..64 {
                    let mut x = good;
                    x[word] ^= 1u64 << bit;
                    let how = seal().heal(&mut x, loc);
                    assert!(!matches!(how, Healed::Unrepairable | Healed::Empty), "word {word} bit {bit}: {how:?}");
                    assert_eq!(TaskXCore::from_block(&x, loc), Some(c), "word {word} bit {bit}");
                }
            }
        }
        let base = TaskXCore::of(&TaskX::default()).words();
        let seal_w = |w: [u64; X_DATA_WORDS]| TaskXCore::from_block(&seal().seal(&w, 5), 5);
        assert!(seal_w(base).is_some());
        let mut w = base;
        w[1] = 9; // bound absent but its word is set
        assert_eq!(seal_w(w), None, "a value with a clear presence flag");
        let mut w = base;
        w[0] |= 1 << 13; // a flag bit that is not listed
        assert_eq!(seal_w(w), None, "a stray flag bit");
        let mut w = base;
        w[0] |= 1 << 6;
        w[10] = 99; // a fault with a kind code outside 1..=8
        assert_eq!(seal_w(w), None, "a bad fault kind code");
    }

    /// SCHED-FRAME-SCAN-1 D: a scalar block in the OLD layout (the priority in flag bit 4 and bits 16..24) is refused by the new decoder, never read as a different state: the priority moved to the core piece.
    #[test]
    fn a_scalar_block_in_the_old_layout_with_a_priority_is_refused() {
        let base = TaskXCore::IDLE.words();
        for (bit_set, byte) in [(true, 0x07u64), (true, 0u64), (false, 0x07u64)] {
            let mut w = base;
            if bit_set {
                w[0] |= 1 << 4;
            }
            w[0] |= byte << 16;
            assert_eq!(TaskXCore::from_block(&seal().seal(&w, 9), 9), None, "old priority bits (flag {bit_set}, byte {byte:#x}) are refused");
        }
        assert_eq!(TaskXCore::from_block(&seal().seal(&base, 9), 9), Some(TaskXCore::IDLE), "the new layout of an idle task reads back");
    }
}
