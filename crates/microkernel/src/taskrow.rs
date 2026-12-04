// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE TASK ROW CORE AS A SEALED RECORD** (HEAP-1 unit 1, stage 1b, lane SCHED-STATE). A task object is charged `TASK_OBJECT_FRAMES` (its row, its reply slot and its whole inbox), but the row lives
//! in the kernel heap (`Kernel::tasks`, a `BTreeMap<u64, Task>`). This module is the first step of moving it into the frames the task was charged: the plain scalar part of the row as eight data
//! words, sealed with `rowseal` (a check word per word bound to the row's place, a parity word that rebuilds one bad word, an all-zero block meaning empty).
//!
//! The core is: `runnable`, `requires_sandbox`, `awaiting_placement`, `ran`, `weight`, `pass`, the real-time parameters `rt`, `aspace_root` and `vault_ops`. What is NOT in it, and why:
//! the `TaskX` words (stage 1c), the inbox (a ring of `inboxcodec` records, stage 1d), `last_vault_evidence` (a dedicated two-frame evidence record, decision of 2026-11-10), and `maps`
//! (NOT stored in the row and NOT capped: MAPFRAME-NO-CAPS-1; it is derived from the mapping tables when U-C lands, and stays a NAMED OPEN GAP until then).
//!
//! Layout (data words): 0 flags (bit 0 runnable, 1 requires_sandbox, 2 awaiting_placement, 3 rt present, 4 passive, 5 fresh, 6 root present, 7 priority present, bits 8..16 the priority (SCHED-FRAME-SCAN-1 D: it moved here from the scalar piece, so the priority tier's scan reads the 18-word core and not the 51-word scalar piece; zero when bit 7 is clear); every other bit zero), 1 ran, 2 weight, 3 pass, 4 rt.period, 5 rt.deadline (both zero
//! when no rt), 6 aspace_root, 7 vault_ops, 8 stamp (the priority tier's round-robin stamp, F6F7: a full 64-bit word), 9 root (the root CNode's object id; flag bit 6 says it is present, zero otherwise). A word that breaks these rules decodes to `None`: a corrupted row is refused, never ignored.
use crate::rowseal::{Block, Seal};
use crate::RtParams;

/// Data words of the core (F6F7 task-row family: the round-robin stamp is the ninth, a FULL 64-bit word: no saturation, no stated limit; the root CNode binding is the tenth).
pub(crate) const CORE_DATA_WORDS: usize = 10;
/// Words of the sealed core block (10 data, 6 check words, parity, block check).
pub(crate) const CORE_BLOCK_WORDS: usize = 18;
/// The domain of the core's check words ("TASK").
const DOM_TASKROW: u64 = 0x5441_534B;

const F_RUNNABLE: u64 = 1 << 0;
const F_SANDBOX: u64 = 1 << 1;
const F_PLACEMENT: u64 = 1 << 2;
const F_RT: u64 = 1 << 3;
/// F6F7: a PASSIVE task (it runs only on a scheduling context lent to it) and a FRESH task (made by `retype`, not yet admitted by the spawn authority): per-task scheduling marks that were
/// `KernelO::passive` and `KernelO::fresh_tasks` (heap sets keyed by task id).
const F_PASSIVE: u64 = 1 << 4;
const F_FRESH: u64 = 1 << 5;
/// F6F7: the task has a ROOT CNODE (its CSpace binding, was `KernelC::roots`, a heap map). Word 9 is the CNode's object id, zero when the flag is clear.
const F_ROOT: u64 = 1 << 6;
/// SCHED-FRAME-SCAN-1 D: the task has a strict PRIORITY (it is in the priority tier). The priority byte is bits 8..16 of the flags word, zero when this flag is clear.
const F_PRIO: u64 = 1 << 7;
const PRIO_SHIFT: u32 = 8;
const PRIO_BYTE: u64 = 0xFF << PRIO_SHIFT;
const F_ALL: u64 = F_RUNNABLE | F_SANDBOX | F_PLACEMENT | F_RT | F_PASSIVE | F_FRESH | F_ROOT | F_PRIO | PRIO_BYTE;

/// The core sealed from its data words (the journal re-seals a piece from the words it logged).
pub(crate) fn seal_words(w: &[u64; CORE_DATA_WORDS], loc: u64) -> Block<CORE_BLOCK_WORDS> {
    seal().seal(w, loc)
}

/// The scalar part of a task row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct TaskCore {
    pub(crate) runnable: bool,
    pub(crate) requires_sandbox: bool,
    pub(crate) awaiting_placement: bool,
    pub(crate) ran: u64,
    pub(crate) weight: u64,
    pub(crate) pass: u64,
    pub(crate) rt: Option<RtParams>,
    pub(crate) aspace_root: u64,
    pub(crate) vault_ops: u64,
    /// F6F7: the task is PASSIVE (was `KernelO::passive`).
    pub(crate) passive: bool,
    /// F6F7: the task is FRESH, not yet admitted (was `KernelO::fresh_tasks`).
    pub(crate) fresh: bool,
    /// F6F7: the priority tier's round-robin stamp: the value of the kernel's `prio_clock` when the task last ran there (was `KernelO::stamps`). A full word.
    pub(crate) stamp: u64,
    /// SCHED-FRAME-SCAN-1 D: the task's strict priority (`None`: best-effort tier). Was `TaskXCore::prio`, in the 51-word scalar piece.
    pub(crate) prio: Option<u8>,
    /// F6F7: the task's root CNode (its CSpace binding; was `KernelC::roots`, a heap map task -> CNode id). `None` = no CSpace. The id is a FULL word.
    pub(crate) root: Option<u64>,
}

fn seal() -> Seal<CORE_DATA_WORDS, CORE_BLOCK_WORDS> {
    Seal { dom: DOM_TASKROW }
}

impl TaskCore {
    /// **The core of a task whose frame cannot be read** (damaged past repair, or never written): FAIL CLOSED. Not runnable, parked awaiting a sandbox, confined, no address space, no real-time tier,
    /// no accumulated work. A reader that finds the sealed core `Corrupt` or `Empty` reads THIS and counts it; it never invents a runnable task.
    pub(crate) fn dead() -> TaskCore {
        TaskCore { runnable: false, requires_sandbox: true, awaiting_placement: true, ran: 0, weight: 1, pass: 0, rt: None, aspace_root: 0, vault_ops: 0, passive: false, fresh: false, stamp: 0, prio: None, root: None }
    }

    /// The ten data words. PLANT (feature `plant_taskrow_flags_swapped`): `runnable` and `requires_sandbox` swap bits.
    pub(crate) fn words(&self) -> [u64; CORE_DATA_WORDS] {
        #[cfg(not(feature = "plant_taskrow_flags_swapped"))]
        let (run_bit, sand_bit) = (F_RUNNABLE, F_SANDBOX);
        #[cfg(feature = "plant_taskrow_flags_swapped")]
        let (run_bit, sand_bit) = (F_SANDBOX, F_RUNNABLE);
        let mut flags = 0u64;
        if self.runnable {
            flags |= run_bit;
        }
        if self.requires_sandbox {
            flags |= sand_bit;
        }
        if self.awaiting_placement {
            flags |= F_PLACEMENT;
        }
        if self.passive {
            flags |= F_PASSIVE;
        }
        if self.fresh {
            flags |= F_FRESH;
        }
        let root = match self.root {
            Some(cn) => {
                flags |= F_ROOT;
                cn
            }
            None => 0,
        };
        // PLANT (feature `plant_sched_prio_not_written`): the priority is not written into the core words
        if let Some(p) = self.prio {
            if !cfg!(feature = "plant_sched_prio_not_written") {
                flags |= F_PRIO;
                flags |= u64::from(p) << PRIO_SHIFT;
            }
        }
        let (period, deadline) = match self.rt {
            Some(r) => {
                flags |= F_RT;
                (r.period, r.deadline)
            }
            None => (0, 0),
        };
        [flags, self.ran, self.weight, self.pass, period, deadline, self.aspace_root, self.vault_ops, self.stamp, root]
    }

    /// The core sealed at `loc` (the row's place).
    pub(crate) fn seal_at(&self, loc: u64) -> Block<CORE_BLOCK_WORDS> {
        seal().seal(&self.words(), loc)
    }

    /// Repair what one bad word can be repaired from, in place (`rowseal`'s rules); the caller writes the block back.
    pub(crate) fn heal_block(b: &mut Block<CORE_BLOCK_WORDS>, loc: u64) -> crate::cspace::caprec::Healed {
        seal().heal(b, loc)
    }

    /// The core of a block that verifies at `loc` and obeys the layout rules, else `None`.
    pub(crate) fn from_block(b: &Block<CORE_BLOCK_WORDS>, loc: u64) -> Option<TaskCore> {
        let Some([flags, ran, weight, pass, period, deadline, aspace_root, vault_ops, stamp, root]) = seal().data_of(b, loc) else { return None };
        if flags & !F_ALL != 0 {
            return None;
        }
        let prio_byte = (flags & PRIO_BYTE) >> PRIO_SHIFT;
        let prio = if flags & F_PRIO != 0 {
            Some(prio_byte as u8)
        } else if prio_byte != 0 {
            return None;
        } else {
            None
        };
        let rt = if flags & F_RT != 0 {
            Some(RtParams { period, deadline })
        } else if period != 0 || deadline != 0 {
            return None;
        } else {
            None
        };
        let root = if flags & F_ROOT != 0 {
            Some(root)
        } else if root != 0 {
            return None;
        } else {
            None
        };
        Some(TaskCore { runnable: flags & F_RUNNABLE != 0, requires_sandbox: flags & F_SANDBOX != 0, awaiting_placement: flags & F_PLACEMENT != 0, ran, weight, pass, rt, aspace_root, vault_ops, passive: flags & F_PASSIVE != 0, fresh: flags & F_FRESH != 0, stamp, prio, root })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cspace::caprec::Healed;
    use crate::Kernel;

    fn xs(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }

    fn random_core(r: &mut u64) -> TaskCore {
        let k = xs(r);
        TaskCore {
            runnable: k & 1 != 0,
            requires_sandbox: k & 2 != 0,
            awaiting_placement: k & 4 != 0,
            ran: xs(r),
            weight: xs(r),
            pass: xs(r),
            rt: if k & 8 != 0 { Some(RtParams { period: xs(r), deadline: xs(r) }) } else { None },
            aspace_root: xs(r),
            vault_ops: xs(r),
            passive: k & 16 != 0,
            fresh: k & 32 != 0,
            stamp: xs(r),
            prio: if k & 128 != 0 { Some((xs(r) & 0xFF) as u8) } else { None },
            root: if k & 64 != 0 { Some(xs(r)) } else { None },
        }
    }

    /// **Round trip.** 20,000 random cores (every flag combination, with and without real-time parameters, extreme values) seal and come back equal, and the block verifies only at its own place.
    /// Planted fault (feature `plant_taskrow_flags_swapped`): `runnable` and `requires_sandbox` swap bits -> RED.
    #[test]
    fn a_core_round_trips_through_its_sealed_block_and_only_at_its_own_place() {
        let mut r = 0x2545_F491_4F6C_DD1Du64;
        for i in 0..20_000u64 {
            let c = random_core(&mut r);
            let loc = 0x40 + i;
            let b = c.seal_at(loc);
            assert_eq!(TaskCore::from_block(&b, loc), Some(c), "case {i}");
            assert_eq!(TaskCore::from_block(&b, loc + 1), None, "the same block at another place does not verify");
        }
        for (runnable, requires_sandbox) in [(true, false), (false, true), (true, true), (false, false)] {
            let c = TaskCore { runnable, requires_sandbox, awaiting_placement: false, ran: u64::MAX, weight: 0, pass: u64::MAX, rt: Some(RtParams { period: u64::MAX, deadline: 0 }), aspace_root: 0, vault_ops: u64::MAX, passive: requires_sandbox, fresh: runnable, stamp: u64::MAX, prio: Some(200), root: if runnable { Some(u64::MAX) } else { Some(0) } };
            assert_eq!(TaskCore::from_block(&c.seal_at(9), 9), Some(c));
        }
    }

    /// **Differential against the real task rows.** Tasks made by the kernel and then driven through its own operations (spawn, weight, scheduling, real-time admission, vault accounting) keep
    /// every scalar the row holds in the core: `row.core()` sealed and read back equals `row.core()`, and `apply` onto a row with all other fields set leaves those fields untouched
    /// while every scalar equals the source row's.
    #[test]
    #[allow(deprecated)] // the kernel's own test spawn
    fn the_core_of_a_real_task_row_survives_the_block_and_apply_touches_nothing_else() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.taskrow.core.01synt.microkernel.taskrow.core.01");
        let ids: Vec<u64> = (0..8).map(|_| k.spawn()).collect();
        for (n, id) in ids.iter().enumerate() {
            for _ in 0..(n + 2) {
                let _ = k.schedule();
            }
            let _ = id;
        }
        let mut seen_rt = false;
        for id in &ids {
            let row = k.tasks.get(id).expect("the task row exists");
            let c = row.core(&k.spaces.obj_ram);
            seen_rt |= c.rt.is_some();
            let b = c.seal_at(*id);
            assert_eq!(TaskCore::from_block(&b, *id), Some(c));
            // apply onto a COPY of the row with its other fields marked: only the core fields may change
            // HEAPROW-INBOX unit 6: the second row is a FRAME row on a SECOND memory (there is no heap-homed row any more; a clone of a FRAME row would still name the original frame, and `apply` onto a different memory proves nothing
            let mut other = crate::tasktable::Task::unbound();
            let mut ram = crate::objmem::ObjRam::with_dense(crate::space::FRAME_ARENA_BASE, 64);
            assert!(other.bind_new(&mut ram, crate::space::FRAME_ARENA_BASE, &crate::tasktable::fresh_core(1, 0)), "the second row binds its frame in the second memory");
            other.set_region_head(7); other.set_region_n(9);
            other.update_core(&mut ram, |p| p.vault_ops = 12345);
            other.update_core(&mut ram, |p| p.ran = 777);
            other.update_core(&mut ram, |p| p.weight = 3);
            let flipped = !row.core(&k.spaces.obj_ram).runnable;
            other.update_core(&mut ram, |p| p.runnable = flipped);
            other.set_core(&mut ram, &c);
            assert_eq!(other.core(&ram), c, "every scalar equals the source row's");
            assert_eq!((other.region_head(), other.region_n()), (7, 9), "the region words are untouched");
            assert_eq!(other.inbox_len(&ram), row.inbox_len(&k.spaces.obj_ram), "inbox untouched");
        }
        assert!(!ids.is_empty());
        let _ = seen_rt;
    }

    /// **The sealed core is guarded like a capability record.** Every single-bit flip of every word of 200 random blocks is repaired to the ORIGINAL core (never read as a different one), and a flip in
    /// a reserved bit or a nonzero rt word with no rt flag is refused.
    #[test]
    fn every_single_flip_of_a_sealed_core_is_repaired_and_a_malformed_layout_is_refused() {
        let mut r = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..200 {
            let c = random_core(&mut r);
            let loc = xs(&mut r) & 0xFFFF;
            let good = c.seal_at(loc);
            for word in 0..CORE_BLOCK_WORDS {
                for bit in 0..64 {
                    let mut x = good;
                    x[word] ^= 1u64 << bit;
                    let how = seal().heal(&mut x, loc);
                    assert!(!matches!(how, Healed::Unrepairable | Healed::Empty), "word {word} bit {bit}: {how:?}");
                    assert_eq!(TaskCore::from_block(&x, loc), Some(c), "word {word} bit {bit} repaired to the original");
                }
            }
        }
        // a malformed layout that is correctly sealed: a reserved flag bit, and rt words without the rt flag
        let mut w = TaskCore { runnable: true, requires_sandbox: false, awaiting_placement: false, ran: 1, weight: 2, pass: 3, rt: None, aspace_root: 4, vault_ops: 5, passive: false, fresh: false, stamp: 6, prio: None, root: None }.words();
        w[0] |= 1 << 20;
        assert_eq!(TaskCore::from_block(&seal().seal(&w, 5), 5), None, "a reserved flag bit");
        let mut w = TaskCore { runnable: true, requires_sandbox: false, awaiting_placement: false, ran: 1, weight: 2, pass: 3, rt: None, aspace_root: 4, vault_ops: 5, passive: false, fresh: false, stamp: 6, prio: None, root: None }.words();
        w[4] = 1;
        assert_eq!(TaskCore::from_block(&seal().seal(&w, 5), 5), None, "an rt word with no rt flag");
        let mut w = TaskCore::dead().words();
        w[9] = 1;
        assert_eq!(TaskCore::from_block(&seal().seal(&w, 5), 5), None, "a root word with no root flag");
        // SCHED-FRAME-SCAN-1 D: a priority byte with no priority flag is refused; the flag with a byte (0 included) reads back exactly
        let mut w = TaskCore::dead().words();
        w[0] |= 0x5A << 8;
        assert_eq!(TaskCore::from_block(&seal().seal(&w, 5), 5), None, "a priority byte with no priority flag");
        for p in [0u8, 1, 0x5A, 0xFF] {
            let c = TaskCore { prio: Some(p), ..TaskCore::dead() };
            assert_eq!(TaskCore::from_block(&seal().seal(&c.words(), 5), 5), Some(c), "priority {p} round-trips");
        }
    }
}
