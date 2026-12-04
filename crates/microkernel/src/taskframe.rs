// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE TASK OBJECT'S FRAME LAYOUT AND ITS CHARGE** (HEAP-1 unit 1, stage 1f, lane SCHED-STATE; decision TASK-OBJECT-CHARGE-1, 2026-11-10). A retyped task keeps its whole state in the frames its
//! region was charged for it: the core row, the scalar and capability-carrying parts of its IPC state, the inbox ring and the last vault evidence, each a sealed record (`rowseal`) at a fixed word
//! offset. This module fixes those offsets, derives the charge FROM them, and gives one store that reads and writes every piece at its place.
//!
//! ```text
//!  OFF_CORE   taskrow::CORE_BLOCK_WORDS      the core row (taskrow.rs)
//!  OFF_X      taskxrow::X_BLOCK_WORDS        the scalar IPC state (ipcx/taskxrow.rs)
//!  OFF_CALL   taskxcall::CALL_BLOCK_WORDS    call state, last transfer list, reply slot (ipcx/taskxcall.rs)
//!  OFF_GATE   taskxgate::GATE_BLOCK_WORDS    gate state: reply capability, reply transfer list, call-receive spec, wait mark (ipcx/taskxgate.rs)
//!  OFF_GRANTS taskxgrants::GRANTS_BLOCK_WORDS  file grants: up to four (file, capability) pairs the store minted for this task (ipcx/taskxgrants.rs)
//!  OFF_JNL    JNL_WORDS                      the shared slotjrn redo journal of the five pieces above
//!  OFF_RING   2 control copies + RING_SLOTS slots                (inboxring.rs)
//!  OFF_EVID   RECORD_WORDS                   two selectors, two banks (vaultevid.rs)
//! ```
//! **The charge is exactly the frames the layout occupies**: `task_frames()` is the word count of the layout, rounded up to whole frames and nothing else (no spare, no growth: a ring or an
//! evidence record that allocated lazily would be heap behaviour in a frame costume). The charge is fixed at retype, so a region that cannot fund all of it refuses the retype. A test walks every word
//! the store writes and requires that EVERY word of the layout is used (there is no spare word) and that the frames touched equal `task_frames()`. Planted fault (feature
//! `plant_taskframe_undercount`): the charge is one frame short -> RED.
//!
//! NOT in the layout, by decision: `maps` (MAPFRAME-NO-CAPS-1: derived from the mapping tables when U-C lands, a named open gap).
use crate::inboxring::{CtlBlock, InboxRing, Pop, Push, InboxMem, SlotBlock, CTL_BLOCK_WORDS, RING_SLOTS, SLOT_BLOCK_WORDS};
use crate::ipcx::taskxcall::{TaskXCall, CALL_BLOCK_WORDS};
use crate::ipcx::taskxgate::{TaskXGate, GATE_BLOCK_WORDS, GATE_DATA_WORDS};
use crate::ipcx::taskxgrants::{TaskXGrants, GRANTS_BLOCK_WORDS, GRANTS_DATA_WORDS};
use crate::ipcx::taskxrow::{TaskXCore, X_BLOCK_WORDS};
use crate::rowseal::Block;
use crate::taskrow::{TaskCore, CORE_BLOCK_WORDS};
use crate::objhdr::HdrMem;
use crate::vaultevid::{EvMem, EvidenceRecord, Got, RECORD_WORDS};
#[cfg(any(test, feature = "vault-host"))]
use crate::vaultevid::Put;
use crate::Delivery;
#[cfg(any(test, feature = "vault-host"))]
use crate::VaultEvidence;
use crate::cspace::caprec::Healed;
use alloc::vec::Vec;

/// What one scrub of a task object's frame found.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct FrameScrub {
    pub(crate) checked: u64,
    pub(crate) repaired: u64,
    pub(crate) corrupt: u64,
}

/// What reading a sealed piece found.
#[derive(Debug, PartialEq)]
pub(crate) enum Read<T> {
    Ok(T),
    /// Never written (all zero).
    Empty,
    /// Damaged past repair, a repair the memory refused to keep, or a layout rule broken: reads as ABSENT, the caller counts it.
    Corrupt,
}

impl<T> Read<T> {
    pub(crate) fn ok(self) -> Option<T> {
        match self {
            Read::Ok(v) => Some(v),
            _ => None,
        }
    }
}

pub(crate) const OFF_CORE: usize = 0;
pub(crate) const OFF_X: usize = OFF_CORE + CORE_BLOCK_WORDS;
pub(crate) const OFF_CALL: usize = OFF_X + X_BLOCK_WORDS;
/// The shared journal of the three single-block pieces (`slotjrn`): the data words (the largest piece, zero-padded for the smaller ones), the tag and the commit word.
pub(crate) const JNL_N: usize = max_words(max_words(max_words(max_words(crate::taskrow::CORE_DATA_WORDS, crate::ipcx::taskxrow::X_DATA_WORDS), crate::ipcx::taskxcall::CALL_DATA_WORDS), GATE_DATA_WORDS), GRANTS_DATA_WORDS);
pub(crate) const JNL_WORDS: usize = JNL_N + 2;
/// The journal's byte place in the task's words (a const item: the multiplication is done, and checked, at compile time).
const JNL_BYTE: u64 = (OFF_JNL as u64) * 8;
pub(crate) const OFF_GATE: usize = OFF_CALL + CALL_BLOCK_WORDS;
pub(crate) const OFF_GRANTS: usize = OFF_GATE + GATE_BLOCK_WORDS;
pub(crate) const OFF_JNL: usize = OFF_GRANTS + GRANTS_BLOCK_WORDS;
pub(crate) const OFF_RING: usize = OFF_JNL + JNL_WORDS;

const fn max_words(a: usize, b: usize) -> usize {
    if a > b {
        a
    } else {
        b
    }
}
/// Words of the ring: two control copies and the slots.
pub(crate) const RING_WORDS: usize = 2 * CTL_BLOCK_WORDS + RING_SLOTS * SLOT_BLOCK_WORDS;
pub(crate) const OFF_EVID: usize = OFF_RING + RING_WORDS;
/// Words of the whole layout.
pub(crate) const TASK_WORDS: usize = OFF_EVID + RECORD_WORDS;
/// Words of one frame.
pub(crate) const FRAME_WORDS: usize = crate::space::FRAME_SIZE as usize / 8;

/// **Frames a retyped task is charged: the layout, rounded up to whole frames.** PLANT (feature `plant_taskframe_undercount`): one frame short.
// THE WCET LOOP ROWS over a task piece, the task journal and a ring block are stated at the widest sealed block of the tree (`chainstore::SEAL_MAX_D` data words, `SEAL_MAX_B` block words):
// every width this file loops over is held under them here, so a wider piece cannot be added without the rows being restated.
const _: () = assert!(JNL_N <= crate::chainstore::SEAL_MAX_D && crate::slotjrn::MAX_DATA_WORDS <= crate::chainstore::SEAL_MAX_D, "a journal body wider than SEAL_MAX_D: the loop rows over it would be understated");
const _: () = assert!(
    CORE_BLOCK_WORDS <= crate::chainstore::SEAL_MAX_B && X_BLOCK_WORDS <= crate::chainstore::SEAL_MAX_B && CALL_BLOCK_WORDS <= crate::chainstore::SEAL_MAX_B && GATE_BLOCK_WORDS <= crate::chainstore::SEAL_MAX_B && GRANTS_BLOCK_WORDS <= crate::chainstore::SEAL_MAX_B && SLOT_BLOCK_WORDS <= crate::chainstore::SEAL_MAX_B && CTL_BLOCK_WORDS <= crate::chainstore::SEAL_MAX_B,
    "a task piece or ring block wider than SEAL_MAX_B: the loop rows over it would be understated"
);

pub(crate) const fn task_frames() -> usize {
    let f = TASK_WORDS.div_ceil(FRAME_WORDS);
    if cfg!(feature = "plant_taskframe_undercount") {
        f - 1
    } else {
        f
    }
}

/// **The words of ONE task object's frames, by word index.** A write returns `false` when the memory REFUSED it (nothing was written). Its own trait, apart from `vaultevid::EvMem`: the evidence
/// record's memory ([`EvAt`]) is built ON a `TaskMem`, so the two layers are two traits and a call through either has a closed, finite set of implementors (`RamWords` and `ReadOverlay` in
/// `tasktable.rs` here; `EvAt` alone for the evidence record over a task frame). The WCET analyser costs a trait call as the worst implementor, and a trait implemented over itself has no bound.
pub(crate) trait TaskMem {
    fn word(&self, at: usize) -> Option<u64>;
    fn set_word(&mut self, at: usize, v: u64) -> bool;
}

/// **Read a sealed piece, healing it** (`$T` is the piece type: its `heal_block` and `from_block` are called directly, so each of the three pieces is its own straight code path). One bad word
/// is repaired and the repair is WRITTEN BACK; a repair the memory refuses to keep is damage (the piece reads `Corrupt`, as the ring and the vault record do); a block that cannot be repaired,
/// or that obeys no layout rule, reads `Corrupt`; an all-zero block is `Empty`. PLANT (feature `plant_taskframe_strict_read`): the block is decoded as found, with no repair, so a single
/// flipped word reads `Corrupt`.
macro_rules! read_piece {
    ($s:expr, $off:expr, $T:ty) => {{
        $s.recover();
        match $s.read_words($off) {
            None => Read::Corrupt,
            Some(mut b) => {
                let loc = $s.loc($off);
                #[cfg(not(feature = "plant_taskframe_strict_read"))]
                let h = <$T>::heal_block(&mut b, loc);
                #[cfg(feature = "plant_taskframe_strict_read")]
                let h = if b.iter().all(|w| *w == 0) { Healed::Empty } else { Healed::Clean };
                if $s.keep_heal($off, &mut b, h) {
                    match h {
                        Healed::Empty => Read::Empty,
                        _ => match <$T>::from_block(&b, loc) {
                            Some(v) => Read::Ok(v),
                            None => Read::Corrupt,
                        },
                    }
                } else {
                    Read::Corrupt
                }
            }
        }
    }};
}

/// The task's words as the word-addressed memory `slotjrn` writes through (`HdrMem`: 8-byte words at byte addresses).
struct WordsAsHdr<'a, M: TaskMem> {
    m: &'a mut M,
}

impl<M: TaskMem> HdrMem for WordsAsHdr<'_, M> {
    fn rd(&self, addr: u64) -> Option<u64> {
        self.m.word((addr / 8) as usize)
    }
    fn wr(&mut self, addr: u64, v: u64) -> bool {
        self.m.set_word((addr / 8) as usize, v)
    }
    /// A task's frames keep no fault counter (the object memory's `note_fault` counts refused physical reads): the body is stated, not inherited, so the WCET row for `<M as HdrMem>::note_fault` has a
    /// body to cost for this implementor.
    fn note_fault(&self) {}
    /// R7b: a task's frames are claimed by `TaskFrames` when the task object is made, not by the header codec: nothing to back here, so the body is STATED (it is the trait's default, `true`), not inherited, so the
    /// WCET analysis has a body to cost for this implementor of `<M as HdrMem>::claim`.
    fn claim(&mut self, _frame: u64) -> bool {
        true
    }
    /// R15-H3: a task's frames are not header frames of a chain, so nothing is given back: the body is STATED (it is the trait's default, empty), not inherited, so the WCET row for `<M as HdrMem>::release`
    /// (reached from `HdrFrames::unlink_frame`) has a body to cost for this implementor.
    fn release(&mut self, _frame: u64) {}
}

/// The word offset of ring slot `i` inside the ring, for `i < RING_SLOTS` (every caller checks it first): at most `RING_WORDS - SLOT_BLOCK_WORDS` (asserted), so the wrapping forms never
/// wrap and carry no assertion.
fn slot_at(i: usize) -> usize {
    (i.wrapping_mul(SLOT_BLOCK_WORDS)).wrapping_add(2 * CTL_BLOCK_WORDS)
}
const _: () = assert!(2 * CTL_BLOCK_WORDS + (RING_SLOTS - 1) * SLOT_BLOCK_WORDS + SLOT_BLOCK_WORDS == RING_WORDS, "the last slot ends exactly at the ring's end");

/// The ring over the task's words: slot and control blocks at their offsets.
struct RingAt<'a, M: TaskMem> {
    m: &'a mut M,
    base: usize,
}

impl<M: TaskMem> RingAt<'_, M> {
    fn rd_block<const B: usize>(&self, at: usize) -> Option<[u64; B]> {
        let mut b = [0u64; B];
        // a COUNTED range (`0..B`, B a const generic): the loop bound is a constant the analyser proves, not an iterator length
        for i in 0..B {
            let Some(a) = self.base.checked_add(at) else { return None };
            let Some(a) = a.checked_add(i) else { return None };
            let Some(v) = self.m.word(a) else { return None };
            if let Some(s) = b.get_mut(i) {
                *s = v;
            }
        }
        Some(b)
    }
    fn wr_block<const B: usize>(&mut self, at: usize, b: &[u64; B]) -> bool {
        for i in 0..B {
            let Some(w) = b.get(i) else { return false };
            let Some(a) = self.base.checked_add(at) else { return false };
            let Some(a) = a.checked_add(i) else { return false };
            if !self.m.set_word(a, *w) {
                return false;
            }
        }
        true
    }
}

impl<M: TaskMem> InboxMem for RingAt<'_, M> {
    fn slot_block(&self, i: usize) -> Option<SlotBlock> {
        if i >= RING_SLOTS {
            return None;
        }
        self.rd_block(slot_at(i))
    }
    fn set_slot_block(&mut self, i: usize, b: &SlotBlock) -> bool {
        i < RING_SLOTS && self.wr_block(slot_at(i), b)
    }
    fn ctl_block(&self, copy: usize) -> Option<CtlBlock> {
        if copy > 1 {
            return None;
        }
        self.rd_block(copy * CTL_BLOCK_WORDS)
    }
    fn set_ctl_block(&mut self, copy: usize, b: &CtlBlock) -> bool {
        copy <= 1 && self.wr_block(copy * CTL_BLOCK_WORDS, b)
    }
}

/// The evidence record over the task's words.
struct EvAt<'a, M: TaskMem> {
    m: &'a mut M,
    base: usize,
}

impl<M: TaskMem> EvMem for EvAt<'_, M> {
    fn read(&self, at: usize) -> Option<u64> {
        match self.base.checked_add(at) {
            Some(a) => self.m.word(a),
            None => None,
        }
    }
    fn write(&mut self, at: usize, v: u64) -> bool {
        match self.base.checked_add(at) {
            Some(a) => self.m.set_word(a, v),
            None => false,
        }
    }
}

/// One task object's frames: `place` is the task's place constant (every sealed block's place is `place` plus its word offset, so a block moved to another task or another offset fails its check).
pub(crate) struct TaskFrame<'a, M: TaskMem> {
    pub(crate) m: &'a mut M,
    pub(crate) place: u64,
}

impl<M: TaskMem> TaskFrame<'_, M> {
    fn loc(&self, off: usize) -> u64 {
        self.place.wrapping_add(off as u64)
    }

    fn read_words<const B: usize>(&self, off: usize) -> Option<[u64; B]> {
        let mut b = [0u64; B];
        for i in 0..B {
            let Some(a) = off.checked_add(i) else { return None };
            let Some(v) = self.m.word(a) else { return None };
            if let Some(s) = b.get_mut(i) {
                *s = v;
            }
        }
        Some(b)
    }

    fn write_words<const B: usize>(&mut self, off: usize, b: &[u64; B]) -> bool {
        for i in 0..B {
            let Some(w) = b.get(i) else { return false };
            match off.checked_add(i) {
                Some(a) if self.m.set_word(a, *w) => {}
                _ => return false,
            }
        }
        true
    }

    /// What a heal verdict means for the block just read: `false` = the piece reads `Corrupt` (it cannot be repaired, or the memory refused to keep the repair); `true` = go on (an `Empty` block
    /// reads `Empty`, a clean or repaired one is decoded). A repair is WRITTEN BACK here.
    fn keep_heal<const B: usize>(&mut self, off: usize, b: &mut [u64; B], h: Healed) -> bool {
        match h {
            Healed::Unrepairable => false,
            Healed::Empty | Healed::Clean => true,
            _ => self.write_words(off, b),
        }
    }

    /// **Update a piece so that a stop at ANY word reads the old value or the new one, never a torn one** (rule 16), through the shared SLOT-WRITE-ATOMIC-1 redo journal
    /// ([`crate::slotjrn::write_atomic`], proof `Synthyrion_CSpaceKSlot`, parametric in the data size; each piece is ONE record in ONE journal body). The data words are padded with zeros to `JNL_N`.
    /// PLANT (feature `plant_taskframe_in_place`): the piece is written in place with no journal, so a stop inside it leaves a torn block.
    fn put_journaled<const D: usize, const B: usize>(&mut self, tag: u64, off: usize, words: &[u64; D], blk: &Block<B>) -> bool {
        #[cfg(feature = "plant_taskframe_in_place")]
        {
            let _ = (tag, words);
            return self.write_words(off, blk);
        }
        #[cfg(not(feature = "plant_taskframe_in_place"))]
        {
            let mut padded = [0u64; JNL_N];
            for i in 0..D {
                if let (Some(s), Some(w)) = (padded.get_mut(i), words.get(i)) {
                    *s = *w;
                }
            }
            // the three phases of `slotjrn::write_atomic_n`, in its order: the journal (body, tag, commit), the target block, the commit cleared
            let journal = JNL_BYTE;
            if !crate::slotjrn::begin_n::<JNL_N, _>(&mut WordsAsHdr { m: &mut *self.m }, journal, tag, &padded) {
                return false;
            }
            if !self.write_words(off, blk) {
                return false;
            }
            crate::slotjrn::end(&mut WordsAsHdr { m: &mut *self.m }, journal, JNL_N)
        }
    }

    /// The `D` data words of a piece out of a journal body: `None` when the padding after them is not zero (it is zero by construction: a body that breaks it is no update of this piece).
    fn unpad<const D: usize>(data: &[u64; JNL_N]) -> Option<[u64; D]> {
        if D > JNL_N {
            return None;
        }
        for i in 0..JNL_N {
            if i >= D && data.get(i).copied().unwrap_or(1) != 0 {
                return None;
            }
        }
        let mut w = [0u64; D];
        for i in 0..D {
            if let (Some(s), Some(v)) = (w.get_mut(i), data.get(i)) {
                *s = *v;
            }
        }
        Some(w)
    }

    /// Finish an interrupted update (`slotjrn::recover`): a committed journal is redone from its logged words. Runs before every read of a piece.
    pub(crate) fn recover(&mut self) -> bool {
        let journal = JNL_BYTE;
        let (tag, data) = match crate::slotjrn::pending_n::<JNL_N, _>(&mut WordsAsHdr { m: &mut *self.m }, journal, JNL_N) {
            crate::slotjrn::Pending::None => return false,
            crate::slotjrn::Pending::Redo { tag, data } => (tag, data),
        };
        // the tag names the piece: its block is sealed again from the logged words and written over the (possibly half written) target
        let done = match tag {
            1 => match Self::unpad(&data) {
                Some(w) => {
                    let blk = crate::taskrow::seal_words(&w, self.loc(OFF_CORE));
                    self.write_words(OFF_CORE, &blk)
                }
                None => false,
            },
            2 => match Self::unpad(&data) {
                Some(w) => {
                    let blk = crate::ipcx::taskxrow::seal_words(&w, self.loc(OFF_X));
                    self.write_words(OFF_X, &blk)
                }
                None => false,
            },
            3 => match Self::unpad(&data) {
                Some(w) => {
                    let blk = crate::ipcx::taskxcall::seal_words(&w, self.loc(OFF_CALL));
                    self.write_words(OFF_CALL, &blk)
                }
                None => false,
            },
            4 => match Self::unpad::<GATE_DATA_WORDS>(&data) {
                Some(w) => {
                    let blk = crate::ipcx::taskxgate::seal_words(&w, self.loc(OFF_GATE));
                    self.write_words(OFF_GATE, &blk)
                }
                None => false,
            },
            5 => match Self::unpad::<GRANTS_DATA_WORDS>(&data) {
                Some(w) => {
                    let blk = crate::ipcx::taskxgrants::seal_words(&w, self.loc(OFF_GRANTS));
                    self.write_words(OFF_GRANTS, &blk)
                }
                None => false,
            },
            _ => false,
        };
        done && crate::slotjrn::end(&mut WordsAsHdr { m: &mut *self.m }, journal, JNL_N)
    }

    /// **Scrub one task object's frame** (the scrubber's unit, `Kernel::selfheal_tasks`): finish an interrupted update (a committed journal is redone and cleared), then read each of the three pieces
    /// with healing, which writes a repair back. `checked` counts pieces looked at, `repaired` the words rewritten (a redone journal counts too), `corrupt` the pieces that read damaged or
    /// empty (nothing is rewritten for those: a block that cannot be repaired is never blessed).
    pub(crate) fn scrub(&mut self) -> FrameScrub {
        // the counts start at 0 here and each grows at most six times in this call (the journal and five pieces): the wrapping forms never wrap, and carry no assertion
        let mut s = FrameScrub::default();
        if self.recover() {
            s.repaired = s.repaired.wrapping_add(1);
        }
        let before = self.read_words::<CORE_BLOCK_WORDS>(OFF_CORE);
        match self.get_core() {
            Read::Ok(_) => {}
            _ => s.corrupt = s.corrupt.wrapping_add(1),
        }
        s.checked = s.checked.wrapping_add(1);
        if before != self.read_words::<CORE_BLOCK_WORDS>(OFF_CORE) {
            s.repaired = s.repaired.wrapping_add(1);
        }
        let before = self.read_words::<X_BLOCK_WORDS>(OFF_X);
        match self.get_x() {
            Read::Ok(_) => {}
            _ => s.corrupt = s.corrupt.wrapping_add(1),
        }
        s.checked = s.checked.wrapping_add(1);
        if before != self.read_words::<X_BLOCK_WORDS>(OFF_X) {
            s.repaired = s.repaired.wrapping_add(1);
        }
        let before = self.read_words::<CALL_BLOCK_WORDS>(OFF_CALL);
        match self.get_call() {
            Read::Ok(_) => {}
            _ => s.corrupt = s.corrupt.wrapping_add(1),
        }
        s.checked = s.checked.wrapping_add(1);
        if before != self.read_words::<CALL_BLOCK_WORDS>(OFF_CALL) {
            s.repaired = s.repaired.wrapping_add(1);
        }
        let before = self.read_words::<GATE_BLOCK_WORDS>(OFF_GATE);
        match self.get_gate() {
            Read::Ok(_) => {}
            _ => s.corrupt = s.corrupt.wrapping_add(1),
        }
        s.checked = s.checked.wrapping_add(1);
        if before != self.read_words::<GATE_BLOCK_WORDS>(OFF_GATE) {
            s.repaired = s.repaired.wrapping_add(1);
        }
        self.scrub_grants(&mut s);
        s
    }

    /// The grants piece of [`scrub`](Self::scrub), a call of its own so that its two 59-word block copies live in THIS frame and not in the frame of `selfheal_step` (which inlines `scrub`: with the
    /// block copies in line its frame was 4,264 B against the 4,096 B budget of `stack_frames`).
    #[inline(never)]
    fn scrub_grants(&mut self, s: &mut FrameScrub) {
        let before = self.read_words::<GRANTS_BLOCK_WORDS>(OFF_GRANTS);
        match self.get_grants() {
            Read::Ok(_) => {}
            _ => s.corrupt = s.corrupt.wrapping_add(1),
        }
        s.checked = s.checked.wrapping_add(1);
        if before != self.read_words::<GRANTS_BLOCK_WORDS>(OFF_GRANTS) {
            s.repaired = s.repaired.wrapping_add(1);
        }
    }

    /// TEST HOOK: an update of the core that STOPS after its journal committed and `target_words` words of the target block were written (the power failed there).
    #[cfg(test)]
    pub(crate) fn put_core_stopped(&mut self, c: &TaskCore, target_words: usize) {
        let blk = crate::taskrow::seal_words(&c.words(), self.loc(OFF_CORE));
        let mut padded = [0u64; JNL_N];
        for (i, w) in c.words().iter().enumerate() {
            if let Some(s) = padded.get_mut(i) {
                *s = *w;
            }
        }
        let mut mem = WordsAsHdr { m: &mut *self.m };
        let _ = crate::slotjrn::write_atomic_n::<JNL_N, _>(&mut mem, (OFF_JNL as u64) * 8, 1, &padded, &mut crate::slotjrn::test_support::fn_target(|m: &mut WordsAsHdr<'_, _>| {
            for (i, w) in blk.iter().enumerate().take(target_words) {
                if !m.wr(((OFF_CORE + i) as u64) * 8, *w) {
                    return false;
                }
            }
            false
        }));
    }

    pub(crate) fn put_core(&mut self, c: &TaskCore) -> bool {
        let w = c.words();
        let blk = crate::taskrow::seal_words(&w, self.loc(OFF_CORE));
        self.put_journaled(1, OFF_CORE, &w, &blk)
    }
    /// SCHED-FRAME-SCAN-1 C: nothing is pending in the journal (its commit word, at word `OFF_JNL + JNL_N + 1`, is zero: `slotjrn::pending_n` with n = JNL_N).
    fn journal_clear(&self) -> bool {
        matches!(self.m.word(OFF_JNL.saturating_add(JNL_N).saturating_add(1)), Some(0))
    }
    /// SCHED-FRAME-SCAN-1 C: the core piece by the FAST read: `Some` only when no journal is pending and the block verifies completely (see `tasktable::fast_core`); `None` sends the caller to `get_core`.
    pub(crate) fn get_core_fast(&self) -> Option<TaskCore> {
        if !self.journal_clear() {
            return None;
        }
        let Some(b) = self.read_words::<{ crate::taskrow::CORE_BLOCK_WORDS }>(OFF_CORE) else { return None };
        // PLANT (`plant_sched_fast_read_unverified`): the words are re-sealed under their own check words, so the seal verifies whatever the memory holds
        #[cfg(feature = "plant_sched_fast_read_unverified")]
        let b = {
            let mut w = [0u64; crate::taskrow::CORE_DATA_WORDS];
            w.copy_from_slice(b.get(..crate::taskrow::CORE_DATA_WORDS)?);
            crate::taskrow::seal_words(&w, self.loc(OFF_CORE))
        };
        TaskCore::from_block(&b, self.loc(OFF_CORE))
    }
    /// SCHED-FRAME-SCAN-1 C: the scalar piece by the fast read (as `get_core_fast`).
    pub(crate) fn get_x_fast(&self) -> Option<TaskXCore> {
        if !self.journal_clear() {
            return None;
        }
        let Some(b) = self.read_words::<{ crate::ipcx::taskxrow::X_BLOCK_WORDS }>(OFF_X) else { return None };
        #[cfg(feature = "plant_sched_fast_read_unverified")]
        let b = {
            let mut w = [0u64; crate::ipcx::taskxrow::X_DATA_WORDS];
            w.copy_from_slice(b.get(..crate::ipcx::taskxrow::X_DATA_WORDS)?);
            crate::ipcx::taskxrow::seal_words(&w, self.loc(OFF_X))
        };
        TaskXCore::from_block(&b, self.loc(OFF_X))
    }
    pub(crate) fn get_core(&mut self) -> Read<TaskCore> {
        read_piece!(self, OFF_CORE, TaskCore)
    }
    pub(crate) fn put_x(&mut self, c: &TaskXCore) -> bool {
        let w = c.words();
        let blk = crate::ipcx::taskxrow::seal_words(&w, self.loc(OFF_X));
        self.put_journaled(2, OFF_X, &w, &blk)
    }
    pub(crate) fn get_x(&mut self) -> Read<TaskXCore> {
        read_piece!(self, OFF_X, TaskXCore)
    }
    pub(crate) fn put_call(&mut self, c: &TaskXCall) -> bool {
        let w = c.words();
        let blk = crate::ipcx::taskxcall::seal_words(&w, self.loc(OFF_CALL));
        self.put_journaled(3, OFF_CALL, &w, &blk)
    }
    pub(crate) fn get_call(&mut self) -> Read<TaskXCall> {
        read_piece!(self, OFF_CALL, TaskXCall)
    }
    pub(crate) fn put_gate(&mut self, c: &TaskXGate) -> bool {
        let w = c.words();
        let blk = crate::ipcx::taskxgate::seal_words(&w, self.loc(OFF_GATE));
        self.put_journaled(4, OFF_GATE, &w, &blk)
    }
    pub(crate) fn get_gate(&mut self) -> Read<TaskXGate> {
        read_piece!(self, OFF_GATE, TaskXGate)
    }
    pub(crate) fn put_grants(&mut self, c: &TaskXGrants) -> bool {
        let w = c.words();
        let blk = crate::ipcx::taskxgrants::seal_words(&w, self.loc(OFF_GRANTS));
        self.put_journaled(5, OFF_GRANTS, &w, &blk)
    }
    pub(crate) fn get_grants(&mut self) -> Read<TaskXGrants> {
        read_piece!(self, OFF_GRANTS, TaskXGrants)
    }

    fn ring(&self) -> InboxRing {
        InboxRing { base: self.loc(OFF_RING) }
    }
    pub(crate) fn ring_init(&mut self) -> bool {
        let r = self.ring();
        r.init(&mut RingAt { m: &mut *self.m, base: OFF_RING })
    }
    pub(crate) fn ring_push(&mut self, d: &Delivery) -> Push {
        let r = self.ring();
        r.push_back(&mut RingAt { m: &mut *self.m, base: OFF_RING }, d)
    }
    pub(crate) fn ring_push_front(&mut self, d: &Delivery) -> Push {
        let r = self.ring();
        r.push_front(&mut RingAt { m: &mut *self.m, base: OFF_RING }, d)
    }
    pub(crate) fn ring_pop(&mut self) -> Pop {
        let r = self.ring();
        r.pop_front(&mut RingAt { m: &mut *self.m, base: OFF_RING })
    }
    pub(crate) fn ring_len(&mut self) -> Option<usize> {
        let r = self.ring();
        r.len(&mut RingAt { m: &mut *self.m, base: OFF_RING })
    }
    /// The delivery at queue POSITION `i` (0 = the oldest), left queued: one control read and one slot read (a damaged slot reads `None`).
    pub(crate) fn ring_at(&mut self, i: usize) -> Option<Delivery> {
        let r = self.ring();
        r.get(&mut RingAt { m: &mut *self.m, base: OFF_RING }, i)
    }
    /// How many queued deliveries are incoming (not bounces): the sealed incoming-slot map's population count, O(1).
    pub(crate) fn ring_incoming(&mut self) -> Option<usize> {
        let r = self.ring();
        r.incoming(&mut RingAt { m: &mut *self.m, base: OFF_RING })
    }
    /// The `i`-th readable delivery (0 = the oldest), left queued: `ring_to_vec().get(i)` with no list built (a damaged slot is skipped, as there).
    pub(crate) fn ring_get(&mut self, i: usize) -> Option<Delivery> {
        let r = self.ring();
        r.nth_readable(&mut RingAt { m: &mut *self.m, base: OFF_RING }, i)
    }
    pub(crate) fn ring_to_vec(&mut self) -> Vec<Delivery> {
        let r = self.ring();
        r.to_vec(&mut RingAt { m: &mut *self.m, base: OFF_RING })
    }

    fn evid(&self) -> EvidenceRecord {
        EvidenceRecord { base: self.loc(OFF_EVID) }
    }
    #[cfg(any(test, feature = "vault-host"))]
    pub(crate) fn evidence_put(&mut self, e: &VaultEvidence) -> Put {
        let r = self.evid();
        r.put(&mut EvAt { m: &mut *self.m, base: OFF_EVID }, e)
    }
    pub(crate) fn evidence_get(&mut self) -> Got {
        let r = self.evid();
        r.get(&mut EvAt { m: &mut *self.m, base: OFF_EVID })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A word memory that records which words were written and refuses any write outside the layout.
    struct TouchMem {
        w: Vec<u64>,
        touched: Vec<bool>,
        outside: u64,
        writes: u64,
        cut_after: Option<u64>,
        /// an address the memory refuses (every write to it fails)
        dead: Option<usize>,
    }

    impl TouchMem {
        fn new() -> TouchMem {
            TouchMem { w: vec![0u64; TASK_WORDS], touched: vec![false; TASK_WORDS], outside: 0, writes: 0, cut_after: None, dead: None }
        }
        fn copy(&self) -> TouchMem {
            TouchMem { w: self.w.clone(), touched: vec![false; TASK_WORDS], outside: 0, writes: 0, cut_after: None, dead: None }
        }
    }

    impl TaskMem for TouchMem {
        fn word(&self, at: usize) -> Option<u64> {
            self.w.get(at).copied()
        }
        fn set_word(&mut self, at: usize, v: u64) -> bool {
            self.writes += 1;
            if self.dead == Some(at) || self.cut_after.is_some_and(|c| self.writes > c) {
                return false;
            }
            match (self.w.get_mut(at), self.touched.get_mut(at)) {
                (Some(s), Some(t)) => {
                    *s = v;
                    *t = true;
                    true
                }
                _ => {
                    self.outside += 1;
                    false
                }
            }
        }
    }

    fn next(x: &mut u64) -> u64 {
        *x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *x >> 17
    }

    /// Exercise EVERY piece to its limit: the core, the scalars, the capability part, a ring filled to its 64 slots (and one pop and push so both control copies are written), and the evidence
    /// record put twice at its maximum size (so both banks and both selectors are written in full).
    fn fill(m: &mut TouchMem, place: u64) {
        let mut s = 0x2545_F491_4F6C_DD1Du64;
        let mut f = TaskFrame { m, place };
        let core = TaskCore { runnable: true, requires_sandbox: false, awaiting_placement: true, ran: next(&mut s), weight: 3, pass: next(&mut s), rt: Some(crate::RtParams { period: 10, deadline: 20 }), aspace_root: next(&mut s), vault_ops: 4, passive: true, fresh: false, stamp: next(&mut s), prio: Some(7), root: Some(next(&mut s)) };
        assert!(f.put_core(&core));
        let x = TaskXCore::of(&crate::ipcx::TaskX::default());
        assert!(f.put_x(&x));
        let call = TaskXCall::of(&crate::ipcx::TaskX::default());
        assert!(f.put_call(&call));
        assert!(f.put_gate(&crate::ipcx::taskxgate::TaskXGate::IDLE));
        assert!(f.put_grants(&crate::ipcx::taskxgrants::TaskXGrants::IDLE));
        assert!(f.ring_init());
        for i in 0..RING_SLOTS as u64 {
            assert_eq!(f.ring_push(&Delivery::Msg { from: i + 1, msg: next(&mut s) }), Push::Done, "slot {i}");
        }
        assert_eq!(f.ring_push(&Delivery::Bounce { msg: 1 }), Push::Full);
        assert!(matches!(f.ring_pop(), Pop::Got(_)));
        assert_eq!(f.ring_push(&Delivery::Bounce { msg: 2 }), Push::Done);
        let big = VaultEvidence::MlDsa87((0..crate::vaultevid::MAX_BYTES).map(|_| next(&mut s) as u8).collect());
        assert_eq!(f.evidence_put(&big), Put::Done);
        assert_eq!(f.evidence_put(&VaultEvidence::MlDsa87((0..crate::vaultevid::MAX_BYTES).map(|_| next(&mut s) as u8).collect())), Put::Done);
    }

    /// **THE CHARGE IS EXACTLY THE FRAMES THE LAYOUT OCCUPIES** (TASK-OBJECT-CHARGE-1). The store is driven to its limits and every word it wrote is recorded: no write falls outside the layout, EVERY
    /// word of the layout is written (there is no spare word, so the rounding to whole frames is the only slack), the frames that hold a written word are exactly `task_frames()`, and `task_frames()`
    /// is the layout rounded up to frames. Planted fault (feature `plant_taskframe_undercount`): the charge is one frame short -> RED.
    #[test]
    fn the_charge_equals_the_frames_the_layout_actually_touches() {
        let mut m = TouchMem::new();
        fill(&mut m, 0x4000);
        assert_eq!(m.outside, 0, "no write fell outside the layout");
        let unused: Vec<usize> = m.touched.iter().enumerate().filter(|(_, t)| !**t).map(|(i, _)| i).take(8).collect();
        assert!(unused.is_empty(), "every word of the layout is used (no hidden spare); unused offsets: {unused:?}");
        let frames_touched = (0..TASK_WORDS.div_ceil(FRAME_WORDS)).filter(|f| m.touched[f * FRAME_WORDS..((f + 1) * FRAME_WORDS).min(TASK_WORDS)].iter().any(|t| *t)).count();
        assert_eq!(task_frames(), frames_touched, "the charge equals the frames the store touches");
        assert_eq!(task_frames(), TASK_WORDS.div_ceil(FRAME_WORDS));
        eprintln!("TASK-OBJECT-CHARGE-1: layout {TASK_WORDS} words = {} frames per task (was TASK_OBJECT_FRAMES = {} in lib.rs)", task_frames(), crate::TASK_OBJECT_FRAMES);
    }

    /// **THE REPLY SLOT IS PART OF THE CHARGED LAYOUT.** A task object's one reply slot lives in the call block of the frames the retype charged: stored through the frame store (every write recorded by
    /// `TouchMem`, none outside the layout), it reads back field for field. Planted fault (feature `plant_reply_slot_not_stored`): the slot's words are left out of the layout -> the slot reads back
    /// empty and this goes RED.
    #[test]
    fn the_reply_slot_is_stored_inside_the_charged_frames_and_reads_back() {
        let mut m = TouchMem::new();
        let want = crate::ipcx::ReplySlot::for_test(0xAAAA_0001, 7, 0xBEEF_0000_1234, 0x55);
        let mut call = TaskXCall::of(&crate::ipcx::TaskX::default());
        call.reply = Some(want);
        {
            let mut f = TaskFrame { m: &mut m, place: 0x4000 };
            assert!(f.put_call(&call));
            let back = f.get_call().ok().expect("the call piece reads back");
            assert!(back.reply.is_some(), "a reply slot comes back");
            assert_eq!(back.reply.map(|r| r.id()), Some(want.id()), "the reply id (seq and caller) survives");
            assert!(back.same(&call), "every field of the slot survives (receiver, flags, donated)");
        }
        assert_eq!(m.outside, 0, "the slot's words fell inside the layout that task_frames() charges");
        assert!(OFF_CALL + CALL_BLOCK_WORDS <= TASK_WORDS && task_frames() * FRAME_WORDS >= TASK_WORDS, "and the call block lies inside the charged frames");
    }

    /// **Every piece reads back, and writing one piece leaves the others as they were.** The pieces sit at their own offsets and are sealed at their own places: the same blocks copied to another
    /// task's place do not verify.
    #[test]
    fn the_pieces_read_back_and_do_not_touch_each_other() {
        let mut m = TouchMem::new();
        fill(&mut m, 0x4000);
        let mut f = TaskFrame { m: &mut m, place: 0x4000 };
        let core = f.get_core().ok().expect("core");
        let x = f.get_x().ok().expect("scalars");
        let call = f.get_call().ok().expect("call");
        let ring = f.ring_to_vec();
        let ev = f.evidence_get();
        assert_eq!(ring.len(), RING_SLOTS);
        assert!(matches!(ev, Got::Evidence(_)));
        // overwrite the core: nothing else changes
        let mut c2 = core;
        c2.weight = 99;
        assert!(f.put_core(&c2));
        assert_eq!(f.get_core(), Read::Ok(c2));
        assert_eq!(f.get_x(), Read::Ok(x));
        assert!(f.get_call().ok().expect("call").same(&call));
        assert_eq!(f.ring_to_vec(), ring);
        assert_eq!(f.evidence_get(), ev);
        // the same words read at another task's place do not verify
        let mut other = TaskFrame { m: &mut m, place: 0x5000 };
        assert_eq!(other.get_core(), Read::Corrupt);
        assert_eq!(other.ring_len(), None);
        assert_eq!(other.evidence_get(), Got::Corrupt);
    }

    fn two_cores() -> (TaskCore, TaskCore) {
        let a = TaskCore { runnable: true, requires_sandbox: false, awaiting_placement: false, ran: 11, weight: 3, pass: 100, rt: None, aspace_root: 0x1000, vault_ops: 2, passive: false, fresh: true, stamp: 7, prio: None, root: None };
        let b = TaskCore { runnable: false, requires_sandbox: true, awaiting_placement: true, ran: 12, weight: 4, pass: 200, rt: Some(crate::RtParams { period: 9, deadline: 90 }), aspace_root: 0x2000, vault_ops: 3, passive: true, fresh: false, stamp: u64::MAX, prio: Some(255), root: Some(u64::MAX) };
        (a, b)
    }
    fn two_xs() -> (TaskXCore, TaskXCore) {
        let a = TaskXCore::of(&crate::ipcx::TaskX::default());
        let mut b = a;
        b.bound = Some(5);
        b.restarts = 3;
        (a, b)
    }
    fn two_calls() -> (TaskXCall, TaskXCall) {
        let a = TaskXCall::of(&crate::ipcx::TaskX::default());
        let mut b = TaskXCall::of(&crate::ipcx::TaskX::default());
        b.last_xfer.set_epoch(5);
        (a, b)
    }

    /// **HEAL ON READ** (the same rules as the ring and the vault record). Every single-bit flip of every word of the core, scalar and call blocks reads back as the ORIGINAL piece AND the repair is
    /// written back (the memory afterwards equals the original); an all-zero piece is `Empty`. Planted fault (feature `plant_taskframe_strict_read`): the block is decoded as found, with no repair -> RED.
    #[test]
    fn a_single_bad_word_in_the_core_scalar_or_call_block_is_repaired_and_written_back() {
        let (core, _) = two_cores();
        let (x, _) = two_xs();
        let (call, _) = two_calls();
        let mut base = TouchMem::new();
        {
            let mut f = TaskFrame { m: &mut base, place: 0x4000 };
            assert_eq!(f.get_core(), Read::Empty);
            assert!(f.put_core(&core) && f.put_x(&x) && f.put_call(&call));
        }
        for (piece, off, len) in [(0, OFF_CORE, CORE_BLOCK_WORDS), (1, OFF_X, X_BLOCK_WORDS), (2, OFF_CALL, CALL_BLOCK_WORDS)] {
            for word in 0..len {
                for bit in 0..64 {
                    let mut m = base.copy();
                    m.w[off + word] ^= 1u64 << bit;
                    {
                        let mut f = TaskFrame { m: &mut m, place: 0x4000 };
                        match piece {
                            0 => assert_eq!(f.get_core(), Read::Ok(core), "core word {word} bit {bit}"),
                            1 => assert_eq!(f.get_x(), Read::Ok(x), "scalar word {word} bit {bit}"),
                            _ => assert!(f.get_call().ok().expect("call").same(&call), "call word {word} bit {bit}"),
                        }
                    }
                    assert_eq!(m.w, base.w, "piece {piece} word {word} bit {bit}: the repair was written back (every bit of the block is covered, the spare half-word included)");
                }
            }
        }
    }

    /// **Fail closed.** Two bad words in a block read `Corrupt` and nothing is written; ONE bad word whose address the memory refuses to rewrite also reads `Corrupt` (a repair that is not kept is
    /// damage); a correctly sealed block that breaks a layout rule reads `Corrupt`.
    #[test]
    fn an_unrepairable_block_fails_closed_and_a_refused_write_back_counts_as_damage() {
        let (core, _) = two_cores();
        let (x, _) = two_xs();
        let (call, _) = two_calls();
        let mut base = TouchMem::new();
        {
            let mut f = TaskFrame { m: &mut base, place: 0x4000 };
            assert!(f.put_core(&core) && f.put_x(&x) && f.put_call(&call));
        }
        for (piece, off) in [(0, OFF_CORE), (1, OFF_X), (2, OFF_CALL)] {
            let mut m = base.copy();
            m.w[off + 1] ^= 1 << 3;
            m.w[off + 2] ^= 1 << 9;
            let before = m.w.clone();
            {
                let mut f = TaskFrame { m: &mut m, place: 0x4000 };
                match piece {
                    0 => assert_eq!(f.get_core(), Read::Corrupt),
                    1 => assert_eq!(f.get_x(), Read::Corrupt),
                    _ => assert_eq!(f.get_call().ok().is_none(), true),
                }
            }
            assert_eq!(m.w, before, "piece {piece}: an unrepairable block is never written over");
            // one flipped word at a refused address: the repair cannot be kept
            let mut m = base.copy();
            m.w[off + 1] ^= 1 << 3;
            m.dead = Some(off + 1);
            let mut f = TaskFrame { m: &mut m, place: 0x4000 };
            let r_ok = match piece {
                0 => f.get_core() == Read::Corrupt,
                1 => f.get_x() == Read::Corrupt,
                _ => f.get_call().ok().is_none(),
            };
            assert!(r_ok, "piece {piece}: a refused write-back counts as damage");
        }
    }

    /// **A put cut at ANY WORD reads the OLD value or the NEW one: never `Corrupt`, never other data** (rule 16), through `slotjrn`. Each of the three pieces is updated and cut after every word of
    /// the whole update (the journal body, the tag, the commit word, the block, the commit clear), and the piece then reads as old or new, with no `Corrupt`; after all the words it is the new one.
    /// Planted fault (feature `plant_taskframe_in_place`): the piece is written in place with no journal, so a cut inside the block reads `Corrupt` -> RED.
    #[test]
    fn a_put_cut_at_any_word_reads_old_or_new_never_corrupt_and_never_other_data() {
        let (c0, c1) = two_cores();
        let (x0, x1) = two_xs();
        let (k0, k1) = two_calls();
        let mut base = TouchMem::new();
        {
            let mut f = TaskFrame { m: &mut base, place: 0x4000 };
            assert!(f.put_core(&c0) && f.put_x(&x0) && f.put_call(&k0));
        }
        let probe = |which: u8| -> u64 {
            let mut p = base.copy();
            let mut f = TaskFrame { m: &mut p, place: 0x4000 };
            assert!(match which {
                0 => f.put_core(&c1),
                1 => f.put_x(&x1),
                _ => f.put_call(&k1),
            });
            p.writes
        };
        let (tc, tx, tk) = (probe(0), probe(1), probe(2));
        for cut in 0..=tc {
            let mut m = base.copy();
            m.cut_after = Some(cut);
            let mut f = TaskFrame { m: &mut m, place: 0x4000 };
            let _ = f.put_core(&c1);
            f.m.cut_after = None;
            let got = f.get_core();
            assert!(got == Read::Ok(c0) || got == Read::Ok(c1), "core cut after {cut} of {tc} word writes: {got:?}");
            if cut == tc {
                assert_eq!(got, Read::Ok(c1));
            }
        }
        for cut in 0..=tx {
            let mut m = base.copy();
            m.cut_after = Some(cut);
            let mut f = TaskFrame { m: &mut m, place: 0x4000 };
            let _ = f.put_x(&x1);
            f.m.cut_after = None;
            let got = f.get_x();
            assert!(got == Read::Ok(x0) || got == Read::Ok(x1), "scalar cut after {cut} of {tx} word writes: {got:?}");
        }
        for cut in 0..=tk {
            let mut m = base.copy();
            m.cut_after = Some(cut);
            let mut f = TaskFrame { m: &mut m, place: 0x4000 };
            let _ = f.put_call(&k1);
            f.m.cut_after = None;
            let got = f.get_call();
            let ok = match &got {
                Read::Ok(v) => v.same(&k0) || v.same(&k1),
                _ => false,
            };
            assert!(ok, "call cut after {cut} of {tk} word writes: {got:?}");
        }
    }

    /// **`slotjrn` carries the largest piece and REFUSES a longer update, truncating nothing.** `MAX_DATA_WORDS` is derived (the max over the object header, the capability record and the three
    /// task pieces), is at least the 40-word call block, and a journal body one word longer is refused with no word written.
    #[test]
    fn the_task_journal_carries_the_largest_piece_and_refuses_one_word_more() {
        assert_eq!(JNL_N, 40, "the journal of the task pieces carries the 40-word call block");
        assert_eq!(JNL_N, crate::taskrow::CORE_DATA_WORDS.max(crate::ipcx::taskxrow::X_DATA_WORDS).max(crate::ipcx::taskxcall::CALL_DATA_WORDS), "derived as the max over the pieces");
        let mut m = TouchMem::new();
        let long = vec![7u64; JNL_N + 1];
        let mut mem = WordsAsHdr { m: &mut m };
        assert!(!crate::slotjrn::write_atomic_n::<JNL_N, _>(&mut mem, (OFF_JNL as u64) * 8, 1, &long, &mut crate::slotjrn::test_support::fn_target(|_: &mut WordsAsHdr<'_, _>| true)), "a body of JNL_N + 1 words is refused");
        assert_eq!(m.writes, 0, "and nothing is written, truncated or not");
    }

    /// **EACH TASK OBJECT OCCUPIES 12 FRAMES, CHARGED AT CREATION** (ROWSEAL-CHECK-WIDTH (a), 2026-11-10): the block-check word's own per-word check costs one word in every block of an ODD data width
    /// (the ring slot, 64 of them, and the vault chunk, 36 of them: +100 words), so the layout was 5,711 words, 11.15 frames, rounded to 12; the core record's ninth word (the round-robin stamp, F6F7) makes it 5,713, still 12 frames (433 of 6,144 words were slack, 431 are). Four thousand and ninety-six tasks, if all exist, are 192 MiB.
    #[test]
    fn each_task_object_occupies_twelve_frames() {
        assert_eq!(TASK_WORDS, 5802, "the layout in words (F6F7 task-row family: the core record gained its tenth data word, the root CNode binding: 5,714; IPC-GATE-STATE-1: the gate piece, a 29-word block, 5,743; FILE-GRANTS-STATE-1: the grants piece, a 59-word block, 5,802; 342 of 6,144 words slack)");
        assert_eq!(task_frames(), 12, "each task object occupies 12 frames");
        assert_eq!(task_frames() * crate::MAX_TASKS * 4096, 192 * 1024 * 1024, "4096 tasks, if all exist");
    }
}
