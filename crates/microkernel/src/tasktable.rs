// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE TASK TABLE AND THE TASK ROW'S ONE ACCESSOR LAYER** (HEAP-1 unit 1b, stage 1b-1, lane SCHED-STATE). `Kernel::tasks` was a `BTreeMap<u64, Task>` whose rows were read and written by
//! field at some 280 places across the kernel. To move a task's state into the frames its object was charged (units 1b-2 to 1b-4) every place that touches the row must go through ONE layer that
//! can change what is behind it. This module is that layer and nothing else: the `Task` row (its fields are private to this module) and the table that holds the rows, with the same lookup
//! methods the `BTreeMap` had. There is NO storage change here: the rows are the same heap values, so every behaviour is the one the existing suite already pins. A source-scan test
//! (`tests/tasktable_scan.rs`) requires that no code outside this file names a `Task` field; its plant adds one direct access and is convicted.
use crate::ipcx;
use crate::objmem::ObjRam;
use crate::inboxring::{Pop, Push};
use crate::taskframe::{FrameScrub, Read, TaskFrame, TaskMem};
use crate::vaultevid::Got;
#[cfg(any(test, feature = "vault-host"))]
use crate::vaultevid::Put;
use crate::objhdr::HdrMem;
use crate::ipcx::taskxcall::TaskXCall;
use crate::ipcx::taskxgate::TaskXGate;
use crate::ipcx::taskxgrants::TaskXGrants;
use crate::ipcx::taskxrow::TaskXCore;
use crate::taskrow::TaskCore;
use crate::{Delivery, VaultEvidence};

/// Bit 63 of a row's `region_n`: the row is retiring (REGION-DROP-STEP-1). A real count never reaches it: the pin is in `mapchain.rs` (region ids are 32-bit, the arena holds far fewer records).
pub(crate) const REGION_RETIRING: u64 = 1 << 63;

/// The most frames a task object occupies (`taskframe::task_frames()`), a LITERAL so the WCET binder can take it as the named capacity of `retire_frame`'s release loop; pinned to the layout below.
pub(crate) const RETIRE_FRAMES: usize = 12;
/// The most words the task layout has (`RETIRE_FRAMES` whole frames of `FRAME_WORDS`), a LITERAL for `retire_frame`'s zeroing loop; pinned to the layout below.
pub(crate) const RETIRE_WORDS: usize = 6144;
const _: () = assert!(
    crate::taskframe::task_frames() <= RETIRE_FRAMES && RETIRE_WORDS == RETIRE_FRAMES * crate::taskframe::FRAME_WORDS && crate::taskframe::TASK_WORDS <= RETIRE_WORDS,
    "RETIRE_FRAMES / RETIRE_WORDS no longer cover the task layout (task_frames(), TASK_WORDS)"
);

/// What one [`Task::inbox_drain_next`] found.
pub(crate) enum DrainStep {
    /// The oldest delivery, taken out.
    Got(Delivery),
    /// A damaged slot, consumed and counted: look at the next.
    Skipped,
    /// Nothing more to take (empty, a heap row, or a ring that refused).
    End,
}
use crate::bidx::{task_capacity, BoundedIdx};
use alloc::vec::Vec;

/// **WHERE A TASK ROW'S CORE, SCALAR AND CALL PIECES LIVE** (HEAP-1 unit 1b-2). `Heap`: the row's own fields (the legacy spawn paths, before the hand-off: TASK-HEAP-ROW-BOUND-1's bounded
/// residue). `Frame`: three sealed records in the task object's first frame at physical address `pa` (`taskframe.rs`), made at retype. The precedent for passing the object memory explicitly is
/// GMAP-STORE-A-1 (a disjoint field borrow, as the scheduling-context table does; F6/F7 gap 1, 2026-11-03).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Home {
    /// HEAPROW-INBOX unit 6: a row with NO pieces: not yet bound to a frame, or retired. (There is no heap-homed row any more: `HeapRow` is deleted.)
    Retired,
    Frame { pa: u64 },
}

/// The words of a task object's frame as the memory `TaskFrame` writes through: byte address `pa + 8 * word`.
struct RamWords<'a> {
    ram: &'a mut ObjRam,
    pa: u64,
}

fn word_addr(pa: u64, at: usize) -> Option<u64> {
    pa.checked_add((at as u64).checked_mul(8)?)
}

/// **SCHED-FRAME-SCAN-1 C: THE FAST READ OF THE TWO HOT PIECES.** A dispatch scan reads the core and scalar piece of every task, and the full read (`frame_ro!`: a read-only overlay with its 2 KiB of windows, a journal
/// check, `heal_block` and then `from_block`, which verifies the block a SECOND time) costs about 1.5 us a piece. The fast read (`TaskFrame::get_core_fast` / `get_x_fast`) takes the SAME seal verification once and
/// nothing else: the journal's commit word must be zero (nothing pending to redo), the block's words are read straight from the object memory (`RoRam`, no overlay; the same `read_words` loop), and `from_block`
/// VERIFIES THE WHOLE SEAL and the layout rules. It answers `Some` only for a block the full path would also decode to the very same value (a block that verifies completely is `Healed::Clean`, which writes nothing);
/// every other state (a pending journal, a damaged or empty block, an unreadable word) answers `None` and the caller takes the full path, which decides (repairs as if recovered, or fails closed) exactly as before.
/// It never skips the integrity check, only the overlay, the first verification and the repair bookkeeping. The differential test (`taskscrub.rs`) compares it with the full read over every single-bit flip of every
/// word of both pieces, a pending journal and random damage. PLANT (`plant_sched_fast_read_unverified`): the block is decoded WITHOUT its verification.
struct RoRam<'a> {
    ram: &'a ObjRam,
    pa: u64,
}

impl TaskMem for RoRam<'_> {
    fn word(&self, at: usize) -> Option<u64> {
        match word_addr(self.pa, at) {
            Some(a) => self.ram.rd(a),
            None => None,
        }
    }
    /// A read-only view: it keeps nothing.
    fn set_word(&mut self, _at: usize, _v: u64) -> bool {
        false
    }
}

pub(crate) fn fast_core(ram: &ObjRam, pa: u64) -> Option<TaskCore> {
    let mut m = RoRam { ram, pa };
    let fr = TaskFrame { m: &mut m, place: pa };
    fr.get_core_fast()
}

pub(crate) fn fast_x(ram: &ObjRam, pa: u64) -> Option<TaskXCore> {
    let mut m = RoRam { ram, pa };
    let fr = TaskFrame { m: &mut m, place: pa };
    fr.get_x_fast()
}

impl TaskMem for RamWords<'_> {
    fn word(&self, at: usize) -> Option<u64> {
        match word_addr(self.pa, at) {
            Some(a) => self.ram.rd(a),
            None => None,
        }
    }
    fn set_word(&mut self, at: usize, v: u64) -> bool {
        match word_addr(self.pa, at) {
            Some(a) => self.ram.wr(a, v),
            None => false,
        }
    }
}

/// The overlay's windows: a read-only decode writes into at most one piece block (at most 63 words) and the journal (`JNL_WORDS` = 42), or into one ring control copy (9) and one slot block (56).
/// Each of those spans at most two aligned windows of `OV_WIDTH` words, so `OV_WINDOWS` windows hold every write one decode makes.
const OV_WINDOWS: usize = 4;
/// Words per window (a power of two: a word's window starts at `at & OV_BASE_MASK`, its place in it is `at & OV_MASK`, and the window's written-map is one `u64`).
const OV_WIDTH: usize = 64;
/// The place of a word in its window, and the window's first word: masks (const items), so no shift or division is done at run time.
const OV_MASK: usize = OV_WIDTH - 1;
const OV_BASE_MASK: usize = !OV_MASK;
const _: () = assert!(OV_WIDTH.is_power_of_two() && OV_WIDTH == 64, "a window's written-map is one u64, one bit per word");
/// Most words a read-only decode may find to repair or redo: every word of its windows.
const OVERLAY_WORDS: usize = OV_WINDOWS * OV_WIDTH;
const _: () = assert!(
    crate::taskframe::JNL_WORDS <= OV_WIDTH
        && crate::taskrow::CORE_BLOCK_WORDS <= OV_WIDTH
        && crate::ipcx::taskxrow::X_BLOCK_WORDS <= OV_WIDTH
        && crate::ipcx::taskxcall::CALL_BLOCK_WORDS <= OV_WIDTH
        && crate::inboxring::SLOT_BLOCK_WORDS <= OV_WIDTH
        && crate::inboxring::CTL_BLOCK_WORDS <= OV_WIDTH,
    "the journal and every block a decode repairs are at most one window wide, so each spans at most two windows"
);
const _: () = assert!(OVERLAY_WORDS >= 96, "the overlay holds at least what the 96-entry list it replaces held");
/// An unused window.
const NO_WIN: usize = usize::MAX;

/// **A READ-ONLY VIEW OF A TASK FRAME "AS IF RECOVERED"** (ruling (b), 2026-11-10). Reads come from the frame; WRITES (a committed journal being redone, a one-word repair) land in this small
/// overlay and are visible to the decode that made them, and are DROPPED with it: the frame is never touched. A pending committed journal is therefore read THROUGH, and a damaged word is read
/// as repaired, while the repair itself waits for the next update of the piece or the scrubber (`Task::scrub_frame`), whose period bounds the deferral. A write that would not fit reports failure,
/// which the decode treats as damage (fail closed).
///
/// **O(1) PER WORD** (IPC-INFRAME2, ruling 1b): the overlay is `OV_WINDOWS` aligned windows of `OV_WIDTH` words, each with a written-map; a read compares the word's window with the four window
/// tags and indexes one slot, instead of scanning a list of every word written. A write outside every window when all four are in use is refused (fail closed, as a full overlay was before).
/// PLANT (feature `plant_overlay_window_alias`): a read matches any window in use, not only the word's own, so a word reads another window's value.
struct ReadOverlay<'a> {
    ram: &'a ObjRam,
    pa: u64,
    /// The first word (`at & OV_BASE_MASK`) of the window each slot holds, or `NO_WIN` (not a multiple of OV_WIDTH, so never a window's first word).
    win: [usize; OV_WINDOWS],
    /// Bit `j` of `set[w]`: word `j` of window `w` was written.
    set: [u64; OV_WINDOWS],
    val: [[u64; OV_WIDTH]; OV_WINDOWS],
    /// Windows in use: they are claimed in order and never given back during one decode, so the next free window is `used` (no search).
    used: usize,
}

impl<'a> ReadOverlay<'a> {
    fn new(ram: &'a ObjRam, pa: u64) -> Self {
        ReadOverlay { ram, pa, win: [NO_WIN; OV_WINDOWS], set: [0; OV_WINDOWS], val: [[0; OV_WIDTH]; OV_WINDOWS], used: 0 }
    }

    /// The window that holds word `at`'s window index, if one does: `OV_WINDOWS` compares, a constant.
    fn window_of(&self, at: usize) -> Option<usize> {
        let base = at & OV_BASE_MASK;
        for w in 0..OV_WINDOWS {
            match self.win.get(w) {
                #[cfg(not(feature = "plant_overlay_window_alias"))]
                Some(x) if *x == base => return Some(w),
                #[cfg(feature = "plant_overlay_window_alias")]
                Some(x) if *x != NO_WIN => return Some(w),
                _ => {}
            }
        }
        None
    }

    /// The overlay's value of word `at`, if it was written.
    fn written(&self, at: usize) -> Option<u64> {
        let Some(w) = self.window_of(at) else { return None };
        let j = at & OV_MASK;
        let Some(m) = self.set.get(w) else { return None };
        // bit j of the written-map: a rotation of 1 by j < 64 is exactly that bit (no shift assertion)
        if *m & 1u64.rotate_left(j as u32) == 0 {
            return None;
        }
        match self.val.get(w) {
            Some(r) => match r.get(j) {
                Some(v) => Some(*v),
                None => None,
            },
            None => None,
        }
    }
}

impl TaskMem for ReadOverlay<'_> {
    fn word(&self, at: usize) -> Option<u64> {
        if let Some(v) = self.written(at) {
            return Some(v);
        }
        match word_addr(self.pa, at) {
            Some(a) => self.ram.rd(a),
            None => None,
        }
    }
    fn set_word(&mut self, at: usize, v: u64) -> bool {
        if let Some(have) = self.word(at) {
            if have == v {
                return true;
            }
        }
        let w = match self.window_of(at) {
            Some(w) => w,
            None => {
                // claim the next unused window (they are claimed in order: no search); none left: refused, the decode treats it as damage (fail closed)
                let w = self.used;
                let Some(slot) = self.win.get_mut(w) else { return false };
                *slot = at & OV_BASE_MASK;
                // w < OV_WINDOWS (the get above refused anything else), so `w + 1 <= OV_WINDOWS`: the wrapping form never wraps
                self.used = w.wrapping_add(1);
                if let Some(m) = self.set.get_mut(w) {
                    *m = 0;
                }
                w
            }
        };
        let j = at & OV_MASK;
        let Some(r) = self.val.get_mut(w) else { return false };
        let Some(slot) = r.get_mut(j) else { return false };
        *slot = v;
        let Some(m) = self.set.get_mut(w) else { return false };
        *m |= 1u64.rotate_left(j as u32);
        true
    }
}

/// Read a piece of a framed row without touching the frame: `$get` is the `TaskFrame` getter; `$dead` what a damaged or empty piece reads as.
macro_rules! frame_ro {
    ($ram:expr, $pa:expr, $get:ident, $dead:expr) => {{
        let mut ov = ReadOverlay::new($ram, $pa);
        let mut fr = TaskFrame { m: &mut ov, place: $pa };
        match fr.$get() {
            Read::Ok(v) => v,
            _ => {
                $ram.note_fault_cell();
                $dead
            }
        }
    }};
}

/// Run a ring or evidence READ on a framed row through the read-only overlay ("as if recovered"): `$m` is the `TaskFrame` method.
macro_rules! frame_view {
    ($ram:expr, $pa:expr, $m:ident) => {{
        let mut ov = ReadOverlay::new($ram, $pa);
        let mut fr = TaskFrame { m: &mut ov, place: $pa };
        fr.$m()
    }};
}

/// Update a piece of a framed row: recover and heal first (the getter does both and writes the repair back), change the copy, put it through the journal. A piece that reads damaged is NOT
/// written (a task whose state cannot be read is not resurrected): `$f` runs on the fail-closed value and the fault is counted.
macro_rules! frame_rw {
    ($ram:expr, $pa:expr, $get:ident, $put:ident, $dead:expr, $f:expr) => {{
        let mut w = RamWords { ram: $ram, pa: $pa };
        let mut fr = TaskFrame { m: &mut w, place: $pa };
        match fr.$get() {
            Read::Ok(mut c) => {
                let r = ($f)(&mut c);
                let _ = fr.$put(&c);
                r
            }
            _ => {
                w.ram.note_fault_cell();
                let mut c = $dead;
                ($f)(&mut c)
            }
        }
    }};
}

/// A schedulable task: the INDEX the kernel keeps for it. Its state is in its frames (`home`); the kernel keeps nothing of it on the heap (HEAPROW-INBOX unit 6 deleted the heap row).
///
/// **THE ROW IS `Copy`** (TASKSIDE-INDEX-1 unit B): the table is a [`crate::bidx::BoundedIdx`], whose records are small `Copy` values in a boxed slice reserved once. The row is therefore a handful of words
/// ([`TASK_ROW_BYTES`], pinned by a test that the two plants below turn RED): a row that grew a heap pointer could not be `Copy`, and the plants keep their bytes INLINE (arrays) so the same pin convicts them.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Task {
    /// Where the core, scalar IPC and call pieces live (see [`Home`]).
    home: Home,
    /// PLANT (feature `plant_task_heap_vec`): bytes left on the task row (an inline array: the row is `Copy`, so a `Vec` cannot be here), which the row-size pin (`tasktable::row_tests`) and `heap_charge.rs` must convict.
    #[cfg(feature = "plant_task_heap_vec")]
    plant_pad: [u8; 1024],
    /// Pages this task has mapped in `aspace_root`, as `(virt, len)`. **THE PERSISTENCE.**
    ///
    /// `MapMemory` used to be `_ => Ok(0)`: it reported success and changed nothing, so no test could
    /// distinguish a working mapper from a stub, and confinement had nothing to confine. This is the
    /// state that makes the syscall real, and it is per-task and per-address-space, so a placed task's
    /// mappings live in its box and are dropped with it.
    /// HEAP-UC 2a: the head of this task's REGION chain (the newest region record, 0 = none) and the number of regions on it; the regions themselves are records in the mapper's charged frames (`mapchain.rs`), the task holds only these two words (they replace the heap `maps` Vec; not in the frame layout, like `maps` before).
    region_head: u64,
    region_n: u64,
    /// PLANT `plant_uc2a_region_vec`: the regions are also kept on the row (an inline array: the row is `Copy`), which the row-size pin convicts.
    #[cfg(feature = "plant_uc2a_region_vec")]
    shadow: [(u64, u64); 64],
}

/// The size of a task row, in bytes: `home` (a tag and a frame address) and the two region-chain words. Pinned by a compile-time-derived test (`row_tests`), so no field can be added without this changing.
#[cfg(test)]
pub(crate) const TASK_ROW_BYTES: usize = 32;

impl Task {
    /// A row with no pieces (`Home::Retired`): the state a row is in before `bind_new` gives it its frame, and after `retire_frame`. It has no queue and no scalar; every read of it answers the idle value.
    pub(crate) fn unbound() -> Task {
        Task {
            home: Home::Retired,
            #[cfg(feature = "plant_task_heap_vec")]
            plant_pad: [0u8; 1024],
            region_head: 0,
            region_n: 0,
            #[cfg(feature = "plant_uc2a_region_vec")]
            shadow: [(0, 0); 64],
        }
    }
}

/// The core of a fresh, runnable, best-effort task of `weight` whose stride pass starts at `pass` (the values the old heap row was made with).
pub(crate) fn fresh_core(weight: u64, pass: u64) -> TaskCore {
    TaskCore { runnable: true, requires_sandbox: false, awaiting_placement: false, ran: 0, weight, pass, rt: None, aspace_root: 0, vault_ops: 0, passive: false, fresh: false, stamp: 0, prio: None, root: None }
}

/// **THE PIECE API** (every method takes the object memory the pieces will live in, `_ram`: unused while the row is a heap value, required once a piece is a sealed record in the task object's frames; passed explicitly as a disjoint field borrow, as the scheduling-context table does, GMAP-STORE-A-1: no `Rc`, no `RefCell`). A task's state is stored as PIECES (stage 1b-2 puts each in the task object's frames, sealed, written through `slotjrn`): the core row, the scalar IPC state, the
/// call / transfer / reply part, the inbox ring, the vault evidence, and (until U-C deletes it, MAPFRAME-NO-CAPS-1) the heap `maps` residue. The API is shaped around those pieces, not around the
/// fields: a READ returns a value or a decoded copy of a piece; a WRITE is `update_<piece>(|copy| ...)`, one read, change and put of the piece (which, in frames, is one `write_atomic`); the inbox is
/// operated on (`push_back`, `pop_front`, `retain`), never handed out as a `&mut VecDeque`. NO accessor returns `&mut` to task state (a scan test pins it), because a piece in sealed frames has
/// no field to lend. Behind it the row is still the heap struct, so behaviour is unchanged.
impl Task {
    /// The core row as a value.
    pub(crate) fn core(&self, _ram: &ObjRam) -> TaskCore {
        if let Home::Frame { pa } = self.home {
            if let Some(c) = fast_core(_ram, pa) {
                return c;
            }
            return frame_ro!(_ram, pa, get_core, TaskCore::dead());
        }
        TaskCore::dead()
    }
    /// TEST ORACLE (SCHED-FRAME-SCAN-1 C): the core read by the FULL path only (no fast read), what `core` was before the fast read.
    #[cfg(test)]
    pub(crate) fn core_slow(&self, _ram: &ObjRam) -> TaskCore {
        if let Home::Frame { pa } = self.home {
            return frame_ro!(_ram, pa, get_core, TaskCore::dead());
        }
        TaskCore::dead()
    }
    /// TEST ORACLE: the scalar piece read by the FULL path only.
    #[cfg(test)]
    pub(crate) fn x_slow(&self, _ram: &ObjRam) -> TaskXCore {
        if let Home::Frame { pa } = self.home {
            return frame_ro!(_ram, pa, get_x, TaskXCore::IDLE);
        }
        TaskXCore::IDLE
    }
    /// Put the core row (one piece write).
    pub(crate) fn set_core(&mut self, _ram: &mut ObjRam, c: &TaskCore) {
        if let Home::Frame { pa } = self.home {
            let c = *c;
            // ONE closure, bound once (the macro names it on both of its arms)
            let set = |p: &mut TaskCore| *p = c;
            frame_rw!(_ram, pa, get_core, put_core, TaskCore::dead(), set);
            return;
        }
        // a retired row keeps nothing
    }
    /// Read the core, change the copy, put it: one piece update.
    pub(crate) fn update_core<R>(&mut self, _ram: &mut ObjRam, f: impl FnOnce(&mut TaskCore) -> R) -> R {
        if let Home::Frame { pa } = self.home {
            return frame_rw!(_ram, pa, get_core, put_core, TaskCore::dead(), f);
        }
        let mut c = self.core(_ram);
        let r = f(&mut c);
        self.set_core(_ram, &c);
        r
    }
    /// The scalar IPC state as a value.
    pub(crate) fn x(&self, _ram: &ObjRam) -> TaskXCore {
        if let Home::Frame { pa } = self.home {
            if let Some(c) = fast_x(_ram, pa) {
                return c;
            }
            return frame_ro!(_ram, pa, get_x, TaskXCore::IDLE);
        }
        TaskXCore::IDLE
    }
    pub(crate) fn update_x<R>(&mut self, _ram: &mut ObjRam, f: impl FnOnce(&mut TaskXCore) -> R) -> R {
        if let Home::Frame { pa } = self.home {
            return frame_rw!(_ram, pa, get_x, put_x, TaskXCore::IDLE, f);
        }
        // a retired row: the closure runs on the idle value and nothing is kept
        let mut c = TaskXCore::IDLE;
        f(&mut c)
    }
    /// The call state, last transfer list and reply slot as a value.
    pub(crate) fn ipc_call(&self, _ram: &ObjRam) -> TaskXCall {
        if let Home::Frame { pa } = self.home {
            return frame_ro!(_ram, pa, get_call, TaskXCall::IDLE);
        }
        TaskXCall::IDLE
    }
    pub(crate) fn update_call<R>(&mut self, _ram: &mut ObjRam, f: impl FnOnce(&mut TaskXCall) -> R) -> R {
        if let Home::Frame { pa } = self.home {
            return frame_rw!(_ram, pa, get_call, put_call, TaskXCall::IDLE, f);
        }
        let mut c = TaskXCall::IDLE;
        f(&mut c)
    }
    /// The gate state (reply capability, reply transfer list, call-receive spec, wait mark) as a value.
    pub(crate) fn ipc_gate(&self, _ram: &ObjRam) -> TaskXGate {
        if let Home::Frame { pa } = self.home {
            return frame_ro!(_ram, pa, get_gate, TaskXGate::IDLE);
        }
        TaskXGate::IDLE
    }
    pub(crate) fn update_gate<R>(&mut self, _ram: &mut ObjRam, f: impl FnOnce(&mut TaskXGate) -> R) -> R {
        if let Home::Frame { pa } = self.home {
            return frame_rw!(_ram, pa, get_gate, put_gate, TaskXGate::IDLE, f);
        }
        let mut c = TaskXGate::IDLE;
        f(&mut c)
    }
    /// The file grants (up to four file -> capability pairs the store minted for this task) as a value.
    #[cfg(any(test, feature = "file-host"))]
    pub(crate) fn ipc_grants(&self, _ram: &ObjRam) -> TaskXGrants {
        if let Home::Frame { pa } = self.home {
            return frame_ro!(_ram, pa, get_grants, TaskXGrants::IDLE);
        }
        TaskXGrants::IDLE
    }
    #[cfg(any(test, feature = "file-host"))]
    pub(crate) fn update_grants<R>(&mut self, _ram: &mut ObjRam, f: impl FnOnce(&mut TaskXGrants) -> R) -> R {
        if let Home::Frame { pa } = self.home {
            return frame_rw!(_ram, pa, get_grants, put_grants, TaskXGrants::IDLE, f);
        }
        let mut c = TaskXGrants::IDLE;
        f(&mut c)
    }
    /// The call state as a VALUE (the long-lived `&CallState` borrow of stage 1b-1 is gone: a call state in sealed frames can only be handed out as a copy).
    pub(crate) fn call_value(&self, _ram: &ObjRam) -> crate::ipcx::CallState {
        match self.home {
            Home::Retired => ipcx::CallState::Idle,
            Home::Frame { .. } => self.ipc_call(_ram).call,
        }
    }
    /// Blocked for a reply, or waiting on a notification, or suspended (`TaskX::is_held`): the heap row answers itself; a framed row is read piece by piece and judged by the SAME definition
    /// (`ipcx::is_held_of`), with no `TaskX` built.
    pub(crate) fn is_held(&self, _ram: &ObjRam) -> bool {
        match self.home {
            Home::Retired => true, // a retired row is never dispatched
            Home::Frame { .. } => ipcx::is_held_of(self.held_by_other(_ram), self.x(_ram).suspended.is_some()),
        }
    }
    /// Held by a call, a notification wait or a fault, not by a TCB suspension (`TaskX::held_by_other`, the same definition: `ipcx::held_by_other_of`).
    pub(crate) fn held_by_other(&self, _ram: &ObjRam) -> bool {
        match self.home {
            Home::Retired => true,
            Home::Frame { .. } => {
                let x = self.x(_ram);
                ipcx::held_by_other_of(matches!(self.ipc_call(_ram).call, ipcx::CallState::Waiting(_)), x.waiting_notif.is_some(), x.fault.is_some())
            }
        }
    }

    /// **Scrub this row's frame** (`None` for a heap row, which has no frame): the scrubber's unit. Recovers an interrupted update, heals each piece and writes the repair back.
    pub(crate) fn scrub_frame(&mut self, ram: &mut ObjRam) -> Option<FrameScrub> {
        let Home::Frame { pa } = self.home else { return None };
        let mut w = RamWords { ram, pa };
        let mut fr = TaskFrame { m: &mut w, place: pa };
        Some(fr.scrub())
    }
    /// TEST HOOK: stop an update of the core after its journal committed and `n` target words were written.
    #[cfg(test)]
    pub(crate) fn test_stop_core(&mut self, ram: &mut ObjRam, c: &TaskCore, n: usize) {
        let Home::Frame { pa } = self.home else { return };
        let mut w = RamWords { ram, pa };
        let mut fr = TaskFrame { m: &mut w, place: pa };
        fr.put_core_stopped(c, n);
    }
    /// Whether this row's pieces live in a frame.
    pub(crate) fn is_framed(&self) -> bool {
        matches!(self.home, Home::Frame { .. })
    }
    /// The physical address of the frame holding this row's pieces (tests: the kernel itself reads `pa` from the row's home).
    #[cfg(any(test, feature = "fault_injection"))]
    pub(crate) fn frame_pa(&self) -> Option<u64> {
        match self.home {
            Home::Frame { pa } => Some(pa),
            Home::Retired => None,
        }
    }

    /// **Give a fresh row its frame** (a boot task or a retype): the five sealed records (core, scalar, call, gate, grants) and the empty ring are written through `TaskFrame` from `core` and the idle pieces,
    /// and read back from the frame from then on; the row becomes `Frame`. `false`: the memory refused a word (the row stays unbound, every frame it claimed is given back, nothing was made).
    /// HEAPROW-INBOX unit 6: there is no heap row to move out of any more, so the row never exists in two homes and nothing is handed back to be dropped (census R1).
    pub(crate) fn bind_new(&mut self, ram: &mut ObjRam, pa: u64, core: &TaskCore) -> bool {
        // a host arena keeps object state in dense blocks: the frame is claimed first (as a header frame is), and given back if the pieces cannot be written
        let frames = crate::taskframe::task_frames();
        let mut claimed = 0usize;
        // DESTROY-HEAP-1 kind B (R6): constant ranges of RETIRE_FRAMES that stop at `frames` (the compile-time assert beside RETIRE_FRAMES holds task_frames() under it); no closure passed to `is_some_and`
        for i in 0..RETIRE_FRAMES {
            if i >= frames {
                break;
            }
            let ok = match word_addr(pa, i.saturating_mul(crate::taskframe::FRAME_WORDS)) {
                Some(a) => ram.claim(a),
                None => false,
            };
            if !ok {
                break;
            }
            // one per frame of the task object (the loop runs to `frames`): never wraps
            claimed = claimed.wrapping_add(1);
        }
        if claimed < frames {
            for i in 0..RETIRE_FRAMES {
                if i >= claimed {
                    break;
                }
                if let Some(a) = word_addr(pa, i.saturating_mul(crate::taskframe::FRAME_WORDS)) {
                    ram.release(a);
                }
            }
            return false;
        }
        let ok = {
            let mut w = RamWords { ram: &mut *ram, pa };
            let mut fr = TaskFrame { m: &mut w, place: pa };
            fr.put_core(core) && fr.put_x(&TaskXCore::IDLE) && fr.put_call(&TaskXCall::IDLE) && fr.put_gate(&TaskXGate::IDLE) && fr.put_grants(&TaskXGrants::IDLE) && fr.ring_init()
        };
        if !ok {
            for i in 0..RETIRE_FRAMES {
                if i >= frames {
                    break;
                }
                if let Some(a) = word_addr(pa, i.saturating_mul(crate::taskframe::FRAME_WORDS)) {
                    ram.release(a);
                }
            }
            return false;
        }
        self.home = Home::Frame { pa };
        true
    }

    /// **Give a retired row's frame back**: a dense host block is released (its words go with it); otherwise the piece words are zeroed so that no stale state is left in a freed frame and the
    /// bounded host emulation is not filled by dead tasks. A heap row has nothing to give back.
    pub(crate) fn retire_frame(&mut self, ram: &mut ObjRam) {
        let Home::Frame { pa } = self.home else { return };
        if ram.has_dense() {
            // F29-HEAL 2b-iii part B (U2): COUNTED passes over named literal capacities (`RETIRE_FRAMES`, `RETIRE_WORDS`), each with a break at the layout's own count.
            for i in 0..RETIRE_FRAMES {
                // PLANT (`plant_retire_frame_one_frame`): only the first frame is given back, the rest leak.
                if i >= crate::taskframe::task_frames() || (cfg!(feature = "plant_retire_frame_one_frame") && i >= 1) {
                    break;
                }
                if let Some(a) = word_addr(pa, i.saturating_mul(crate::taskframe::FRAME_WORDS)) {
                    ram.release(a);
                }
            }
        } else {
            for i in 0..RETIRE_WORDS {
                if i >= crate::taskframe::TASK_WORDS {
                    break;
                }
                if let Some(a) = word_addr(pa, i) {
                    let _ = ram.wr(a, 0);
                }
            }
        }
        self.home = Home::Retired;
    }

    // ---- the inbox: operations on the ring, never a `&mut VecDeque` ----
    pub(crate) fn inbox_len(&self, _ram: &ObjRam) -> usize {
        if let Home::Frame { pa } = self.home {
            return match frame_view!(_ram, pa, ring_len) {
                Some(n) => n,
                None => {
                    _ram.note_fault_cell();
                    crate::INBOX_SLOTS // an unreadable ring reads FULL: nothing more is delivered into it (fail closed)
                }
            };
        }
        crate::INBOX_SLOTS // a retired row reads FULL
    }
    /// How many queued deliveries are INCOMING (not bounces). Framed: the population count of the ring's sealed incoming-slot map, O(1); a ring whose control record cannot be trusted
    /// reads as holding `INBOX_CAP` incoming deliveries (FULL: nothing more is delivered into it, fail closed). Heap: a counted pass over at most `INBOX_SLOTS` entries.
    pub(crate) fn inbox_incoming(&self, _ram: &ObjRam) -> usize {
        if let Home::Frame { pa } = self.home {
            return match frame_view!(_ram, pa, ring_incoming) {
                Some(n) => n,
                None => {
                    _ram.note_fault_cell();
                    crate::INBOX_CAP
                }
            };
        }
        crate::INBOX_CAP // a retired row reads FULL
    }
    pub(crate) fn inbox_is_empty(&self, _ram: &ObjRam) -> bool {
        if let Home::Frame { .. } = self.home {
            return self.inbox_len(_ram) == 0;
        }
        true
    }
    /// The delivery at queue POSITION `i` (0 = the oldest), as a value; a damaged framed slot reads `None` (its neighbours stay readable by their own positions).
    pub(crate) fn inbox_get(&self, _ram: &ObjRam, i: usize) -> Option<Delivery> {
        if let Home::Frame { pa } = self.home {
            let mut ov = ReadOverlay::new(_ram, pa);
            let mut fr = TaskFrame { m: &mut ov, place: pa };
            return fr.ring_at(i);
        }
        None
    }
    pub(crate) fn inbox_front(&self, _ram: &ObjRam) -> Option<Delivery> {
        if let Home::Frame { pa } = self.home {
            let mut ov = ReadOverlay::new(_ram, pa);
            let mut fr = TaskFrame { m: &mut ov, place: pa };
            return fr.ring_get(0);
        }
        None
    }
    /// The queued deliveries, oldest first, as values.
    pub(crate) fn inbox_to_vec(&self, _ram: &ObjRam) -> Vec<Delivery> {
        if let Home::Frame { pa } = self.home {
            return frame_view!(_ram, pa, ring_to_vec);
        }
        Vec::new()
    }
    /// Queue `d`; `false` (nothing queued, the fault counted) when the ring refuses it (a refused write, an unrepairable control record). A heap row always accepts.
    pub(crate) fn inbox_push_back(&mut self, _ram: &mut ObjRam, d: Delivery) -> bool {
        if let Home::Frame { pa } = self.home {
            let mut w = RamWords { ram: _ram, pa };
            let mut fr = TaskFrame { m: &mut w, place: pa };
            let ok = matches!(fr.ring_push(&d), Push::Done);
            if !ok {
                w.ram.note_fault_cell();
            }
            return ok;
        }
        false // a heap row has no queue
    }
    /// Put `d` back at the FRONT (what a receive took; `unreceive`): `false` (nothing queued, the fault counted) when the ring is full or refuses. A heap row is bounded by `INBOX_SLOTS` too.
    pub(crate) fn inbox_push_front(&mut self, _ram: &mut ObjRam, d: Delivery) -> bool {
        // PLANT `plant_unreceive_front_in_frame_skipped`: an in-frame row skips the push, the message put back is lost (convicted by `gate_receive_atomic_in_frame`)
        #[cfg(feature = "plant_unreceive_front_in_frame_skipped")]
        if matches!(self.home, Home::Frame { .. }) {
            return true;
        }
        if let Home::Frame { pa } = self.home {
            let mut w = RamWords { ram: _ram, pa };
            let mut fr = TaskFrame { m: &mut w, place: pa };
            let ok = matches!(fr.ring_push_front(&d), Push::Done);
            if !ok {
                w.ram.note_fault_cell();
            }
            return ok;
        }
        false // a heap row has no queue
    }
    pub(crate) fn inbox_pop_front(&mut self, _ram: &mut ObjRam) -> Option<Delivery> {
        if let Home::Frame { pa } = self.home {
            let mut w = RamWords { ram: _ram, pa };
            let mut fr = TaskFrame { m: &mut w, place: pa };
            // a slot that does not verify is CONSUMED and counted; the next one is tried (at most one pass over the ring)
            let (mut got, mut faults) = (None, 0usize);
            for _ in 0..crate::INBOX_SLOTS {
                match fr.ring_pop() {
                    Pop::Got(d) => {
                        got = Some(d);
                        break;
                    }
                    Pop::Empty => break,
                    // faults grows at most once per pass of this loop (INBOX_SLOTS passes): the wrapping form never wraps
                    Pop::Corrupt => faults = faults.wrapping_add(1),
                    Pop::Refused | Pop::Damaged => {
                        faults = faults.wrapping_add(1);
                        break;
                    }
                }
            }
            for _ in 0..faults {
                w.ram.note_fault_cell();
            }
            return got;
        }
        None
    }
    /// Keep only the deliveries `keep` says yes to, in their order. TEST-ONLY since F29-HEAL 2b-iii part B (U1): the production caller (`drop_reply_slot`) uses [`Task::inbox_remove_reply`], the same pass
    /// with its predicate inline, because a `dyn FnMut` call has no cost the analyser can name.
    #[cfg(test)]
    pub(crate) fn inbox_retain(&mut self, _ram: &mut ObjRam, keep: &mut dyn FnMut(&Delivery) -> bool) {
        if let Home::Frame { pa } = self.home {
            // one pass over what is queued: ONE ring pop per entry (a damaged slot is consumed and counted), the kept ones pushed back in their order; each pop and push is one atomic
            // ring operation. (Not `inbox_pop_front`, which itself walks the ring past damaged slots: that made this pass INBOX_SLOTS x INBOX_SLOTS pops.)
            let n = self.inbox_len(_ram);
            for _ in 0..n.min(crate::INBOX_SLOTS) {
                let popped = {
                    let mut w = RamWords { ram: &mut *_ram, pa };
                    let mut fr = TaskFrame { m: &mut w, place: pa };
                    fr.ring_pop()
                };
                match popped {
                    Pop::Got(d) => {
                        if keep(&d) {
                            let _ = self.inbox_push_back(_ram, d);
                        }
                    }
                    Pop::Corrupt => _ram.note_fault_cell(),
                    Pop::Empty => break,
                    Pop::Refused | Pop::Damaged => {
                        _ram.note_fault_cell();
                        break;
                    }
                }
            }
            return;
        }
    }
    /// **ONE drain step** (F29-HEAL 2b-iii part B, U1): pop the OLDEST queued delivery with the same per-pop accounting `inbox_drain_all` had (a damaged slot is consumed and counted, a refused or damaged
    /// ring ends the drain). The caller loops at most `INBOX_SLOTS` times; nothing is collected.
    pub(crate) fn inbox_drain_next(&mut self, ram: &mut ObjRam) -> DrainStep {
        if let Home::Frame { pa } = self.home {
            let mut w = RamWords { ram, pa };
            let mut fr = TaskFrame { m: &mut w, place: pa };
            return match fr.ring_pop() {
                Pop::Got(d) => DrainStep::Got(d),
                Pop::Corrupt => {
                    fr.m.ram.note_fault_cell();
                    DrainStep::Skipped
                }
                Pop::Empty => DrainStep::End,
                Pop::Refused | Pop::Damaged => {
                    fr.m.ram.note_fault_cell();
                    DrainStep::End
                }
            };
        }
        DrainStep::End // a heap row has no queue
    }
    /// **Remove every queued delivery that carries reply id `reply`**, keeping the others in their order: the pass `inbox_retain` made for `drop_reply_slot`, with the predicate INLINE (no `dyn FnMut`).
    /// One ring pop per entry (a damaged slot is consumed and counted), the kept ones pushed back in their order; at most `INBOX_SLOTS` passes.
    pub(crate) fn inbox_remove_reply(&mut self, ram: &mut ObjRam, reply: u64) {
        if let Home::Frame { pa } = self.home {
            let n = self.inbox_len(ram);
            for k in 0..crate::INBOX_SLOTS {
                if k >= n {
                    break;
                }
                let popped = {
                    let mut w = RamWords { ram: &mut *ram, pa };
                    let mut fr = TaskFrame { m: &mut w, place: pa };
                    fr.ring_pop()
                };
                match popped {
                    Pop::Got(d) => {
                        // PLANT (`plant_remove_reply_removes_nothing`): every delivery is kept, the reply's own too.
                        if cfg!(feature = "plant_remove_reply_removes_nothing") || !matches!(&d, Delivery::Rich(rich) if rich.reply_id() == Some(reply)) {
                            let _ = self.inbox_push_back(ram, d);
                        }
                    }
                    Pop::Corrupt => ram.note_fault_cell(),
                    Pop::Empty => break,
                    Pop::Refused | Pop::Damaged => {
                        ram.note_fault_cell();
                        break;
                    }
                }
            }
        }
    }
    /// Take every queued delivery out, oldest first. TEST-ONLY since U1: the kernel drains with [`Task::inbox_drain_next`] in a counted pass (`bounce_inbox_of`), nothing collected.
    #[cfg(test)]
    pub(crate) fn inbox_drain_all(&mut self, _ram: &mut ObjRam) -> Vec<Delivery> {
        if let Home::Frame { pa } = self.home {
            // ONE ring pop per pass (a damaged slot is consumed and counted), at most INBOX_SLOTS passes: not `inbox_pop_front`, whose own walk past damaged slots made this
            // INBOX_SLOTS x INBOX_SLOTS pops
            let mut out = Vec::new();
            let mut w = RamWords { ram: _ram, pa };
            let mut fr = TaskFrame { m: &mut w, place: pa };
            for _ in 0..crate::INBOX_SLOTS {
                match fr.ring_pop() {
                    Pop::Got(d) => out.push(d),
                    Pop::Corrupt => fr.m.ram.note_fault_cell(),
                    Pop::Empty => break,
                    Pop::Refused | Pop::Damaged => {
                        fr.m.ram.note_fault_cell();
                        break;
                    }
                }
            }
            return out;
        }
        Vec::new() // a heap row has no queue
    }
    /// The slots the inbox was built with.
    pub(crate) fn inbox_capacity(&self, _ram: &ObjRam) -> usize {
        if let Home::Frame { .. } = self.home {
            return crate::INBOX_SLOTS; // the ring is built at INBOX_SLOTS and never grows
        }
        0
    }

    // ---- the region chain words (HEAP-UC 2a; not in the frame layout): read and written ONLY through these ----
    pub(crate) fn region_head(&self) -> u64 {
        self.region_head
    }
    /// The number of region records the row still holds (the RETIRING flag, bit 63, is not part of it).
    pub(crate) fn region_n(&self) -> u64 {
        // PLANT (`plant_region_n_unmasked`): the flag is read as part of the count.
        if cfg!(feature = "plant_region_n_unmasked") {
            return self.region_n;
        }
        self.region_n & !REGION_RETIRING
    }
    /// **REGION-DROP-STEP-1: the row is RETIRING** (its task is gone, its frame given back, its region records still being returned, a bounded step at a time). Bit 63 of `region_n`: a count is at most the
    /// records the arena can hold (2^23), so the bit is free and the row gains no field.
    pub(crate) fn region_retiring(&self) -> bool {
        self.region_n & REGION_RETIRING != 0
    }
    pub(crate) fn set_region_retiring(&mut self) {
        self.region_n |= REGION_RETIRING;
    }
    pub(crate) fn set_region_head(&mut self, v: u64) {
        self.region_head = v;
    }
    /// Set the record count; the RETIRING flag is kept.
    pub(crate) fn set_region_n(&mut self, v: u64) {
        self.region_n = (v & !REGION_RETIRING) | (self.region_n & REGION_RETIRING);
    }
    /// PLANT `plant_uc2a_region_vec`: the region is also kept on the row.
    #[cfg(feature = "plant_uc2a_region_vec")]
    pub(crate) fn shadow_push(&mut self, m: (u64, u64)) {
        if let Some(s) = self.shadow.get_mut((self.region_n & 63) as usize) {
            *s = m;
        }
    }

    // ---- the vault evidence ----
    /// The last vault evidence. (A reference into the heap row: one of the places stage 1b-4 changes, because a record in frames can only be handed out as a value.)
    pub(crate) fn evidence(&self, _ram: &ObjRam) -> Option<VaultEvidence> {
        if let Home::Frame { pa } = self.home {
            return match frame_view!(_ram, pa, evidence_get) {
                Got::Evidence(e) => Some(e),
                Got::None => None,
                Got::Corrupt => {
                    _ram.note_fault_cell();
                    None
                }
            };
        }
        None
    }
    /// Store `e` as the row's vault evidence. The evidence is BORROWED and the heap row's previous value is RETURNED (not dropped here): this function owns nothing, so it has no drop and
    /// no unwind clean-up (census R1); the caller drops what it gets back. A framed row returns `None` (its record keeps the old evidence active until the new one is whole).
    #[cfg(any(test, feature = "vault-host"))]
    pub(crate) fn set_evidence(&mut self, _ram: &mut ObjRam, e: &VaultEvidence) -> Option<VaultEvidence> {
        if let Home::Frame { pa } = self.home {
            let mut w = RamWords { ram: _ram, pa };
            let mut fr = TaskFrame { m: &mut w, place: pa };
            if !matches!(fr.evidence_put(e), Put::Done) {
                w.ram.note_fault_cell(); // the old evidence stays the active one
            }
            return None;
        }
        None
    }
}

/// The most ids one `ids_from` call finds: the scrubber's quota per step (a longer `out` slice is filled only this far). The WCET loop row names it.
pub(crate) const IDS_FROM_MAX: usize = 2;
const _: () = assert!(IDS_FROM_MAX == crate::selfheal::TASK_SCRUB_PER_STEP, "ids_from fills at least the scrubber's quota");

/// The table of task rows, keyed by task id: the lookups the kernel made on its `BTreeMap<u64, Task>`, unchanged in meaning.
///
/// **A BOUNDED, NON-ALLOCATING SORTED INDEX** (TASKSIDE-INDEX-1 unit B): the rows are [`crate::bidx::BoundedIdx`] records, reserved ONCE when the kernel is built with the structural capacity
/// [`crate::bidx::task_capacity`] (`min(MAX_TASKS, arena frames / task_frames())`: every live row owns `task_frames()` distinct arena frames, a boot-reserve slot or a retyped task object), so a create,
/// destroy or retire never allocates. A row past the capacity is REFUSED (`insert` answers `false`), nothing changed.
pub(crate) struct TaskTable {
    m: BoundedIdx<Task>,
}

impl TaskTable {
    /// The table of a kernel over `frames` arena frames: its capacity is reserved now, once, and never grown. Out of line, so `Kernel::build`'s frame does not grow.
    #[inline(never)]
    pub(crate) fn sized(frames: usize) -> TaskTable {
        TaskTable { m: BoundedIdx::with_capacity(task_capacity(frames), Task::unbound()) }
    }
    pub(crate) fn get(&self, id: &u64) -> Option<&Task> {
        self.m.get(id)
    }
    pub(crate) fn get_mut(&mut self, id: &u64) -> Option<&mut Task> {
        self.m.get_mut(id)
    }
    /// Make `id` a row. `false` when the table is full and `id` is new: nothing changed.
    pub(crate) fn insert(&mut self, id: u64, t: Task) -> bool {
        self.m.insert(id, t)
    }
    pub(crate) fn remove(&mut self, id: &u64) -> Option<Task> {
        self.m.remove(id)
    }
    pub(crate) fn contains_key(&self, id: &u64) -> bool {
        self.m.contains_key(id)
    }
    pub(crate) fn len(&self) -> usize {
        self.m.len()
    }
    /// The most rows this table holds.
    pub(crate) fn cap(&self) -> usize {
        self.m.cap()
    }
    /// Whether one more NEW row would be refused.
    pub(crate) fn is_full(&self) -> bool {
        self.m.is_full()
    }
    pub(crate) fn keys(&self) -> impl Iterator<Item = &u64> {
        self.m.keys()
    }
    pub(crate) fn values(&self) -> impl Iterator<Item = &Task> {
        self.m.values()
    }
    pub(crate) fn values_mut(&mut self) -> impl Iterator<Item = &mut Task> {
        self.m.values_mut()
    }
    pub(crate) fn iter(&self) -> impl Iterator<Item = (&u64, &Task)> {
        self.m.iter()
    }
    /// The first row whose id is `>= from` (one bounded search, no walk): the cursor step of every ordered pass over the table.
    pub(crate) fn first_from(&self, from: u64) -> Option<(u64, Task)> {
        self.m.first_from(from)
    }
    /// Up to `out.len()` task ids at or after `from`, in order; how many were found (the scrubber's cursor step: one bounded search per id, no walk of the table). The cursor is the last id found plus one.
    pub(crate) fn ids_from(&self, from: u64, out: &mut [u64]) -> usize {
        let mut n = 0usize;
        let mut cur = from;
        // a COUNTED loop over the named constant (the WCET loop row), not over `out.len()`: a longer slice is filled only up to IDS_FROM_MAX
        for k in 0..IDS_FROM_MAX {
            let Some(slot) = out.get_mut(k) else { break };
            let Some((id, _)) = self.m.first_from(cur) else { break };
            *slot = id;
            // one per element of `out` written: at most out.len(), so it never wraps
            n = n.wrapping_add(1);
            let Some(next) = id.checked_add(1) else { break };
            cur = next;
        }
        n
    }
    /// How many rows are unbound (retired or not yet bound) and how many live in a frame.
    pub(crate) fn homes(&self) -> (usize, usize) {
        let frames = self.m.values().filter(|t| t.is_framed()).count();
        // both counted directly (no subtraction, so nothing to underflow)
        let heap = self.m.values().filter(|t| !t.is_framed()).count();
        (heap, frames)
    }
}

// (No `Index` impl: `tasks[&id]` would panic for an unknown id, a callee-panic site in ring 0 (census R6). Every reader uses `get` and says what a missing row means.)

/// **THE READ OVERLAY: O(1) WINDOWS** (IPC-INFRAME2, ruling 1b). Four aligned windows of 64 words, each with a written-map: a word reads its own window's value, never another's; an unwritten
/// word of a window in use reads the frame; a fifth window is refused (fail closed) and leaves what was written intact; the frame is never touched. Planted fault (feature
/// `plant_overlay_window_alias`): a read matches any window in use -> RED.
#[cfg(test)]
mod overlay_tests {
    use super::*;
    use crate::{Kernel, RetypeKind};

    fn frame_word(ram: &ObjRam, pa: u64, at: usize) -> Option<u64> {
        word_addr(pa, at).and_then(|a| ram.rd(a))
    }

    fn framed() -> (Kernel, u64) {
        let mut k = Kernel::with_secret(*b"synt.microkernel.overlay.0000001synt.microkernel.overlay.0000001");
        let ut = k.create_root_untyped_for(crate::TASK_OBJECT_FRAMES * 2, 2).expect("a region");
        let caps = k.retype(&ut, RetypeKind::Task, 1).expect("a task");
        let id = k.retyped_task_id(&caps[0]).expect("an id");
        let pa = k.tasks.get(&id).and_then(|t| t.frame_pa()).expect("framed");
        (k, pa)
    }

    #[test]
    fn each_word_reads_its_own_windows_value_and_a_fifth_window_is_refused() {
        let (k, pa) = framed();
        let frame: Vec<Option<u64>> = (0..5 * OV_WIDTH).map(|i| frame_word(&k.spaces.obj_ram, pa, i)).collect();
        let mut ov = ReadOverlay::new(&k.spaces.obj_ram, pa);
        // the same place (offset 7) in four different windows, each a value the frame does not hold there
        for w in 0..OV_WINDOWS {
            let at = w * OV_WIDTH + 7;
            assert!(ov.set_word(at, 0xA000 + w as u64), "window {w} is claimed");
        }
        for w in 0..OV_WINDOWS {
            assert_eq!(ov.word(w * OV_WIDTH + 7), Some(0xA000 + w as u64), "window {w} reads its own value");
            assert_eq!(ov.word(w * OV_WIDTH + 8), frame[w * OV_WIDTH + 8], "an unwritten word of window {w} reads the frame");
        }
        // a fifth window: refused, and the four stay as written
        let fifth = OV_WINDOWS * OV_WIDTH + 7;
        let differs = frame[fifth].map_or(1, |v| v ^ 1);
        assert!(!ov.set_word(fifth, differs), "a fifth window is refused (fail closed)");
        assert_eq!(ov.word(fifth), frame[fifth], "the refused write is not visible");
        for w in 0..OV_WINDOWS {
            assert_eq!(ov.word(w * OV_WIDTH + 7), Some(0xA000 + w as u64));
        }
        // a write of the value already there takes no window
        drop(ov);
        let mut ov = ReadOverlay::new(&k.spaces.obj_ram, pa);
        for w in 0..5 {
            let at = w * OV_WIDTH + 3;
            assert!(ov.set_word(at, frame[at].unwrap_or(0)), "an unchanged word needs no window");
        }
        for (i, v) in frame.iter().enumerate() {
            assert_eq!(frame_word(&k.spaces.obj_ram, pa, i), *v, "the frame is never touched (word {i})");
        }
    }

    /// RED-first against the 96-entry list it replaces: a decode that redoes a whole interrupted update writes up to a block and its journal; 100 changed words in two windows fit (the old list
    /// refused the 97th and the decode read as damage).
    #[test]
    fn a_hundred_changed_words_in_two_windows_fit() {
        let (k, pa) = framed();
        let mut ov = ReadOverlay::new(&k.spaces.obj_ram, pa);
        for i in 0..100usize {
            let at = 2 * OV_WIDTH + i;
            let v = frame_word(&k.spaces.obj_ram, pa, at).unwrap_or(0) ^ 0xFFFF;
            assert!(ov.set_word(at, v), "word {i} fits");
        }
        for i in 0..100usize {
            let at = 2 * OV_WIDTH + i;
            assert_eq!(ov.word(at), Some(frame_word(&k.spaces.obj_ram, pa, at).unwrap_or(0) ^ 0xFFFF));
        }
    }
}

/// **TASKSIDE-INDEX-1 unit B: THE TASK TABLE IS A BOUNDED, NON-ALLOCATING INDEX OF `Copy` ROWS.** The row's size is pinned (the two plants keep bytes inline on it and turn the pin RED), the table answers what a
/// `BTreeMap` answers over 80,000 operations at four capacities, a full table refuses by name and changes nothing, and the capacity is the structural one.
#[cfg(test)]
mod row_tests {
    use super::*;
    use crate::{Kernel, Limit, RetypeKind};
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;

    fn xs(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }

    fn with_cap(cap: usize) -> TaskTable {
        TaskTable { m: BoundedIdx::with_capacity(cap, Task::unbound()) }
    }

    fn tagged(v: u64) -> Task {
        let mut t = Task::unbound();
        t.set_region_head(v);
        t
    }

    /// The row is a handful of words, whatever is added to it. PLANTS `plant_task_heap_vec` (a 1 KiB pad) and `plant_uc2a_region_vec` (a 1 KiB shadow) -> RED by name.
    #[test]
    fn the_task_row_is_a_small_copy_record_of_the_pinned_size() {
        fn copy_only<T: Copy>() {}
        copy_only::<Task>();
        assert_eq!(core::mem::size_of::<Task>(), TASK_ROW_BYTES, "the task row grew: it is an index record (home + two region words), not a place for task state");
        assert_eq!(core::mem::size_of::<Task>(), core::mem::size_of::<Home>() + 2 * core::mem::size_of::<u64>());
    }

    /// **Differential: every operation answers what `BTreeMap` answers.** 40 random sequences of 2,000 operations (insert, replace, remove, get, first_from, ids_from, ordered walks) over ids drawn from a small
    /// range, at capacities 1, 7, 64 and 300 = 80,000 operations; an insert the table refuses (full, new id) is skipped on the model too. PLANT `plant_bidx_cap_unchecked` -> RED.
    #[test]
    fn the_task_table_answers_what_a_btreemap_answers_over_80000_operations() {
        let mut ops = 0usize;
        for (seq, cap) in [(1u64, 1usize), (2, 7), (3, 64), (4, 300)].into_iter().flat_map(|(s, c)| (0..10).map(move |i| (s * 100 + i, c))) {
            let mut t = with_cap(cap);
            let mut model: BTreeMap<u64, u64> = BTreeMap::new();
            let mut s = 0x9E37_79B9_7F4A_7C15u64 ^ seq;
            for _ in 0..2000 {
                let r = xs(&mut s);
                let id = (r >> 8) % 400 + 1;
                let v = xs(&mut s);
                match r % 7 {
                    0 | 1 => {
                        let full = model.len() >= cap && !model.contains_key(&id);
                        let placed = t.insert(id, tagged(v));
                        assert_eq!(placed, !full, "insert({id}) at cap {cap}");
                        if placed {
                            model.insert(id, v);
                        }
                    }
                    2 => assert_eq!(t.remove(&id).map(|x| x.region_head()), model.remove(&id), "remove({id})"),
                    3 => assert_eq!(t.get(&id).map(|x| x.region_head()), model.get(&id).copied(), "get({id})"),
                    4 => assert_eq!(t.first_from(id).map(|(k, x)| (k, x.region_head())), model.range(id..).next().map(|(&k, &x)| (k, x)), "first_from({id})"),
                    5 => {
                        let mut out = [0u64; IDS_FROM_MAX];
                        let n = t.ids_from(id, &mut out);
                        let want: Vec<u64> = model.range(id..).map(|(&k, _)| k).take(IDS_FROM_MAX).collect();
                        assert_eq!(&out[..n], &want[..], "ids_from({id}) into {IDS_FROM_MAX}");
                    }
                    _ => assert_eq!(t.contains_key(&id), model.contains_key(&id)),
                }
                ops += 1;
                assert_eq!(t.len(), model.len());
                assert!(t.keys().copied().eq(model.keys().copied()), "ordered ids");
                assert!(t.iter().map(|(&k, x)| (k, x.region_head())).eq(model.iter().map(|(&k, &x)| (k, x))), "ordered rows");
            }
        }
        assert_eq!(ops, 80_000);
    }

    /// `ids_from` is the cursor step: from the last id plus one, a pass finds every id once and ends; an id at `u64::MAX` ends it without a wrap.
    #[test]
    fn ids_from_walks_the_table_by_a_cursor_and_ends_at_the_top_of_the_id_space() {
        let mut t = with_cap(8);
        for id in [3u64, 9, 10, u64::MAX - 1, u64::MAX] {
            assert!(t.insert(id, Task::unbound()));
        }
        let (mut seen, mut cur) = (Vec::new(), 0u64);
        let mut one = [0u64; 1];
        while t.ids_from(cur, &mut one) == 1 {
            seen.push(one[0]);
            match one[0].checked_add(1) {
                Some(c) => cur = c,
                None => break,
            }
        }
        assert_eq!(seen, [3, 9, 10, u64::MAX - 1, u64::MAX]);
        let mut two = [0u64; IDS_FROM_MAX];
        assert_eq!(t.ids_from(u64::MAX, &mut two), 1, "from the last id: that id only, no wrap");
        assert_eq!(two[0], u64::MAX);
        let mut long = [0u64; 3 * IDS_FROM_MAX];
        assert_eq!(t.ids_from(0, &mut long), IDS_FROM_MAX, "a longer slice is filled only up to IDS_FROM_MAX");
        assert_eq!(t.ids_from(0, &mut []), 0, "an empty window finds nothing");
    }

    /// **A full table REFUSES a new id by name and changes nothing; a known id is still replaceable.** PLANT `plant_bidx_cap_unchecked` -> RED.
    #[test]
    fn a_full_task_table_refuses_a_new_id_and_changes_nothing() {
        let mut t = with_cap(3);
        assert!(t.insert(30, tagged(3)) && t.insert(10, tagged(1)) && t.insert(20, tagged(2)));
        assert!(t.is_full() && t.cap() == 3);
        let before: Vec<(u64, u64)> = t.iter().map(|(&k, x)| (k, x.region_head())).collect();
        assert!(!t.insert(15, tagged(9)), "a fourth id is refused");
        assert_eq!(t.iter().map(|(&k, x)| (k, x.region_head())).collect::<Vec<_>>(), before, "nothing changed");
        assert!(t.insert(20, tagged(22)), "a known id is replaced even when full");
        assert_eq!(t.get(&20).map(|x| x.region_head()), Some(22));
    }

    /// **The capacity is structural: `min(MAX_TASKS, arena frames / task_frames())`.** A default 65,536-frame arena holds MAX_TASKS rows; a small arena holds only as many as it has task objects' worth of frames.
    #[test]
    fn the_capacity_is_the_structural_one_derived_from_the_arena() {
        let k = Kernel::with_secret(*b"synt.microkernel.tasktable.cap.1synt.microkernel.tasktable.cap.1");
        assert_eq!(k.tasks.cap(), crate::MAX_TASKS, "the default arena holds MAX_TASKS rows");
        for frames in [768usize, 1024, 2048] {
            let mut slot = None;
            let k = Kernel::init_in_with_arena_no_boot_reserve(&mut slot, *b"synt.microkernel.tasktable.cap.2synt.microkernel.tasktable.cap.2", frames);
            assert_eq!(k.tasks.cap(), crate::bidx::task_capacity(frames));
            assert_eq!(k.tasks.cap(), (frames / crate::TASK_OBJECT_FRAMES).min(crate::MAX_TASKS), "{frames} frames");
            assert!(k.tasks.cap() <= frames / crate::TASK_OBJECT_FRAMES, "every row owns task_frames() arena frames");
        }
    }

    /// **A kernel whose table is full refuses a spawn and a retype BY NAME and changes nothing**: `Limit::Tasks` is counted, no id is consumed, no row is made, no frame word is written.
    /// PLANT `plant_task_cap_unchecked` (the refusal is ignored: an id and a queue entry, no row) -> RED; `plant_retype_task_unbounded` -> RED on the retype half.
    #[test]
    fn a_kernel_whose_task_table_is_full_refuses_a_spawn_and_a_retype_and_changes_nothing() {
        let mut slot = None;
        let k = Kernel::init_in_with_arena_no_boot_reserve(&mut slot, *b"synt.microkernel.tasktable.cap.3synt.microkernel.tasktable.cap.3", 1024);
        let cap = k.tasks.cap();
        assert!(cap >= 2 && cap < crate::MAX_TASKS, "a small arena has a small table ({cap})");
        let ut = k.create_root_untyped_for(crate::TASK_OBJECT_FRAMES * 3, 3).expect("a region");
        // fill all but one row with unbound rows (ids far above next_id, so a real spawn never collides)
        for i in 0..cap - 1 {
            assert!(k.tasks.insert(1_000_000 + i as u64, Task::unbound()));
        }
        // a retype of TWO tasks would take the table past its capacity: refused whole, counted, nothing made
        let (len, next, refused, free) = (k.tasks.len(), k.next_id, k.limit_refusals(Limit::Tasks), k.untyped_free_frames(&ut).expect("region"));
        assert_eq!(k.retype(&ut, RetypeKind::Task, 2).map(|v| v.len()), Err(crate::ObjError::Exhausted), "a retype past the table's capacity is refused whole");
        assert_eq!((k.tasks.len(), k.next_id, k.untyped_free_frames(&ut).expect("region")), (len, next, free), "nothing made, no id consumed, the region unchanged");
        assert_eq!(k.limit_refusals(Limit::Tasks), refused + 1, "the refusal is counted by name");
        // one task fits: the last row
        assert_eq!(k.retype(&ut, RetypeKind::Task, 1).map(|v| v.len()), Ok(1));
        assert!(k.tasks.is_full());
        // the table is full: a spawn into a frame is refused BEFORE the frame is written
        let (len, next, refused) = (k.tasks.len(), k.next_id, k.limit_refusals(Limit::Tasks));
        let pa = crate::FRAME_ARENA_BASE + 700 * crate::space::FRAME_SIZE;
        let before: Vec<Option<u64>> = (0..8).map(|i| k.spaces.obj_ram.rd(pa + 8 * i)).collect();
        assert_eq!(k.spawn_task_in_frame(1, pa), None, "a spawn into a full table is refused");
        assert_eq!((k.tasks.len(), k.next_id), (len, next), "no row made, no id consumed");
        assert_eq!(k.limit_refusals(Limit::Tasks), refused + 1, "counted by name");
        let after: Vec<Option<u64>> = (0..8).map(|i| k.spaces.obj_ram.rd(pa + 8 * i)).collect();
        assert_eq!(before, after, "no frame word was written");
    }
}
