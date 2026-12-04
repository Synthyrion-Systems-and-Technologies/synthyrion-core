// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE OBJECT HEADER TABLE `objs`, ON THE HEADER FRAMES** (HEAP-C unit 4, wiring; unit 2a: no index). It replaces the `GMap<Obj>` of `objguard.rs` (a working copy plus a guarded copy in the
//! kernel heap, 653 B an object). A header is a sealed 256-byte slot of a HEADER FRAME carved from the TOP of its parent untyped (`objhdr.rs`, `objstore.rs`); this type gives `objects.rs` the
//! shape it used: `get` returns the header BY VALUE (nothing is borrowed from memory that can change), `get_mut` returns a guard that writes the copy back when it drops, and the children of an
//! untyped are the intrusive ring of `cspace/linktree.rs` (no `Vec`). Every call takes the kernel's memory state (`Spaces`: the object memory, the frame table, the region map) explicitly.
//!
//! **HOW AN ID FINDS ITS HEADER (HEAP-C unit 2a; the interim heap map `ID_LOCATOR_MAP` is gone).** [`ObjMap::header_loc`]:
//!   * a FRAME-window or UNTYPED-window id carries the arena index of its header frame and the slot (`objstore::hdr_id`). The frame is read ONLY when the kernel's frame table says it is a
//!     header frame NOW (`FrameTab::is_hdr`): a header frame that went back to its untyped may be a user's frame today, whose words the user writes, and a stale id must never read it.
//!   * a CNode's id keeps its capability-space form; the locator of its header is entry `cn_idx` of a table allocated ONCE at `MAX_CNODES` (fixed capacity, like `FrameNodes::base`).
//!   * then the slot must hold exactly that id (`HdrFrames::probe`). A free slot or one holding a younger object is an ordinary absence; a slot that does not verify is a counted fault.
//!
//! No search, no allocation, no per-object heap: a lookup is a decode, one frame-table word, the region map and one slot.
use super::objguard::{payload_of, payload_words};
use super::{Obj, Payload, FRAME_OBJ_BASE, UNTYPED_BASE};
use crate::cspace::cnode_place;
use crate::cspace::linktree::{append_child, first_child, last_child, next_child, unlink, LinkAccess, Links, WALK_MAX};
use crate::limits::MAX_CNODES;
use crate::objhdr::{loc_frame, loc_of, loc_slot, HdrFrames, Healed, Loc, FRAME_SLOTS};
use crate::objmem::ObjRam;
use crate::objstore::{hdr_id, hdr_id_base, hdr_id_frame, hdr_id_slot, ObjHeaders, ObjView, StoreErr};
use crate::space::{Spaces, FRAME_ARENA_BASE, FRAME_SIZE};
use alloc::vec::Vec;

/// **R15 (RING-ONE-HEAVY-1): the most slots one containment scan recovers by a table walk** (`ObjMap::slot_id`'s last step). A slot the direct naming cannot name is DAMAGED header memory; the scan
/// keeps the first RECOVER_MAX such slots and recovers them after the frame walk, so the gate arm that scans (`is_retyped_task`, `frame_obj_by_phys`) costs O(frames x slots) plus RECOVER_MAX walks,
/// never a walk per slot (a quadratic that overflowed u64). A damaged slot past the RECOVER_MAX-th is not named in that one scan (the scrubber and the next scan meet it).
pub(crate) const RECOVER_MAX: usize = 4;

/// The slots a containment scan could not name directly. **THE RULE: exact for at most RECOVER_MAX such slots, FAIL-CLOSED above, never wrong.** The first RECOVER_MAX are kept and recovered by a walk
/// after the frame walk (exactly as `ids()` + `get` met them); every one past that is counted in the header-fault counter at once (the counter feeds self-heal detection, which queues the damaged
/// header for repair, as for any damaged slot) and sets `over`, so the scan answers `complete = false` and its caller returns the answer that refuses the operation, never a silent miss.
struct Deferred {
    locs: [u64; RECOVER_MAX],
    n: usize,
    over: bool,
}

impl Deferred {
    fn new() -> Deferred {
        Deferred { locs: [0u64; RECOVER_MAX], n: 0, over: false }
    }

    /// Keep `loc` for the recovery, or (when RECOVER_MAX are kept already) count it as a fault and mark the scan incomplete.
    fn defer(&mut self, faults: &Cell<u64>, loc: u64) {
        match self.locs.get_mut(self.n) {
            Some(cell) => {
                *cell = loc;
                self.n = self.n.saturating_add(1);
            }
            None => {
                // the header-fault counter of the table (`ObjMap::faults`, what `selfheal_obj_read_faults` reads and the scrubber reports)
                #[cfg(not(feature = "plant_r15_recover_uncounted"))]
                faults.set(faults.get().saturating_add(1));
                #[cfg(feature = "plant_r15_recover_uncounted")]
                let _ = faults;
                self.over = true;
            }
        }
    }
}
use core::cell::Cell;

/// The header flag bits that exist, an ALLOWLIST of exactly bits 0..=6 and bits 8..=11 (the destruction-queue generation, `dq_gen`; bit 7 is unused and refused) (is_untyped, cnode, revoking, dead, keeper_seen, destroy_queued, stranded): a header with any other bit set does not decode
/// (fail closed), so a stray bit written by a future change or by a fault is rejected, not ignored.
pub(crate) const HDR_FLAGS_ALLOWED: u64 = 0b1111_0111_1111;

fn flags_of(o: &Obj) -> u64 {
    u64::from(o.is_untyped) | (u64::from(o.cnode) << 1) | (u64::from(o.revoking) << 2) | (u64::from(o.dead) << 3) | (u64::from(o.keeper_seen) << 4) | (u64::from(o.destroy_queued) << 5) | (u64::from(o.stranded) << 6) | (u64::from(o.dq_gen & 0xF) << 8)
}

fn to_view(id: u64, o: &Obj) -> ObjView {
    let (tag, val) = payload_words(&o.payload);
    // an untyped's `val` word carries its revoke cursor (a payload of None ignores it on decode); every other kind has none
    let val = if tag == 0 { o.rev_cursor } else { val };
    ObjView {
        id,
        parent: o.parent.unwrap_or(0),
        flags: flags_of(o),
        tag,
        val,
        first: o.first as u64,
        frames: o.frames as u64,
        pad: o.pad as u64,
        mark: o.mark as u64,
        first_child: o.first_child,
        next: o.next,
        prev: o.prev,
        hdr: o.hdr as u64,
        hframe: o.hframe,
        born: o.born,
        rm_cursor: o.rm_cursor,
        dq: o.dq,
    }
}

/// The header a view describes; `None` when it does not describe a legal one (an unknown payload tag, a flag bit that is not one): FAIL CLOSED.
fn from_view(v: &ObjView) -> Option<Obj> {
    if v.flags & !HDR_FLAGS_ALLOWED != 0 || v.born >> crate::objstore::BORN_BITS != 0 || (v.dq != 0 && crate::objstore::DqPlace::from_raw(v.dq).is_none()) {
        return None;
    }
    let payload: Payload = match payload_of(v.tag, v.val) {
        Some(p) => p,
        None => return None,
    };
    Some(Obj {
        parent: if v.parent == 0 { None } else { Some(v.parent) },
        is_untyped: v.flags & 1 != 0,
        cnode: v.flags & 2 != 0,
        payload,
        first: v.first as usize,
        frames: v.frames as usize,
        pad: v.pad as usize,
        mark: v.mark as usize,
        hdr: v.hdr as usize,
        hframe: v.hframe,
        born: v.born,
        dq: v.dq,
        first_child: v.first_child,
        next: v.next,
        prev: v.prev,
        revoking: v.flags & 4 != 0,
        dead: v.flags & 8 != 0,
        keeper_seen: v.flags & 16 != 0,
        destroy_queued: v.flags & 32 != 0,
        stranded: v.flags & 64 != 0,
        rev_cursor: if v.tag == 0 { v.val } else { 0 },
        rm_cursor: v.rm_cursor,
        dq_gen: ((v.flags >> 8) & 0xF) as u8,
    })
}

/// The table. `faults` counts reads of a filed header that did not check (what the scrubber reports), `last_bad` the id of the last one. `cn` is the CNode locator table (fixed capacity).
pub(crate) struct ObjMap {
    t: ObjHeaders,
    /// `cn[cn_idx]` = the locator of the header of the CNode with that table index (0 = none). Allocated once at `MAX_CNODES`; never grows.
    cn: Vec<u64>,
    /// CNODE-HDR-1 (a): the table indexes whose header entry was just forgotten (a CNode's header left the table), each once. The slot-tree side takes an index back into its free list only when
    /// it has finished tearing the CNode down AND this table no longer files a header under it: one lifetime for one index (`Kernel::drain_cn_gone`). An intrusive list over a link table allocated once (`cspace/cnfree.rs`, CNFREE-1): no allocation after construction; an index is pending at most once (a second notice for it adds nothing). Drained at CNode creation.
    cn_gone: crate::cspace::cnfree::CnFree,
    pub(crate) faults: Cell<u64>,
    last_bad: Cell<u64>,
    /// WALK-RM-INTERLEAVE-1: removal cursors rejected on resume because the node they named is not inside the removed root's range (forged, stale-and-reused or corrupted): each restarted the walk from the root.
    rm_rejected: Cell<u64>,
    /// PLANT state (feature `plant_rm_cursor_single_slot`, tests only, never shipped): the one root whose cursor the old single kernel-wide slot held.
    #[cfg(feature = "plant_rm_cursor_single_slot")]
    rm_owner: Cell<u64>,
    /// REVOKE-CURSOR-INTERLEAVE-1: cursors rejected on resume because the node they named is not inside the region (a forged, stale-and-reused or corrupted cursor): each restarted the descent from the region.
    rev_rejected: Cell<u64>,
    /// PLANT state (feature `plant_rev_cursor_single_slot`, tests only, never shipped): the one region whose cursor the old single kernel-wide slot held.
    #[cfg(feature = "plant_rev_cursor_single_slot")]
    rev_owner: Cell<u64>,
    /// TEST HOOK (`cfg(test)` only, never in the kernel): filings still allowed before every filing is REFUSED (`None` = no refusal). Forces the refusal after an object was made that the all-or-nothing rollback of `retype` must take back.
    #[cfg(test)]
    refuse_filing_after: Cell<Option<u32>>,
}

/// A header being changed: the copy is written back to its slot when the guard drops (a refused write is counted).
pub(crate) struct ObjMut<'a> {
    ram: &'a mut ObjRam,
    /// The header's locator (`objhdr::Loc`), spelled `u64`: the kernel-math census proves a destructor cannot unwind only for a type whose fields it can read as plain, and it does not
    /// look through a type alias (a guard with a `Loc` field made every function that drops one BLOCKED).
    loc: u64,
    id: u64,
    o: Obj,
}

impl core::ops::Deref for ObjMut<'_> {
    type Target = Obj;
    fn deref(&self) -> &Obj {
        &self.o
    }
}

impl core::ops::DerefMut for ObjMut<'_> {
    fn deref_mut(&mut self) -> &mut Obj {
        &mut self.o
    }
}

impl Drop for ObjMut<'_> {
    fn drop(&mut self) {
        if HdrFrames::put(self.ram, self.loc, &to_view(self.id, &self.o).to_data()).is_err() {
            self.ram.note_fault_cell();
        }
    }
}

impl Default for ObjMap {
    fn default() -> Self {
        Self::new()
    }
}

/// What one step of the scrubber's walk over the header frames found ([`ObjMap::scrub_next`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Scan {
    /// The next used slot (its locator, `objhdr::Loc`, spelled `u64` for the census, as in `ObjMut`).
    Slot(u64),
    /// The step moved to the next frame and found no used slot there yet (an emptied frame its region still keeps): nothing to check this unit.
    Idle,
    /// The chain is finished (or the frame the cursor stood on left the chain): the cursor is back at the start.
    End,
}

/// The views one header frame yields (the slots of a header frame), as a `usize` literal for the counted scans of `slot_id_in_views` / `min_root_in_views`; the assertion pins it to FRAME_SLOTS.
const VIEWS_PER_FRAME: usize = 16;
const _: () = assert!(VIEWS_PER_FRAME as u64 == FRAME_SLOTS);

impl ObjMap {
    pub(crate) fn new() -> Self {
        ObjMap { t: ObjHeaders::new(), cn: alloc::vec![0u64; MAX_CNODES], cn_gone: crate::cspace::cnfree::CnFree::new(), faults: Cell::new(0), last_bad: Cell::new(0), rm_rejected: Cell::new(0), #[cfg(feature = "plant_rm_cursor_single_slot")] rm_owner: Cell::new(0), rev_rejected: Cell::new(0), #[cfg(feature = "plant_rev_cursor_single_slot")] rev_owner: Cell::new(0), #[cfg(test)] refuse_filing_after: Cell::new(None) }
    }

    /// CNODE-HDR-1 (a): whether a header is still filed under table index `idx` (a live CNode's, or a destroyed one's tombstone).
    pub(crate) fn cn_filed(&self, idx: u16) -> bool {
        self.cn.get(usize::from(idx)).is_some_and(|e| *e != 0)
    }

    /// CNODE-HDR-1 (a): a forgotten table index, taken out of the notice list (`None` when there is none).
    pub(crate) fn take_cn_gone(&mut self) -> Option<u16> {
        self.cn_gone.pop()
    }

    fn bad(&self, id: u64) {
        self.faults.set(self.faults.get().saturating_add(1));
        self.last_bad.set(id);
    }

    /// The model address of the arena frame with index `idx`.
    fn model_of_idx(idx: u64) -> u64 {
        FRAME_ARENA_BASE.saturating_add(idx.saturating_mul(FRAME_SIZE))
    }

    /// F29 U-B2b: the PLACE of the header of `id`, the value the destruction link stores: the arena index of its header frame and its slot, packed by `DqPlace::new` (which refuses a value that does not fit). `None` when
    /// the id has no header that reads as filed now (or the place does not fit). The same for a CNode, whose header is located through its table entry.
    pub(crate) fn dq_place_of(&self, sp: &Spaces, id: u64) -> Option<crate::objstore::DqPlace> {
        let loc = self.header_loc(sp, id)?;
        let model = sp.model_of_real(loc_frame(loc));
        let idx = model.checked_sub(FRAME_ARENA_BASE)? / FRAME_SIZE;
        crate::objstore::DqPlace::new(idx, loc_slot(loc)).ok()
    }

    /// Repair the header filed at `place` in place (the destruction queue reaches a root by its place, so a head whose id word is the bad one can still be healed). `None` when nothing was repaired.
    pub(crate) fn dq_heal_at(&self, sp: &mut Spaces, place: crate::objstore::DqPlace) -> Option<Healed> {
        let loc = loc_of(sp.real_phys(Self::model_of_idx(place.frame())), place.slot());
        self.t.heal_at(&mut sp.obj_ram, loc)
    }

    /// The destruction link of the header filed at `place`, read from header word 2 ALONE when that word verifies against its own check word (the slot as a whole may not): the next root's place (raw, 0 = the end),
    /// or `None` when word 2 itself cannot be trusted.
    pub(crate) fn dq_link_at(&self, sp: &Spaces, place: crate::objstore::DqPlace) -> Option<u64> {
        let loc = loc_of(sp.real_phys(Self::model_of_idx(place.frame())), place.slot());
        let w = HdrFrames::word_if_ok(&sp.obj_ram, loc, 2)?;
        Some(w.wrapping_shr(crate::objstore::DQ_SHIFT) & (1u64.wrapping_shl(crate::objstore::DQ_BITS).wrapping_sub(1)))
    }

    /// The id of the header filed at `place` (the inverse of [`ObjMap::dq_place_of`]); `None` when that slot holds no header that verifies. The queue follows links through this, so a link to a slot that was reused
    /// by another object reaches that OBJECT (with its own id): the caller compares ids where it needs the same object.
    pub(crate) fn dq_id_at(&self, sp: &Spaces, place: crate::objstore::DqPlace) -> Option<u64> {
        let loc = loc_of(sp.real_phys(Self::model_of_idx(place.frame())), place.slot());
        self.view_at(sp, loc).map(|v| v.id)
    }

    /// **The locator of the header of `id`, from the id alone** (module doc). `None` when the id is of no range that has headers, names no slot, or names a frame that is not a header frame now.
    /// PLANT (feature `plant_objid_hdr_flag_ignored`): the frame table is not asked, so a stale id reads whatever frame it names (a user's frame).
    pub(crate) fn header_loc(&self, sp: &Spaces, id: u64) -> Option<Loc> {
        if let Some(i) = cnode_place(id) {
            return match self.cn.get(i) {
                Some(&l) if l != 0 => Some(l),
                _ => None,
            };
        }
        let base = hdr_id_base(id);
        if base != FRAME_OBJ_BASE && base != UNTYPED_BASE {
            return None;
        }
        let slot = hdr_id_slot(id);
        if slot == 0 {
            return None;
        }
        let model = Self::model_of_idx(hdr_id_frame(id));
        #[cfg(not(feature = "plant_objid_hdr_flag_ignored"))]
        if !sp.frame_tab.is_hdr(model) {
            return None;
        }
        Some(loc_of(sp.real_phys(model), slot))
    }

    /// The id an object of range `base` (FRAME or UNTYPED window) created as number `seq` of its kind takes when its header is filed at `loc`. `None`: the sequence or the frame does not fit
    /// (the creation is refused).
    pub(crate) fn id_for(&self, sp: &Spaces, base: u64, seq: u64, loc: Loc) -> Option<u64> {
        let model = sp.model_of_real(loc_frame(loc));
        let off = model.checked_sub(FRAME_ARENA_BASE)?;
        hdr_id(base, seq, off / FRAME_SIZE, loc_slot(loc))
    }

    /// The header of `id` as plain words. `Ok(None)`: not filed. `Err(())`: its slot does not check (counted here and by the object memory, and remembered for the scrubber).
    fn header_view(&self, sp: &Spaces, id: u64) -> Result<Option<ObjView>, ()> {
        let loc = match self.header_loc(sp, id) {
            Some(l) => l,
            None => return Ok(None),
        };
        match self.t.get_at(&sp.obj_ram, loc, id) {
            Ok(v) => Ok(v),
            Err(_) => {
                self.bad(id);
                Err(())
            }
        }
    }

    /// The header of `id` as a copy. `None` when it is not filed, or its slot does not check (counted, and remembered for the scrubber).
    pub(crate) fn get(&self, sp: &Spaces, id: &u64) -> Option<Obj> {
        // plain matches, no combinators: this is on every object path the WCET analysis bounds
        let v = match self.header_view(sp, *id) {
            Ok(Some(v)) => v,
            Ok(None) | Err(()) => return None,
        };
        match from_view(&v) {
            Some(o) => Some(o),
            None => {
                self.bad(*id);
                None
            }
        }
    }

    pub(crate) fn get_mut<'a>(&'a self, sp: &'a mut Spaces, id: &u64) -> Option<ObjMut<'a>> {
        let loc = match self.header_loc(&*sp, *id) {
            Some(l) => l,
            None => return None,
        };
        match self.get(&*sp, id) {
            Some(o) => Some(ObjMut { ram: &mut sp.obj_ram, loc, id: *id, o }),
            None => None,
        }
    }

    /// Whether a header is filed for `id`: its slot holds it, OR its slot is used and does not verify (a damaged header is still a header: containment asks).
    #[cfg(any(feature = "fault_injection", test))]
    pub(crate) fn contains_key(&self, sp: &Spaces, id: &u64) -> bool {
        match self.header_loc(sp, *id) {
            Some(loc) => !matches!(self.t.get_at(&sp.obj_ram, loc, *id), Ok(None)),
            None => false,
        }
    }

    #[allow(dead_code)] // the census and the differential read it
    pub(crate) fn len(&self) -> usize {
        self.t.len()
    }

    /// The id of the header in the USED slot at `loc`: the stored id when the slot verifies; else the id word when that word alone verifies against its own check word; else an id that some
    /// readable header's link words (parent, first child, next, previous) give this slot. `None` when nothing names it. (The last step scans the table: containment only.)
    ///
    /// R15 (RING-ONE-HEAVY-1): the first two steps of [`ObjMap::slot_id`] only (the stored id, or the id word that verifies alone): no table walk. The containment scans of a gate arm take this
    /// for every slot and defer the slots it cannot name to at most [`RECOVER_MAX`] recoveries per scan (`slot_id`), so a scan costs O(frames x slots) plus RECOVER_MAX walks, not a walk per slot.
    pub(crate) fn slot_id_direct(&self, sp: &Spaces, loc: Loc) -> Option<u64> {
        if let Some(d) = HdrFrames::peek_data(&sp.obj_ram, loc) {
            return d.first().copied();
        }
        if let Some(id) = HdrFrames::id_if_word_ok(&sp.obj_ram, loc) {
            if self.header_loc(sp, id) == Some(loc) {
                return Some(id);
            }
        }
        None
    }

    pub(crate) fn slot_id(&self, sp: &Spaces, loc: Loc) -> Option<u64> {
        if let Some(d) = HdrFrames::peek_data(&sp.obj_ram, loc) {
            return d.first().copied();
        }
        if let Some(id) = HdrFrames::id_if_word_ok(&sp.obj_ram, loc) {
            if self.header_loc(sp, id) == Some(loc) {
                return Some(id);
            }
        }
        // DESTROY-HEAP-1 kind B (R6): a counted loop of WALK_MAX frames; each frame's views are scanned by `slot_id_in_views` (its own counted loop), so no closure and no nested loop
        let mut frame = self.t.head();
        let mut out = [ObjView::default(); FRAME_SLOTS as usize];
        for _ in 0..crate::limits::MAX_CAP_NODES {
            if frame == 0 {
                break;
            }
            let Ok((n, next)) = self.t.frame_step(&sp.obj_ram, frame, &mut out) else { break };
            if let Some(w) = self.slot_id_in_views(sp, &out, n, loc) {
                return Some(w);
            }
            frame = next;
        }
        None
    }

    /// The first header word (parent, first child, next, prev) of the first of the `n` views that names a header located at `loc` (a counted scan of at most FRAME_SLOTS views).
    fn slot_id_in_views(&self, sp: &Spaces, out: &[ObjView], n: usize, loc: Loc) -> Option<u64> {
        for i in 0..VIEWS_PER_FRAME {
            if i >= n {
                break;
            }
            let Some(v) = out.get(i) else { break };
            if v.parent != 0 && self.header_loc(sp, v.parent) == Some(loc) {
                return Some(v.parent);
            }
            if v.first_child != 0 && self.header_loc(sp, v.first_child) == Some(loc) {
                return Some(v.first_child);
            }
            if v.next != 0 && self.header_loc(sp, v.next) == Some(loc) {
                return Some(v.next);
            }
            if v.prev != 0 && self.header_loc(sp, v.prev) == Some(loc) {
                return Some(v.prev);
            }
        }
        None
    }

    /// Run `f` on every header that reads, frame by frame along the chain (at most `WALK_MAX` frames). No allocation.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn for_each(&self, sp: &Spaces, f: &mut dyn FnMut(&ObjView)) {
        let mut frame = self.t.head();
        let mut out = [ObjView::default(); FRAME_SLOTS as usize];
        for _ in 0..WALK_MAX {
            if frame == 0 {
                break;
            }
            let Ok((n, next)) = self.t.frame_step(&sp.obj_ram, frame, &mut out) else { break };
            for v in out.iter().take(n) {
                f(v);
            }
            frame = next;
        }
    }

    /// Every filed id, ascending (the whole-table scans: audits, containment, tests). A used slot that does not verify is listed under the id [`ObjMap::slot_id`] gives it. A walk of the chain.
    pub(crate) fn ids(&self, sp: &Spaces) -> Vec<u64> {
        let mut v = Vec::new();
        let mut frame = self.t.head();
        for _ in 0..WALK_MAX {
            if frame == 0 {
                break;
            }
            let mut locs = [0u64; FRAME_SLOTS as usize];
            let Ok(n) = HdrFrames::locs_into(&sp.obj_ram, frame, &mut locs) else { break };
            for loc in locs.iter().take(n) {
                if let Some(id) = self.slot_id(sp, *loc) {
                    v.push(id);
                }
            }
            frame = HdrFrames::next_frame(&sp.obj_ram, frame).unwrap_or(0);
        }
        v.sort_unstable();
        v
    }

    /// **R15-H3: the smallest filed id GREATER than `after`** (`None` for no lower bound), `None` when there is none: the id [`ObjMap::ids`] lists next, found with NO allocation. ONE counted walk of at most
    /// `WALK_MAX` header frames (`slot_id` names each used slot as `ids` does), each frame scanned by `lowest_above_in_locs` (its own counted loop). Walking it from `None` with the id it returned
    /// each time lists exactly what `ids` lists, in the same (ascending) order (the test `next_id_after_lists_what_ids_lists`).
    #[allow(dead_code)] // the audits and tests walk the table with it where they must not allocate; the kernel paths use the two walks below
    pub(crate) fn next_id_after(&self, sp: &Spaces, after: Option<u64>) -> Option<u64> {
        let mut best: Option<u64> = None;
        let mut frame = self.t.head();
        for _ in 0..crate::limits::MAX_CAP_NODES {
            if frame == 0 {
                break;
            }
            let mut locs = [0u64; FRAME_SLOTS as usize];
            let Ok(n) = HdrFrames::locs_into(&sp.obj_ram, frame, &mut locs) else { break };
            best = self.lowest_above_in_locs(sp, &locs, n, after, best);
            frame = match HdrFrames::next_frame(&sp.obj_ram, frame) {
                Ok(f) => f,
                Err(_) => 0,
            };
        }
        best
    }

    /// `best` lowered to the smallest id above `after` among the first `n` used slots `locs` names (a counted scan of at most FRAME_SLOTS locators).
    fn lowest_above_in_locs(&self, sp: &Spaces, locs: &[u64], n: usize, after: Option<u64>, best: Option<u64>) -> Option<u64> {
        let mut best = best;
        for i in 0..VIEWS_PER_FRAME {
            if i >= n {
                break;
            }
            let Some(&loc) = locs.get(i) else { break };
            let Some(id) = self.slot_id(sp, loc) else { continue };
            let above = match after {
                Some(a) => id > a,
                None => true,
            };
            let lower = match best {
                Some(b) => id < b,
                None => true,
            };
            if above && lower {
                best = Some(id);
            }
        }
        best
    }

    /// **R15-H3: whether a LIVE retyped task object holds the task `tid`** (`Kernel::is_retyped_task`), by ONE counted walk of the header frames (`MAX_CAP_NODES`, the `WALK_MAX` of `ids`) and a counted
    /// scan of each frame's locators (`task_in_locs`): no id list is built and none is sorted (the answer does not depend on the order). A slot is named by `slot_id` and read by `get` EXACTLY as
    /// `ids` + `get` named and read it, so a DAMAGED slot is met by `get` and counted in the header-fault counter (`bad`, which feeds self-heal detection) as before. The pass does not stop at the
    /// first match: every slot is read, so every damaged slot is counted (the old `any` counted those before the match, in ascending id order).
    pub(crate) fn retyped_task_filed(&self, sp: &Spaces, tid: u64) -> (bool, bool) {
        let mut found = false;
        // slots the direct naming could not name (R15: the recovery is a table walk, so it stays OUT of the frame x slot nest; see [`Deferred`] for the rule above RECOVER_MAX)
        let mut later = Deferred::new();
        let mut frame = self.t.head();
        for _ in 0..crate::limits::MAX_CAP_NODES {
            if frame == 0 {
                break;
            }
            let mut locs = [0u64; FRAME_SLOTS as usize];
            let Ok(n) = HdrFrames::locs_into(&sp.obj_ram, frame, &mut locs) else { break };
            if self.task_in_locs(sp, &locs, n, tid, &mut later) {
                found = true;
            }
            frame = match HdrFrames::next_frame(&sp.obj_ram, frame) {
                Ok(f) => f,
                Err(_) => 0,
            };
        }
        for j in 0..RECOVER_MAX {
            if j >= later.n {
                break;
            }
            let Some(&loc) = later.locs.get(j) else { break };
            let Some(id) = self.slot_id(sp, loc) else { continue };
            if self.task_hit(sp, id, tid) {
                found = true;
            }
        }
        (found, !later.over)
    }

    /// Whether the header `id` is a live retyped task object for `tid` (read through `get`: a damaged header is met and counted here).
    fn task_hit(&self, sp: &Spaces, id: u64, tid: u64) -> bool {
        match self.get(sp, &id) {
            Some(o) => !o.dead && matches!(o.payload, Payload::Task(t) if t == tid),
            None => false,
        }
    }

    /// Whether one of the first `n` used slots `locs` names is the header of a live retyped task object for `tid` (a counted scan of at most FRAME_SLOTS locators). Every named slot is READ (`get`), a
    /// damaged one included, so the fault is counted; PLANT (`plant_h3_walk_skips_damaged`): a slot that does not verify is not read, so its fault is not counted.
    fn task_in_locs(&self, sp: &Spaces, locs: &[u64], n: usize, tid: u64, later: &mut Deferred) -> bool {
        let mut hit = false;
        for i in 0..VIEWS_PER_FRAME {
            if i >= n {
                break;
            }
            let Some(&loc) = locs.get(i) else { break };
            let Some(id) = self.slot_id_direct(sp, loc) else {
                later.defer(&self.faults, loc);
                continue;
            };
            #[cfg(feature = "plant_h3_walk_skips_damaged")]
            if HdrFrames::peek_data(&sp.obj_ram, loc).is_none() {
                continue;
            }
            if self.task_hit(sp, id, tid) {
                hit = true;
            }
        }
        hit
    }

    /// **R15-H3: the id of the LIVE plain or big frame object whose first byte is at MODEL address `phys`** (`Kernel::frame_obj_by_phys`): the smallest such id, which is the one the ascending `ids` walk met
    /// first. ONE counted walk of the header frames (`MAX_CAP_NODES`), each frame scanned by `frame_at_in_locs`; no id list is built. Every slot is named by `slot_id` and read by `get` as `ids` + `get` did, so a
    /// damaged slot is counted in the header-fault counter; the pass does not stop at the first match (the old scan stopped there, so it counted only the damaged slots before it).
    pub(crate) fn frame_id_at_phys(&self, sp: &Spaces, phys: u64) -> (Option<u64>, bool) {
        let mut best: Option<u64> = None;
        let mut later = Deferred::new();
        let mut frame = self.t.head();
        for _ in 0..crate::limits::MAX_CAP_NODES {
            if frame == 0 {
                break;
            }
            let mut locs = [0u64; FRAME_SLOTS as usize];
            let Ok(n) = HdrFrames::locs_into(&sp.obj_ram, frame, &mut locs) else { break };
            best = self.frame_at_in_locs(sp, &locs, n, phys, best, &mut later);
            frame = match HdrFrames::next_frame(&sp.obj_ram, frame) {
                Ok(f) => f,
                Err(_) => 0,
            };
        }
        for j in 0..RECOVER_MAX {
            if j >= later.n {
                break;
            }
            let Some(&loc) = later.locs.get(j) else { break };
            let Some(id) = self.slot_id(sp, loc) else { continue };
            best = self.frame_at_id(sp, id, phys, best);
        }
        (best, !later.over)
    }

    /// `best` lowered to `id` when the header `id` is a live plain or big frame object starting at `phys`.
    fn frame_at_id(&self, sp: &Spaces, id: u64, phys: u64, best: Option<u64>) -> Option<u64> {
        let Some(o) = self.get(sp, &id) else { return best };
        if o.dead || o.is_untyped || o.cnode || !matches!(o.payload, Payload::None | Payload::BigFrame(_)) {
            return best;
        }
        if Self::model_of_idx(o.first as u64) != phys {
            return best;
        }
        match best {
            Some(b) if b <= id => Some(b),
            _ => Some(id),
        }
    }

    /// `best` lowered to the smallest id among the first `n` used slots that are a live plain or big frame object starting at `phys` (a counted scan of at most FRAME_SLOTS locators; every slot is read).
    fn frame_at_in_locs(&self, sp: &Spaces, locs: &[u64], n: usize, phys: u64, best: Option<u64>, later: &mut Deferred) -> Option<u64> {
        let mut best = best;
        for i in 0..VIEWS_PER_FRAME {
            if i >= n {
                break;
            }
            let Some(&loc) = locs.get(i) else { break };
            let Some(id) = self.slot_id_direct(sp, loc) else {
                later.defer(&self.faults, loc);
                continue;
            };
            #[cfg(feature = "plant_h3_walk_skips_damaged")]
            if HdrFrames::peek_data(&sp.obj_ram, loc).is_none() {
                continue;
            }
            best = self.frame_at_id(sp, id, phys, best);
        }
        best
    }

    /// The smallest id of a header that reads and satisfies `pred` (a walk of the chain, no allocation); `None` when there is none.
    pub(crate) fn min_nondevice_root_id(&self, sp: &Spaces) -> Option<u64> {
        // DESTROY-HEAP-1 kind B (R6): the predicate its one caller passed (an untyped root that is not a device region), written out: a counted frame loop (WALK_MAX) and a per-frame helper, no `dyn Fn`
        let mut best: Option<u64> = None;
        let mut frame = self.t.head();
        let mut out = [ObjView::default(); FRAME_SLOTS as usize];
        for _ in 0..crate::limits::MAX_CAP_NODES {
            if frame == 0 {
                break;
            }
            let Ok((n, next)) = self.t.frame_step(&sp.obj_ram, frame, &mut out) else { break };
            best = Self::min_root_in_views(sp, &out, n, best);
            frame = next;
        }
        best
    }

    /// `best` lowered to the smallest id among the first `n` views that are an untyped root outside the device range (a counted scan of at most FRAME_SLOTS views).
    fn min_root_in_views(sp: &Spaces, out: &[ObjView], n: usize, best: Option<u64>) -> Option<u64> {
        let mut best = best;
        for i in 0..VIEWS_PER_FRAME {
            if i >= n {
                break;
            }
            let Some(v) = out.get(i) else { break };
            let hit = v.flags & 1 != 0 && v.parent == 0 && !sp.is_device(FRAME_ARENA_BASE.saturating_add(v.first.saturating_mul(FRAME_SIZE)));
            if hit {
                best = match best {
                    Some(b) if b <= v.id => Some(b),
                    _ => Some(v.id),
                };
            }
        }
        best
    }

    /// **One step of the scrubber's walk** over every used slot, by LOCATOR (`cur` is the slot last visited; 0 = start). Constant work: one used-mask word, and at most one hop to the next
    /// frame. A cursor whose frame is no longer a header frame (it emptied and left the chain since the last step) ends the pass.
    pub(crate) fn scrub_next(&self, sp: &Spaces, cur: &mut u64) -> Scan {
        let (frame, after) = if *cur == 0 { (self.t.head(), 0) } else { (loc_frame(*cur), loc_slot(*cur)) };
        if frame == 0 || !sp.frame_tab.is_hdr(sp.model_of_real(frame)) {
            *cur = 0;
            return Scan::End;
        }
        if let Ok(Some(loc)) = HdrFrames::next_used(&sp.obj_ram, frame, after) {
            *cur = loc;
            return Scan::Slot(loc);
        }
        // this frame is done: one hop
        let next = HdrFrames::next_frame(&sp.obj_ram, frame).unwrap_or(0);
        if next == 0 {
            *cur = 0;
            return Scan::End;
        }
        match HdrFrames::next_used(&sp.obj_ram, next, 0) {
            Ok(Some(loc)) => {
                *cur = loc;
                Scan::Slot(loc)
            }
            _ => {
                // parked past the last slot of `next`: the following step hops again
                *cur = loc_of(next, FRAME_SLOTS.saturating_sub(1));
                Scan::Idle
            }
        }
    }

    /// The first header frame of the chain (0 when none).
    #[allow(dead_code)]
    pub(crate) fn head(&self) -> u64 {
        self.t.head()
    }

    /// The addresses of every header frame, newest first (a walk of the one chain, at most `WALK_MAX` frames): what a census of "every nonzero word of object memory" must allow besides the
    /// object frames themselves.
    #[allow(dead_code)] // used by the fault-injection hook object_header_frames
    pub(crate) fn chain(&self, sp: &Spaces) -> Vec<u64> {
        let mut out = Vec::new();
        let mut f = self.t.head();
        for _ in 0..WALK_MAX {
            if f == 0 {
                break;
            }
            out.push(f);
            f = HdrFrames::next_frame(&sp.obj_ram, f).unwrap_or(0);
        }
        out
    }

    /// Back the 4 KiB at physical `frame` as a header frame: marked in the frame table FIRST (so no id can name it before it is one), then linked into the chain. `false` (nothing marked) when
    /// the frame is not an arena frame or the memory refused.
    pub(crate) fn add_frame(&mut self, sp: &mut Spaces, frame: u64) -> bool {
        let model = sp.model_of_real(frame);
        if sp.frame_tab.is_hdr(model) || !sp.frame_tab.set_hdr(model, true) {
            return false;
        }
        if self.t.add_frame(&mut sp.obj_ram, frame).is_err() {
            sp.frame_tab.set_hdr(model, false);
            return false;
        }
        true
    }

    /// The locator of a free slot of the header frame `frame` (nothing changes): `NeedFrame` when it is full or there is none.
    pub(crate) fn reserve(&self, sp: &Spaces, frame: u64) -> Result<Loc, StoreErr> {
        self.t.slot_free(&sp.obj_ram, frame)
    }

    /// File the new header of `id` at the reserved slot `loc`. The id must NAME that slot (a FRAME or UNTYPED window id: by its own bits; a CNode: its table entry is set here and must be
    /// empty): `Refused` otherwise, nothing changed.
    pub(crate) fn insert_at(&mut self, sp: &mut Spaces, loc: Loc, id: u64, o: &Obj) -> Result<(), StoreErr> {
        #[cfg(test)]
        if let Some(left) = self.refuse_filing_after.get() {
            if left == 0 {
                return Err(StoreErr::Refused);
            }
            self.refuse_filing_after.set(Some(left - 1));
        }
        if let Some(i) = cnode_place(id) {
            match self.cn.get(i) {
                Some(0) => {}
                Some(_) => return Err(StoreErr::Dup),
                None => return Err(StoreErr::Refused),
            }
            self.t.insert_at(&mut sp.obj_ram, loc, &to_view(id, o))?;
            if let Some(e) = self.cn.get_mut(i) {
                *e = loc;
            }
            return Ok(());
        }
        if self.header_loc(&*sp, id) != Some(loc) {
            return Err(StoreErr::Refused);
        }
        self.t.insert_at(&mut sp.obj_ram, loc, &to_view(id, o))
    }

    /// Forget the CNode table entry of `id` when it still names `loc`.
    fn cn_forget(&mut self, id: u64, loc: Loc) {
        if let Some((i, e)) = cnode_place(id).and_then(|i| self.cn.get_mut(i).map(|e| (i, e))) {
            if *e == loc {
                *e = 0;
                if let Ok(i16) = u16::try_from(i) {
                    let _ = self.cn_gone.push(i16);
                }
            }
        }
    }

    /// Take the header `id` out (verified). Returns it and the header frame that EMPTIED, if any.
    pub(crate) fn remove(&mut self, sp: &mut Spaces, id: &u64) -> Option<(Obj, Option<u64>)> {
        let loc = self.header_loc(&*sp, *id)?;
        let (v, f) = self.t.remove_at(&mut sp.obj_ram, loc, *id)?;
        self.cn_forget(*id, loc);
        Some((from_view(&v)?, f))
    }

    /// Take the header out WITHOUT verifying it (containment). `false` when the id names no used slot, or its slot verifiably holds ANOTHER object (which is never touched).
    pub(crate) fn remove_unchecked(&mut self, sp: &mut Spaces, id: &u64) -> bool {
        let Some(loc) = self.header_loc(&*sp, *id) else { return false };
        if matches!(self.t.get_at(&sp.obj_ram, loc, *id), Ok(None)) {
            return false;
        }
        let done = self.t.force_remove_at(&mut sp.obj_ram, loc);
        if done {
            self.cn_forget(*id, loc);
        }
        done
    }

    /// Release an EMPTY header frame (its region emptied): out of the chain, then unmarked in the frame table (from then on no id reads it).
    pub(crate) fn release_frame(&mut self, sp: &mut Spaces, frame: u64) -> bool {
        if !self.t.release_frame(&mut sp.obj_ram, frame) {
            return false;
        }
        let model = sp.model_of_real(frame);
        sp.frame_tab.set_hdr(model, false);
        true
    }

    /// Headers `frame` holds.
    pub(crate) fn frame_used(&self, sp: &Spaces, frame: u64) -> Option<u32> {
        self.t.frame_used(&sp.obj_ram, frame)
    }

    // ---- the children ring ----

    /// The children of `id`, oldest first (the creation order, which is address order). A counted walk of at most `WALK_MAX` steps.
    pub(crate) fn children(&self, sp: &Spaces, id: &u64) -> Vec<u64> {
        let l = RoLinks { o: self, sp };
        let mut out = Vec::new();
        let mut c = first_child(&l, *id);
        for _ in 0..WALK_MAX {
            let Some(x) = c else { break };
            out.push(x);
            c = next_child(&l, *id, x);
        }
        out
    }

    /// Whether `id` has a child that is not dead: the same walk as [`ObjMap::children`] (oldest first, at most `WALK_MAX` steps) but it keeps nothing, so it allocates nothing (F29-CNODE: the
    /// untyped-region test of a copy, mint or transfer used to build the whole children `Vec` first). A child whose header does not read is not live.
    pub(crate) fn has_live_child(&self, sp: &Spaces, id: &u64) -> bool {
        let l = RoLinks { o: self, sp };
        let mut c = first_child(&l, *id);
        for _ in 0..WALK_MAX {
            let Some(x) = c else { break };
            if let Some(v) = self.get(sp, &x) {
                if !v.dead {
                    return true;
                }
            }
            c = next_child(&l, *id, x);
        }
        false
    }

    pub(crate) fn last_child(&self, sp: &Spaces, id: &u64) -> Option<u64> {
        last_child(&RoLinks { o: self, sp }, *id)
    }

    pub(crate) fn has_children(&self, sp: &Spaces, id: &u64) -> bool {
        first_child(&RoLinks { o: self, sp }, *id).is_some()
    }

    /// Link `child` (filed, unlinked) as the youngest child of `parent`.
    pub(crate) fn append_child(&self, sp: &mut Spaces, parent: u64, child: u64) -> bool {
        append_child(&mut RwLinks { o: self, sp }, parent, child)
    }

    /// Take `child` out of its parent's ring.
    pub(crate) fn unlink_child(&self, sp: &mut Spaces, child: u64) -> bool {
        unlink(&mut RwLinks { o: self, sp }, child)
    }

    /// The header words of `id` when they read, without counting a miss (the ring checks below).
    fn peek(&self, sp: &Spaces, id: u64) -> Option<ObjView> {
        let loc = self.header_loc(sp, id)?;
        self.t.get_at(&sp.obj_ram, loc, id).ok()?
    }

    /// Write the header words back; `false` when the header cannot be found or the memory refused.
    fn poke(&self, sp: &mut Spaces, v: &ObjView) -> bool {
        match self.header_loc(&*sp, v.id) {
            Some(loc) => self.t.put_at(&mut sp.obj_ram, loc, v),
            None => false,
        }
    }

    /// The filed headers whose PARENT word names `p` (a scan of the whole table: containment only), whether or not `p`'s ring is intact.
    #[cfg(feature = "fault_injection")]
    #[allow(dead_code)]
    pub(crate) fn members_of_parent(&self, sp: &Spaces, p: u64) -> Vec<u64> {
        let mut out = Vec::new();
        self.for_each(sp, &mut |v: &ObjView| {
            if v.parent == p {
                out.push(v.id);
            }
        });
        out.sort_unstable();
        out
    }

    /// **THE LOCAL LINK CHECK** (OBJ-SCRUB unit 2b-ii, SCRUB-WALK-1: O(1), no walk): whether the header `id`'s own links contradict its neighbours'. A child (it is linked: `next` or `prev` set) must have
    /// BOTH neighbours readable, symmetric (`next.prev == id`, `prev.next == id`) and under the same parent; a parent's `first_child` must read and name it as parent. NECESSARY, NOT SUFFICIENT: symmetric
    /// links on every node prove disjoint cycles, not ONE cycle per parent; the closure (count and walk) is the object job's resumable verification (`objcontain.rs`, Verify kind).
    pub(crate) fn link_bad(&self, sp: &Spaces, id: u64) -> bool {
        let Some(v) = self.peek(sp, id) else { return false };
        if v.first_child != 0 {
            match self.peek(sp, v.first_child) {
                Some(f) => {
                    if f.parent != id {
                        return true;
                    }
                }
                None => return true,
            }
        }
        if v.next == 0 && v.prev == 0 {
            return false;
        }
        let (Some(n), Some(p)) = (self.peek(sp, v.next), self.peek(sp, v.prev)) else { return true };
        n.prev != id || p.next != id || n.parent != v.parent || p.parent != v.parent
    }

    /// TEST HOOK support: set the three link words of `id` (first_child, next, prev) as written. `false` when the header does not read.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn set_links_raw(&self, sp: &mut Spaces, id: u64, first_child: u64, next: u64, prev: u64) -> bool {
        match self.peek(&*sp, id) {
            Some(mut v) => {
                v.first_child = first_child;
                v.next = next;
                v.prev = prev;
                self.poke(sp, &v)
            }
            None => false,
        }
    }

    /// The header words of `id` when they read (no counter): the verification's own read of a ring member.
    pub(crate) fn view_of(&self, sp: &Spaces, id: u64) -> Option<ObjView> {
        self.peek(sp, id)
    }

    /// The id of the header in the used slot at `loc` WITHOUT the table scan of [`ObjMap::slot_id`]: the stored id when the slot verifies, else the id word when that word alone verifies. `None` when neither
    /// does (the slot is then identified by the object job's Ident phase, one header per fuel unit).
    pub(crate) fn slot_id_fast(&self, sp: &Spaces, loc: Loc) -> Option<u64> {
        if let Some(d) = HdrFrames::peek_data(&sp.obj_ram, loc) {
            return d.first().copied();
        }
        if let Some(id) = HdrFrames::id_if_word_ok(&sp.obj_ram, loc) {
            if self.header_loc(sp, id) == Some(loc) {
                return Some(id);
            }
        }
        None
    }

    /// Whether a link word of the header `v` names the slot `loc` (the Ident scan's test, O(1)).
    pub(crate) fn names_loc(&self, sp: &Spaces, v: &ObjView, loc: Loc) -> Option<u64> {
        // the four link words, one after the other (no array iterator: an iterator would be a loop the WCET table must bound)
        if v.parent != 0 && self.header_loc(sp, v.parent) == Some(loc) {
            return Some(v.parent);
        }
        if v.first_child != 0 && self.header_loc(sp, v.first_child) == Some(loc) {
            return Some(v.first_child);
        }
        if v.next != 0 && self.header_loc(sp, v.next) == Some(loc) {
            return Some(v.next);
        }
        if v.prev != 0 && self.header_loc(sp, v.prev) == Some(loc) {
            return Some(v.prev);
        }
        None
    }

    /// Free the used slot at `loc` (nothing can name its header) WITHOUT touching the CNode index table: the job forgets the CNode entries one per fuel unit afterwards. `true` when a used slot was freed.
    pub(crate) fn free_slot_only(&mut self, sp: &mut Spaces, loc: Loc) -> bool {
        self.t.force_remove_at(&mut sp.obj_ram, loc)
    }

    /// Forget the CNode index entry `i` when it names `loc` (one table entry: the Ident job's resumable replacement for the loop of [`ObjMap::remove_slot_unchecked`]). `true` when the cursor is past the table.
    pub(crate) fn cn_forget_at(&mut self, i: usize, loc: Loc) -> bool {
        match self.cn.get_mut(i) {
            Some(e) => {
                if *e == loc {
                    *e = 0;
                }
                false
            }
            None => true,
        }
    }

    /// **The header words of the used slot at `loc` when they verify** (F29-HEAL unit 2b, the containment job's scan: one slot, constant work, no repair, no list).
    pub(crate) fn view_at(&self, sp: &Spaces, loc: Loc) -> Option<ObjView> {
        match HdrFrames::peek_data(&sp.obj_ram, loc) {
            Some(d) => Some(ObjView::from_data(&d)),
            None => None,
        }
    }

    /// Set the `prev` word of `id` (a ring placement of the resumable rebuild). `false` when the header does not read.
    pub(crate) fn ring_set_prev(&self, sp: &mut Spaces, id: u64, prev: u64) -> bool {
        match self.peek(&*sp, id) {
            Some(mut v) => {
                v.prev = prev;
                self.poke(sp, &v)
            }
            None => false,
        }
    }

    /// Set the `next` word of `id`. `false` when the header does not read.
    pub(crate) fn ring_set_next(&self, sp: &mut Spaces, id: u64, next: u64) -> bool {
        match self.peek(&*sp, id) {
            Some(mut v) => {
                v.next = next;
                self.poke(sp, &v)
            }
            None => false,
        }
    }

    /// Set the `first_child` word of `p`. `false` when the header does not read.
    pub(crate) fn ring_set_first(&self, sp: &mut Spaces, p: u64, first: u64) -> bool {
        match self.peek(&*sp, p) {
            Some(mut v) => {
                v.first_child = first;
                self.poke(sp, &v)
            }
            None => false,
        }
    }

    /// The parent of the header `m` that does not read: a readable header that names `m` as its next or previous sibling gives its own parent; one that names `m` as its first child IS the parent.
    #[cfg(feature = "fault_injection")]
    pub(crate) fn parent_of_unreadable(&self, sp: &Spaces, m: u64) -> Option<u64> {
        for id in self.ids(sp) {
            if id == m {
                continue;
            }
            if let Some(v) = self.peek(sp, id) {
                if v.first_child == m {
                    return Some(id);
                }
                if (v.next == m || v.prev == m) && v.parent != 0 {
                    return Some(v.parent);
                }
            }
        }
        None
    }

    /// REBUILD the ring of `p` from the children whose parent words verify, oldest first by frame address (the creation order). Used after containment removed some of them.
    #[cfg(feature = "fault_injection")]
    #[allow(dead_code)]
    pub(crate) fn rebuild_ring(&self, sp: &mut Spaces, p: u64) {
        let mut kids: Vec<(u64, u64)> = Vec::new();
        for id in self.members_of_parent(&*sp, p) {
            if let Some(v) = self.peek(&*sp, id) {
                kids.push((v.first.saturating_sub(v.pad), id));
            }
        }
        kids.sort_unstable();
        for (i, &(_, id)) in kids.iter().enumerate() {
            if let Some(mut v) = self.peek(&*sp, id) {
                v.next = match kids.get(i.saturating_add(1)) {
                    Some(k) => k.1,
                    None => kids.first().map_or(0, |k| k.1),
                };
                v.prev = match i.checked_sub(1) {
                    Some(j) => kids.get(j),
                    None => kids.last(),
                }
                .map_or(0, |k| k.1);
                let _ = self.poke(sp, &v);
            }
        }
        if let Some(mut pv) = self.peek(&*sp, p) {
            pv.first_child = kids.first().map_or(0, |k| k.1);
            let _ = self.poke(sp, &pv);
        }
    }

    // ---- self-heal ----

    /// Repair header `id` in place (one flipped bit or bad word). `None` when it is not filed.
    pub(crate) fn heal(&self, sp: &mut Spaces, id: &u64) -> Option<Healed> {
        let loc = self.header_loc(&*sp, *id)?;
        self.t.heal_at(&mut sp.obj_ram, loc)
    }

    /// Repair the header in the slot at `loc` in place (the scrubber walks by locator). `None` when the slot is not live or the memory refused.
    pub(crate) fn heal_at(&self, sp: &mut Spaces, loc: Loc) -> Option<Healed> {
        self.t.heal_at(&mut sp.obj_ram, loc)
    }

    /// The id a reader last found bad, once (0 when none).
    pub(crate) fn take_last_bad(&self) -> u64 {
        self.last_bad.replace(0)
    }

    pub(crate) fn clear_suspect(&self) {
        self.last_bad.set(0);
    }

    /// TEST HOOK: flip bit `bit` of word `word` of the slot of `id` (a data word 0..13, a check word or the parity word: any of the 32 words).
    #[cfg(feature = "fault_injection")]
    pub(crate) fn inject_slot(&self, sp: &mut Spaces, id: u64, word: usize, bit: u32) -> bool {
        use crate::objhdr::{HdrMem, REC_BYTES, REC_WORDS};
        let Some(loc) = self.header_loc(&*sp, id) else { return false };
        if word >= REC_WORDS || bit >= 64 {
            return false;
        }
        let a = loc_frame(loc) + loc_slot(loc) * REC_BYTES as u64 + (word as u64) * 8;
        let Some(v) = sp.obj_ram.rd(a) else { return false };
        sp.obj_ram.wr(a, v ^ (1u64 << bit))
    }
}

/// CAPACITY-FROM-BOUNDS-1 (F29 class B U-B2): the most steps any walk of the object tree takes. An object occupies at least one arena frame and the arena has at most `MEM_MAX_FRAMES` (2^20) frames, so
/// the tree has at most that many objects; it is the same number as [`WALK_MAX`] (`MAX_CAP_NODES`), the bound every ring walk of this file already counts to, and the equality is pinned at compile time.
// DESTROY-HEAP-1 kind B (R6): a literal, so the WCET capacity row can be checked against it; the assertion pins it to MEM_MAX_FRAMES.
pub(crate) const SUBTREE_MAX: usize = 1048576;
const _: () = assert!(SUBTREE_MAX == crate::MEM_MAX_FRAMES as usize);
const _: () = assert!(SUBTREE_MAX == WALK_MAX, "the object-tree walk bound is the ring walk bound");
/// DISPOSE-SHAPE-1 (coordinator ruling): the nodes ONE STEP of a subtree walk visits or removes: one page table's 512 entries, a hardware-format bound (the granularity the dispose and retire steps already use), so a step's
/// cost is a small constant and does not grow with the tree. The step APIs (`revoke_untyped_step`) carry the rest of the work to their next call: the tree itself is the cursor (each node removed is unlinked first).
pub(crate) const SUBTREE_STEP_NODES: usize = 512;
/// The domain of the walk cursors' guard ("WALK").
const _: () = assert!(SUBTREE_STEP_NODES <= SUBTREE_MAX);

impl ObjMap {
    /// The number of live (not dead) objects under `root`, `root` itself excluded: a pre-order walk of the whole subtree with NO stack and no allocation (the replaced code kept the pending nodes on a `Vec`).
    /// The walk keeps ONE node and its parent: down to the oldest child, else across to the next sibling, else up and across. A node whose header does not read is not counted and its children are not
    /// visited (nothing links below it that can be read); the walk goes on past it. At most [`SUBTREE_MAX`] steps, each climb at most [`SUBTREE_MAX`].
    pub(crate) fn count_live_descendants(&self, sp: &Spaces, root: u64) -> usize {
        self.count_live_descendants_bounded(sp, root, SUBTREE_MAX).0
    }

    /// [`ObjMap::count_live_descendants`] visiting at most `visit_cap` nodes: the live count so far and whether the walk COMPLETED. An incomplete answer is a lower bound and never a short complete count: the
    /// step API that reports `remaining` uses it with [`SUBTREE_STEP_NODES`], so one step's walk is a small constant (DISPOSE-SHAPE-1).
    pub(crate) fn count_live_descendants_bounded(&self, sp: &Spaces, root: u64, visit_cap: usize) -> (usize, bool) {
        let l = RoLinks { o: self, sp };
        let Some(mut cur) = first_child(&l, root) else { return (0, true) };
        let mut par = root;
        let mut n = 0usize;
        for _ in 0..visit_cap.min(SUBTREE_MAX) {
            let readable = self.get(sp, &cur);
            if let Some(o) = &readable {
                if !o.dead {
                    n = n.saturating_add(1);
                }
            }
            if readable.is_some() {
                if let Some(c) = first_child(&l, cur) {
                    par = cur;
                    cur = c;
                    continue;
                }
            }
            // PLANT (feature `plant_count_stops_at_leaf`, tests only, never shipped): the walk ends at the first leaf instead of going across and up.
            if cfg!(feature = "plant_count_stops_at_leaf") {
                return (n, true);
            }
            let (mut at, mut atp) = (cur, par);
            let mut moved = false;
            for _ in 0..SUBTREE_MAX {
                if let Some(s) = next_child(&l, atp, at) {
                    cur = s;
                    par = atp;
                    moved = true;
                    break;
                }
                if atp == root {
                    break;
                }
                let Some(pl) = l.links(atp) else { break };
                at = atp;
                atp = pl.parent;
            }
            if !moved {
                return (n, true);
            }
        }
        (n, false)
    }

    /// Remove every object under `root` (and `root` itself when `include_root`), CHILDREN BEFORE THEIR PARENT, at most `max_nodes` per call: a post-order walk with NO stack and no allocation (the replaced code kept the pending nodes on a
    /// `Vec`) that decides the next node BEFORE the current one leaves. Every call site passes a budget (SUBTREE_STEP_NODES; the tests pass SUBTREE_MAX to remove a whole tree).
    /// [`ObjMap::remove_subtree`] removing at most `max_nodes` objects: (`true`, n) = the subtree is gone after n removals, (`false`, n) = nodes remain and the NEXT call carries on (the tree is the cursor: every node removed here was
    /// unlinked from its parent first, so a fresh call descends to the next leaf through what is left). One step is at most `max_nodes` removals plus one descent.
    pub(crate) fn remove_subtree_step(&mut self, sp: &mut Spaces, root: u64, include_root: bool, max_nodes: usize) -> (bool, usize) {
        let (done, removed, _) = self.remove_subtree_step_counted(sp, root, include_root, max_nodes);
        (done, removed)
    }

    /// The removal cursor kept in the header of `root` (WALK-RM-INTERLEAVE-1), as `(node, its parent)`, when it is PROVEN still inside the subtree: the node must still name a header (its id carries the object's
    /// sequence, so a destroyed node whose slot was reused is absent) AND its frame range must lie inside `root`'s range, which does not rest on the id (a 32-bit sequence can wrap, and an id naming a live object OUTSIDE
    /// the subtree must never be followed): children tile their parent's range and root regions are disjoint. A cursor that fails is counted and ignored (the walk restarts from the root: always safe, the tree is the
    /// cursor). PLANT (feature `plant_walk_cursor_unvalidated`, tests only, never shipped): the stored node is trusted as it stands.
    fn rm_resume(&self, sp: &Spaces, root: u64) -> Option<(u64, u64)> {
        let r = self.get(sp, &root)?;
        let x = r.rm_cursor();
        if x == 0 {
            return None;
        }
        // PLANT: today's single slot: a cursor is only honoured while this root is the one that holds the slot
        #[cfg(feature = "plant_rm_cursor_single_slot")]
        if self.rm_owner.get() != root {
            return None;
        }
        let n = self.get(sp, &x)?;
        if cfg!(feature = "plant_walk_cursor_unvalidated") {
            return Some((x, n.parent.unwrap_or(root)));
        }
        let inside = x != root && n.first >= r.first && n.first.saturating_add(n.frames) <= r.first.saturating_add(r.frames);
        if !inside {
            self.rm_rejected.set(self.rm_rejected.get().saturating_add(1));
            return None;
        }
        Some((x, n.parent.unwrap_or(root)))
    }

    /// Keep (`Some(node)`) or drop (`None`) the removal cursor in the header of `root`: ONE write of it, only when the value changes. The root itself is not a cursor (a walk from it is the default).
    fn rm_keep(&mut self, sp: &mut Spaces, root: u64, node: Option<u64>) {
        let want = node.filter(|n| *n != root).unwrap_or(0);
        #[cfg(feature = "plant_rm_cursor_single_slot")]
        if want != 0 {
            self.rm_owner.set(root);
        }
        if let Some(mut r) = self.get_mut(sp, &root) {
            if r.rm_cursor() != want {
                r.set_rm_cursor(want);
            }
        }
    }

    /// Removal cursors rejected on resume since boot (see the field).
    #[cfg(any(test, feature = "fault_injection"))]
    pub(crate) fn rm_rejected(&self) -> u64 {
        self.rm_rejected.get()
    }

    /// [`ObjMap::remove_subtree_step`] that also reports the STEPS it took (descents and removals), so a test can show a call never exceeds its budget. Every descent step is charged against the budget like a
    /// removal (DISPOSE-SHAPE-1: a deep chain is no longer one call), and where the budget runs out the walk's current node is kept in the guarded cursor, so the NEXT call resumes there instead of descending
    /// from the root again.
    pub(crate) fn remove_subtree_step_counted(&mut self, sp: &mut Spaces, root: u64, include_root: bool, max_nodes: usize) -> (bool, usize, usize) {
        // PLANT (feature `plant_subtree_step_ignores_budget`, tests only, never shipped): the step walks the whole subtree whatever its budget.
        let limit = if cfg!(feature = "plant_subtree_step_ignores_budget") { SUBTREE_MAX } else { max_nodes.min(SUBTREE_MAX) };
        let (mut x, mut par) = match self.rm_resume(&*sp, root) {
            Some(c) => c,
            None => (root, root),
        };
        let (mut removed, mut steps) = (0usize, 0usize);
        // DESTROY-HEAP-1 kind B (R6): a constant range of SUBTREE_MAX that stops at the budget `limit` (never more than SUBTREE_MAX); every pass spends at least one step
        for _ in 0..SUBTREE_MAX {
            if steps >= limit {
                break;
            }
            let l = RoLinks { o: &*self, sp: &*sp };
            // down: the oldest child (a counted step)
            if let Some(c) = first_child(&l, x) {
                par = x;
                x = c;
                steps = steps.saturating_add(1);
                continue;
            }
            // `x` has no child left
            if x == root {
                if include_root && self.remove(sp, &x).is_some() {
                    removed = removed.saturating_add(1);
                }
                self.rm_keep(sp, root, None);
                return (true, removed, steps.saturating_add(1));
            }
            let (nx, np) = match next_child(&l, par, x) {
                Some(s) => (s, par),
                None => (par, l.links(par).map_or(0, |k| k.parent)),
            };
            // out of its parent's ring first (the tree stays well formed between steps), then its header goes. PLANT (feature `plant_subtree_remove_without_unlink`, tests only, never shipped): the header goes
            // WITHOUT leaving its parent's ring, so the parent keeps naming a header that is gone and the walk cannot make progress.
            if !cfg!(feature = "plant_subtree_remove_without_unlink") {
                self.unlink_child(sp, x);
            }
            if self.remove(sp, &x).is_some() {
                removed = removed.saturating_add(1);
            }
            steps = steps.saturating_add(1);
            x = nx;
            par = np;
        }
        // the budget is spent before the walk came back to the root: keep where it stands; `false` = call again
        self.rm_keep(sp, root, Some(x));
        (false, removed, steps)
    }

    /// TEST HOOK: the removal cursor for `root` as a resume would see it after validation (`None` = the walk would restart from the root).
    #[cfg(test)]
    pub(crate) fn rm_cursor_for_test(&self, sp: &Spaces, root: u64) -> Option<(u64, u64)> {
        self.rm_resume(sp, root)
    }

    /// TEST HOOK: install a removal cursor (what a walk cut short leaves behind) in the header of `root`, to model a cursor that outlives an interleaved destroy done by a path that does not use it (`par` is derived
    /// from the node's own header now, so it is ignored).
    #[cfg(test)]
    pub(crate) fn rm_cursor_set_for_test(&mut self, sp: &mut Spaces, root: u64, node: u64, _par: u64) {
        self.rm_keep(sp, root, Some(node));
    }

    /// The node the revoke step's descent stopped at last time for the region `root`, when it is PROVEN still inside the region (REVOKE-CURSOR-INTERLEAVE-1). The proof does not rest on the id: an id's 32-bit
    /// sequence can wrap while a revoke is paused, so a live object OUTSIDE the region could carry the cursor's id. The node's frame range must lie within the region's (children tile their parent's range, root regions
    /// are pairwise disjoint), and it is not the region itself; a cursor that fails is counted and ignored (the descent restarts from the region: always safe, the tree is the cursor).
    pub(crate) fn rev_resume(&self, sp: &Spaces, root: u64) -> Option<u64> {
        let r = self.get(sp, &root)?;
        let node = r.rev_cursor();
        if node == 0 {
            return None;
        }
        // PLANT: today's single kernel-wide slot: a cursor is only honoured while this region is the one that holds the slot
        #[cfg(feature = "plant_rev_cursor_single_slot")]
        if self.rev_owner.get() != root {
            return None;
        }
        // PLANT (feature `plant_rev_cursor_unvalidated`, tests only, never shipped): the cursor is trusted as stored
        if cfg!(feature = "plant_rev_cursor_unvalidated") {
            return Some(node);
        }
        let inside = self.get(sp, &node).is_some_and(|n| node != root && n.first >= r.first && n.first.saturating_add(n.frames) <= r.first.saturating_add(r.frames));
        if !inside {
            self.rev_rejected.set(self.rev_rejected.get().saturating_add(1));
            return None;
        }
        Some(node)
    }

    /// Cursors rejected on resume since boot (see the field).
    #[cfg(any(test, feature = "fault_injection"))]
    pub(crate) fn rev_rejected(&self) -> u64 {
        self.rev_rejected.get()
    }

    /// Keep (`Some(node)`) or drop (`None`) the descent cursor of the region `root`: ONE write of its own header, and only when the value changes (a call that neither resumed nor paused writes nothing).
    pub(crate) fn rev_keep(&mut self, sp: &mut Spaces, root: u64, node: Option<u64>) {
        let want = node.unwrap_or(0);
        #[cfg(feature = "plant_rev_cursor_single_slot")]
        self.rev_owner.set(if node.is_some() { root } else { 0 });
        if let Some(mut r) = self.get_mut(sp, &root) {
            if r.rev_cursor() != want {
                r.set_rev_cursor(want);
            }
        }
    }
}

/// Read-only links over the table (the walks that only have `&Spaces`).
struct RoLinks<'a> {
    o: &'a ObjMap,
    sp: &'a Spaces,
}

impl LinkAccess for RoLinks<'_> {
    fn links(&self, id: u64) -> Option<Links> {
        let v = self.o.peek(self.sp, id)?;
        Some(Links { parent: v.parent, first: v.first_child, next: v.next, prev: v.prev })
    }
    fn set_links(&mut self, _id: u64, _l: Links) -> bool {
        false
    }
}

/// The children ring as the [`LinkAccess`] the linktree code edits (header words parent, first_child, next, prev). A header that does not read has NO links.
struct RwLinks<'a> {
    o: &'a ObjMap,
    sp: &'a mut Spaces,
}

impl LinkAccess for RwLinks<'_> {
    fn links(&self, id: u64) -> Option<Links> {
        let v = self.o.peek(&*self.sp, id)?;
        Some(Links { parent: v.parent, first: v.first_child, next: v.next, prev: v.prev })
    }
    fn set_links(&mut self, id: u64, l: Links) -> bool {
        let Some(mut v) = self.o.peek(&*self.sp, id) else { return false };
        v.parent = l.parent;
        v.first_child = l.first;
        v.next = l.next;
        v.prev = l.prev;
        self.o.poke(self.sp, &v)
    }
}

#[cfg(test)]
impl ObjMap {
    /// TEST HOOK: let `n` more filings succeed, then refuse every filing (`None` lifts the refusal).
    pub(crate) fn refuse_filings_after(&self, n: Option<u32>) {
        self.refuse_filing_after.set(n);
    }
}

/// KEEPER-SEEN-1 and DESTROY-QUEUED-1 (header word 2, flag bits 4 and 5): the encode/decode of every flag combination, the ALLOWLIST (exactly bits 0..=5: a stray bit does not decode), and a header
/// written before the flags existed (bits 4 and 5 clear) decodes as flag-clear: it cannot be collected until a keeper joins.
#[cfg(test)]
mod flag_tests {
    use super::*;

    fn base() -> Obj {
        Obj {
            parent: None,
            is_untyped: false,
            cnode: false,
            payload: Payload::None,
            first: 0,
            frames: 1,
            pad: 0,
            mark: 0,
            hdr: 0,
            hframe: 0,
            born: 0,
            dq: 0,
            first_child: 0,
            next: 0,
            prev: 0,
            revoking: false,
            dead: false,
            keeper_seen: false,
            destroy_queued: false,
            stranded: false,
            rev_cursor: 0,
            rm_cursor: 0,
            dq_gen: 0,
        }
    }

    #[test]
    fn every_flag_combination_round_trips_through_the_header_words() {
        for bits in 0u8..128 {
            let mut o = base();
            o.is_untyped = bits & 1 != 0;
            o.cnode = bits & 2 != 0;
            o.revoking = bits & 4 != 0;
            o.dead = bits & 8 != 0;
            o.keeper_seen = bits & 16 != 0;
            o.destroy_queued = bits & 32 != 0;
            o.stranded = bits & 64 != 0;
            let v = to_view(7, &o);
            assert_eq!(v.flags, u64::from(bits), "the flags word is the seven bits");
            // through the data words of a slot and back
            let back = crate::objstore::ObjView::from_data(&v.to_data());
            let d = from_view(&back).expect("a header with any of the seven flags decodes");
            assert_eq!((d.is_untyped, d.cnode, d.revoking, d.dead, d.keeper_seen, d.destroy_queued, d.stranded), (o.is_untyped, o.cnode, o.revoking, o.dead, o.keeper_seen, o.destroy_queued, o.stranded), "bits {bits:#b}");
        }
    }

    #[test]
    fn a_stray_flag_bit_does_not_decode() {
        let mut v = to_view(7, &base());
        for stray in [7u32] {
            v.flags = 1u64 << stray;
            assert!(from_view(&v).is_none(), "flag bit {stray} is not one of bits 0..=6: the header must be refused, not read with the bit ignored");
        }
        v.flags = 0b111_1111;
        assert!(from_view(&v).is_some(), "bits 0..=6 are all allowed");
        v.flags = 0b111_1111 | (1 << 7);
        assert!(from_view(&v).is_none(), "an allowed combination plus one stray bit is refused");
    }

    #[test]
    fn a_header_written_before_the_flags_decodes_as_flag_clear() {
        // an old header carries only bits 0..=3
        let mut v = to_view(7, &base());
        v.flags = 0b0101;
        let d = from_view(&v).expect("an old header decodes");
        assert!(!d.keeper_seen && !d.destroy_queued, "no keeper seen, nothing queued: it cannot be collected until a keeper joins");
        assert!(!d.is_orphan(), "and so it is never an orphan");
    }

    #[test]
    fn the_orphan_predicate_needs_every_condition() {
        let mut o = base();
        assert!(!o.is_orphan(), "never had a keeper");
        o.keeper_seen = true;
        assert!(o.is_orphan(), "had one, ring empty, alive, not queued");
        o.born = 5;
        assert!(!o.is_orphan(), "a keeper is in the ring");
        o.born = 0;
        o.dead = true;
        assert!(!o.is_orphan(), "destroyed");
        o.dead = false;
        o.revoking = true;
        assert!(!o.is_orphan(), "being revoked");
        o.revoking = false;
        o.destroy_queued = true;
        assert!(!o.is_orphan(), "already queued");
    }
}
