// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **MAPPING RECORDS IN THE MAPPER'S CHARGED FRAMES, ON AN INTRUSIVE PER-FRAME CHAIN (U-C, HEAP-UC, MAPFRAME-NO-CAPS-1).**
//!
//! `o.fmaps` was a kernel `BTreeMap<frame object, Vec<(root, virt)>>`: a heap table holding the state of every mapping, unbounded by anything the caller had paid for, and its entries went stale
//! so every reader re-walked the page tables. This module replaces it. Nothing here is a cap on what the kernel can do: the number of mappings is bounded only by the memory the mapper was charged.
//!
//! * A mapping record is 4 words (32 B): `r0` the mapper's root, `r1` the virtual address with the leaf size (bits 0..1), WRITABLE (bit 2) and EXECUTABLE (bit 3), `r2` the next record on the frame's
//!   chain (low 32 bits) and the previous one (high 32 bits), `r3` LIVE (bit 63) and the arena index of the mapped frame (low 32 bits).
//! * Records live in RECORD FRAMES: 128 slots of 32 B, slot 0 is the header (`h0` the owner root, `h1` the live records, `h2` the next older record frame of the same root, `h3` the bump index of the
//!   never-used slots). A record frame is drawn from the arena when the mapper needs one (charged: it is gone from the arena until the mapper's space is disposed) and is reached from the mapper's space
//!   through two words (`AddressSpace::rec_words`: the newest record frame, the head of the free-record list). Allocation is a free-list pop or a bump: O(1).
//! * The frame's chain head is word 2 of its frame-table entry, the writer and executor counters are word 3 and the record count is the high half of word 0 (`frametab.rs`). The W^X questions
//!   ("does this frame have a live writable / executable mapping?") are therefore one word read. They are exact because EVERY removal of a mapping goes through [`Kernel::map_rec_remove`],
//!   [`Kernel::map_rec_pop`] or [`Kernel::map_rec_drop_root`], each of which unlinks the record and decrements the counters.
//! * The chain is doubly linked, so unlinking a known record is O(1). Finding the record of `(root, virt)` walks the one frame's chain, counted by the frame's own record count.
//!
//! The host stand-in for the memory is the object-memory emulation (`objmem.rs`), whose capacity grows by the NAMED term `MAP_REC_EMU_WORDS`; a kernel built over real memory keeps the records in its
//! object window like every other kernel object state.
use crate::space::{FRAME_ARENA_BASE, FRAME_SIZE};
use crate::Kernel;
use synthyrion_vmm::bigpage::PageSize;

/// Slots of one record frame (slot 0 is the header).
pub(crate) const REC_SLOTS: u64 = 128;
/// **The most record frames one space can own, so the guard of the walk that returns them all** (R4): a kernel over a real memory map holds up to `MEM_MAX_FRAMES` frames (`check_memory` refuses more), so the guard must be that, NOT the model arena default `FRAME_ARENA_FRAMES` (65,536): a guard
/// of 65,536 would end the walk early on a real-memory kernel and leave the dead space's records on their frames' chains. Plant `plant_map_drop_guard_arena` restores the arena default (the pin `tests/retype_mapchain_loop_rows.rs` is then RED).
pub const MAP_DROP_GUARD: usize = if cfg!(feature = "plant_map_drop_guard_arena") { crate::space::FRAME_ARENA_FRAMES } else { crate::MEM_MAX_FRAMES as usize };
/// Bytes of one record (and of the header).
const SLOT_BYTES: u64 = 32;
/// **REGION-DROP-STEP-1**: the most region records one retirement step returns to the mapper (a LITERAL, the named capacity of `region_drop_step`'s loop; at most one record frame's 127 usable slots).
pub(crate) const REGION_DROP_PER_STEP: usize = 32;
// the RETIRING flag (bit 63 of a row's region count) can never be reached by a count: a record id is 32 bits (`LOW32`) and the arena holds at most MEM_MAX_FRAMES record frames (FRAME_ARENA_FRAMES is only the model arena's DEFAULT size: a kernel over a real memory map has up to MEM_MAX_FRAMES frames) of REC_SLOTS records
const _: () = assert!(crate::tasktable::REGION_RETIRING > (LOW32 << 1) && crate::MEM_MAX_FRAMES * REC_SLOTS < crate::tasktable::REGION_RETIRING, "a region count could reach the RETIRING flag");
/// The most region records the arena can hold, so the most a task's region chain can be (F29-SYSCALL): MEM_MAX_FRAMES record frames of REC_SLOTS records each (a kernel over a real memory map can have up to MEM_MAX_FRAMES arena frames; FRAME_ARENA_FRAMES is only the model arena's default), a LITERAL (the named capacity of `region_find`'s walk). Each region takes one record, and a record comes from a record frame of the arena.
pub(crate) const MAX_REGION_RECORDS: u64 = 134217728;
const _: () = assert!(MAX_REGION_RECORDS == crate::MEM_MAX_FRAMES * REC_SLOTS, "MAX_REGION_RECORDS is the arena's record capacity at its largest");
const _: () = assert!(REGION_DROP_PER_STEP > 0 && REGION_DROP_PER_STEP < REC_SLOTS as usize, "a step never returns more records than one record frame holds");
/// The host emulation holds at most this many record frames (a NAMED term of `objmem::EMU_WORDS`; the machine's window is bounded by the arena). Like the emulation itself (`objmem.rs`,
/// HEAP-C unit 4) the two terms exist only in the builds that have one: test and `host-emu`.
#[cfg(any(test, feature = "host-emu"))]
pub(crate) const MAP_REC_EMU_FRAMES: usize = 160;
/// Words the host emulation reserves for mapping records: `MAP_REC_EMU_FRAMES` frames of 512 words.
#[cfg(any(test, feature = "host-emu"))]
pub(crate) const MAP_REC_EMU_WORDS: usize = MAP_REC_EMU_FRAMES * 512;

// BOUNDS THE SATURATING ARITHMETIC RELIES ON (every site is case (a): the operation CANNOT overflow; the asserts below are the pin, checked at compile time so the census sees no runtime assert):
//  * `w.saturating_mul(8)`: w is a word index of a 4-word record (w < 4) or of a 512-word frame (w < FRAME_SIZE / 8): w * 8 <= FRAME_SIZE;
//  * `bump.saturating_add(1)`: bump < REC_SLOTS (the caller's guard), so bump + 1 <= REC_SLOTS <= BUMP_MASK;
//  * the chain-walk counter `i < n` with n the 32-bit record count, and the `guard > 0` loop guard, cannot wrap.
const _: () = assert!(FRAME_SIZE / 8 <= u64::MAX / 8, "a frame word offset fits");
const _: () = assert!(REC_SLOTS < BUMP_MASK, "the bump index plus one fits its mask");
const _: () = assert!(REC_SLOTS * SLOT_BYTES == FRAME_SIZE, "a record frame is exactly REC_SLOTS slots");
const _: () = assert!(4 * 8 == SLOT_BYTES, "a record is 4 words");

const LIVE: u64 = 1 << 63;
const BUMP_MASK: u64 = 0xFFFF;
const F_WRITE: u64 = 1 << 2;
const F_EXEC: u64 = 1 << 3;
const SIZE_MASK: u64 = 3;
const LOW32: u64 = 0xFFFF_FFFF;
/// A region record's flag in `r1` (HEAP-UC 2a): bit 4, clear of the frame records' size / W / X bits (0..3) and of the page offset a virtual address leaves free.
const REGION: u64 = 1 << 4;
/// A region record's IMPORTED mark in `r1` (F6F7-RESIDUAL-OWNERS-1, KM6-D1): bit 5, a region this tree gained through the share door, which carries no re-share right. It lives in the region's own record, so it is born with the region (`region_add_with`) and dies with it (`region_unlink`): no separate set to keep in step.
const IMPORTED: u64 = 1 << 5;
/// The longest region a record holds: its length is the low 32 bits of `r3`. A longer one is REFUSED, never cut.
pub(crate) const REGION_LEN_MAX: u64 = LOW32;
// the pin: the longest region the kernel can map (a legacy request of MAX_MAP_PAGES pages, or a 1 GiB leaf) fits the field, so the refusal below guards lengths no caller can reach today and the const keeps it so
const _: () = assert!(crate::space::MAX_MAP_PAGES * FRAME_SIZE <= REGION_LEN_MAX, "a legacy map fits a region record");
/// The most 4 KiB pages a region record can hold: REGION_LEN_MAX (the low 32 bits of the length) in pages. The bound of the per-page walks of `dispatch_unmap`.
pub(crate) const REGION_PAGES_MAX: u64 = 1048575;
const _: () = assert!(REGION_PAGES_MAX * FRAME_SIZE <= REGION_LEN_MAX && (REGION_PAGES_MAX + 1) * FRAME_SIZE > REGION_LEN_MAX, "REGION_PAGES_MAX is REGION_LEN_MAX in whole pages");
const _: () = assert!(PageSize::G1.bytes() <= REGION_LEN_MAX, "a 1 GiB leaf fits a region record");
const _: () = assert!(REGION > SIZE_MASK && REGION < 0x1000 && REGION != F_WRITE && REGION != F_EXEC, "the region flag is its own bit below the page offset");
const _: () = assert!(IMPORTED < 0x1000 && IMPORTED != REGION && IMPORTED != F_WRITE && IMPORTED != F_EXEC && IMPORTED > SIZE_MASK, "the imported mark is its own bit below the page offset");

fn size_code(s: PageSize) -> u64 {
    match s {
        PageSize::K4 => 0,
        PageSize::M2 => 1,
        PageSize::G1 => 2,
    }
}

fn code_size(c: u64) -> PageSize {
    match c & SIZE_MASK {
        1 => PageSize::M2,
        2 => PageSize::G1,
        _ => PageSize::K4,
    }
}

/// The model address of record `id` (`id` = frame index * 128 + slot; 0 is "none").
fn rec_addr(id: u64) -> u64 {
    FRAME_ARENA_BASE.saturating_add((id / REC_SLOTS).saturating_mul(FRAME_SIZE)).saturating_add((id % REC_SLOTS).saturating_mul(SLOT_BYTES))
}

fn rec_id(frame: u64, slot: u64) -> u64 {
    (frame.saturating_sub(FRAME_ARENA_BASE) / FRAME_SIZE).saturating_mul(REC_SLOTS).saturating_add(slot)
}

/// What a removed record said.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct MapRec {
    pub root: u64,
    pub virt: u64,
    pub size: PageSize,
    pub write: bool,
    pub exec: bool,
}

impl Kernel {
    fn mr(&mut self, id: u64, w: u64) -> u64 {
        self.obj_word(rec_addr(id), w.saturating_mul(8))
    }

    fn mr_set(&mut self, id: u64, w: u64, v: u64) -> bool {
        self.obj_set_word_ok(rec_addr(id), w.saturating_mul(8), v)
    }

    /// How many records the mapper can take WITHOUT drawing a record frame, capped at 2 (the free list is walked at most two nodes, the newest record frame's unused slots are one subtraction): O(1).
    fn rec_room(&mut self, root: u64) -> u64 {
        let [cur, free] = self.spaces.space(root).map_or([0, 0], |s| s.rec_words());
        let mut n = 0u64;
        if free != 0 {
            n = 1;
            if self.mr(free, 2) & LOW32 != 0 {
                n = 2;
            }
        }
        if n < 2 && cur != 0 {
            let bump = self.obj_word(cur, 24) & BUMP_MASK;
            if bump != 0 && bump < REC_SLOTS {
                // case (a): n < 2 and the term is at most REC_SLOTS, so the sum cannot overflow
                n = n.saturating_add(REC_SLOTS.saturating_sub(bump)).min(2);
            }
        }
        n
    }

    /// Whether the mapper holds room for BOTH records of one mapping (the frame-chain record and the task's region record, HEAP-UC 2a F2) without drawing a record frame. When not, the next map needs one
    /// more donated frame than its tables (one frame holds 127 records, so one frame always covers the two).
    pub(crate) fn map_rec_room_for_map(&mut self, root: u64) -> bool {
        self.map_rec_room_for(root, 2)
    }

    /// Whether the mapper holds room for `n` (at most 2) records without drawing a record frame.
    pub(crate) fn map_rec_room_for(&mut self, root: u64, n: u64) -> bool {
        self.rec_room(root) >= n
    }

    /// HOST/TEST ACCESSOR (F28d unit A): how many ARENA frames the legacy trees' table windows hold: each legacy tree drew its root table and sidecar from the arena and every supplied table a pair, so the
    /// frames are `2 x` the table frames its window holds. A record frame is one of those table frames taken from the supply, so [`Kernel::mapper_record_frames`] of them are counted a second time there.
    /// A frame allocated and held by NO tree, like the share table's and the record frames: `synthyrion_kmath::sep::alpha` must name it, not absorb it in a slack. Not reached from any kernel entry point.
    pub fn legacy_window_arena_frames(&self) -> usize {
        self.spaces.roots.born_roots().filter(|r| self.spaces.roots.birth_of(*r) != Some(crate::space::SpaceBirth::Charged)).filter_map(|r| self.spaces.space(r)).map(|s| s.recorded_pair_count().saturating_mul(2)).fold(0usize, usize::saturating_add)
    }

    /// HOST/TEST ACCESSOR (KMATH-SEP-RED-1): how many mapper RECORD frames exist across every space, counted by walking each space's record-frame chain (the newest frame is
    /// `rec_words()[0]`, each frame's word 2 (byte offset 16) names the one before it). A record frame is allocated and held by NO tree, so a model that audits "every allocated frame is a
    /// tree's hold or one of the kernel's own" (`synthyrion_kmath::sep::alpha`) must name these like the share table's. The walk is bounded by the arena's frames-in-use, so a damaged (cyclic)
    /// chain ends the count instead of spinning. Not reached from any kernel entry point.
    pub fn mapper_record_frames(&self) -> usize {
        let cap = self.spaces.pmm.used();
        let mut n = 0usize;
        for root in self.spaces.roots.born_roots() {
            let Some(space) = self.spaces.space(root) else { continue };
            let mut f = space.rec_words()[0];
            let mut steps = 0usize;
            while f != 0 && steps < cap {
                n = n.saturating_add(1);
                steps = steps.saturating_add(1);
                f = self.obj_peek_word(f, 16);
            }
        }
        n
    }

    /// Whether the TWO records of one mapping can be had for `root` (room in its record frames, or one new record frame can be drawn; a read only, nothing changes). Asked BEFORE a mapping is installed.
    pub(crate) fn map_rec_available(&mut self, root: u64) -> bool {
        if self.rec_room(root) >= 2 {
            return true;
        }
        match self.spaces.space(root).and_then(|s| s.table_supply_len()) {
            // a space that lives on donated frames: its records come from what it donated, and only from that
            Some(n) if !cfg!(feature = "plant_uc_record_from_arena") => n > 0,
            // F28d unit A: NO exception any more -- every tree is supplied (a donated charged tree, or a legacy tree born in the table window with a supply topped up before every map), so a tree with no supply has
            // no record frame to give. PLANT `plant_uc_record_from_arena`: the record frame is drawn from the arena allocator instead (the retired HEAP-BORN-EXCEPTION-1 behaviour).
            _ => cfg!(feature = "plant_uc_record_from_arena") && self.spaces.pmm.free_count() > 0,
        }
    }

    /// Take one record for `root`: the free list's head, the next never-used slot of the newest record frame, or the first slot of a fresh record frame. `None`: the arena (or the object memory) has no more.
    fn map_rec_take(&mut self, root: u64) -> Option<u64> {
        let [cur, free] = self.spaces.space(root).map_or([0, 0], |s| s.rec_words());
        if free != 0 {
            let next = self.mr(free, 2) & LOW32;
            if self.mr(free, 3) & LIVE != 0 {
                self.obj_fault(); // a live record on the free list: the list is damaged, never reused
            } else {
                self.spaces.edit(root, |sp| sp.set_rec_words([cur, next]));
                return Some(free);
            }
        }
        if cur != 0 {
            let w3 = self.obj_word(cur, 24);
            let bump = w3 & BUMP_MASK;
            if bump != 0 && bump < REC_SLOTS {
                if !self.obj_set_word_ok(cur, 24, (w3 & !BUMP_MASK) | (bump.saturating_add(1))) {
                    return None;
                }
                return Some(rec_id(cur, bump));
            }
        }
        let supplied = self.spaces.space(root).and_then(|s| s.table_supply_len()).is_some() && !cfg!(feature = "plant_uc_record_from_arena");
        let f = if supplied {
            // THE ONE SOURCE (HEAP-UC-RULINGS-1 B): a donated frame still waiting in the mapper's supply; none spare = refused, the mapper donates more like it does for tables
            // the frame stays the space's (its owner mark is kept: a record frame is never mappable as data, never a table candidate)
            self.spaces.edit(root, |sp| sp.take_spare_supply_frame()).flatten()?
        } else if cfg!(feature = "plant_uc_record_from_arena") {
            self.spaces.alloc_frame()? // the PLANT only (see `map_rec_available`): the retired HEAP-BORN-EXCEPTION-1
        } else {
            return None; // no supply = no record frame (F28d unit A: there is no tree without one)
        };
        let ok = self.obj_set_word_ok(f, 0, root) && self.obj_set_word_ok(f, 8, 0) && self.obj_set_word_ok(f, 16, cur) && self.obj_set_word_ok(f, 24, 2);
        if !ok {
            self.map_rec_zero_frame(f);
            self.map_rec_return_frame(root, f, supplied);
            return None;
        }
        let [_, free_now] = self.spaces.space(root).map_or([0, 0], |s| s.rec_words());
        self.spaces.edit(root, |sp| sp.set_rec_words([f, free_now]));
        Some(rec_id(f, 1))
    }

    /// A scrubbed record frame leaves its mapper: a donated frame stays listed by its space and goes back to the mapper's pool in the space's teardown, an arena frame (heap-born tree) to the allocator.
    fn map_rec_return_frame(&mut self, _root: u64, f: u64, supplied: bool) {
        if supplied {
            // nothing to return: the space still lists the frame (`take_spare_supply_frame`), and its teardown hands it back to the mapper's pool with its table frames
        } else {
            let _ = self.spaces.free_frame(f);
        }
    }

    fn map_rec_zero_frame(&mut self, f: u64) {
        for w in 0..(FRAME_SIZE / 8) {
            if self.obj_peek_word(f, w.saturating_mul(8)) != 0 {
                self.obj_set_word(f, w.saturating_mul(8), 0);
            }
        }
    }

    /// Record the mapping `(root, virt)` of the frame at `phys` (leaf size `size`, writable / executable as installed): a record is taken, filled and linked at the head of the frame's chain, and the
    /// counters go up. O(1). `false`: no record could be had (nothing changed).
    pub(crate) fn map_rec_insert(&mut self, root: u64, phys: u64, virt: u64, size: PageSize, write: bool, exec: bool) -> bool {
        if self.spaces.frame_tab.chain_head(phys) == 0 && self.spaces.frame_tab.map_count(phys) != 0 {
            self.obj_fault(); // a count with no chain: damaged, refuse to add to it
            return false;
        }
        let Some(id) = self.map_rec_take(root) else { return false };
        let head = self.spaces.frame_tab.chain_head(phys);
        let idx = phys.saturating_sub(FRAME_ARENA_BASE) / FRAME_SIZE;
        let r1 = (virt & !0xFFF) | size_code(size) | if write { F_WRITE } else { 0 } | if exec { F_EXEC } else { 0 };
        let ok = self.mr_set(id, 0, root) && self.mr_set(id, 1, r1) && self.mr_set(id, 2, head & LOW32) && self.mr_set(id, 3, LIVE | idx);
        if !ok || !self.spaces.frame_tab.note_mapping(phys, write, exec) {
            for w in 0..4u64 {
                self.obj_set_word(rec_addr(id), w.saturating_mul(8), 0);
            }
            self.map_rec_free(root, id);
            return false;
        }
        if head != 0 {
            let w2 = self.mr(head, 2) & LOW32;
            self.mr_set(head, 2, w2 | (id << 32));
        }
        self.spaces.frame_tab.set_chain_head(phys, id);
        let owner_frame = FRAME_ARENA_BASE.saturating_add((id / REC_SLOTS).saturating_mul(FRAME_SIZE));
        let live = self.obj_word(owner_frame, 8);
        self.obj_set_word(owner_frame, 8, live.saturating_add(1));
        true
    }

    /// Put a record on `root`'s free list (its words are already zero).
    fn map_rec_free(&mut self, root: u64, id: u64) {
        let [cur, free] = self.spaces.space(root).map_or([0, 0], |s| s.rec_words());
        self.mr_set(id, 2, free & LOW32);
        let _ = self.spaces.edit(root, |s| s.set_rec_words([cur, id]));
    }

    /// Unlink the live record `id` from the chain of the frame at `phys`, decrement the counters and free the record. Returns what it said.
    fn map_rec_unlink(&mut self, phys: u64, id: u64) -> Option<MapRec> {
        let (r0, r1, r2, r3) = (self.mr(id, 0), self.mr(id, 1), self.mr(id, 2), self.mr(id, 3));
        if r3 & LIVE == 0 {
            self.obj_fault();
            return None;
        }
        let (next, prev) = (r2 & LOW32, r2 >> 32);
        if prev != 0 {
            let w = self.mr(prev, 2);
            self.mr_set(prev, 2, (w & !LOW32) | next);
        } else {
            // PLANT `plant_uc_unlink_skips_chain`: the head is left naming the removed record
            if !cfg!(feature = "plant_uc_unlink_skips_chain") {
                self.spaces.frame_tab.set_chain_head(phys, next);
            }
        }
        if next != 0 {
            let w = self.mr(next, 2);
            self.mr_set(next, 2, (w & LOW32) | (prev << 32));
        }
        let (write, exec) = (r1 & F_WRITE != 0, r1 & F_EXEC != 0);
        self.spaces.frame_tab.drop_mapping(phys, write, exec);
        for w in 0..4u64 {
            self.obj_set_word(rec_addr(id), w.saturating_mul(8), 0);
        }
        let owner_frame = FRAME_ARENA_BASE.saturating_add((id / REC_SLOTS).saturating_mul(FRAME_SIZE));
        let live = self.obj_word(owner_frame, 8);
        self.obj_set_word(owner_frame, 8, live.saturating_sub(1));
        self.map_rec_free(r0, id);
        Some(MapRec { root: r0, virt: r1 & !0xFFF, size: code_size(r1), write, exec })
    }

    /// The record of the mapping `(root, virt)` on the chain of the frame at `phys`: a walk of that one chain, counted by the frame's own record count (a damaged chain ends the walk, never loops).
    fn map_rec_find(&mut self, phys: u64, root: u64, virt: u64) -> Option<u64> {
        let mut id = self.spaces.frame_tab.chain_head(phys);
        let n = self.spaces.frame_tab.map_count(phys);
        // R10: a frame's chain holds at most the record slots the arena can hold (MAX_REGION_RECORDS = MEM_MAX_FRAMES x REC_SLOTS), not the 2^32 - 1 its 32-bit count could say: a larger count is a DAMAGED word, and the
        // call FAILS CLOSED (a fault counted, no record found), never quietly skipping the records past the cap. PLANT `plant_map_rec_count_unchecked`: the check is gone.
        #[cfg(not(feature = "plant_map_rec_count_unchecked"))]
        if n > MAX_REGION_RECORDS {
            self.obj_fault();
            return None;
        }
        let mut i = 0u64;
        while id != 0 && i < n {
            if self.mr(id, 0) == root && self.mr(id, 1) & !0xFFF == virt & !0xFFF {
                return Some(id);
            }
            id = self.mr(id, 2) & LOW32;
            i = i.saturating_add(1);
        }
        None
    }

    /// Whether `(root, virt)` is a recorded mapping of the frame at `phys`.
    pub(crate) fn map_rec_has(&mut self, phys: u64, root: u64, virt: u64) -> bool {
        self.map_rec_find(phys, root, virt).is_some()
    }

    /// Remove the record of `(root, virt)` from the chain of the frame at `phys` (the leaf was unmapped by the caller). `None` when there is no such record.
    pub(crate) fn map_rec_remove(&mut self, phys: u64, root: u64, virt: u64) -> Option<MapRec> {
        let id = self.map_rec_find(phys, root, virt)?;
        self.map_rec_unlink(phys, id)
    }

    /// Remove the FIRST record of the frame's chain (frame deletion: one record per unit of destruction work). `None` when the chain is empty.
    pub(crate) fn map_rec_pop(&mut self, phys: u64) -> Option<MapRec> {
        let id = self.spaces.frame_tab.chain_head(phys);
        if id == 0 {
            return None;
        }
        self.map_rec_unlink(phys, id)
    }

    /// The mapper's space is going: unlink every record of `root` from its frame's chain (decrementing the counters) and return its record frames to the arena, scrubbed.
    pub(crate) fn map_rec_drop_root(&mut self, root: u64) {
        if cfg!(feature = "plant_uc_drop_root_keeps_records") {
            return; // PLANT: the dead space's records stay on their frames' chains
        }
        let mut f = self.spaces.space(root).map_or(0, |s| s.rec_words()[0]);
        let supplied = self.spaces.space(root).and_then(|s| s.table_supply_len()).is_some();
        // each record frame is visited once; a damaged link (a frame that does not name this root) ends the walk
        let mut guard = MAP_DROP_GUARD; // R4: not the model arena default: a kernel over a real memory map holds up to MEM_MAX_FRAMES frames
        while f != 0 && guard > 0 {
            guard = guard.saturating_sub(1);
            if self.obj_word(f, 0) != root {
                self.obj_fault();
                break;
            }
            let w3 = self.obj_word(f, 24);
            let bump = (w3 & BUMP_MASK).min(REC_SLOTS);
            let older = self.obj_word(f, 16);
            for slot in 1..bump {
                let id = rec_id(f, slot);
                let r3 = self.mr(id, 3);
                if r3 & LIVE != 0 {
                    if self.mr(id, 1) & REGION != 0 {
                        let _ = self.region_unlink(id); // HEAP-UC 2a: a region of a task that outlives the space leaves the task's chain
                    } else {
                        let phys = FRAME_ARENA_BASE.saturating_add((r3 & LOW32).saturating_mul(FRAME_SIZE));
                        let _ = self.map_rec_unlink(phys, id);
                    }
                }
            }
            self.map_rec_zero_frame(f);
            self.map_rec_return_frame(root, f, supplied);
            f = older;
        }
        let _ = self.spaces.edit(root, |s| s.set_rec_words([0, 0]));
    }

    // ═══════════════════════ HEAP-UC 2a: a task's mapped REGIONS are records in the mapper's charged frames ═══════════════════════
    //
    // `Task.maps` was a per-task heap `Vec<(virt, len)>`. A region is now a 4-word record in the SAME record frames as the frame-chain records, on a PER-TASK chain:
    // `r0` the task id, `r1` the virtual address with REGION (bit 4, clear of the frame records' size / W / X bits 0..3 and of the page offset), `r2` the next region of the task (low 32 bits) and the
    // previous one (high 32 bits), `r3` LIVE and the length in bytes (low 32 bits). The task holds the chain head and the count (two words). The chain is newest first; a host accessor reverses it.
    // Every kernel path (`Unmap`, `share_publish`, `frame_unmap`, the IPC-buffer check) walks the chain directly, counted by the task's own region count (a damaged chain ends the walk, never loops).

    /// Word `w` of record `id`, for a `&self` reader (a refused read is not counted).
    fn mrp(&self, id: u64, w: u64) -> u64 {
        self.obj_peek_word(rec_addr(id), w.saturating_mul(8))
    }

    /// Record the region `(virt, len)` for `task`, its record drawn from the mapper `root`'s record frames. `false` (nothing changed): `len` is zero or does not fit the record's 32-bit field (REFUSED,
    /// never truncated), `virt` is not page-aligned, the task is unknown, or no record could be had.
    pub(crate) fn region_add(&mut self, task: u64, root: u64, virt: u64, len: u64) -> bool {
        self.region_add_with(task, root, virt, len, false)
    }

    /// [`Kernel::region_add`] with the region's IMPORTED mark decided at birth: `imported` is the share door (KM6-D1), written into the same record word as the address, so no step can leave the region without its mark.
    pub(crate) fn region_add_with(&mut self, task: u64, root: u64, virt: u64, len: u64, imported: bool) -> bool {
        // PLANT `plant_imported_mark_dropped`: the share door's region is born unmarked (the KM6-D1 refusal is gone). PLANT `plant_imported_heap_set`: a heap value is kept per imported region (the heap census convicts it).
        #[cfg(feature = "plant_imported_mark_dropped")]
        let imported = imported && false;
        #[cfg(feature = "plant_imported_heap_set")]
        if imported {
            let _ = core::hint::black_box(alloc::boxed::Box::leak(alloc::boxed::Box::new([0u64; 6])));
        }
        if virt & 0xFFF != 0 || len == 0 {
            return false;
        }
        // PLANT `plant_uc2a_len_truncates`: the refusal is skipped, so a length past the field is cut to its low 32 bits
        #[cfg(not(feature = "plant_uc2a_len_truncates"))]
        if len > REGION_LEN_MAX {
            return false;
        }
        // REGION-DROP-STEP-1: the records of a retiring task are returned BEFORE a new one is drawn, whatever drives the kernel (no timer is needed to reclaim)
        self.region_reclaim_on_demand();
        let Some(head) = self.tasks.get(&task).map(|t| t.region_head()) else { return false };
        let Some(id) = self.map_rec_take(root) else { return false };
        let ok = self.mr_set(id, 0, task) && self.mr_set(id, 1, virt | REGION | if imported { IMPORTED } else { 0 }) && self.mr_set(id, 2, head & LOW32) && self.mr_set(id, 3, LIVE | (len & LOW32));
        if !ok {
            for w in 0..4u64 {
                self.obj_set_word(rec_addr(id), w.saturating_mul(8), 0);
            }
            self.map_rec_free(root, id);
            return false;
        }
        if head != 0 {
            let w2 = self.mr(head, 2) & LOW32;
            self.mr_set(head, 2, w2 | (id << 32));
        }
        if let Some(t) = self.tasks.get_mut(&task) {
            t.set_region_head(id);
            t.set_region_n(t.region_n().saturating_add(1)); // case (a): the count is at most the records the arena can hold (2^23)
            // PLANT `plant_uc2a_region_vec`: the region is ALSO kept in a kernel heap Vec
            #[cfg(feature = "plant_uc2a_region_vec")]
            t.shadow_push((virt, len));
        }
        let owner_frame = FRAME_ARENA_BASE.saturating_add((id / REC_SLOTS).saturating_mul(FRAME_SIZE));
        let live = self.obj_word(owner_frame, 8);
        self.obj_set_word(owner_frame, 8, live.saturating_add(1));
        true
    }

    /// The record of `task`'s region starting at `virt` (and, when `len` is given, exactly that long): a walk of the task's chain counted by its region count.
    fn region_find(&self, task: u64, virt: u64, len: Option<u64>) -> Option<u64> {
        // PLANT `plant_uc2a_kernel_path_vec`: a kernel path builds the host accessor's Vec
        #[cfg(feature = "plant_uc2a_kernel_path_vec")]
        let _plant = self.regions_in_map_order(task);
        let t = self.tasks.get(&task)?;
        let (mut id, n) = (t.region_head(), t.region_n());
        let mut i = 0u64;
        while id != 0 && i < n {
            // F29-SYSCALL: a `match`, not `Option::is_none_or(closure)` (a closure-taking core call the WCET table cannot cost)
            let len_ok = match len {
                None => true,
                Some(l) => self.mrp(id, 3) & LOW32 == l,
            };
            if self.mrp(id, 1) & !0xFFF == virt && len_ok {
                return Some(id);
            }
            id = self.mrp(id, 2) & LOW32;
            i = i.saturating_add(1);
        }
        None
    }

    /// The length of `task`'s region that starts at `virt`.
    pub(crate) fn region_len(&self, task: u64, virt: u64) -> Option<u64> {
        self.region_find(task, virt, None).map(|id| self.mrp(id, 3) & LOW32)
    }

    /// Whether `task`'s region starting at `virt` was gained through the share door (KM6-D1): its record's IMPORTED mark. `false` for no such region.
    pub(crate) fn region_is_imported(&self, task: u64, virt: u64) -> bool {
        self.region_find(task, virt, None).is_some_and(|id| self.mrp(id, 1) & IMPORTED != 0)
    }

    /// Whether `task` holds exactly the region `(virt, len)`.
    pub(crate) fn region_has_exact(&self, task: u64, virt: u64, len: u64) -> bool {
        self.region_find(task, virt, Some(len)).is_some()
    }

    /// Whether `[vaddr, vaddr + bytes)` lies inside ONE region of `task` (checked arithmetic: an overflowing range is not backed).
    pub(crate) fn region_backs(&self, task: u64, vaddr: u64, bytes: u64) -> bool {
        // PLANT `plant_uc2a_kernel_path_vec`: a kernel path builds the host accessor's Vec
        #[cfg(feature = "plant_uc2a_kernel_path_vec")]
        let _plant = self.regions_in_map_order(task);
        let Some(end) = vaddr.checked_add(bytes) else { return false };
        let Some(t) = self.tasks.get(&task) else { return false };
        let (mut id, n) = (t.region_head(), t.region_n());
        let mut i = 0u64;
        while id != 0 && i < n {
            let v = self.mrp(id, 1) & !0xFFF;
            let l = self.mrp(id, 3) & LOW32;
            if v.checked_add(l).is_some_and(|e| vaddr >= v && end <= e) {
                return true;
            }
            id = self.mrp(id, 2) & LOW32;
            i = i.saturating_add(1);
        }
        false
    }

    /// Unlink the live region record `id` from its task's chain, free the record to the mapper that owns its frame, and return what it said `(virt, len)`.
    fn region_unlink(&mut self, id: u64) -> Option<(u64, u64)> {
        let (r0, r1, r2, r3) = (self.mr(id, 0), self.mr(id, 1), self.mr(id, 2), self.mr(id, 3));
        if r3 & LIVE == 0 || r1 & REGION == 0 {
            self.obj_fault();
            return None;
        }
        let (next, prev) = (r2 & LOW32, r2 >> 32);
        if prev != 0 {
            let w = self.mr(prev, 2);
            self.mr_set(prev, 2, (w & !LOW32) | next);
        } else if let Some(t) = self.tasks.get_mut(&r0) {
            t.set_region_head(next);
        }
        if next != 0 {
            let w = self.mr(next, 2);
            self.mr_set(next, 2, (w & LOW32) | (prev << 32));
        }
        if let Some(t) = self.tasks.get_mut(&r0) {
            t.set_region_n(t.region_n().saturating_sub(1));
        }
        for w in 0..4u64 {
            self.obj_set_word(rec_addr(id), w.saturating_mul(8), 0);
        }
        let owner_frame = FRAME_ARENA_BASE.saturating_add((id / REC_SLOTS).saturating_mul(FRAME_SIZE));
        let live = self.obj_word(owner_frame, 8);
        self.obj_set_word(owner_frame, 8, live.saturating_sub(1));
        let owner_root = self.obj_word(owner_frame, 0);
        self.map_rec_free(owner_root, id);
        Some((r1 & !0xFFF, r3 & LOW32))
    }

    /// Remove `task`'s region that starts at `virt` (`Unmap`, `frame_unmap`). `None` when it holds no such region.
    pub(crate) fn region_remove(&mut self, task: u64, virt: u64) -> Option<(u64, u64)> {
        let id = self.region_find(task, virt, None)?;
        self.region_unlink(id)
    }

    /// The task is leaving: every region record it holds is unlinked and freed (one per step, bounded by its own count). Called by `retire_task`, BEFORE the task row goes and before its box's record
    /// frames are scrubbed.
    ///
    /// **REGION-DROP-STEP-1 (F29-HEAL 2b-iii part B): a BOUNDED step, not a drop.** At most `REGION_DROP_PER_STEP` records are unlinked from the HEAD of the task's own chain (the head is the cursor: no extra
    /// state), under the caller's step. Returns whether the chain is now EMPTY. A chain whose head cannot be unlinked (a damaged record) is abandoned: the head and count are cleared, so the step always
    /// finishes. The caller keeps the task's row (flagged retiring) until this returns true.
    pub(crate) fn region_drop_step(&mut self, task: u64) -> bool {
        // (no closure anywhere in this function: `region_head_of` is a plain match)
        let mut damaged = false;
        for _ in 0..REGION_DROP_PER_STEP {
            let head = self.region_head_of(task);
            if head == 0 {
                break;
            }
            // PLANT (`plant_region_step_unlinks_nothing`): the step does no work, so a chain never empties.
            if cfg!(feature = "plant_region_step_unlinks_nothing") {
                break;
            }
            if self.region_unlink(head).is_none() {
                damaged = true;
                break;
            }
            // PLANT (`plant_region_step_skips_one`): the next record is passed over without being freed (it leaks, still live in its frame).
            if cfg!(feature = "plant_region_step_skips_one") {
                let skipped = self.region_head_of(task);
                let next = self.mr(skipped, 2) & LOW32;
                if let Some(t) = self.tasks.get_mut(&task) {
                    if t.region_head() != 0 {
                        t.set_region_head(next);
                        t.set_region_n(t.region_n().saturating_sub(1));
                    }
                }
            }
        }
        let empty = damaged || self.region_head_of(task) == 0;
        if empty {
            if let Some(t) = self.tasks.get_mut(&task) {
                t.set_region_head(0);
                t.set_region_n(0);
            }
        }
        empty
    }

    /// The head of `task`'s region chain (0 for no chain or no row): a plain `match`, no closure.
    fn region_head_of(&self, task: u64) -> u64 {
        match self.tasks.get(&task) {
            Some(t) => t.region_head(),
            None => 0,
        }
    }

    /// HOST / TEST ACCESSOR (no kernel path and no WCET entry reaches it): the regions of `task` as `(virt, len)` in MAP ORDER (the chain is newest first).
    pub(crate) fn regions_in_map_order(&self, task: u64) -> Option<alloc::vec::Vec<(u64, u64)>> {
        let t = self.tasks.get(&task)?;
        let (mut id, n) = (t.region_head(), t.region_n());
        let mut out = alloc::vec::Vec::new();
        let mut i = 0u64;
        while id != 0 && i < n {
            out.push((self.mrp(id, 1) & !0xFFF, self.mrp(id, 3) & LOW32));
            id = self.mrp(id, 2) & LOW32;
            i = i.saturating_add(1);
        }
        out.reverse();
        Some(out)
    }

    /// Live writable and executable mappings of the frame (O(1): two reads of one word).
    pub(crate) fn map_rec_counts(&self, phys: u64) -> (u64, u64) {
        (self.spaces.frame_tab.writers(phys), self.spaces.frame_tab.executors(phys))
    }
}

#[cfg(test)]
mod region_unit {
    use super::*;
    use crate::KERNEL_ASPACE_ROOT;

    /// **HEAP-UC 2a F1: a length the record's 32-bit field cannot hold is REFUSED, never truncated** (the record layer's own refusal: the syscall paths reject such a length earlier, so this is where it is
    /// convicted). PLANT `plant_uc2a_len_truncates` (the refusal is skipped, the length is cut to its low 32 bits) turns it RED.
    #[test]
    fn a_region_longer_than_its_field_is_refused_and_the_longest_page_multiple_is_kept_whole() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.uc2a.regionlen1synt.microkernel.uc2a.regionlen1");
        #[allow(deprecated)] // HEAPROW-INBOX unit 6: a boot task (a frame row of the reserve), not a heap row
        let t = k.spawn();
        let va = 0x5000_0000u64;
        // F28d unit A: the kernel's tree is born in the table window, with a supply (a record frame comes from it), exactly as a legacy map makes it
        assert!(k.spaces.legacy_window_prepare(KERNEL_ASPACE_ROOT, va, 1, 1, 0).is_ok(), "the tree and its supply are made");
        assert!(!k.region_add(t, KERNEL_ASPACE_ROOT, va, 1u64 << 32), "4 GiB does not fit 32 bits");
        assert!(!k.region_add(t, KERNEL_ASPACE_ROOT, va, (1u64 << 32) + 0x1000), "a longer one neither");
        assert!(!k.region_add(t, KERNEL_ASPACE_ROOT, va, u64::MAX), "nor the largest");
        assert!(!k.region_add(t, KERNEL_ASPACE_ROOT, va, 0), "an empty region is not one");
        assert!(!k.region_add(t, KERNEL_ASPACE_ROOT, va + 8, 0x1000), "an unaligned start is refused");
        assert_eq!(k.mappings(t).0, Some(vec![]), "a refused region lists nothing");
        let longest = REGION_LEN_MAX & !0xFFF;
        assert!(k.region_add(t, KERNEL_ASPACE_ROOT, va, longest));
        assert_eq!(k.mappings(t).0, Some(vec![(va, longest)]), "the longest page multiple is kept whole, not cut");
        assert_eq!(k.region_len(t, va), Some(longest));
        assert!(k.region_backs(t, va + longest - 512, 512) && !k.region_backs(t, va + longest - 511, 512));
    }

    /// The chain is exact under interleaved adds and removals (head, middle, tail), and a task's records are all freed with it.
    #[test]
    fn the_task_chain_survives_removal_from_every_position_and_the_task_leaving() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.uc2a.regionchn1synt.microkernel.uc2a.regionchn1");
        #[allow(deprecated)] // HEAPROW-INBOX unit 6: boot tasks (frame rows of the reserve), not heap rows
        let (a, b) = (k.spawn(), k.spawn());
        let v = |i: u64| 0x4000_0000 + i * 0x20_0000;
        // F28d unit A: the tree is born in the table window with a supply (the record frames come from it)
        assert!(k.spaces.legacy_window_prepare(KERNEL_ASPACE_ROOT, v(0), 1, 1, 0).is_ok(), "the tree and its supply are made");
        for i in 0..6 {
            assert!(k.region_add(a, KERNEL_ASPACE_ROOT, v(i), 0x1000 * (i + 1)));
            assert!(k.region_add(b, KERNEL_ASPACE_ROOT, v(i) + 0x1000, 0x1000));
        }
        assert_eq!(k.region_remove(a, v(5)), Some((v(5), 0x6000)), "the newest (head)");
        assert_eq!(k.region_remove(a, v(0)), Some((v(0), 0x1000)), "the oldest (tail)");
        assert_eq!(k.region_remove(a, v(3)), Some((v(3), 0x4000)), "a middle one");
        assert_eq!(k.region_remove(a, v(3)), None, "gone");
        assert_eq!(k.mappings(a).0, Some(vec![(v(1), 0x2000), (v(2), 0x3000), (v(4), 0x5000)]));
        assert_eq!(k.mappings(b).0.map(|m| m.len()), Some(6), "the other task's chain is untouched");
        assert!(k.region_has_exact(a, v(2), 0x3000) && !k.region_has_exact(a, v(2), 0x1000));
        assert!(k.region_drop_step(a), "six records are returned in one bounded step");
        assert_eq!(k.mappings(a).0, Some(vec![]));
        assert_eq!(k.mappings(b).0.map(|m| m.len()), Some(6));
        // the freed records are reused: more adds draw from the free list, not a new frame
        let before = k.frames_free();
        for i in 10..13 {
            assert!(k.region_add(a, KERNEL_ASPACE_ROOT, v(i), 0x1000));
        }
        assert_eq!(k.frames_free(), before, "the records of the departed chain were reused");
    }
}

#[cfg(test)]
mod map_rec_find_tests {
    use super::*;

    /// **R10: a frame whose mapping-record count is above what the arena can hold is a DAMAGED word: `map_rec_find` refuses (no record) and COUNTS a fault.** Plant `plant_map_rec_count_unchecked`: the check is gone, the walk runs
    /// on the damaged count and no fault is counted: RED.
    #[test]
    fn a_record_count_above_the_arena_s_capacity_is_a_counted_fault_and_finds_nothing() {
        let mut k = Kernel::with_secret_and_arena(*b"synt.mapchain.count.fault.secretsynt.mapchain.count.fault.secret", 128);
        let phys = FRAME_ARENA_BASE + 5 * FRAME_SIZE;
        let before = k.spaces.obj_ram.faults();
        assert_eq!(k.map_rec_find(phys, 1, 0x1000), None);
        assert_eq!(k.spaces.obj_ram.faults(), before, "a frame with no records is not a fault");
        k.spaces.frame_tab.set_map_count_for_test(phys, MAX_REGION_RECORDS + 1);
        assert_eq!(k.map_rec_find(phys, 1, 0x1000), None, "a count past the cap finds nothing");
        assert_eq!(k.spaces.obj_ram.faults(), before + 1, "and is COUNTED as a fault, never silent");
    }
}

#[cfg(test)]
mod unmap_pages_tests {
    use super::*;
    use crate::space::KERNEL_ASPACE_ROOT;
    use crate::MAX_MAP_PAGES;
    use synthyrion_abi::SysResult;

    /// **R10: an unmap whose region record claims more 4 KiB pages than a map can ever make is a DAMAGED record: refused (`Invalid`), a fault COUNTED, nothing unmapped.** Plant `plant_unmap_pages_unchecked`: the check is gone,
    /// the walk runs on the damaged length and the call does not refuse: RED.
    #[test]
    fn a_region_longer_than_any_map_can_make_is_a_counted_fault_and_unmaps_nothing() {
        let mut k = Kernel::with_secret_and_arena(*b"synt.mapchain.unmap.pages.secretsynt.mapchain.unmap.pages.secret", 128);
        // SPAWN-DEPRECATED-TESTS-1: the authorised spawn (an unconfined task), not the deprecated `spawn`
        let spawn_auth = k.sealed_spawn_cap(synthyrion_caps::Rights::WRITE);
        let t = k.spawn_authorized(&spawn_auth, false, 1).expect("a task");
        let virt = 0x4000_0000u64;
        let long = (MAX_MAP_PAGES + 1) * FRAME_SIZE;
        assert!(matches!(k.map_anonymous(t, KERNEL_ASPACE_ROOT, virt, 2 * FRAME_SIZE), SysResult::Ok(_)), "a real two-page region");
        let id = k.region_find(t, virt, None).expect("its record");
        let w = k.mrp(id, 3);
        assert!(k.mr_set(id, 3, (w & !LOW32) | long), "the record's length field is damaged to MAX_MAP_PAGES + 1 pages");
        let before = k.spaces.obj_ram.faults();
        assert_eq!(k.dispatch_unmap(t, [virt, 0, 0, 0]), SysResult::Invalid, "refused");
        assert_eq!(k.spaces.obj_ram.faults(), before + 1, "and COUNTED as a fault");
    }
}
