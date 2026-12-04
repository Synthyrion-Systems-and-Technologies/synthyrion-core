// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **AN IO SPACE'S STATE LIVES IN THE FRAMES IT WAS CHARGED** (F6/F7 HEAP-1 for IO spaces, owner priority BIG-THREE-1, 2026-11-04; the same pattern as the VCPU, `vcpu/record.rs`, and the same walker as
//! the EPT, `vcpu/ept_tables.rs` / `vcpu/io_tree.rs`). The IO space's mapping records and device bindings were the last of the virtualisation objects in a kernel-heap box (`IoTables`: a 4,096-record
//! slice and a 256-entry device slice, allocated at attach). They are now words in the [`IOSPACE_FRAMES`] frames `retype` charges for the space:
//!
//! * **frame 0 = the ROOT table** (512 entries, the full 48-bit IOVA, exactly as an EPT's): a mapping is a real leaf entry in a separately retyped table the holder installed
//!   (`Kernel::iospace_install_table`), see `vcpu/io_tree.rs`;
//! * **frame 1 = the DEVICE words and the counts**: words `0..`[`MAX_IO_DEVICES`] one per bound-device slot (bit 16 = occupied, bits 0-15 = the device id), word [`W_META`] the counts
//!   (mappings of this space in bits 0-31, bound devices in bits 32-63).
//!
//! The kernel keeps one index entry per space ([`IoHome`]: id, the backend's handle, the two frames) and the kernel-wide counters. The 4,096-mapping and 256-device caps stay (enforced by those
//! counters); nothing else caps the mappings but the memory the holder retyped into tables. No working copy is made and nothing is allocated on a map, unmap, lookup or bind.
use super::*;
use crate::vcpu::io_tree::{InstallErr, IoLeaf, LeafErr};

// DESTROY-HEAP-1 kind B (R5): the steps of `io_next_map_of_pa` -- one per space advance (at most MAX_IOSPACES) plus one per leaf visited (at most MAX_IO_MAPS in all). ONE named constant, so the loop end is a constant
// operand in the MIR (the loop binder does not read a sum).
const IO_PA_SCAN_MAX: usize = 4112;
const _: () = assert!(IO_PA_SCAN_MAX == MAX_IOSPACES + MAX_IO_MAPS);
// R10: the steps of the WHOLE sweep for the mappings of one dying frame (`iospace_drop_frame`): the cursor advances by one space (at most MAX_IOSPACES) or one leaf (at most MAX_IO_MAPS in all) per step and a found leaf is
// handled in the step that finds it, so the sweep is at most IO_PA_SCAN_MAX steps for the scanning plus MAX_IO_MAPS for the unmaps: ONE counted loop, not a loop of passes each restarting a scan (a product the WCET arithmetic cannot bound)
pub(super) const IO_DROP_SWEEP_MAX: usize = 8208;
const _: () = assert!(IO_DROP_SWEEP_MAX == IO_PA_SCAN_MAX + MAX_IO_MAPS);

/// What one step of the sweep did (R10): found a leaf of the frame, moved the cursor, or finished.
pub(super) enum PaStep {
    Found(usize, IoLeaf),
    Move(usize, u64),
    Done,
}

/// F28d M4 test hook: leaf records the device-writable question has read (a scan reads one per leaf of every space).
#[cfg(feature = "fault_injection")]
static IO_SCAN_STEPS: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// F28d M4 test hook: the leaf records read so far by the physical-page scan.
#[cfg(feature = "fault_injection")]
pub fn io_scan_steps() -> u64 {
    IO_SCAN_STEPS.load(core::sync::atomic::Ordering::Relaxed)
}

/// **Frames one IO space is charged**: the root table and the device words.
pub const IOSPACE_FRAMES: usize = 2;
/// The counts word of the device frame.
const W_META: usize = 256;

const _: () = assert!(MAX_IO_DEVICES <= W_META);

/// **EPT-STATE-1: the word of the device frame that names the guest EPT this space is the device mirror of** (the EPT object id + 1; 0 = not a guest's mirror). It replaced the `io` field of the
/// EPT's heap record: the binding now lives in the space's own charged frame, so it dies (the frame is scrubbed) with the space and cannot name a space that is gone.
const W_GUEST: usize = 257;
const _: () = assert!(W_GUEST > W_META && W_GUEST < 512, "the guest word is in the device frame, past the counts word");

const D_USED: u64 = 1 << 16;

/// One space's index entry: the object id (0 = the slot is free), the backend's handle, the MODEL addresses of its root frame and its device frame, and whether those frames came from the
/// allocator (the legacy pre-seal creator) and so go back to it.
#[derive(Clone, Copy)]
pub(super) struct IoHome {
    pub(super) id: u64,
    pub(super) handle: SpaceHandle,
    root: u64,
    devs: u64,
    legacy: bool,
}

const NO_HOME: IoHome = IoHome { id: 0, handle: 0, root: 0, devs: 0, legacy: false };

/// The kernel's whole IO-space index: [`MAX_IOSPACES`] entries, allocated once at attach. Everything else is in the frames.
pub(super) struct IoIndex {
    spaces: [IoHome; MAX_IOSPACES],
}

impl IoIndex {
    pub(super) fn new() -> Self {
        IoIndex { spaces: [NO_HOME; MAX_IOSPACES] }
    }

    pub(super) fn slot_of(&self, id: u64) -> Option<usize> {
        if id == 0 {
            return None;
        }
        // F29 U10 part 2b: a counted scan over the fixed table (MAX_IOSPACES slots), the first slot holding `id`, as `iter().position` found it (no iterator, no closure)
        let mut i = 0usize;
        while i < self.spaces.len() {
            if let Some(s) = self.spaces.get(i) {
                if s.id == id {
                    return Some(i);
                }
            }
            i = i.saturating_add(1);
        }
        None
    }

    /// The first free slot of the space table (DESTROY-HEAP-1 kind B, R5: a counted loop over the fixed table, no closure passed to an iterator consumer).
    pub(super) fn free_space_slot(&self) -> Option<usize> {
        for i in 0..MAX_IOSPACES {
            if let Some(s) = self.spaces.get(i) {
                if s.id == 0 {
                    return Some(i);
                }
            }
        }
        None
    }

    /// The spaces in use (a counted loop over the fixed table, as `free_space_slot`).
    pub(super) fn space_count(&self) -> usize {
        let mut n = 0usize;
        for i in 0..MAX_IOSPACES {
            if let Some(s) = self.spaces.get(i) {
                if s.id != 0 {
                    n = n.saturating_add(1);
                }
            }
        }
        n
    }

    pub(super) fn home(&self, slot: usize) -> Option<&IoHome> {
        self.spaces.get(slot).filter(|s| s.id != 0)
    }
}

impl Kernel {
    fn io_home(&self, slot: usize) -> Option<IoHome> {
        self.io.t.as_deref()?.home(slot).copied()
    }

    /// The MODEL address of the root frame of the space with object id `id` (the walker's seam, `Owner::Io`).
    pub(crate) fn io_root_of(&self, id: u64) -> Option<u64> {
        let t = self.io.t.as_deref()?;
        let slot = t.slot_of(id)?;
        t.home(slot).map(|h| h.root)
    }

    fn io_root(&self, slot: usize) -> Option<u64> {
        self.io_home(slot).map(|h| h.root)
    }

    fn iow(&self, slot: usize, w: usize) -> u64 {
        let Some(h) = self.io_home(slot) else { return 0 };
        self.obj_peek_word(h.devs, (w as u64).saturating_mul(8))
    }

    /// Store word `w` of the device frame; `false` when the space is gone or the memory refused the word.
    fn io_set(&mut self, slot: usize, w: usize, v: u64) -> bool {
        let Some(h) = self.io_home(slot) else { return false };
        self.obj_set_word_ok(h.devs, (w as u64).saturating_mul(8), v)
    }

    // ---- the guest this space mirrors (B24; EPT-STATE-1) ----

    /// The EPT (object id) the space with object id `space` is the device mirror of, if any.
    pub(crate) fn io_guest_of(&self, space: u64) -> Option<u64> {
        let slot = match self.io.t.as_deref() {
            Some(t) => t.slot_of(space)?,
            None => return None,
        };
        self.iow(slot, W_GUEST).checked_sub(1)
    }

    /// Bind the space with object id `space` to the guest EPT `ept`. `false` (nothing bound) for no such space, an id that cannot be stored, or a memory that refused the word.
    pub(crate) fn io_bind_guest(&mut self, space: u64, ept: u64) -> bool {
        let Some(word) = ept.checked_add(1) else { return false };
        let slot = match self.io.t.as_deref() {
            Some(t) => match t.slot_of(space) {
                Some(s) => s,
                None => return false,
            },
            None => return false,
        };
        self.io_set(slot, W_GUEST, word)
    }

    /// The IO space (object id) that is the device mirror of guest EPT `ept`, if any: a counted scan over the fixed [`MAX_IOSPACES`] slots.
    pub(crate) fn io_space_of_guest(&self, ept: u64) -> Option<u64> {
        let want = ept.checked_add(1)?;
        let mut slot = 0usize;
        while slot < MAX_IOSPACES {
            if let Some(h) = self.io_home(slot) {
                if self.iow(slot, W_GUEST) == want {
                    return Some(h.id);
                }
            }
            slot = slot.saturating_add(1);
        }
        None
    }

    /// Unbind guest EPT `ept` from whichever space mirrors it (the EPT is destroyed): the same counted scan, clearing the word.
    pub(crate) fn io_unbind_guest_of_ept(&mut self, ept: u64) {
        let Some(want) = ept.checked_add(1) else { return };
        let mut slot = 0usize;
        while slot < MAX_IOSPACES {
            if self.io_home(slot).is_some() && self.iow(slot, W_GUEST) == want {
                self.io_set(slot, W_GUEST, 0);
            }
            slot = slot.saturating_add(1);
        }
    }

    // ---- counts ----

    /// How many mappings the space in `slot` holds (its META word).
    pub(super) fn io_map_count(&self, slot: usize) -> usize {
        (self.iow(slot, W_META) & 0xFFFF_FFFF) as usize
    }

    fn io_dev_count(&self, slot: usize) -> usize {
        (self.iow(slot, W_META) >> 32) as usize
    }

    fn io_set_counts(&mut self, slot: usize, maps: usize, devs: usize) -> bool {
        self.io_set(slot, W_META, (maps as u64 & 0xFFFF_FFFF) | ((devs as u64) << 32))
    }

    // ---- mappings (leaf entries in the retyped tables, `vcpu/io_tree.rs`) ----

    /// The mapping at `iova` in the space in `slot`.
    pub(super) fn io_find_map(&self, slot: usize, iova: u64) -> Option<IoLeaf> {
        self.iot_find(self.io_root(slot)?, iova)
    }

    /// Record a mapping: write the leaf and count it. The refusal names what is missing.
    pub(super) fn io_add_map(&mut self, slot: usize, iova: u64, pa: u64, write: bool) -> Result<(), LeafErr> {
        let Some(h) = self.io_home(slot) else { return Err(LeafErr::Invalid) };
        self.iot_put(h.id, h.root, iova, pa, write, h.legacy)?;
        let (maps, devs) = (self.io_map_count(slot), self.io_dev_count(slot));
        if !self.io_set_counts(slot, maps.saturating_add(1), devs) {
            self.iot_clear(h.root, iova); // the count was not stored: the leaf must not exist uncounted (review F5)
            return Err(LeafErr::Invalid);
        }
        // F28d M4: a writable mapping raises its frame's device-writable count (the leaf holds the REAL page; the count is indexed by the model frame)
        if write {
            let model = self.spaces.model_of_real_dev(pa);
            self.spaces.frame_tab.devw_inc(model);
        }
        Ok(())
    }

    /// Clear the mapping at `iova` and uncount it.
    pub(super) fn io_del_map(&mut self, slot: usize, iova: u64) {
        let Some(root) = self.io_root(slot) else { return };
        let was = self.iot_find(root, iova);
        if self.iot_clear(root, iova) {
            let (maps, devs) = (self.io_map_count(slot), self.io_dev_count(slot));
            self.io_set_counts(slot, maps.saturating_sub(1), devs);
            // F28d M4: the writable mapping is gone: its frame's count drops (`plant_f28d_devw_not_dropped`: it does not)
            #[cfg(not(feature = "plant_f28d_devw_not_dropped"))]
            if let Some(l) = was {
                if l.write {
                    let model = self.spaces.model_of_real_dev(l.pa);
                    self.spaces.frame_tab.devw_dec(model);
                }
            }
            #[cfg(feature = "plant_f28d_devw_not_dropped")]
            let _ = was;
        }
    }

    /// The first mapping of the space in `slot` at or after `from` (a destroy walks with `from` just past the last leaf it removed, so the cleared prefix is not read again).
    pub(super) fn io_map_of_space_from(&self, slot: usize, from: u64) -> Option<IoLeaf> {
        if self.io_map_count(slot) == 0 {
            return None;
        }
        self.iot_next(self.io_root(slot)?, from)
    }

    /// Hand every mapping of the space in `slot` to `f`, in IOVA order (a walk of the tables; nothing is allocated here). `f` is taken by `&mut` so this function owns nothing with a destructor (CENSUS-CHECK-RULE-1: a closure passed by value is a drop that may panic).
    pub(super) fn io_for_each_map(&self, slot: usize, f: &mut impl FnMut(IoLeaf)) {
        let Some(root) = self.io_root(slot) else { return };
        let mut left = self.io_map_count(slot);
        let mut from = 0u64;
        while left > 0 {
            let Some(l) = self.iot_next(root, from) else { break };
            left = left.saturating_sub(1);
            f(l);
            from = l.iova.saturating_add(4096);
        }
    }

    /// The first mapping, in any space, of the physical page `pa` at or after `(slot, from)`: `(slot, leaf)`.
    /// **ONE STEP of the sweep for the mappings of physical page `pa`** (R10), from the cursor `(slot, at)`: a space with no mapping, or none at all, is passed (`Move` to the next space), one leaf is looked at (`Found` when it names `pa`, else `Move`
    /// past it). `Done` when the cursor is past the last space. No loop: the caller's ONE counted loop drives it, so its cost is steps x this step, not passes x a scan.
    pub(super) fn io_pa_step(&self, slot: usize, at: u64, pa: u64) -> PaStep {
        // PLANT `plant_io_sweep_one_short`: the sweep stops one space short (the last space's mappings of the frame are never reached)
        let last = if cfg!(feature = "plant_io_sweep_one_short") { MAX_IOSPACES.saturating_sub(1) } else { MAX_IOSPACES };
        if slot >= last {
            return PaStep::Done;
        }
        if self.io_home(slot).is_none() || self.io_map_count(slot) == 0 {
            return PaStep::Move(slot.saturating_add(1), 0);
        }
        let Some(root) = self.io_root(slot) else { return PaStep::Move(slot.saturating_add(1), 0) };
        match self.iot_next(root, at) {
            Some(l) if l.pa == pa => PaStep::Found(slot, l),
            Some(l) => PaStep::Move(slot, l.iova.saturating_add(4096)),
            None => PaStep::Move(slot.saturating_add(1), 0),
        }
    }

    /// TEST ORACLE (R10): the mappings of `pa` as the PRE-R10 sweep visited them: MAX_IO_MAPS passes, each calling the two-level scan `io_next_map_of_pa` and resuming after the leaf it found.
    #[cfg(test)]
    pub(super) fn io_sweep_oracle(&self, pa: u64) -> alloc::vec::Vec<(usize, u64)> {
        let mut out = alloc::vec::Vec::new();
        let mut from = (0usize, 0u64);
        for _ in 0..MAX_IO_MAPS {
            let Some((slot, l)) = self.io_next_map_of_pa(from, pa) else { break };
            out.push((slot, l.iova));
            from = (slot, l.iova.saturating_add(4096));
        }
        out
    }

    /// The mappings of `pa` as the R10 sweep (`iospace_drop_frame`'s ONE forward loop over `io_pa_step`) visits them, read-only (the unmap of a found leaf does not change what the cursor sees after it).
    #[cfg(test)]
    pub(super) fn io_sweep_forward(&self, pa: u64) -> alloc::vec::Vec<(usize, u64)> {
        let mut out = alloc::vec::Vec::new();
        let (mut slot, mut at) = (0usize, 0u64);
        for _ in 0..IO_DROP_SWEEP_MAX {
            match self.io_pa_step(slot, at, pa) {
                PaStep::Done => break,
                PaStep::Move(s, a) => {
                    slot = s;
                    at = a;
                }
                PaStep::Found(s, l) => {
                    out.push((s, l.iova));
                    slot = s;
                    at = l.iova.saturating_add(4096);
                }
            }
        }
        out
    }

    // R10: after the single-step sweep this two-level scan is reached only by the test oracle and the `plant_f28d_devw_scan` reference; it stays compiled (its loop row IO_PA_SCAN_MAX is still checked).
    #[cfg_attr(not(any(test, feature = "plant_f28d_devw_scan")), allow(dead_code))]
    pub(super) fn io_next_map_of_pa(&self, from: (usize, u64), pa: u64) -> Option<(usize, IoLeaf)> {
        // DESTROY-HEAP-1 kind B (R5): ONE counted loop (a constant range the binder reads) over the spaces and their leaves together. A step either advances to the next space (at most MAX_IOSPACES of those) or visits one
        // leaf of the current space (at most MAX_IO_MAPS in all: the live mappings of every space together, each visited once as `at` only moves forward), so the bound is the sum
        let (mut slot, mut at) = from;
        for _ in 0..IO_PA_SCAN_MAX {
            if slot >= MAX_IOSPACES {
                return None;
            }
            if self.io_home(slot).is_none() || self.io_map_count(slot) == 0 {
                slot = slot.saturating_add(1);
                at = 0;
                continue;
            }
            let Some(root) = self.io_root(slot) else {
                slot = slot.saturating_add(1);
                at = 0;
                continue;
            };
            match self.iot_next(root, at) {
                Some(l) => {
                    #[cfg(feature = "fault_injection")]
                    IO_SCAN_STEPS.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
                    if l.pa == pa {
                        return Some((slot, l));
                    }
                    at = l.iova.saturating_add(4096);
                }
                None => {
                    slot = slot.saturating_add(1);
                    at = 0;
                }
            }
        }
        None
    }

    /// Whether any space holds a WRITABLE mapping of the physical page `pa`.
    pub(crate) fn io_pa_device_writable(&self, pa: u64) -> bool {
        if self.io.total_maps == 0 {
            return false;
        }
        // F28d M4: a counter read (the frame table's per-frame writable-I/O-mapping count). PLANT `plant_f28d_devw_scan`: the scan over every mapping again.
        #[cfg(not(feature = "plant_f28d_devw_scan"))]
        return self.spaces.frame_tab.devw_nonzero(self.spaces.model_of_real_dev(pa));
        #[cfg(feature = "plant_f28d_devw_scan")]
        {
            self.io_pa_device_writable_scan(pa)
        }
    }

    /// The scan the counter replaced (kept for the plant and as the reference answer).
    #[cfg(feature = "plant_f28d_devw_scan")]
    fn io_pa_device_writable_scan(&self, pa: u64) -> bool {
        let mut from = (0usize, 0u64);
        while let Some((slot, l)) = self.io_next_map_of_pa(from, pa) {
            if l.write {
                return true;
            }
            from = (slot, l.iova.saturating_add(4096));
        }
        false
    }

    /// Mappings flagged stuck (their frame died and the backend refused to unmap them), in every space.
    pub(super) fn io_stuck_flagged(&self) -> usize {
        let mut n = 0usize;
        for slot in 0..MAX_IOSPACES {
            self.io_for_each_map(slot, &mut |l| {
                if l.stuck {
                    n = n.saturating_add(1);
                }
            });
        }
        n
    }

    /// Everything a map needs BEFORE the backend is asked, so a refusal changes nothing: the physical address fits an entry, and the tables down to the leaf table are installed (a LEGACY space
    /// provisions the missing ones from the allocator; a retyped one is refused with [`IoError::MissingLevel`]).
    pub(super) fn io_prepare_map(&mut self, slot: usize, iova: u64, pa: u64) -> Result<(), IoError> {
        if pa & !hypervisor::EPT_PHYS_MASK != 0 {
            return Err(IoError::Invalid);
        }
        let Some(h) = self.io_home(slot) else { return Err(IoError::Denied) };
        let mut made = 0u8;
        while let Some(l) = self.iot_missing(h.root, iova) {
            if !h.legacy || made >= 3 {
                return Err(IoError::MissingLevel);
            }
            if self.iot_provision_one(h.id, h.root, iova, l).is_err() {
                return Err(IoError::Exhausted);
            }
            made = made.saturating_add(1);
        }
        Ok(())
    }

    /// Flag the mapping at `iova` stuck (its frame died and the backend refused to unmap it).
    pub(super) fn io_mark_stuck(&mut self, slot: usize, iova: u64) {
        if let Some(root) = self.io_root(slot) {
            self.iot_mark_stuck(root, iova);
        }
    }

    // ---- devices (words of the device frame) ----

    /// The `(slot, word)` that binds device `devid`, in any space.
    pub(super) fn io_find_dev(&self, devid: u16) -> Option<(usize, usize)> {
        for slot in 0..MAX_IOSPACES {
            let mut left = self.io_dev_count(slot);
            if left == 0 || self.io_home(slot).is_none() {
                continue;
            }
            for i in 0..MAX_IO_DEVICES {
                let w = self.iow(slot, i);
                if w & D_USED != 0 {
                    left = left.saturating_sub(1);
                    if w & 0xFFFF == u64::from(devid) {
                        return Some((slot, i));
                    }
                    if left == 0 {
                        break;
                    }
                }
            }
        }
        None
    }

    /// Devices bound across all spaces.
    pub(super) fn io_total_devs(&self) -> usize {
        let mut n = 0usize;
        for slot in 0..MAX_IOSPACES {
            n = n.saturating_add(self.io_dev_count(slot));
        }
        n
    }

    /// The first free device word of the space in `slot`.
    pub(super) fn io_free_dev(&self, slot: usize) -> Option<usize> {
        // F29 R15 (H2): a counted scan over the device words (no iterator, no closure)
        for i in 0..MAX_IO_DEVICES {
            if self.iow(slot, i) & D_USED == 0 {
                return Some(i);
            }
        }
        None
    }

    /// Record a bound device: its word and the count. `false` (nothing recorded) when the memory refused either word; the caller then releases the device at the backend (review F5).
    pub(super) fn io_add_dev(&mut self, slot: usize, i: usize, devid: u16) -> bool {
        if !self.io_set(slot, i, D_USED | u64::from(devid)) {
            return false;
        }
        let (maps, devs) = (self.io_map_count(slot), self.io_dev_count(slot));
        if !self.io_set_counts(slot, maps, devs.saturating_add(1)) {
            self.io_set(slot, i, 0);
            return false;
        }
        true
    }

    pub(super) fn io_del_dev(&mut self, slot: usize, i: usize) {
        self.io_set(slot, i, 0);
        let (maps, devs) = (self.io_map_count(slot), self.io_dev_count(slot));
        self.io_set_counts(slot, maps, devs.saturating_sub(1));
    }

    /// The first bound device of the space in `slot`: `(word, device id)`.
    pub(super) fn io_first_dev_of_space(&self, slot: usize) -> Option<(usize, u16)> {
        if self.io_dev_count(slot) == 0 {
            return None;
        }
        for i in 0..MAX_IO_DEVICES {
            let w = self.iow(slot, i);
            if w & D_USED != 0 {
                return Some((i, (w & 0xFFFF) as u16));
            }
        }
        None
    }

    // ---- placing and dropping a space ----

    fn io_scrub_frame(&mut self, frame: u64) {
        for w in 0..512u64 {
            self.obj_set_word(frame, w.saturating_mul(8), 0);
        }
    }

    /// **Place a new space**: take a free index slot, make its home (`base` = the MODEL address of the first of its [`IOSPACE_FRAMES`] contiguous charged frames, or `None` for the legacy pre-seal
    /// creator, which takes single frames from the allocator), ask the backend for a space, record it. Nothing changes on a refusal.
    pub(crate) fn io_create_core_at(&mut self, base: Option<u64>) -> Result<u64, IoError> {
        let Some(slot) = self.io_tables()?.free_space_slot() else { return Err(IoError::Invalid) };
        let legacy = base.is_none();
        let (root, devs) = match base {
            Some(b) => {
                let Some(d) = b.checked_add(FRAME_SIZE) else { return Err(IoError::Invalid) };
                (b, d)
            }
            None => {
                let Some(r) = self.spaces.alloc_frame() else { return Err(IoError::Exhausted) };
                let Some(d) = self.spaces.alloc_frame() else {
                    let _ = self.spaces.free_frame(r);
                    return Err(IoError::Exhausted);
                };
                (r, d)
            }
        };
        let handle = match self.io.backend.as_mut() {
            Some(b) => match b.create_space() {
                Ok(h) => h,
                Err(e) => {
                    if legacy {
                        let _ = self.spaces.free_frame(root);
                        let _ = self.spaces.free_frame(devs);
                    }
                    return Err(e);
                }
            },
            None => return Err(IoError::NoIommu),
        };
        self.io.next = self.io.next.saturating_add(1);
        let id = IOSPACE_BASE | self.io.next;
        self.io_scrub_frame(root);
        self.io_scrub_frame(devs);
        if let Some(t) = self.io.t.as_deref_mut() {
            if let Some(s) = t.spaces.get_mut(slot) {
                *s = IoHome { id, handle, root, devs, legacy };
            }
        }
        Ok(id)
    }

    /// The space in `slot` leaves the index: its installed tables are released, both its frames are scrubbed, and a legacy frame goes back to the allocator.
    pub(super) fn io_drop_home(&mut self, slot: usize) {
        let Some(home) = self.io_home(slot) else { return };
        self.iot_release_tables(home.id);
        self.io_scrub_frame(home.root);
        self.io_scrub_frame(home.devs);
        if let Some(t) = self.io.t.as_deref_mut() {
            if let Some(s) = t.spaces.get_mut(slot) {
                *s = NO_HOME;
            }
        }
        if home.legacy {
            let _ = self.spaces.free_frame(home.root);
            let _ = self.spaces.free_frame(home.devs);
        }
    }

    /// **A table of this space is about to die: release every leaf in `[base, base + len)`** through the backend (each unmap clears its record). `false` the moment the backend refuses one: that leaf and
    /// the rest stay recorded and the table must NOT die (review F4: it used to be counted as lost and scrubbed, leaving a page the device could still reach with no record of it). A space that is gone has no leaves.
    pub(crate) fn io_table_release(&mut self, sid: u64, base: u64, len: u64) -> bool {
        let Some(slot) = self.io.t.as_deref().and_then(|t| t.slot_of(sid)) else { return true };
        let Some(h) = self.io_home(slot) else { return true };
        let end = base.saturating_add(len);
        let mut from = base;
        // DESTROY-HEAP-1 kind B (R5): counted by MAX_IO_MAPS (the leaves of one space, each visited once as `from` only moves forward)
        for _ in 0..MAX_IO_MAPS {
            let Some(l) = self.iot_next(h.root, from) else { break };
            if l.iova >= end {
                break;
            }
            if self.io_unmap_one(sid, l.iova).is_err() {
                return false;
            }
            from = l.iova.saturating_add(4096);
        }
        true
    }

    /// **A table of this space is dying** (after [`Kernel::io_table_release`] succeeded, so no leaf is left; this runs BEFORE the parent entry is cleared, which is how the walk reaches the leaves). A leaf still found is a defect and is counted ([`Kernel::iospace_stuck_mappings`]), never forgotten.
    pub(crate) fn io_table_dying(&mut self, sid: u64, base: u64, len: u64) {
        let Some(slot) = self.io.t.as_deref().and_then(|t| t.slot_of(sid)) else { return };
        let Some(h) = self.io_home(slot) else { return };
        let end = base.saturating_add(len);
        let mut from = base;
        // DESTROY-HEAP-1 kind B (R5): counted by MAX_IO_MAPS (the leaves of one space, each visited once as `from` only moves forward)
        for _ in 0..MAX_IO_MAPS {
            let Some(l) = self.iot_next(h.root, from) else { break };
            if l.iova >= end {
                break;
            }
            // not reachable: `io_table_release` took every leaf out through the backend before the table could die. A leaf found here has no record that can outlive its table, so it is COUNTED (never silent)
            self.io.stuck_lost = self.io.stuck_lost.saturating_add(1);
            let (maps, devs) = (self.io_map_count(slot), self.io_dev_count(slot));
            self.io_set_counts(slot, maps.saturating_sub(1), devs);
            self.io.total_maps = self.io.total_maps.saturating_sub(1);
            if l.write {
                let model = self.spaces.model_of_real_dev(l.pa);
                self.spaces.frame_tab.devw_dec(model); // the record is gone with its table: it can no longer be asked about
            }
            from = l.iova.saturating_add(4096);
        }
    }

    // ---- the holder's surface ----

    /// **Install a retyped table into an IO space** (needs MAP on the space and MAP on the table object). `level` is which table it is (3 = PDPT, 2 = PD, 1 = PT) and `iova` the first IO virtual address it
    /// will cover (aligned to its span: 512 GiB, 1 GiB, 2 MiB). The table one level up must already be installed ([`IoError::MissingLevel`]), the slot must be empty (`Conflict`), and a table is
    /// installed once (`Invalid`). The entry written is the table's real physical address.
    pub fn iospace_install_table(&mut self, space: &SealedCap, table: &SealedCap, level: u8, iova: u64) -> Result<(), IoError> {
        self.io_tables()?;
        let id = self.io_space_id(space, Rights::MAP)?;
        let tid = self.retyped_ept_table_id(table).ok_or(IoError::Denied)?;
        if iova >= IOVA_LIMIT {
            return Err(IoError::Invalid);
        }
        let (slot, _) = self.io_space_slot(id)?;
        let Some(root) = self.io_root(slot) else { return Err(IoError::Denied) };
        match self.iot_install(id, root, tid, level, iova) {
            Ok(()) => Ok(()),
            Err(InstallErr::Denied) => Err(IoError::Denied),
            Err(InstallErr::Invalid) => Err(IoError::Invalid),
            Err(InstallErr::Missing) => Err(IoError::MissingLevel),
            Err(InstallErr::Present) => Err(IoError::Conflict),
        }
    }

    /// The level (3, 2 or 1) whose table must be installed before `iova` can be mapped in the space (needs READ): `Some(None)` when the leaf table is there, `None` for a capability that names no live space.
    pub fn iospace_missing_level(&self, space: &SealedCap, iova: u64) -> Option<Option<u8>> {
        let id = self.io_space_id(space, Rights::READ).ok()?;
        let (slot, _) = self.io_space_slot(id).ok()?;
        Some(self.iot_missing(self.io_root(slot)?, iova))
    }

    /// **The PHYSICAL address of frame `f` of space `id`'s home** (HEAP-1): `0` is the root table, `1` the device words. For the tests that read the entries through the memory window behind the
    /// kernel's back.
    pub fn iospace_frame(&self, id: u64, f: usize) -> Option<u64> {
        let h = self.io_home(self.io.t.as_deref()?.slot_of(id)?)?;
        let m = match f {
            0 => h.root,
            1 => h.devs,
            _ => return None,
        };
        Some(self.spaces.real_phys(m))
    }
}
