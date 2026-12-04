// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F23 U5 + F21: the kernel's TLB queue reaches EVERY core** (2026-10-29). U2 (`asidobj.rs`) gave the kernel ONE TLB: every path that removes a mapping queues `(pcid, vaddr)` and
//! the arch layer drains it before returning to user mode. On SMP that is not enough, for four reasons this file closes, each measured by `tests/f23_kernel_shootdown.rs` (a host model
//! of N per-core TLBs driven ONLY by what the kernel answers) and each with a PLANT that turns a named test RED:
//!
//! 1. **The other cores.** A drained invalidation must be executed on every core that MAY cache it, before the call returns. [`Kernel::tlb_shootdown_begin`] drains the queue and names
//!    the target cores: every core (other than the initiator) that has loaded one of the drained PCIDs since it last flushed everything (`resident`). The arch layer runs
//!    `synthyrion_smp::shootdown::unmap_steps` with that mask (IPI, handler flush, acknowledgement) and then calls [`Kernel::tlb_shootdown_complete`]. Plant `plant_shoot_targets_none`.
//! 2. **The frame.** A frame freed while a stale translation may still exist on another core must not be REUSED (nor its scrub undone by a late store through that translation) until
//!    every core has dropped it. With SMP on, `Spaces::free_frame` HOLDS the frame (validated and scrubbed as before, but kept out of the allocator) under the open epoch; the
//!    shootdown that drains that epoch releases it, scrubbing it AGAIN (a store through a stale translation between the page-table change and the remote flush is wiped). Frames of a
//!    deleted region object are held the same way (re-scrubbed at release) and the region refuses `retype` (`Revoking`) while any of them is held. Plants `plant_shoot_hold_off`,
//!    `plant_shoot_no_rescrub`, `plant_shoot_region_retype_early`.
//! 3. **A PCID that changed owner.** The generation scheme (`synthyrion_vmm::asid`) decides a flush ONCE, at the first switch after a PCID was handed to a new space (`FlushAsid`) or after
//!    the generation wrapped (`FlushAll`); the core that switched pays it, every other core still holds the old owner's entries under that PCID. Each such decision now marks every
//!    OTHER core (`must_flush` per PCID, `must_flush_all`), and that core's next [`Kernel::space_switch_on`] upgrades its own decision to pay it. Plant `plant_shoot_no_remote_mark`.
//! 4. **A space still loaded on a core.** After a wrap, a space that is still RUNNING on another core is no longer live in its pool, so U2's `note_unmap` queued nothing for it
//!    ("nothing cached") while that core still caches it under its old PCID. `note_unmap` now also queues the PCID every core has the space LOADED under. A core whose loaded space no
//!    longer exists (disposed) is EVICTED by the shootdown: its handler loads the kernel's own address space and drops everything. Plants `plant_shoot_no_loaded_inval`,
//!    `plant_shoot_no_evict`.
//!
//! With SMP on, the single-core `Kernel::space_switch` is REFUSED (`Invalid`): a switch that does not name its core would skip rules 3 and 4. Plant `plant_shoot_global_switch_allowed`.
//!
//! **Bounded.** At most `MAX_TLB_CORES` cores; per core two 4,096-bit maps (one bit per hardware PCID), reserved at [`Kernel::smp_tlb_enable`] and never grown. The held frames are
//! an intrusive queue through dense per-frame columns sized once with the arena (`framelink.rs`, HEAP-UC unit 1): nothing is allocated when a frame is held or released, so enabling SMP tracking reserves nothing for them.
//!
//! **What this is, stated at the mechanism:** host-model evidence (the real `Kernel`, a modelled TLB per core, exhaustive to a stated depth plus seeded random walks). The protocol
//! that executes a plan on real cores is `synthyrion_smp::shootdown` (model-checked in `synthyrion_kmath::smptlb`, run in QEMU by `boot_uefi/src/smp_tlb.rs`). Page-table FRAMES of a disposed
//! space are not modelled here (the model's page tables are `synthyrion_vmm` data, not arena frames).

use crate::{Kernel, ObjError, TlbInval};
use synthyrion_vmm::asid::{SwitchKind, PCID_COUNT};
use alloc::vec::Vec;

/// The most cores the kernel tracks TLB state for (a core index is a DENSE index, `0..cores`, as `boot_uefi/src/smp.rs` numbers them).
pub const MAX_TLB_CORES: usize = crate::smpcore::MAX_CORES;

/// The bit of each dense core index in a core mask (`CORE_BIT[i] == 1 << i`), built at compile time: a shift by a run-time index is an overflow check the census cannot discharge, a
/// table lookup that answers `None` past `MAX_TLB_CORES` is not. `MAX_TLB_CORES <= 32` (a mask is a `u32`) is checked at compile time below.
const CORE_BIT: [u32; MAX_TLB_CORES] = {
    let mut a = [0u32; MAX_TLB_CORES];
    let mut i = 0;
    while i < MAX_TLB_CORES {
        a[i] = 1 << i;
        i += 1;
    }
    a
};
const _: () = assert!(MAX_TLB_CORES <= 32, "a core mask is a u32");

/// The mask bit of core `i`; `None` past `MAX_TLB_CORES` (unreachable for a core of the table: `smp_tlb_enable` refuses more cores).
fn core_bit(i: usize) -> Option<u32> {
    CORE_BIT.get(i).copied()
}
const PCID_WORDS: usize = (PCID_COUNT as usize) / 64;

/// One PCID bit map.
#[derive(Clone, Debug)]
struct PcidSet([u64; PCID_WORDS]);

impl Default for PcidSet {
    fn default() -> Self {
        PcidSet([0; PCID_WORDS])
    }
}

impl PcidSet {
    fn word_bit(p: u16) -> Option<(usize, u64)> {
        let p = usize::from(p);
        if p >= PCID_COUNT as usize {
            return None;
        }
        Some((p / 64, 1u64 << (p % 64)))
    }
    fn set(&mut self, p: u16) {
        if let Some((w, b)) = Self::word_bit(p) {
            if let Some(x) = self.0.get_mut(w) {
                *x |= b;
            }
        }
    }
    fn clear(&mut self, p: u16) {
        if let Some((w, b)) = Self::word_bit(p) {
            if let Some(x) = self.0.get_mut(w) {
                *x &= !b;
            }
        }
    }
    fn has(&self, p: u16) -> bool {
        Self::word_bit(p).is_some_and(|(w, b)| self.0.get(w).is_some_and(|x| x & b != 0))
    }
    fn any(&self) -> bool {
        self.0.iter().any(|w| *w != 0)
    }
    fn wipe(&mut self) {
        self.0 = [0; PCID_WORDS];
    }
}

/// What the kernel knows about one core's TLB.
#[derive(Clone, Debug, Default)]
pub(crate) struct CoreTlb {
    /// PCIDs this core has loaded since it last flushed everything: it MAY hold translations under them.
    resident: PcidSet,
    /// PCIDs whose owner changed (a `FlushAsid` decided on another core) since this core last flushed them.
    must_flush: PcidSet,
    /// A generation wrap or an owed full flush was paid on another core: this core flushes everything at its next switch.
    must_flush_all: bool,
    /// The address space (root) and PCID this core runs now.
    loaded: Option<(u64, u16)>,
}

/// The per-core TLB tables (empty = SMP off, the single-TLB behaviour of U2).
#[derive(Clone, Debug, Default)]
pub(crate) struct CoreTlbs {
    pub(crate) cores: Vec<CoreTlb>,
    open: Option<OpenShoot>,
}

#[derive(Clone, Copy, Debug)]
struct OpenShoot {
    ticket: u64,
    initiator: usize,
    targets: u32,
    evict: u32,
    flush_all: bool,
}

impl CoreTlbs {
    pub(crate) fn on(&self) -> bool {
        !self.cores.is_empty()
    }

    /// Rule 4: the PCIDs other than `global` under which some core has `root` loaded now (each needs the invalidation too).
    pub(crate) fn loaded_pcids(&self, root: u64, global: Option<u16>, out: &mut [Option<u16>; MAX_TLB_CORES]) {
        if cfg!(feature = "plant_shoot_no_loaded_inval") {
            return;
        }
        // DESTROY-HEAP-1 kind B (asid unit): a constant range of MAX_CORES that stops at the last core, no iterator adaptor
        for i in 0..crate::smpcore::MAX_CORES {
            let Some(c) = self.cores.get(i) else { break };
            if let (Some((r, p)), Some(slot)) = (c.loaded, out.get_mut(i)) {
                if r == root && Some(p) != global {
                    *slot = Some(p);
                }
            }
        }
    }
}

/// The held-frame POLICY (in `Spaces`, beside the allocator): the open epoch. The held frames themselves are the intrusive queue of `framelink.rs` (HEAP-UC unit 1: dense per-frame columns,
/// no heap list, no index maps).
#[derive(Clone, Debug, Default)]
pub(crate) struct FrameHold {
    /// `Some(epoch)` while SMP is on: frames freed now are held under this epoch.
    pub(crate) epoch: Option<u64>,
}

/// What the arch layer executes for one kernel exit (from [`Kernel::tlb_shootdown_begin`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShootPlan {
    /// Pass this to [`Kernel::tlb_shootdown_complete`] once every target acknowledged.
    pub ticket: u64,
    /// Entries in the caller's buffer: every target (and the initiator) invalidates each `(pcid, vaddr)`.
    pub n: usize,
    /// Drop every translation instead (the queue overflowed or the buffer was too small).
    pub flush_all: bool,
    /// Cores (bit = dense core index) that must run the handler; never the initiator.
    pub targets: u32,
    /// Cores whose loaded address space no longer exists: the handler loads the kernel's own address space and drops EVERY translation (may include the initiator, which does it locally).
    pub evict: u32,
}

impl Kernel {
    /// **Turn on per-core TLB tracking for `cores` cores** (dense indices `0..cores`); once, before any task runs on a second core. From now on frames freed by the kernel are HELD until
    /// the shootdown of the call that freed them completes, and the arch layer switches with [`Kernel::space_switch_on`]. `Invalid` for 0 or more than `MAX_TLB_CORES` cores, or a
    /// second enable.
    pub fn smp_tlb_enable(&mut self, cores: usize) -> Result<(), ObjError> {
        if cores == 0 || cores > MAX_TLB_CORES || self.o.asid.cores.on() {
            return Err(ObjError::Invalid);
        }
        self.o.asid.cores.cores.reserve_exact(cores);
        for _ in 0..cores {
            self.o.asid.cores.cores.push(CoreTlb::default());
        }
        if !cfg!(feature = "plant_shoot_hold_off") {
            self.spaces.hold.epoch = Some(0);
        }
        Ok(())
    }

    /// How many frames are freed but not yet reusable (held for a shootdown).
    pub fn tlb_held_frames(&self) -> usize {
        self.spaces.links.held_len()
    }

    /// **The switch to `task`'s address space on core `core`** (SMP; dense index). The pool's decision (`space_switch` U2) is made first; then rule 3: a `FlushAsid` / `FlushAll` it
    /// decided is owed by every OTHER core too (marked), and THIS core's own marks upgrade the decision. The core's `resident` / `loaded` record follows what it now runs.
    /// `Invalid` for a core that does not exist, SMP off, or a task not placed.
    pub fn space_switch_on(&mut self, core: usize, task: u64) -> Result<crate::SpaceSwitch, ObjError> {
        use crate::SpaceSwitch;
        if core >= self.o.asid.cores.cores.len() {
            return Err(ObjError::Invalid);
        }
        let root = self.task_space_root(task).ok_or(ObjError::Invalid)?;
        let sw = self.space_switch_global(task)?;
        let (pcid, global_all, global_asid) = match sw {
            SpaceSwitch::Pcid { pcid, kind } => (pcid, kind == SwitchKind::FlushAll, kind == SwitchKind::FlushAsid),
            SpaceSwitch::Pcid0 { flush_all, .. } => (0, flush_all, false),
        };
        // rule 3: the others owe what this switch decided
        if !cfg!(feature = "plant_shoot_no_remote_mark") {
            for (i, c) in self.o.asid.cores.cores.iter_mut().enumerate() {
                if i == core {
                    continue;
                }
                if global_all {
                    c.must_flush_all = true;
                } else if global_asid {
                    c.must_flush.set(pcid);
                }
            }
        }
        let me = self.o.asid.cores.cores.get_mut(core).ok_or(ObjError::Invalid)?;
        let flush_all = global_all || me.must_flush_all;
        let flush_pcid = !flush_all && me.must_flush.has(pcid);
        if flush_all {
            me.must_flush_all = false;
            me.must_flush.wipe();
            me.resident.wipe();
        } else {
            me.must_flush.clear(pcid);
        }
        me.resident.set(pcid);
        me.loaded = Some((root, pcid));
        Ok(match sw {
            SpaceSwitch::Pcid { pcid, kind } => {
                let kind = if flush_all {
                    SwitchKind::FlushAll
                } else if flush_pcid {
                    SwitchKind::FlushAsid
                } else {
                    kind
                };
                SpaceSwitch::Pcid { pcid, kind }
            }
            SpaceSwitch::Pcid0 { flush, .. } => SpaceSwitch::Pcid0 { flush: flush || flush_pcid, flush_all },
        })
    }

    /// The root of the address space `task` runs in (`KERNEL_ASPACE_ROOT` for an unplaced-but-running kernel-space task), `None` for no such task / awaiting placement.
    fn task_space_root(&self, task: u64) -> Option<u64> {
        match self.tasks.get(&task) {
            Some(t) if !t.core(&self.spaces.obj_ram).awaiting_placement => Some(if t.core(&self.spaces.obj_ram).aspace_root == 0 { crate::KERNEL_ASPACE_ROOT } else { t.core(&self.spaces.obj_ram).aspace_root }),
            _ => None,
        }
    }

    /// **Start the shootdown of this kernel exit on core `initiator`** (SMP): the owed invalidations are copied into `out` (the queue is cleared) and the cores that must execute them are
    /// named (rule 1), plus the cores to evict (rule 4). Every frame freed since the last shootdown is released by [`Kernel::tlb_shootdown_complete`] with the returned ticket, never
    /// before. `Invalid` for SMP off, an unknown core, or a shootdown already open; `Exhausted` if the epoch counter is at its end (the frames then stay held: safe, never reused).
    pub fn tlb_shootdown_begin(&mut self, initiator: usize, out: &mut [TlbInval]) -> Result<ShootPlan, ObjError> {
        let ncores = self.o.asid.cores.cores.len();
        // refused BEFORE the queue is drained: every core of the table and the initiator have a mask bit (so no entry is ever taken and then lost)
        let Some(init_bit) = core_bit(initiator) else { return Err(ObjError::Invalid) };
        if initiator >= ncores || ncores > MAX_TLB_CORES || self.o.asid.cores.open.is_some() {
            return Err(ObjError::Invalid);
        }
        let ticket = self.spaces.hold.epoch.unwrap_or(0);
        let next = ticket.checked_add(1).ok_or(ObjError::Exhausted)?;
        let d = self.take_tlb_invalidations(out);
        let mut targets = 0u32;
        let mut evict = 0u32;
        for (i, c) in self.o.asid.cores.cores.iter().enumerate() {
            let Some(bit) = core_bit(i) else { continue }; // unreachable: ncores <= MAX_TLB_CORES was checked above
            if let Some((root, _)) = c.loaded {
                if root != crate::KERNEL_ASPACE_ROOT && !self.spaces.has_space(root) && !cfg!(feature = "plant_shoot_no_evict") {
                    evict |= bit;
                }
            }
            if i == initiator {
                continue;
            }
            let hit = if d.flush_all { c.resident.any() } else { out.iter().take(d.n).any(|e| c.resident.has(e.pcid)) };
            if hit && !cfg!(feature = "plant_shoot_targets_none") {
                targets |= bit;
            }
        }
        targets |= evict & !init_bit;
        if self.spaces.hold.epoch.is_some() {
            self.spaces.hold.epoch = Some(next);
        }
        self.o.asid.cores.open = Some(OpenShoot { ticket, initiator, targets, evict, flush_all: d.flush_all });
        Ok(ShootPlan { ticket, n: d.n, flush_all: d.flush_all, targets, evict })
    }

    /// **Every target acknowledged the shootdown `ticket`**: the frames held in its epoch (and earlier) are released (scrubbed again, then reusable), and the cores that dropped every
    /// translation (a `flush_all` plan's initiator and targets, every evicted core) start clean. `Invalid` for a ticket that is not the open shootdown.
    pub fn tlb_shootdown_complete(&mut self, ticket: u64) -> Result<usize, ObjError> {
        let open = match self.o.asid.cores.open {
            Some(o) if o.ticket == ticket => o,
            _ => return Err(ObjError::Invalid),
        };
        self.o.asid.cores.open = None;
        for (i, c) in self.o.asid.cores.cores.iter_mut().enumerate() {
            let Some(bit) = core_bit(i) else { continue }; // unreachable: the table never holds more than MAX_TLB_CORES cores
            if open.evict & bit != 0 {
                *c = CoreTlb::default();
            } else if open.flush_all && (i == open.initiator || open.targets & bit != 0) {
                c.resident.wipe();
                c.must_flush.wipe();
                c.must_flush_all = false;
                if let Some((_, p)) = c.loaded {
                    c.resident.set(p); // it still runs that space and will refill under its PCID
                }
            }
        }
        Ok(self.spaces.release_held(ticket))
    }

    /// The host model's stand-in for a USER store through a translation a core still caches: writes the modelled word of the frame at `phys` (an issued or held arena frame;
    /// `false` otherwise). On hardware the store is the CPU's; the arch layer never calls this.
    #[doc(hidden)]
    pub fn model_store_through_stale(&mut self, phys: u64, word: u64) -> bool {
        let base = phys - (phys % crate::space::FRAME_SIZE);
        if base < crate::FRAME_ARENA_BASE {
            return false;
        }
        self.spaces.frame_tab.word_set(base, word)
    }

    /// The modelled word of the frame at `phys` (0 = scrubbed / never written).
    #[doc(hidden)]
    pub fn model_word_at(&self, phys: u64) -> u64 {
        let base = phys - (phys % crate::space::FRAME_SIZE);
        self.spaces.frame_tab.word_get(base)
    }
}

impl crate::space::Spaces {
    /// Rule 2: hold a deleted region object's frame (not pooled: its region reissues it, so release only re-scrubs it). `false` for a frame with no column entry (a device frame: no RAM, nothing to hold).
    /// A pooled frame is held by [`Spaces::free_frame`] itself, which never puts it on the pool in the first place.
    pub(crate) fn hold_frame(&mut self, base: u64, pooled: bool) -> bool {
        let Some(epoch) = self.hold.epoch else { return false };
        self.links.hold_push(base, epoch, pooled)
    }

    /// Release every frame held in an epoch up to `ticket`: scrubbed AGAIN (plant `plant_shoot_no_rescrub` skips it) and, for a pooled frame, handed back. Returns how many.
    pub(crate) fn release_held(&mut self, ticket: u64) -> usize {
        let mut n = 0usize;
        // F29B unit H: a counted loop. At most HOLD_RELEASE_STEP frames go per completed shootdown; the rest stay held (the safe state) for the next one.
        #[cfg(not(feature = "plant_f29b_hold_release_unbounded"))]
        let step = crate::HOLD_RELEASE_STEP;
        #[cfg(feature = "plant_f29b_hold_release_unbounded")]
        let step = usize::MAX;
        while n < step {
            let Some((phys, pooled)) = self.links.hold_pop_released(ticket) else { break };
            if !cfg!(feature = "plant_shoot_no_rescrub") {
                self.frame_tab.word_clear(phys);
            }
            if pooled {
                // the frame just left the queue (it is on no list) and its pool record existed when it was held; a record gone since (the domain was torn down) sends it to the allocator instead
                if self.links.owner(phys).is_some_and(|dom| self.links.pool_push_existing(dom, phys)) {
                } else if let Some(off) = phys.checked_sub(crate::FRAME_ARENA_BASE) {
                    let _ = self.pmm.free(synthyrion_pmm::Frame((off / crate::space::FRAME_SIZE) as usize));
                }
            }
            n = n.saturating_add(1);
        }
        n
    }

    /// Whether a held region frame lies in `[first, first + frames)` (arena frame numbers): the region may not reissue it yet.
    pub(crate) fn holds_region(&self, first: usize, frames: usize) -> bool {
        if cfg!(feature = "plant_shoot_region_retype_early") {
            return false;
        }
        // a range that does not fit is answered "held" (the refusal), never clamped
        let Some(_end) = first.checked_add(frames) else { return self.links.held_len() > 0 };
        self.links.unpooled_in(first, frames)
    }
}
