// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SEL4-EQUIV (owner rulings SEL4-SUPERSET-1/-2, SEL4-FEATURES-1 #4 and #7): the three seL4 kernel features the equivalence table
//! (`docs/kernel/SYNTHYRION_SEL4_EQUIVALENCE_2026-10-19.md`) found missing in the frozen core, built from the FACTS of what each must do
//! (nothing here is seL4 code):
//!
//!   * UNTYPED MEMORY AND RETYPE. A root region of physical frames is carved once from the kernel's frame allocator. Objects are made
//!     out of it only by `retype`, which CHARGES the region: a watermark that only rises. Nothing is returned until the whole untyped
//!     is revoked, so a holder can never get more than it was given and two live objects never share a frame.
//!   * PREEMPTIBLE REVOKE. Revoking an untyped deletes everything made from it. That is the one operation whose cost grows with the
//!     number of objects, so it runs in BUDGETED STEPS: each call deletes at most `budget` objects and says how many remain. Between
//!     steps the untyped is `revoking` (retype refused) and the kernel is back in its caller's hands.
//!   * SCHEDULING CONTEXTS (the budget half of MCS). A context holds a budget and a period; a task bound to one may be dispatched at
//!     most `budget` times in each aligned window of `period` clock ticks. A task with no context is untouched.
//!
//! What this is NOT (stated at the granularity of the mechanism): retype yields FRAMES and nested untypeds only. Tasks, endpoints and
//! notifications are still created from the kernel's heap, so "no dynamic kernel allocation" is NOT yet true of the whole kernel. A retyped
//! frame is not yet mappable through `MapMemory` (it can be written and read through its capability). A scheduling context does not donate
//! over call/reply. Each gap is a row in the equivalence table.
use super::asidobj::{TlbDrain, TlbInval};
use super::mapchain::MapRec;
use super::space::{FRAME_ARENA_BASE, FRAME_SIZE};
use super::*;
#[cfg(test)]
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use synthyrion_capauth::SealedCap;
use synthyrion_sched_rt::sporadic::{Refills, MAX_REFILLS};
mod objguard;
mod scstore;
/// Words of a scheduling context's sealed block (the host object-memory emulation must hold one per context).
#[cfg(any(test, feature = "host-emu"))]
pub(crate) const SC_BLOCK_WORDS: usize = scstore::SC_B;
pub(crate) mod objcontain;
pub(crate) mod objheal;
pub(crate) mod objtab;
use objtab::ObjMap;
use scstore::ScStore;

/// Untyped-region object ids live in `[UNTYPED_BASE, 2 * UNTYPED_BASE)`; task ids never reach this bit.
pub const UNTYPED_BASE: u64 = 1 << 62;
/// Retyped frame object ids.
pub const FRAME_OBJ_BASE: u64 = 1 << 61;
/// Scheduling-context object ids.
pub const SCHED_CONTEXT_BASE: u64 = 1 << 60;
/// Most objects one `retype` call may create.
pub const MAX_RETYPE: usize = 16;

/// DEVICE-FRAME-1: the most frames one device region may have (a device window, not a RAM carve-out).
pub const MAX_DEVICE_FRAMES: usize = 4096;

/// DEVICE-FRAME-1: the most device regions a kernel marks. SOURCE: seL4's `CONFIG_MAX_NUM_BOOTINFO_UNTYPED_CAPS` (230 by default), the bound on the device untypeds its boot info can hold; a machine with
/// 100+ PCIe BARs fits. The walk (`Spaces::device_real`, `model_of_real_dev`) is taken only by the leaf encoder, the leaf readers and the frame-address calls, never by an object-memory access; the count is a
/// WCET input (`wcet_constants.tsv`).
pub const MAX_DEVICE_REGIONS: usize = 230;

/// DEVICE-FRAME-1: why a device region was not marked (a typed refusal at boot, never a silent `None`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeviceRegionError {
    /// Object creation is sealed: device regions are marked at boot.
    Sealed,
    /// Zero frames, or more than [`MAX_DEVICE_FRAMES`].
    Size,
    /// The physical base is not 4 KiB aligned, or the range wraps.
    Unaligned,
    /// The range overlaps RAM (a region the kernel was built over, or the default arena).
    OverlapsRam,
    /// The range overlaps a device region already marked.
    OverlapsDevice,
    /// [`MAX_DEVICE_REGIONS`] regions are already marked.
    TooMany,
    /// The range overlaps a RESERVED range the boot named (the kernel image, the loader).
    Reserved,
    /// The range overlaps a range the hypervisor declared PROTECTED.
    Protected,
    /// DEVICE-HEADERS-ROOT-1: no RAM root untyped exists to hold the headers of what is made from the region.
    NoHeaderRoot,
    /// DEVICE-HEADERS-ROOT-1: the root has no frame left for the region's headers.
    NoHeaderRoom,
}
/// Most scheduling contexts the kernel will hold.
pub const MAX_SCHED_CONTEXTS: usize = 64;
/// The probes of a binary search of the scheduling-context index: `floor(log2 MAX_SCHED_CONTEXTS) + 1` (a literal, so the WCET constants table can name it; the assert pins it to the formula
/// and to `FMap::PROBES`, the counted loop's bound).
pub const SC_INDEX_PROBES: usize = 7;
const _: () = assert!(SC_INDEX_PROBES == (usize::BITS - MAX_SCHED_CONTEXTS.leading_zeros()) as usize, "SC_INDEX_PROBES must be floor(log2 MAX_SCHED_CONTEXTS) + 1");
/// What `retype` makes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RetypeKind {
    /// One physical frame per object.
    Frame,
    /// A smaller untyped region of `frames` frames per object (splitting).
    Untyped { frames: usize },
    /// A CNode of `1 << bits` capability slots (`1 <= bits <= CNODE_MAX_BITS`), charged ONE frame (its slots are 16 bytes each).
    CNode { bits: u8 },
    /// A task (a TCB), charged ONE frame. It is born PARKED and confined (no address space, awaiting placement) with weight 1: holding an untyped region
    /// is the right to make the object, not the right to run it; `admit_task_object` (the spawn authority) releases it.
    Task,
    /// A notification object, charged ONE frame.
    Notification,
    /// **B13: a 2 MiB frame** (512 contiguous frames, NATURALLY aligned: the retype rounds the watermark up and charges the padding to the region).
    Frame2M,
    /// **B13: a 1 GiB frame** (262,144 contiguous frames, naturally aligned). The kernel's modelled arena is 256 MiB, so against it this is always `Exhausted`;
    /// the alignment and the refusal are the same decision (`synthyrion_vmm::bigpage::retype_base`) a bigger arena would use.
    Frame1G,
    /// **B13: an ASID pool** (`1..=4095` PCIDs), charged ONE frame. `asid_assign` binds an address space to it; `asid_switch` is the per-switch decision.
    AsidPool { pcids: u16 },
    /// **F21 U1: the ASID control** (seL4 `ASIDControl`), charged ONE frame; at most one exists. A pool is minted only through `asid_pool_make(control, untyped, pcids)`, never by `retype`.
    AsidControl,
    /// A scheduling context (MCS): at most `budget` dispatches in each aligned window of `period` ticks for the task it is bound to (`0 < budget <= period`), charged ONE frame.
    /// A context only RESTRICTS the task it is bound to, so holding the region is enough to make one; at most [`MAX_SCHED_CONTEXTS`] exist.
    SchedContext { budget: u64, period: u64 },
    /// A badged-endpoint TABLE ENTRY (the object a badged endpoint capability names), charged ONE frame. NOT constructible through [`Kernel::retype`] or `cs_retype`: it needs the authority to
    /// send to `target` (a source endpoint capability with GRANT), so the only way to make one is [`Kernel::retype_badged_endpoint`].
    BadgedEndpoint { target: u64, badge: u64 },
    /// A signal SLOT (the object a signal capability names), charged ONE frame. Same rule: only [`Kernel::retype_signal_slot`], which needs WRITE on the notification object.
    SignalSlot { notification: u64, badge: u64 },
    /// A submission/completion ring (ASYNC-RING), charged ONE frame (the ring MEMORY is the owner's own, supplied at `ring_create`): `1 <= sq_bits <= cq_bits <= synthyrion_ring::RING_MAX_BITS`.
    /// Made by `ring_create` it is bound to the calling task; made by a plain `retype` it is unbound and `ring_enter` on it is `INVALID`.
    Ring { sq_bits: u8, cq_bits: u8 },
    /// **F22a: a VCPU**, charged ONE frame, born UNBOUND (no EPT, no task: it cannot be started). Named by a Memory object capability with READ | WRITE; `vcpu_cap` turns that into the VCPU capability
    /// (kind Task) that `vcpu_set_regs`, `vcpu_bind`, `vcpu_start`, `vcpu_inject` ... take. Revoking the untyped destroys the VCPU and every capability to it. At most `MAX_VCPUS` exist.
    Vcpu { backend: crate::Backend },
    /// **F25d / F22 on RISC-V: a RISC-V VCPU** (`vcpu/rv.rs`, H extension), charged ONE frame, born UNBOUND exactly like [`RetypeKind::Vcpu`]; `rvcpu_bind` gives it a G-stage and a task. Through the
    /// gate it is `RETYPE_KIND_VCPU_FLAG` with family word 3. The capability is the same `vcpu_cap` (a Task-kind capability over the VCPU id).
    RvVcpu,
    /// HEAP-1 E1: one table (PDPT, PD or PT) of a guest address space, one frame, born empty and unbound; `ept_install_table` links it in.
    EptTable,
    /// **F6/F7-f: an IO SPACE** (an IOMMU address space for device DMA), charged ONE frame. NOT constructible through [`Kernel::retype`] or `cs_retype`: it needs the IOMMU authority, so the
    /// only way to make one is [`Kernel::retype_iospace`]. Revoking the untyped destroys the space (its mappings unmapped, its devices returned to deny) and every capability to it. At most
    /// `MAX_IOSPACES` exist.
    IoSpace,
    /// **F6/F7-f: an EPT object** (a guest-physical address space), charged ONE frame. Same rule as an IO space: it needs the hypervisor authority, so only [`Kernel::retype_ept`] makes one.
    /// Revoking the untyped destroys it: every guest mapping goes and every VCPU bound to it is Dead. At most `MAX_EPTS` exist.
    Ept,
}

/// Why an untyped or scheduling-context call was refused. A refused call changes nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ObjError {
    /// The capability does not verify, lacks the right, or names an object that no longer exists (revoked).
    Denied,
    /// A malformed request: zero count, zero budget, wrong object type, a binding that already exists.
    Invalid,
    /// The region has fewer free frames than the request needs. After a CONTAINED FAULT an object that lost its last capability is destroyed by the next object-scrub pass (CONTAIN-ORPHAN-1), so a retype made right
    /// after it may be refused with this until then and succeeds when resubmitted; an ordinary delete destroys at once and never opens that window.
    Exhausted,
    /// The untyped is being revoked, a deleted object of its memory is still held for a TLB shootdown, or an object CONTAINMENT job holds it (OBJ-CONTAIN-2B-1: the job's cursor, or the parent whose child ring it is rebuilding);
    /// retype waits for that to finish and succeeds when resubmitted (`st::WOULD_BLOCK`). The capability-level counterpart: a copy, mint or install from a capability that keeps alive the header under the
    /// containment job's cursor is refused `CsError::Busy` (`st::BUSY`), so no keeper can be added while the keepers are handed over.
    Revoking,
}

/// The outcome of one budgeted revoke step.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RevokeStep {
    /// Everything made from the untyped is gone and its watermark is back at zero.
    /// `deleted` counts queued destruction units (objects destroyed) in this step.
    /// `work` = `deleted` + the HV scan cost + one per mapping record unlinked: the budget units charged to the step.
    /// `deleted <= work` always; the step budget and `MAP_UNLINK_BUDGET` bound `work`, never `deleted`.
    Done { deleted: usize, work: usize },
    /// `deleted` / `work` as for `Done`; call again. REVOKE-REMAINING-1 (coordinator ruling): `remaining` is EXACT while the subtree has at most `objtab::SUBTREE_STEP_NODES` (512) objects and a LOWER BOUND
    /// (never 0) above that: the step's count visits at most 512 nodes, so one step's walk is a small constant. The only thing a caller may rely on is: nonzero means call again.
    More { deleted: usize, work: usize, remaining: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Payload {
    None,
    Task(u64),
    Notification(u64),
    /// B13: a 2 MiB or 1 GiB frame object. Not a 4 KiB frame: the 4 KiB map/freeze calls refuse it (large mappings are the arch unit's).
    BigFrame(synthyrion_vmm::bigpage::PageSize),
    /// B13: an ASID pool; its state is in `KernelO::asid`.
    AsidPool,
    /// F21 U1: the ASID control (at most one): the authority that mints ASID pools.
    AsidControl,
    SchedContext(u64),
    /// A badged-endpoint table entry (its object id).
    Endpoint(u64),
    /// A signal slot (its object id).
    SignalSlot(u64),
    /// A submission/completion ring; its state is in `KernelO::rings`.
    Ring,
    /// A VCPU (its object id, `VCPU_BASE | n`; the state is in `vcpu.rs`).
    Vcpu(u64),
    /// An IO space (its object id, `IOSPACE_BASE | n`; the state is in `iospace.rs`).
    IoSpace(u64),
    /// An EPT object (its object id, `EPT_BASE | n`; the state is in `vcpu.rs`).
    Ept(u64),
    /// HEAP-1 E1: a paging-structure table of a guest address space (its table id; the entries are words in its frame, `vcpu/ept_tables.rs`).
    EptTable(u64),
}

#[derive(Clone, Debug)]
pub(crate) struct Obj {
    parent: Option<u64>,
    is_untyped: bool,
    /// A CNode (`cspace.rs`): charged one frame, its slot table lives in `KernelC`. Not a frame: the frame calls refuse it.
    cnode: bool,
    /// What a non-frame, non-untyped, non-CNode object IS: a task or a notification charged one frame (B1). Not a frame either.
    payload: Payload,
    /// First frame (an index into the kernel's frame arena) and how many.
    first: usize,
    frames: usize,
    /// B13: frames of alignment padding charged to the parent region IMMEDIATELY BEFORE `first` (a large frame is naturally aligned). The child's charge to
    /// its parent is `pad + frames`.
    pad: usize,
    /// Untyped only: frames already handed to children. Only `revoke` lowers it.
    mark: usize,
    /// Untyped only (HEADER-FRAMES-TOP-1): header frames carved from the TOP END of the region, `[first + frames - hdr, first + frames)`. They are NOT tiling children: the children tile from the
    /// bottom as before, so free = frames - mark - hdr and `mark + hdr <= frames` always. Released only when the region holds no child. 0 until the header table is wired.
    hdr: usize,
    /// Untyped only: the header frame (address) its children's headers are being filed in; 0 = none yet.
    hframe: u64,
    /// HEAP-C unit 2b: the place + 1 of the first slot of the ring of capabilities that keep this object alive (`cspace/bornring.rs`); 0 = none. In the header word 2, above the payload tag.
    born: u64,
    /// F29 U-B2b (PENDSTACK-INTRUSIVE-1): the place + 1 of the next header in the destruction-root queue; 0 = none / the end. In the header word 2, above `born`.
    dq: u64,
    /// The CHILDREN RING (`cspace/linktree.rs`), as header words: the oldest child of this untyped, and this object's place among its siblings (next / prev, circular). 0 = none. The creation order is
    /// the address order. No `Vec`.
    first_child: u64,
    next: u64,
    prev: u64,
    revoking: bool,
    /// Destroyed (its last capability went, B-INVOKE): the object is gone and its capabilities are dead, but its frames stay accounted to the parent until
    /// every later sibling is gone too (the tiling invariant), so the entry stays as a tombstone.
    dead: bool,
    /// KEEPER-SEEN-1 (F29-CONTAIN-ORPHAN-1): a capability has joined this object's keeper ring AT LEAST ONCE (set by `set_born_place(Some(_))`, never cleared; header word 2, flag bit 4). Together with an
    /// EMPTY ring it is what an ORPHAN is: an object that had a keeper and lost its last. An object that never had one (a root region, a `spawn()` task referred to by id) has the flag clear and is
    /// never collected. A header written before the flag existed decodes as flag-CLEAR: it cannot be collected until a keeper joins (the safe default).
    keeper_seen: bool,
    /// DESTROY-QUEUED-1 (F29-CONTAIN-ORPHAN-1): the destruction of this object is already queued (`Work::Expand`) or running: the object scrub does not queue it again (header word 2, flag bit 5).
    /// Set by whoever queues it (the immediate path or the scrub's orphan arm), never read as an authority, cleared with the header when the object is destroyed.
    destroy_queued: bool,
    /// SELFHEAL-RETYPE-OVERLAP-1 (header flag bit 6, in the untyped's own integrity-covered record): a retype is WRITING headers under this untyped, or was refused part-way and may have left a header that
    /// names it as parent without being in its ring. It is set BEFORE the first header is written (while the memory works; a refused set is a clean refusal) and cleared by the retype's own last write
    /// (the watermark's, the same record write). A retype from it is refused until a verification of its ring that BEGAN with the flag set has finished (`objcontain.rs`, `verify_done`).
    stranded: bool,
    /// REVOKE-CURSOR-INTERLEAVE-1 (untyped only): the id of the node this region's revoke descent stopped at when its budget ran out (0 = none). It lives in the region's OWN header, in the `val` word (an untyped's
    /// payload is `Payload::None`, which encodes tag 0 and ignores `val`): per region, so one region's progress never depends on another revoker, sealed by the slot's check words like every header word. A HINT:
    /// every resume proves the node is still inside the region (`ObjMap::rev_resume`), else the descent restarts from the region.
    rev_cursor: u64,
    /// WALK-RM-INTERLEAVE-1 (any object, header data word 13): the node the budgeted REMOVAL of THIS object's subtree (`ObjMap::remove_subtree_step`: the tombstone tail of a revoke, the dead tail of a region the
    /// destruction worker is expanding) stopped at when its budget ran out; 0 = none. Per removed root, in the root's own header: two removals of different roots never touch each other's cursor, and it is
    /// separate from `rev_cursor` (the live descent), so a revoke descent and a tombstone removal of ONE region can both be in flight. Proven on resume (`ObjMap::rm_resume`), never trusted.
    rm_cursor: u64,
    /// F29 U-B2b: the GENERATION (4 bits, header word 2 flags bits 8..11) of the destruction-root queue this header's link belongs to. The queue's table holds the CURRENT generation and moves it on when its list
    /// is CUT; a root whose generation differs from the table's is NOT in the queue whatever its stale link says, so the rebuild can link it again (without it a cut root's old link made it look queued and it
    /// was never found). Stamped at every push.
    dq_gen: u8,
}

impl Obj {
    /// DESTROY-QUEUED-1: the destruction of this object is queued (see the flag).
    /// The revoke descent cursor of this untyped (see the field).
    pub(crate) fn rev_cursor(&self) -> u64 {
        self.rev_cursor
    }
    pub(crate) fn set_rev_cursor(&mut self, n: u64) {
        self.rev_cursor = n;
    }
    /// The removal cursor of this object's subtree (see the field).
    pub(crate) fn rm_cursor(&self) -> u64 {
        self.rm_cursor
    }
    pub(crate) fn set_rm_cursor(&mut self, n: u64) {
        self.rm_cursor = n;
    }
    /// F29 U-B2b: the place of the next header in the destruction-root queue (raw `DqPlace`, 0 = none / the end).
    pub(crate) fn dq_link(&self) -> u64 {
        self.dq
    }
    /// Set the destruction link (a raw `DqPlace` value or 0): the caller built it from a validated `DqPlace`.
    pub(crate) fn set_dq_link(&mut self, raw: u64) {
        self.dq = raw;
    }
    #[cfg(any(test, feature = "fault_injection"))]
    pub(crate) fn parent_is_some(&self) -> bool {
        self.parent.is_some()
    }
    /// Whether this is an untyped region.
    #[cfg(test)]
    pub(crate) fn untyped(&self) -> bool {
        self.is_untyped
    }
    /// The frames this object was charged to its parent (its frames plus its padding).
    #[cfg(test)]
    pub(crate) fn frames_charged(&self) -> usize {
        self.frames.saturating_add(self.pad)
    }
    /// Lower the watermark of this untyped by `n` frames (a child's frames given back): the stale-cursor test's hook.
    #[cfg(test)]
    pub(crate) fn lower_mark(&mut self, n: usize) {
        self.mark = self.mark.saturating_sub(n);
    }
    /// The queue generation this header's link belongs to (see the field).
    pub(crate) fn dq_gen(&self) -> u8 {
        self.dq_gen
    }
    pub(crate) fn set_dq_gen(&mut self, g: u8) {
        self.dq_gen = g & 0xF;
    }
    /// Whether this header was ever queued as a destruction root (set at the push, never cleared): the queue invariant check's.
    #[cfg(test)]
    pub(crate) fn is_destroy_queued(&self) -> bool {
        self.destroy_queued
    }
    pub(crate) fn mark_destroy_queued(&mut self) {
        self.destroy_queued = true;
    }

    /// KEEPER-SEEN-1: this object had a keeper, has none now, and is neither destroyed nor being revoked: the object scrub destroys it (`objheal.rs`).
    /// Whether the untyped is marked `stranded` (SELFHEAL-RETYPE-OVERLAP-1): a retype is writing under it or was cut part-way.
    pub(crate) fn is_stranded(&self) -> bool {
        self.stranded
    }

    pub(crate) fn is_orphan(&self) -> bool {
        // PLANT (feature `plant_orphan_ring_empty_only`): the predicate is loosened to "the ring is empty" -- a root region, a spawn() task, anything that never had a keeper reads as an orphan
        if cfg!(feature = "plant_orphan_ring_empty_only") {
            return self.born == 0 && !self.dead && !self.revoking && !self.destroy_queued;
        }
        self.keeper_seen && self.born == 0 && !self.dead && !self.revoking && !self.destroy_queued
    }

    /// HEAP-C unit 2b: the place of the first slot of the ring of capabilities that keep this object alive, `None` when none does.
    pub(crate) fn born_place(&self) -> Option<u32> {
        if self.born == 0 {
            None
        } else {
            Some((self.born.wrapping_sub(1)) as u32)
        }
    }

    pub(crate) fn set_born_place(&mut self, p: Option<u32>) {
        self.born = match p {
            Some(x) => u64::from(x).wrapping_add(1),
            None => 0,
        };
        // a keeper joined: remembered for ever (KEEPER-SEEN-1). PLANT (feature `plant_keeper_seen_never_set`): the flag is never set, so no orphan is ever found (a leak).
        if p.is_some() && !cfg!(feature = "plant_keeper_seen_never_set") {
            self.keeper_seen = true;
        }
    }
}

/// Headers one header frame holds (a 4 KiB frame is 16 slots of 256 B; slot 0 is the frame meta): `objhdr::FRAME_SLOTS - 1`.
pub const HEADERS_PER_FRAME: usize = 15;
const _: () = assert!(HEADERS_PER_FRAME as u64 == crate::objhdr::FRAME_SLOTS - 1, "a header frame holds one frame's slots minus its meta slot");

/// **THE COST FUNCTION (HEADER-FRAMES-TOP-1): header frames an untyped needs to hold `objects` children's headers** = ceil(objects / 15). Worst case, holes included: a frame whose other headers were
/// deleted stays until the region empties, so a region that has MADE `objects` children over its life (not holds) can need more; the bound for a region that holds at most `objects` at once and
/// never reuses is this. Every test region and boot region size is derived from it, never typed.
pub const fn hdr_frames_for(objects: usize) -> usize {
    objects.div_ceil(HEADERS_PER_FRAME)
}

#[allow(dead_code)] // the test regions are derived from it (tests/), the kernel itself uses hdr_frames_for
/// Frames a region must be created with to hand out `object_frames` frames to `objects` children: the frames themselves plus their header frames.
pub const fn region_frames_for(object_frames: usize, objects: usize) -> usize {
    object_frames.saturating_add(hdr_frames_for(objects))
}

/// **DEVICE-HEADERS-ROOT-1 bound:** header frames the ROOT RAM untyped must carry for the headers of every object that can be made from device regions of `device_frames` frames in total
/// (a device region's children are frames, at most one per device frame) = ceil(device_frames / 15).
pub const fn device_hdr_frames_for(device_frames: usize) -> usize {
    hdr_frames_for(device_frames)
}

impl Obj {
    /// Frames of an untyped still free: what the children have not taken and the header frames at the top do not hold.
    pub(crate) fn free(&self) -> usize {
        // PLANT (feature `plant_hdr_free_ignored`): the header frames are not subtracted, so a region hands out the frames its headers sit in
        #[cfg(not(feature = "plant_hdr_free_ignored"))]
        return self.frames.saturating_sub(self.mark).saturating_sub(self.hdr);
        #[cfg(feature = "plant_hdr_free_ignored")]
        return self.frames.saturating_sub(self.mark);
    }
}

/// One object `retype_in` made: its id in the untyped tree, the rights its capability carries, and the kind and object the capability names
/// (a task or a notification is named by its own id, everything else by the tree id).
#[derive(Clone, Copy)]
pub(crate) struct Made {
    pub(crate) cid: u64,
    pub(crate) rights: Rights,
    pub(crate) kind: ObjKind,
    pub(crate) object: u64,
}

/// CAPACITY-FROM-BOUNDS-1 (coordinator 2026-11-27, F29 class B U-B1): the list of objects one retype made holds at most [`MADE_CAP`] entries, DERIVED from [`MAX_RETYPE`], the count `retype_in_for` already
/// refuses above (`ObjError::Invalid`, before any state changes). The equality is pinned at compile time, so the list can never be sized apart from the bound that makes it sufficient. It replaces the
/// `Vec<Made>` the retype built (a heap allocation per call); a push past the capacity answers `false` (never truncation, never a panic) and the caller refuses BY NAME (`ObjError::Invalid`).
pub(crate) const MADE_CAP: usize = MAX_RETYPE;
const _: () = assert!(MADE_CAP == MAX_RETYPE);

pub(crate) struct MadeList {
    items: [Made; MADE_CAP],
    n: usize,
}

impl MadeList {
    const BLANK: Made = Made { cid: 0, rights: Rights::EMPTY, kind: ObjKind::Memory, object: 0 };
    pub(crate) const fn new() -> Self {
        MadeList { items: [Self::BLANK; MADE_CAP], n: 0 }
    }
    /// Append one made object; `false` = the list is full (the capacity is MAX_RETYPE and the count was checked against it, so the caller treats `false` as a refusal by name).
    pub(crate) fn push(&mut self, m: Made) -> bool {
        match self.items.get_mut(self.n) {
            Some(slot) => {
                *slot = m;
                self.n = self.n.saturating_add(1); // saturating: a plain `+= 1` is an overflow assertion, which the census reports BLOCKED
                true
            }
            None => false,
        }
    }
}

impl core::ops::Deref for MadeList {
    type Target = [Made];
    fn deref(&self) -> &[Made] {
        match self.items.get(..self.n) {
            Some(s) => s,
            None => &[],
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Sc {
    budget: u64,
    period: u64,
    /// F10 (seL4 `SchedContext_Consumed`): ticks this context has been charged since its consumed time was last read. Guarded scalar word 2.
    consumed: u64,
    /// F10 per-core SchedControl (seL4: a context is configured on ONE core and runs only there): the core `configure_sched_context` placed it on. `None` for a context given its
    /// budget at boot (heap `create_sched_context`, a retype before the seal): it may run on any core. Guarded scalar word 3 (core + 1).
    core: Option<u64>,
    /// The REFILL QUEUE of the sporadic-server rule (F10 MCS 3/n), as flat words `[release, amount, release, amount, ...]`: the state of the proved
    /// `synthyrion_sched_rt::sporadic::Refills`, rebuilt (and validated) by [`Sc::queue`] and written back by [`Sc::set_queue`]. It is the record's guarded CHILD LIST
    /// (`objects/objguard.rs`), so a flipped word is caught like any other. A FIXED array of [`SC_REFILL_WORDS`] (F6/F7, seL4's shape: an seL4 scheduling context holds a
    /// fixed refill array sized when it is made, never a growing list), so a context is a fixed-size `Copy` record that can live in its charged frame; `nrefill` words are used.
    refills: [u64; SC_REFILL_WORDS],
    nrefill: u8,
    /// The task running on this context NOW (the one `sc_of` maps back to this context): the owner, or a server the owner's call donated the context to
    /// (F10 MCS 2/n).
    task: Option<u64>,
    /// The task the context BELONGS to (bound by `bind`): where a donation ends up when the call is answered. `None` while unbound.
    owner: Option<u64>,
    /// The notification this context is BOUND to (F10 MCS 4/n, seL4 MCS notification-side donation), by `bind_sched_context_notification`. Such a context has no owner: it is lent to a
    /// PASSIVE task that a signal on that notification wakes (a waiter or the bound task), and it comes back when that task waits again. Guarded scalar word 6 (notification + 1).
    notif: Option<u64>,
}

/// **Words of a scheduling context's refill array**: two per refill (`release`, `amount`), [`MAX_REFILLS`] refills. seL4 sizes the array when the context is retyped (its size bits,
/// at least `MIN_REFILLS` = 2); here every context holds the proved queue's whole capacity, `synthyrion_sched_rt::sporadic::MAX_REFILLS` (8), so one constant bounds it and a context is
/// a fixed-size record (F10 MCS 3/n; F6/F7 state in the charged frame).
pub(crate) const SC_REFILL_WORDS: usize = 16;
const _: () = assert!(SC_REFILL_WORDS == 2 * MAX_REFILLS, "SC_REFILL_WORDS is two words per refill of the proved queue");

impl Sc {
    /// A new context with its whole budget available from `now`.
    fn full(budget: u64, period: u64, now: u64) -> Sc {
        let mut refills = [0u64; SC_REFILL_WORDS];
        refills[0] = now;
        refills[1] = budget;
        Sc { budget, period, consumed: 0, core: None, refills, nrefill: 2, task: None, owner: None, notif: None }
    }

    /// The used words of the refill array (empty if the count is corrupt: the queue then does not validate).
    fn refill_words(&self) -> &[u64] {
        self.refills.get(..usize::from(self.nrefill)).unwrap_or(&[])
    }

    /// Replace the refill words. **A list longer than the array is REFUSED** (`false`, nothing changed): a refill is never dropped silently. The self-heal repair reaches this
    /// through `Rec::set_children`, so a guarded copy that claims more refills than a context holds cannot be written back (the repair reports a conflict instead).
    fn set_refill_words(&mut self, w: &[u64]) -> bool {
        let Ok(n) = u8::try_from(w.len()) else { return false };
        if w.len() > SC_REFILL_WORDS {
            return false;
        }
        let mut next = [0u64; SC_REFILL_WORDS];
        // a COUNTED copy with checked access (F29): `w` is at most SC_REFILL_WORDS long (checked above), so every word is copied
        for i in 0..SC_REFILL_WORDS {
            if let (Some(dst), Some(src)) = (next.get_mut(i), w.get(i)) {
                *dst = *src;
            }
        }
        self.refills = next;
        self.nrefill = n;
        true
    }

    /// The queue the stored words describe; `None` if they do not describe a valid one (a corrupt record: the caller grants no time from it).
    fn queue(&self) -> Option<Refills> {
        let w = self.refill_words();
        if w.len() % 2 != 0 {
            return None;
        }
        let mut parts = [(0u64, 0u64); MAX_REFILLS];
        // a COUNTED copy (F29: the bound analysis reads fixed `for` ranges, not iterator chains): pair `i` is words 2i and 2i+1, copied while both exist (`w` is at most SC_REFILL_WORDS long)
        // PLANT (feature `plant_f29_sc_queue_short`): the copy stops one pair early
        #[cfg(feature = "plant_f29_sc_queue_short")]
        let pairs = MAX_REFILLS.saturating_sub(1);
        #[cfg(not(feature = "plant_f29_sc_queue_short"))]
        let pairs = MAX_REFILLS;
        for i in 0..pairs {
            let lo = i.saturating_mul(2);
            if let (Some(slot), Some(release), Some(amount)) = (parts.get_mut(i), w.get(lo), w.get(lo.saturating_add(1))) {
                *slot = (*release, *amount);
            }
        }
        // `w` has at most SC_REFILL_WORDS words, so at most MAX_REFILLS pairs: the slice below is the pairs just copied
        Refills::from_parts(self.budget, self.period, parts.get(..w.len() / 2).unwrap_or(&[]))
    }

    /// Store `q` back as flat words. The proved queue never holds more than `MAX_REFILLS` entries, so it always fits; were it ever longer, nothing is written and the old
    /// queue stays (refused, never truncated).
    fn set_queue(&mut self, q: &Refills) {
        let mut w = [0u64; SC_REFILL_WORDS];
        // a COUNTED copy (F29): entry `i` is words 2i and 2i+1, written while the entry exists
        for i in 0..MAX_REFILLS {
            let lo = i.saturating_mul(2);
            if let Some(&(release, amount)) = q.entries().get(i) {
                if let Some(r) = w.get_mut(lo) {
                    *r = release;
                }
                if let Some(a) = w.get_mut(lo.saturating_add(1)) {
                    *a = amount;
                }
            }
        }
        // a queue longer than the array would not fit: `get` answers None and nothing is written (refused, never truncated)
        if let Some(used) = q.entries().len().checked_mul(2).and_then(|n| w.get(..n)) {
            let _ = self.set_refill_words(used);
        }
    }

    /// Ticks of budget usable at `now` (0 for a corrupt queue: fail closed).
    fn available(&self, now: u64) -> u64 {
        match self.queue() {
            Some(q) => q.available(now),
            None => 0,
        }
    }
}

/// U-C: the most mapping records one attempt at a frame's destruction removes; a longer chain is finished by the next revoke step or capability deletion (incremental destruction work, like a CNode's slots).
const MAP_UNLINK_BUDGET: usize = 256;

impl KernelO {
    /// The state of a fresh kernel: the ring index gets its capacity now (`RING_CAPACITY`, reserved once, never grown). Out of line, so `Kernel::build`'s frame does not grow.
    #[inline(never)]
    pub(crate) fn sized() -> Self {
        let mut o = KernelO::default();
        // the default index is EMPTY (no allocation behind it), so it is moved out and forgotten: an assignment would run its destructor, a census BLOCKED row (R1: a destructor may panic)
        // F29 R15: the arch hook record exists from the first instruction (it used to be made on the first charged space, an allocation on the `vspace_place_task` gate path)
        core::mem::forget(core::mem::replace(&mut o.arch, Some(alloc::boxed::Box::default())));
        core::mem::forget(core::mem::replace(&mut o.rings, crate::bidx::BoundedIdx::with_capacity(crate::bidx::RING_CAPACITY, 0)));
        o
    }
}

/// Kernel-wide state of this file.
#[derive(Default)]
pub(crate) struct KernelO {
    /// F10 (seL4 `SchedContext_YieldTo`): the task the next priority-tier decision runs first, if it is eligible there and at the priority being served. One-shot.
    yield_to: Option<u64>,
    /// F10 per-core SchedControl: the core a dispatch decision is being made for (`dispatch_core` sets it around the tiers; `None` is the single-core paths, which are core 0).
    pub(crate) cur_core: Option<u64>,
    /// SELF-HEAL: each header in a working copy and a guarded copy that must agree (objects/objguard.rs).
    pub(crate) objs: ObjMap,
    /// F29-HEAL unit 2b: the running object containment job, if any (`objects/objcontain.rs`): a `Copy` struct, no heap.
    pub(crate) contain: objcontain::ObjContain,
    next_untyped: u64,
    next_frame: u64,
    /// SELF-HEAL: each scheduling context in a working copy and a guarded copy that must agree.
    scs: ScStore,
    next_sc: u64,
    /// task -> the scheduling context it runs on. FIXED CAPACITY (F29-LIMITS-1): a context is held by at most one task, so at most [`MAX_SCHED_CONTEXTS`] entries; an insert past it is refused and counted (`Limit::ScBindings`).
    sc_of: synthyrion_btab::BTab<u64, u64, { MAX_SCHED_CONTEXTS }>,
    // F6F7 task-row family: `passive` moved into the task's own sealed core record (taskrow.rs); no kernel table keeps it any more.
    clock: u64,
    // F6F7 task-row family: `stamps` moved into the task's own sealed core record (taskrow.rs); no kernel table keeps it any more.
    prio_clock: u64,
    /// SCHED-DOMAIN-1: once armed, tasks of more than one partition are not admitted while no partition schedule is installed.
    pub(crate) isolation_armed: bool,
    // F6F7 task-row family: `fresh_tasks` moved into the task's own sealed core record (taskrow.rs); no kernel table keeps it any more.
    /// Once set, the legacy heap creators (`spawn_weighted`, `spawn_authorized`, `create_notification`) create nothing: every task and notification
    /// is an object charged to an untyped region.
    sealed: bool,
    /// U-C: mapping records unlinked by frame-death work since the last revoke step took the count (charged to that step's budget, like `hv_take_scan_cost`).
    pub(crate) map_unlink_work: u64,
    /// B13 / F21 U1: the ASID control, the pools with their disjoint PCID ranges, and the assigned spaces (`asidobj.rs`).
    pub(crate) asid: crate::asidobj::AsidTable,
    /// F21 U4: the arch layer's cache-maintenance executor (`None` in the host model).
    /// F21 U4 + F24: the arch layer's executors (cache maintenance; the address-space switch run by a dispatch). `None` in the host model. ONE pointer in the kernel's state: the hooks live behind it.
    pub(crate) arch: Option<alloc::boxed::Box<crate::asidcs::ArchHooks>>,
    /// ASYNC-RING: the rings, by object id.
    pub(crate) rings: crate::bidx::BoundedIdx<u64>,
    /// ASYNC-RING: set by `ring_create` for the duration of its retype: the (owner task, ring memory base) the new ring is bound to.
    pub(crate) ring_bind_next: Option<(u64, u64)>,
}

impl KernelO {
    /// May `task` be dispatched now? `false` for a task whose scheduling context has no budget available at the kernel clock (the SPORADIC rule: time spent returns one
    /// period after it was spent, so in ANY `period` ticks the task runs at most `budget`), and for a PASSIVE task that runs on no
    /// context (it has no time of its own: a call must donate some). Every dispatch path asks this one function.
    pub(crate) fn sc_ok(&self, ram: &crate::objmem::ObjRam, task: u64, passive: bool) -> bool {
        match self.sc_of.get(&task) {
            // the task runs on a context: it needs budget. A context that does not READ (its record disagrees with its guarded copy) or whose refill queue is corrupt grants NONE: a
            // budget that cannot be trusted is not time, and a task must not run unthrottled until the scrubber repairs the record (containment removes the `sc_of` entry itself).
            // F10 per-core SchedControl: a context placed on a core runs only on that core
            Some(sid) => self.scs.get(ram, sid).is_some_and(|sc| sc.available(self.clock) > 0 && sc.core.is_none_or(|c| c == self.cur_core.unwrap_or(0))),
            None => !passive,
        }
    }

    /// Charge one dispatch to `task`'s scheduling context, if it has one: the tick is spent at the kernel clock and comes back one period later.
    pub(crate) fn sc_charge(&mut self, ram: &mut crate::objmem::ObjRam, task: u64) {
        let now = self.clock;
        if let Some(mut sc) = self.sc_of.get(&task).copied().and_then(|s| self.scs.get_mut(ram, &s)) {
            if let Some(mut q) = sc.queue() {
                if q.charge(now, 1) {
                    sc.set_queue(&q);
                    if let Some(c) = sc.consumed.checked_add(1) {
                        sc.consumed = c;
                    }
                }
            }
        }
    }

    fn count_descendants(&self, sp: &crate::space::Spaces, id: u64) -> usize {
        // F29 class B U-B2: a stackless walk (objtab.rs), not the `Vec` of pending nodes it replaced
        self.objs.count_live_descendants(sp, id)
    }
}

impl Kernel {
    // ═══════════════════════════════════════════ untyped memory and retype ═══════════════════════════════════════════

    /// **Carve a root untyped region** of `frames` contiguous frames out of the kernel's frame allocator and return the capability that
    /// owns it. This is the boot-time act: whoever holds the capability can retype the region and revoke what was made from it.
    /// `None` when `frames` is zero or the allocator has no such run. The frames are marked used in the allocator, so no other
    /// part of the kernel can be given them while the region lives.
    pub fn create_root_untyped(&mut self, frames: usize) -> Option<SealedCap> {
        if frames == 0 {
            return None;
        }
        // ROOT-HEADER-SELF-1: the root's own header frames are carved from the root's own memory, the first at construction; a region that cannot also hold a usable frame is refused
        if frames < 2 {
            return None;
        }
        let first = self.spaces.pmm.alloc_contiguous(frames)?.0;
        let top_model = FRAME_ARENA_BASE.saturating_add((first.saturating_add(frames).saturating_sub(1) as u64).saturating_mul(FRAME_SIZE));
        let pa = self.spaces.real_phys(top_model);
        if !self.hdr_back_frame(pa) {
            for f in first..first.saturating_add(frames) {
                let _ = self.spaces.pmm.free(synthyrion_pmm::Frame(f));
            }
            return None;
        }
        let root = Obj { parent: None, is_untyped: true, cnode: false, payload: Payload::None, first, frames, pad: 0, mark: 0, hdr: 1, hframe: pa, born: 0, dq: 0, first_child: 0, next: 0, prev: 0, revoking: false, dead: false, keeper_seen: false, destroy_queued: false, stranded: false, dq_gen: 0, rev_cursor: 0, rm_cursor: 0 };
        // the root's id names the slot its own header takes in that frame (HEAP-C unit 2a: an id carries its header's place); a sequence or a frame that does not fit the id refuses the region
        let filed = match self.o.objs.reserve(&self.spaces, pa).ok().and_then(|loc| self.hdr_untyped_id(loc).map(|id| (loc, id))) {
            Some((loc, id)) => self.o.objs.insert_at(&mut self.spaces, loc, id, &root).ok().map(|()| id),
            None => None,
        };
        let Some(id) = filed else {
            self.o.objs.release_frame(&mut self.spaces, pa);
            for f in first..first.saturating_add(frames) {
                let _ = self.spaces.pmm.free(synthyrion_pmm::Frame(f));
            }
            return None;
        };
        Some(self.cap_authority.mint(ObjKind::Memory, id, Rights::READ.union(Rights::WRITE).union(Rights::MAP).union(Rights::GRANT)))
    }

    /// **A root untyped with `object_frames` usable frames for at most `objects` objects** (HEADER-FRAMES-TOP-1): the physical region is `object_frames` plus the header frames the objects and the
    /// region's own header need ([`region_frames_for`] with `objects + 1`), so the region hands out exactly `object_frames` while the objects stay within `objects`. The cost function lives here, once.
    pub fn create_root_untyped_for(&mut self, object_frames: usize, objects: usize) -> Option<SealedCap> {
        self.create_root_untyped(region_frames_for(object_frames, objects.saturating_add(1)))
    }

    /// **DEVICE-FRAME-1 (seL4's device untyped): mark a DEVICE region at boot.** `frames` 4 KiB frames of a device's registers at physical `real_base` become a root untyped whose only product is
    /// plain frames (`retype` of anything else out of it is `Invalid`). Such a frame maps UNCACHED (Device memory in stage-2, memory type UC in EPT, PCD|PWT in NPT) and never executable; it is
    /// never zeroed, never a table, a CNode or a kernel object, and never charged as RAM: its model frames lie above the RAM arena, so the allocator holds none of them (a death frees nothing,
    /// scrubs nothing). A typed [`DeviceRegionError`]: object creation sealed (a boot-time act), an empty or oversized region, an unaligned one, one that overlaps RAM or another device region, or past [`MAX_DEVICE_REGIONS`].
    pub fn create_device_untyped(&mut self, real_base: u64, frames: usize) -> Result<SealedCap, DeviceRegionError> {
        if self.creation_sealed() {
            return Err(DeviceRegionError::Sealed);
        }
        if frames == 0 || frames > MAX_DEVICE_FRAMES {
            return Err(DeviceRegionError::Size);
        }
        if real_base % FRAME_SIZE != 0 {
            return Err(DeviceRegionError::Unaligned);
        }
        let Some(end) = (frames as u64).checked_mul(FRAME_SIZE).and_then(|b| real_base.checked_add(b)) else { return Err(DeviceRegionError::Unaligned) };
        let overlaps = |lo: u64, hi: u64| real_base < hi && lo < end;
        for &(_, base, n) in &self.spaces.mem_map {
            if overlaps(base, base.saturating_add(n.saturating_mul(FRAME_SIZE))) {
                return Err(DeviceRegionError::OverlapsRam);
            }
        }
        if self.spaces.mem_map.is_empty() && overlaps(FRAME_ARENA_BASE, FRAME_ARENA_BASE.saturating_add((self.spaces.pmm.total() as u64).saturating_mul(FRAME_SIZE))) {
            return Err(DeviceRegionError::OverlapsRam);
        }
        for &(_, base, n) in &self.spaces.dev_map {
            if overlaps(base, base.saturating_add(n.saturating_mul(FRAME_SIZE))) {
                return Err(DeviceRegionError::OverlapsDevice);
            }
        }
        // the kernel image / loader the boot reserved, and the ranges the hypervisor protects, are not device windows
        if self.spaces.reserved.iter().any(|&(rs, rl)| overlaps(rs, rs.saturating_add(rl))) {
            return Err(DeviceRegionError::Reserved);
        }
        if self.hv_overlaps_protected(real_base, end) {
            return Err(DeviceRegionError::Protected);
        }
        // the region count is bounded; plants_device_frame.py plants this check away
        if self.spaces.dev_map.len() >= MAX_DEVICE_REGIONS {
            return Err(DeviceRegionError::TooMany);
        }
        // one guard model frame between regions, so two regions never read as one
        let first = self.spaces.dev_map.last().map_or(crate::space::DEVICE_FIRST_FRAME, |l| l.0.saturating_add(l.2).saturating_add(1));
        self.spaces.dev_map.push((first, real_base, frames as u64));
        self.spaces.dev_lo = self.spaces.dev_lo.min(real_base);
        self.spaces.dev_hi = self.spaces.dev_hi.max(end);
        // DEVICE-HEADERS-ROOT-1: the headers of what is made from a device region live in the top frames of the lowest-id non-device root, ceil(frames / 15) of them reserved NOW (boot), so a region
        // that cannot be paid for is refused here, never at a retype. Nothing has changed yet when this refuses.
        let Some(root) = self.dev_header_root() else { return Err(DeviceRegionError::NoHeaderRoot) };
        let need = device_hdr_frames_for(frames);
        if self.o.objs.get(&self.spaces, &root).is_none_or(|r| r.free() < need) {
            return Err(DeviceRegionError::NoHeaderRoom);
        }
        let dev = Obj { parent: None, is_untyped: true, cnode: false, payload: Payload::None, first: first as usize, frames, pad: 0, mark: 0, hdr: 0, hframe: 0, born: 0, dq: 0, first_child: 0, next: 0, prev: 0, revoking: false, dead: false, keeper_seen: false, destroy_queued: false, stranded: false, dq_gen: 0, rev_cursor: 0, rm_cursor: 0 };
        let reserved = self.hdr_reserve(root, root).ok().and_then(|loc| self.hdr_untyped_id(loc).map(|id| (loc, id)));
        let Some(id) = reserved.and_then(|(loc, id)| self.o.objs.insert_at(&mut self.spaces, loc, id, &dev).ok().map(|()| id)) else {
            return Err(DeviceRegionError::NoHeaderRoom);
        };
        Ok(self.cap_authority.mint(ObjKind::Memory, id, Rights::READ.union(Rights::WRITE).union(Rights::MAP).union(Rights::GRANT)))
    }

    /// DEVICE-FRAME-1: is the frame object `cap` a frame of a device region (needs READ)?
    pub fn frame_is_device(&self, cap: &SealedCap) -> bool {
        self.retyped_frame_phys(cap).is_some_and(|m| self.spaces.is_device(m))
    }

    /// The one authority test of this file: authentic, right kind and rights, and the object still exists with the expected type.
    pub(crate) fn obj_cap(&self, cap: &SealedCap, need: Rights, want_untyped: bool) -> Result<u64, ObjError> {
        if !self.cap_verify(cap) || cap.kind() != ObjKind::Memory || !cap.allows(need) {
            return Err(ObjError::Denied);
        }
        match self.o.objs.get(&self.spaces, &cap.object()) {
            // The object is gone: deleting it withdrew every capability to it.
            None => Err(ObjError::Denied),
            Some(o) if o.dead => Err(ObjError::Denied),
            Some(o) if o.is_untyped == want_untyped => Ok(cap.object()),
            Some(_) => Err(ObjError::Invalid),
        }
    }

    /// **Retype**: make `count` objects of `kind` out of the untyped `ut` and return one capability for each. Needs WRITE on `ut`.
    /// The region's watermark rises by the frames used and never falls except through a completed revoke, so objects never overlap
    /// and never exceed the region.
    pub fn retype(&mut self, ut: &SealedCap, kind: RetypeKind, count: usize) -> Result<Vec<SealedCap>, ObjError> {
        let id = self.obj_cap(ut, Rights::WRITE, true)?;
        // These two name a target or a notification and so need the authority over it, which `retype` cannot see: only `retype_badged_endpoint` / `retype_signal_slot` make them.
        if matches!(kind, RetypeKind::BadgedEndpoint { .. } | RetypeKind::SignalSlot { .. } | RetypeKind::IoSpace | RetypeKind::Ept) {
            return Err(ObjError::Invalid);
        }
        let made = self.retype_in(id, kind, count)?;
        // PLANT (feature `plant_closing_frame_heap`, never shipped): a plain Frame retype leaves 64 B live on the kernel heap, which tests/heap_closing.rs (the Frame row, class Zero) must convict.
        #[cfg(feature = "plant_closing_frame_heap")]
        if matches!(kind, RetypeKind::Frame) {
            core::mem::forget(core::hint::black_box(alloc::boxed::Box::new([0u64; 8]))); // black_box: see lib.rs (TEST-OPT2-1)
        }
        // PLANT (feature `plant_closing_ring_heap`, never shipped): a Ring retype leaves 64 B live on the kernel heap, which the Ring row of tests/heap_closing.rs convicts by name.
        #[cfg(feature = "plant_closing_ring_heap")]
        if matches!(kind, RetypeKind::Ring { .. }) {
            core::mem::forget(core::hint::black_box(alloc::boxed::Box::new([0u64; 8]))); // black_box: see lib.rs (TEST-OPT2-1)
        }
        // RETYPE-RIGHTS-CEILING-1 (owner 2026-11-10): the capability of a retyped object never has more rights than the untyped capability it was made through. PLANT (feature `plant_retype_no_ceiling`): the kind's fixed rights are given whole.
        let ceiling = if cfg!(feature = "plant_retype_no_ceiling") { Rights::ALL } else { ut.rights() };
        Ok(made.iter().map(|m| self.cap_authority.mint(ObjKind::Memory, m.cid, m.rights.intersection(ceiling))).collect())
    }

    /// The body of `retype`, on an untyped named by its object id (the caller has already established the authority): the objects made, in order.
    pub(crate) fn retype_in(&mut self, id: u64, kind: RetypeKind, count: usize) -> Result<MadeList, ObjError> {
        self.retype_in_domain(id, kind, count, None)
    }

    /// [`Kernel::retype_in`] FOR A DOMAIN (TIME-PROT-1, u2d). For plain Frame objects and a domain that owns colours (once any domain is coloured), every frame whose colour the domain does not own is SKIPPED
    /// and charged to the region as padding (the same accounting the 2 MiB alignment padding uses: charged, never given away, never silently dropped). A region with too few frames of the domain's colours is
    /// `Exhausted` and nothing changes. `None`, or colouring off, is the plain retype.
    pub(crate) fn retype_in_domain(&mut self, id: u64, kind: RetypeKind, count: usize, domain: Option<u64>) -> Result<MadeList, ObjError> {
        // SELFHEAL-RETYPE-OVERLAP-1: `clean` is true only while the retype has the untyped marked `stranded` AND has written nothing the failure could leave behind (or has taken every write back): then the
        // mark is released here, in one write (best effort: a refused release leaves the mark for the verification). Every other failure leaves it set.
        self.retype_in_for_marked(id, kind, count, domain, true)
    }

    /// [`Kernel::retype_in_for`] for the slot retype (`cs_retype_core`), which keeps the untyped marked `stranded` on SUCCESS: the capabilities still have to be installed, and a refused install takes
    /// the made objects out again (`kill_object`), a ring edit that can itself be cut. It releases the mark with [`Kernel::strand_release`] once the capabilities are in; a cap-stage failure leaves it
    /// for the verification. `release_on_ok` false = that contract.
    pub(crate) fn retype_in_marked(&mut self, id: u64, kind: RetypeKind, count: usize) -> Result<MadeList, ObjError> {
        self.retype_in_for_marked(id, kind, count, None, false)
    }

    /// TEST ONLY: the retype WITHOUT the allocation-path drain of [`Self::retype_in_for_marked`] (DQ-DRIVER-1 would first destroy pending work, here the leaf the test just made of the parent): for the tests of what a
    /// STALE queue cursor does, whose premise is that the destruction work is still pending when a new object takes a freed header slot.
    #[cfg(test)]
    pub(crate) fn retype_in_without_drain(&mut self, id: u64, kind: RetypeKind, count: usize) -> Result<MadeList, ObjError> {
        let mut clean = false;
        self.retype_in_for(id, kind, count, None, &mut clean, false)
    }

    /// R3: take back the first `n` objects a failed retype made, YOUNGEST first (header unlinked and removed, a CNode unregistered: `rollback_cnode`), and say whether every step succeeded. A counted
    /// loop over the retype's own capacity (`MAX_RETYPE`, the size of `ids`), left at `n`: no iterator adaptor, so the WCET row is a literal-bounded loop, not three adaptor rows.
    fn undo_made(&mut self, ids: &[u64; MAX_RETYPE], n: usize) -> bool {
        let mut undone = true;
        for k in 0..MAX_RETYPE {
            if k >= n {
                break;
            }
            let Some(done) = ids.get(n.saturating_sub(1).saturating_sub(k)).copied() else { break };
            undone &= self.o.objs.unlink_child(&mut self.spaces, done);
            undone &= self.o.objs.remove(&mut self.spaces, &done).is_some();
            self.rollback_cnode(done, true);
        }
        undone
    }

    fn retype_in_for_marked(&mut self, id: u64, kind: RetypeKind, count: usize, domain: Option<u64>, release_on_ok: bool) -> Result<MadeList, ObjError> {
        // DQ-DRIVER-1 (the allocation-path driver): a creation that finds destruction work pending first runs ONE bounded drain step (at most TICK_DESTROY_UNITS units) BEFORE it allocates, so an image with no scrub tick
        // (boot_aarch32, boot_riscv64 use the microkernel and have none) still finishes the work a corruption left behind. Constant cost per call. Every creation path (retype, a CNode's table index) goes through here.
        // PLANT (feature `plant_alloc_drain_dropped`, tests only, never shipped): no drain here.
        #[cfg(not(feature = "plant_alloc_drain_dropped"))]
        if self.pending_destruction() > 0 {
            let _ = self.drain_few(); // POLISH-1: `drain(TICK_DESTROY_UNITS)` with the rounds that budget can use (cspace.rs `drain_few`)
        }
        let mut clean = false;
        let r = self.retype_in_for(id, kind, count, domain, &mut clean, release_on_ok);
        if r.is_err() && clean {
            self.strand_release(id);
        }
        r
    }

    /// Release the `stranded` mark of the untyped `id` (one record write; best effort: a refused write leaves the mark and the verification clears it).
    pub(crate) fn strand_release(&mut self, id: u64) {
        if self.o.objs.get(&self.spaces, &id).is_some_and(|o| o.is_stranded()) {
            if let Some(mut o) = self.o.objs.get_mut(&mut self.spaces, &id) {
                o.stranded = false;
            }
        }
    }

    fn retype_in_for(&mut self, id: u64, kind: RetypeKind, count: usize, domain: Option<u64>, clean: &mut bool, release_on_ok: bool) -> Result<MadeList, ObjError> {
        match self.o.objs.get(&self.spaces, &id) {
            None => return Err(ObjError::Denied),
            Some(o) if o.dead => return Err(ObjError::Denied),
            Some(o) if !o.is_untyped => return Err(ObjError::Invalid),
            Some(_) => {}
        }
        // CAPACITY-FROM-BOUNDS-1: this is the refusal BY NAME (`Invalid`) that makes the fixed lists below sufficient: no state has changed yet. PROBE (feature `probe_made_full`, tests only, never shipped): one
        // more is let through so tests/retype_made_cap.rs can reach the full-list refusal and prove its rollback.
        let max_count = if cfg!(feature = "probe_made_full") { MAX_RETYPE + 1 } else { MAX_RETYPE };
        if count == 0 || count > max_count {
            return Err(ObjError::Invalid);
        }
        // DEVICE-FRAME-1: a device region yields plain frames and nothing else (no table, CNode, task, VCPU or any kernel object, no sub-region, no large frame)
        let device_region = self.o.objs.get(&self.spaces, &id).is_some_and(|o| self.spaces.is_device(FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE))));
        if device_region && !matches!(kind, RetypeKind::Frame) {
            return Err(ObjError::Invalid);
        }
        let each = match kind {
            RetypeKind::Frame => 1usize,
            RetypeKind::Untyped { frames } if frames > 0 => frames,
            RetypeKind::Untyped { .. } => return Err(ObjError::Invalid),
            RetypeKind::CNode { bits } if (1..=super::cspace::CNODE_MAX_BITS).contains(&bits) => match super::cspace::cnode_frames(bits) {
                Some(f) => f,
                None => return Err(ObjError::Invalid),
            },
            RetypeKind::CNode { .. } => return Err(ObjError::Invalid),
            RetypeKind::Task => crate::TASK_OBJECT_FRAMES,
            RetypeKind::Notification => 1usize,
            RetypeKind::Frame2M => (synthyrion_vmm::bigpage::PageSize::M2.bytes() / FRAME_SIZE) as usize,
            RetypeKind::Frame1G => (synthyrion_vmm::bigpage::PageSize::G1.bytes() / FRAME_SIZE) as usize,
            // a pool is made by `asid_pool_make` (which holds the control and picks the PCID range), never by a bare retype: two pools from bare retypes would share PCIDs
            RetypeKind::AsidPool { pcids } if (1..synthyrion_vmm::asid::PCID_COUNT as u16).contains(&pcids) && self.o.asid.make_next.is_some() && count == 1 => 1usize,
            RetypeKind::AsidPool { .. } => return Err(ObjError::Invalid),
            RetypeKind::AsidControl if (self.o.asid.control().is_none() || cfg!(feature = "plant_asid_control_twice")) && count == 1 => crate::asidobj::ASID_CONTROL_FRAMES,
            RetypeKind::AsidControl => return Err(ObjError::Invalid),
            // F10 SchedControl (2026-10-29): `{0, 0}` is an UNCONFIGURED context (it grants no time until `configure_sched_context`, which needs the schedule authority, seL4's
            // SchedControl). A configured budget at retype is the boot path only: once object creation is sealed it is refused, because a retype shows no authority over CPU time.
            RetypeKind::SchedContext { budget: 0, period: 0 } => 1usize,
            RetypeKind::SchedContext { .. } if self.creation_sealed() => return Err(ObjError::Denied),
            RetypeKind::SchedContext { budget, period } if budget > 0 && period > 0 && budget <= period => 1usize,
            RetypeKind::SchedContext { .. } => return Err(ObjError::Invalid),
            RetypeKind::BadgedEndpoint { badge, .. } | RetypeKind::SignalSlot { badge, .. } if badge != 0 && count == 1 => 1usize,
            RetypeKind::BadgedEndpoint { .. } | RetypeKind::SignalSlot { .. } => return Err(ObjError::Invalid),
            RetypeKind::Ring { sq_bits, cq_bits } if synthyrion_ring::Ring::new(sq_bits, cq_bits).is_ok() => 1usize,
            RetypeKind::Ring { .. } => return Err(ObjError::Invalid),
            RetypeKind::Vcpu { .. } | RetypeKind::RvVcpu => 1usize,
            RetypeKind::EptTable => 1usize,
            // HEAP-1: the root table and the device words are in the frames it is charged (`iospace/record.rs`)
            RetypeKind::IoSpace if count == 1 => crate::IOSPACE_FRAMES,
            RetypeKind::IoSpace => return Err(ObjError::Invalid),
            RetypeKind::Ept if count == 1 => 1usize,
            RetypeKind::Ept => return Err(ObjError::Invalid),
        };
        let (first, mark, frames, revoking, hdr, stranded) = match self.o.objs.get(&self.spaces, &id) {
            Some(o) => (o.first, o.mark, o.frames, o.revoking, o.hdr, o.stranded),
            None => return Err(ObjError::Denied),
        };
        // F23 U5: a frame of this region that a deleted object left behind may still be cached by another core until the shootdown completes: the region waits, as it waits for a revoke
        // OBJ-CONTAIN-2B-1 rule 2: also refused while a containment job holds the region (its cursor, or the parent whose ring it is rebuilding): resubmit when the job is done
        if revoking || self.spaces.holds_region(first, frames) || self.obj_contain_holds(id) {
            return Err(ObjError::Revoking);
        }
        // SELFHEAL-RETYPE-OVERLAP-1 (coordinator ruling 2026-11-26, Option A): the region must TILE before anything is placed on it: its youngest child ends exactly at `first + mark` (no child: mark is 0)
        // and `mark + hdr <= frames`. A retype the object memory refused part-way can leave a child filed and linked with the watermark behind it; a retype on that stale watermark would place its
        // object over a frame that child already owns (a frame handed out twice). O(1): the youngest child is two header reads from the parent. Refused as `Revoking` (`st::WOULD_BLOCK`, resubmit): the
        // object scrub verifies this parent's ring and repairs the watermark (`objcontain.rs`, `verify_done`), asked here to do it now. No write path is added to retype. PLANT (feature
        // `plant_retype_skips_tiling_guard`): no guard.
        if !cfg!(feature = "plant_retype_skips_tiling_guard") && (stranded || !self.region_tiled(id, first, mark, frames, hdr)) {
            let _ = self.obj_verify_start(id, false);
            return Err(ObjError::Revoking);
        }
        // B13: a large frame is NATURALLY aligned. The padding before each object is decided by `synthyrion_vmm::bigpage::retype_base` and CHARGED to the region
        // (never given away, never silently dropped); a region too small for padding + objects is `Exhausted` and nothing changes.
        let big = match kind {
            RetypeKind::Frame2M => Some(synthyrion_vmm::bigpage::PageSize::M2),
            RetypeKind::Frame1G => Some(synthyrion_vmm::bigpage::PageSize::G1),
            _ => None,
        };
        // `count` was checked against MAX_RETYPE above (refused by name, `Invalid`, before any state changed), so the pads fit the fixed array: CAPACITY-FROM-BOUNDS-1.
        let mut pads = [0usize; MAX_RETYPE + 1]; // +1 only so the probe feature has a pad for its extra object; `count` never exceeds MAX_RETYPE in a shipped build
        let colour_dom = if matches!(kind, RetypeKind::Frame) && !cfg!(feature = "plant_colour_retype_unfiltered") { domain.filter(|_| self.colours_active()) } else { None };
        let need = match big {
            None if colour_dom.is_some() => {
                let dom = colour_dom.unwrap_or(0);
                let end = first.saturating_add(frames.saturating_sub(hdr));
                let mut cursor = first.saturating_add(mark);
                let mut total = 0usize;
                for pad in pads.iter_mut().take(count) {
                    let mut skipped = 0usize;
                    loop {
                        if cursor >= end {
                            return Err(ObjError::Exhausted);
                        }
                        if self.colour_allows_domain(dom, FRAME_ARENA_BASE.saturating_add((cursor as u64).saturating_mul(FRAME_SIZE))) {
                            break;
                        }
                        cursor += 1;
                        skipped += 1;
                    }
                    *pad = skipped;
                    cursor += 1;
                    // PLANT (`plant_colour_charge_dropped`): the skipped frames are not charged, so the region's watermark lags its children and the tiling breaks.
                    total = total.saturating_add(if cfg!(feature = "plant_colour_charge_dropped") { 0 } else { skipped }).saturating_add(1);
                }
                total
            }
            Some(size) => {
                let region_base = FRAME_ARENA_BASE.saturating_add((first as u64).saturating_mul(FRAME_SIZE));
                let region_bytes = (frames.saturating_sub(hdr) as u64).saturating_mul(FRAME_SIZE);
                let mut used = (mark as u64).saturating_mul(FRAME_SIZE);
                for pad in pads.iter_mut().take(count) {
                    let (obj_phys, watermark) = synthyrion_vmm::bigpage::retype_base(region_base, region_bytes, used, size).map_err(|_| ObjError::Exhausted)?;
                    *pad = (obj_phys.saturating_sub(region_base.saturating_add(used)) / FRAME_SIZE) as usize;
                    used = watermark;
                }
                #[cfg(not(feature = "plant_big_pad_uncharged"))]
                let charged = (used / FRAME_SIZE) as usize - mark;
                #[cfg(feature = "plant_big_pad_uncharged")]
                let charged = each.checked_mul(count).ok_or(ObjError::Invalid)?; // the plant: the padding is not charged to the region
                charged
            }
            None => each.checked_mul(count).ok_or(ObjError::Invalid)?,
        };
        // HEADER-FRAMES-TOP-1: the new headers need slots in the carrier's current header frame, and further header frames carved from the top of the carrier when that frame fills. All of it is
        // checked BEFORE anything changes (an Exhausted retype creates nothing).
        let hdr_new = self.hdr_frames_needed(id, count);
        // a device region's headers are carved from its header root (DEVICE-HEADERS-ROOT-1), not from the device's own frames: only the objects' frames are charged to the region itself
        let space = self.hdr_space_of(id);
        let hdr_here = if space == Some(id) { hdr_new } else { 0 };
        if frames.saturating_sub(mark).saturating_sub(if cfg!(feature = "plant_hdr_free_ignored") { 0 } else { hdr }) < need.saturating_add(hdr_here) {
            return Err(ObjError::Exhausted);
        }
        if let Some(root) = space {
            #[cfg(not(feature = "plant_device_root_full_ignored"))]
            if root != id && self.o.objs.get(&self.spaces, &root).is_none_or(|r| r.free() < hdr_new) {
                return Err(ObjError::Exhausted);
            }
        }
        // TASK-RETYPE-BOUND-1 (coordinator 2026-11-10): the task table's own bound holds for the retype path too, ALL OR NOTHING: a count that would take the table past `MAX_TASKS` is refused whole
        // (`Exhausted`, counted `Limit::Tasks`), before anything is made, so no id is consumed and the untyped region's watermark does not move. PLANT (feature `plant_retype_task_unbounded`): no guard.
        #[cfg(not(feature = "plant_retype_task_unbounded"))]
        if matches!(kind, RetypeKind::Task) && self.tasks.len().saturating_add(count) > self.tasks.cap() {
            self.lim.refused(crate::Limit::Tasks);
            return Err(ObjError::Exhausted);
        }
        if matches!(kind, RetypeKind::SchedContext { .. }) && self.o.scs.len().saturating_add(count) > MAX_SCHED_CONTEXTS {
            return Err(ObjError::Exhausted);
        }
        if matches!(kind, RetypeKind::Vcpu { .. } | RetypeKind::RvVcpu) && self.hv_vcpu_count().saturating_add(count) > crate::MAX_VCPUS {
            return Err(ObjError::Exhausted);
        }
        if matches!(kind, RetypeKind::BadgedEndpoint { .. }) && self.badged_endpoint_count() >= crate::MAX_BADGED_ENDPOINTS {
            self.lim.refused(crate::Limit::BadgedEndpoints);
            return Err(ObjError::Exhausted);
        }
        if matches!(kind, RetypeKind::SignalSlot { .. }) && self.signal_slot_count() >= crate::MAX_SIGNAL_SLOTS {
            return Err(ObjError::Exhausted);
        }
        if matches!(kind, RetypeKind::CNode { .. }) {
            self.cnode_room(count)?;
        }
        if matches!(kind, RetypeKind::Notification) && !self.notif_room(count) {
            return Err(ObjError::Exhausted);
        }
        if matches!(kind, RetypeKind::IoSpace) && self.iospace_count() >= crate::MAX_IOSPACES {
            return Err(ObjError::Exhausted);
        }
        if matches!(kind, RetypeKind::Ept) && self.hv_ept_count() >= crate::MAX_EPTS {
            return Err(ObjError::Exhausted);
        }
        // HEAP-C unit 2a: an id carries a 32-bit creation sequence; a retype that would pass it is refused before anything changes (never a truncated id)
        if self.o.next_frame.max(self.o.next_untyped).saturating_add(count as u64) > crate::objstore::HDR_SEQ_MAX {
            return Err(ObjError::Exhausted);
        }
        // SELFHEAL-RETYPE-OVERLAP-1: the untyped is marked `stranded` BEFORE the first header is written, in its own record: a retype the object memory refuses part-way cannot write a mark then (that is the
        // fault), so the mark is already there. A refused mark is a clean refusal (nothing was made). The retype's last write clears it together with the watermark; every other exit leaves it for the verification.
        if !self.strand_begin(id) {
            return Err(ObjError::Exhausted);
        }
        *clean = true;
        let hdr_space = self.hdr_space_of(id).unwrap_or(id);
        let mut start = first.saturating_add(mark);
        let mut caps = MadeList::new();
        let mut new_ids = [0u64; MAX_RETYPE];
        let mut new_n = 0usize;
        for pad in pads.iter().copied().take(count) {
            start = start.saturating_add(pad);
            let mut payload = Payload::None;
            // the slot the new header takes is reserved FIRST: the object's id names it (HEAP-C unit 2a). Nothing is written until `insert_at` below; a refusal here (the room was checked
            // above, so only the object memory failing) takes back what this call made, as a refused filing does.
            let hloc = match self.hdr_reserve(hdr_space, id) {
                Ok(l) => l,
                Err(_) => {
                    *clean = self.undo_made(&new_ids, new_n); // CNODE-HDR-1 (b)
                    return Err(ObjError::Exhausted);
                }
            };
            let (cid, is_untyped, rights) = match kind {
                RetypeKind::Task => {
                    // HEAP-1 1b-2: the core, scalar and call pieces of the task row live in the object's first frame (`taskframe.rs`), not on the kernel heap
                    let Some(frame) = (start as u64).checked_mul(FRAME_SIZE).and_then(|o| FRAME_ARENA_BASE.checked_add(o)) else { return Err(ObjError::Invalid) };
                    let pa = self.spaces.real_phys(frame);
                    // PLANT (feature `plant_task_retype_heap_row`): the retype path makes a HEAP row
                    #[cfg(feature = "plant_task_retype_heap_row")]
                    let tid = self.spawn_task_inner(1);
                    #[cfg(not(feature = "plant_task_retype_heap_row"))]
                    let Some(tid) = self.spawn_task_in_frame(1, pa) else { return Err(ObjError::Exhausted) };
                    if let Some(tk) = self.tasks.get_mut(&tid) {
                        tk.update_core(&mut self.spaces.obj_ram, |p| p.requires_sandbox = true);
                        tk.update_core(&mut self.spaces.obj_ram, |p| p.awaiting_placement = true);
                        tk.update_core(&mut self.spaces.obj_ram, |p| p.aspace_root = 0);
                        tk.update_core(&mut self.spaces.obj_ram, |p| p.fresh = true);
                    }
                    payload = Payload::Task(tid);
                    self.o.next_frame = self.o.next_frame.saturating_add(1);
                    (self.hdr_frame_id(hloc), false, Rights::READ.union(Rights::WRITE))
                }
                RetypeKind::SchedContext { budget, period } => {
                    self.o.next_sc = self.o.next_sc.saturating_add(1);
                    let sid = SCHED_CONTEXT_BASE | self.o.next_sc;
                    // its state lives in the frame it was charged (F6/F7-h, as a notification's does): the record's 32 words start at that frame. The count was checked against
                    // MAX_SCHED_CONTEXTS above; a refusal is still reported, never ignored (`Overlap`: that frame already holds another record, or is the table's own).
                    let Some(frame) = (start as u64).checked_mul(FRAME_SIZE).and_then(|o| FRAME_ARENA_BASE.checked_add(o)) else { return Err(ObjError::Invalid) };
                    let pa = self.spaces.real_phys(frame);
                    match self.o.scs.insert_at(&mut self.spaces.obj_ram, sid, Sc::full(budget, period, self.o.clock), pa, None) {
                        Ok(()) => {}
                        Err(crate::chainstore::PlaceErr::Full) => return Err(ObjError::Exhausted),
                        Err(crate::chainstore::PlaceErr::Overlap) | Err(crate::chainstore::PlaceErr::Damaged) => return Err(ObjError::Invalid),
                    }
                    payload = Payload::SchedContext(sid);
                    self.o.next_frame = self.o.next_frame.saturating_add(1);
                    (self.hdr_frame_id(hloc), false, Rights::READ.union(Rights::WRITE))
                }
                RetypeKind::Vcpu { backend } => {
                    // its whole record lives in the frame it was charged (HEAP-1, `vcpu/record.rs`), as a notification's does
                    let Some(frame) = (start as u64).checked_mul(FRAME_SIZE).and_then(|o| FRAME_ARENA_BASE.checked_add(o)) else { return Err(ObjError::Invalid) };
                    let Some(vid) = self.hv_new_vcpu(backend, frame) else { return Err(ObjError::Exhausted) };
                    payload = Payload::Vcpu(vid);
                    self.o.next_frame = self.o.next_frame.saturating_add(1);
                    (self.hdr_frame_id(hloc), false, Rights::READ.union(Rights::WRITE))
                }
                RetypeKind::RvVcpu => {
                    // its whole record lives in the frame it was charged (F28d unit RV, `vcpu/rv_record.rs`), as an x86 VCPU's does
                    let Some(frame) = (start as u64).checked_mul(FRAME_SIZE).and_then(|o| FRAME_ARENA_BASE.checked_add(o)) else { return Err(ObjError::Invalid) };
                    let Some(vid) = self.hv_new_rvcpu(frame) else { return Err(ObjError::Exhausted) };
                    payload = Payload::Vcpu(vid);
                    self.o.next_frame = self.o.next_frame.saturating_add(1);
                    (self.hdr_frame_id(hloc), false, Rights::READ.union(Rights::WRITE))
                }
                RetypeKind::EptTable => {
                    let Some(frame) = (start as u64).checked_mul(FRAME_SIZE).and_then(|o| FRAME_ARENA_BASE.checked_add(o)) else { return Err(ObjError::Invalid) };
                    let Some(tid) = self.hv_new_table(frame) else { return Err(ObjError::Exhausted) };
                    payload = Payload::EptTable(tid);
                    self.o.next_frame = self.o.next_frame.saturating_add(1);
                    (self.hdr_frame_id(hloc), false, Rights::READ.union(Rights::WRITE).union(Rights::MAP))
                }
                RetypeKind::BadgedEndpoint { target, badge } => {
                    // its two words live in the frame it was charged (HEAP-1 unit 3, as a scheduling context's record does)
                    let Some(frame) = (start as u64).checked_mul(FRAME_SIZE).and_then(|o| FRAME_ARENA_BASE.checked_add(o)) else { return Err(ObjError::Invalid) };
                    let pa = self.spaces.real_phys(frame);
                    let Some(o) = self.badged_insert_charged(target, badge, pa) else { return Err(ObjError::Invalid) };
                    payload = Payload::Endpoint(o);
                    self.o.next_frame = self.o.next_frame.saturating_add(1);
                    (self.hdr_frame_id(hloc), false, Rights::READ.union(Rights::WRITE))
                }
                RetypeKind::IoSpace => {
                    let Some(frame) = (start as u64).checked_mul(FRAME_SIZE).and_then(|o| FRAME_ARENA_BASE.checked_add(o)) else { return Err(ObjError::Invalid) };
                    let Ok(sid) = self.io_create_core_at(Some(frame)) else { return Err(ObjError::Invalid) };
                    payload = Payload::IoSpace(sid);
                    self.o.next_frame = self.o.next_frame.saturating_add(1);
                    (self.hdr_frame_id(hloc), false, Rights::READ.union(Rights::WRITE).union(Rights::MAP))
                }
                RetypeKind::Ept => {
                    // its root table is the frame it was charged (HEAP-1 E1, `vcpu/ept_tables.rs`)
                    let Some(frame) = (start as u64).checked_mul(FRAME_SIZE).and_then(|o| FRAME_ARENA_BASE.checked_add(o)) else { return Err(ObjError::Invalid) };
                    let Some(eid) = self.hv_new_ept(frame, false) else { return Err(ObjError::Exhausted) };
                    payload = Payload::Ept(eid);
                    self.o.next_frame = self.o.next_frame.saturating_add(1);
                    (self.hdr_frame_id(hloc), false, Rights::READ.union(Rights::WRITE).union(Rights::MAP).union(Rights::GRANT))
                }
                RetypeKind::SignalSlot { notification, badge } => {
                    // its two words live in the frame it was charged (HEAP-1 unit 3b)
                    let Some(frame) = (start as u64).checked_mul(FRAME_SIZE).and_then(|o| FRAME_ARENA_BASE.checked_add(o)) else { return Err(ObjError::Invalid) };
                    let pa = self.spaces.real_phys(frame);
                    let Some(s) = self.signal_insert_charged(notification, badge, pa) else { return Err(ObjError::Invalid) };
                    payload = Payload::SignalSlot(s);
                    self.o.next_frame = self.o.next_frame.saturating_add(1);
                    (self.hdr_frame_id(hloc), false, Rights::READ.union(Rights::WRITE))
                }
                RetypeKind::Notification => {
                    // its state lives in the frame it was charged (F6/F7-g)
                    let Some(frame) = (start as u64).checked_mul(FRAME_SIZE).and_then(|o| FRAME_ARENA_BASE.checked_add(o)) else { return Err(ObjError::Invalid) };
                    let n = self.create_notification_inner(frame);
                    payload = Payload::Notification(n);
                    self.o.next_frame = self.o.next_frame.saturating_add(1);
                    (self.hdr_frame_id(hloc), false, Rights::READ.union(Rights::WRITE))
                }
                RetypeKind::Frame => {
                    self.o.next_frame = self.o.next_frame.saturating_add(1);
                    (self.hdr_frame_id(hloc), false, Rights::READ.union(Rights::WRITE).union(Rights::MAP))
                }
                RetypeKind::Frame2M | RetypeKind::Frame1G => {
                    if let Some(size) = big {
                        payload = Payload::BigFrame(size);
                    }
                    self.o.next_frame = self.o.next_frame.saturating_add(1);
                    (self.hdr_frame_id(hloc), false, Rights::READ.union(Rights::WRITE).union(Rights::MAP))
                }
                RetypeKind::AsidPool { pcids } => {
                    payload = Payload::AsidPool;
                    let Some(base) = self.o.asid.make_next.take() else { return Err(ObjError::Invalid) };
                    self.o.next_frame = self.o.next_frame.saturating_add(1);
                    // plant_asid_pool_shares_id: the pool takes the id of the object made before it, the control (the id-range class of objid_ranges). Since HEAP-C unit 2a an id names
                    // its header's slot, so the header table refuses the shared id and the pool is not made.
                    let cid = if cfg!(feature = "plant_asid_pool_shares_id") { self.o.asid.control().unwrap_or(0) } else { self.hdr_frame_id(hloc) };
                    self.o.asid.add_pool(&mut self.spaces.obj_ram, cid, base, pcids);
                    (cid, false, Rights::READ.union(Rights::WRITE))
                }
                RetypeKind::AsidControl => {
                    payload = Payload::AsidControl;
                    // its pool, space and invalidation tables are words in the ASID_CONTROL_FRAMES frames it was charged (F28d, `asidobj.rs`)
                    let Some(frame) = (start as u64).checked_mul(FRAME_SIZE).and_then(|o| FRAME_ARENA_BASE.checked_add(o)) else { return Err(ObjError::Invalid) };
                    let pa = self.spaces.real_phys(frame);
                    self.o.next_frame = self.o.next_frame.saturating_add(1);
                    let cid = self.hdr_frame_id(hloc);
                    let _ = self.o.asid.set_control(cid, pa);
                    (cid, false, Rights::READ.union(Rights::WRITE))
                }
                RetypeKind::Ring { sq_bits, cq_bits } => {
                    let Ok(ring) = synthyrion_ring::Ring::new(sq_bits, cq_bits) else { return Err(ObjError::Invalid) };
                    // its state lives in the frame it was charged (F6F7 Ring unit); the kernel keeps the index entry only
                    let Some(frame) = (start as u64).checked_mul(FRAME_SIZE).and_then(|o| FRAME_ARENA_BASE.checked_add(o)) else { return Err(ObjError::Invalid) };
                    if !self.ring_room() {
                        return Err(ObjError::Exhausted);
                    }
                    let (owner, base) = match self.o.ring_bind_next.take() {
                        Some((t, b)) => (Some(t), b),
                        None => (None, 0),
                    };
                    if !self.ring_state_write(frame, owner, base, &ring) {
                        return Err(ObjError::Invalid);
                    }
                    payload = Payload::Ring;
                    self.o.next_frame = self.o.next_frame.saturating_add(1);
                    let cid = self.hdr_frame_id(hloc);
                    self.o.rings.insert(cid, frame);
                    (cid, false, Rights::READ.union(Rights::WRITE))
                }
                RetypeKind::CNode { bits } => {
                    // the capability records of this CNode live in the first frames it was charged
                    let records_pa = match (start as u64).checked_mul(FRAME_SIZE).and_then(|o| FRAME_ARENA_BASE.checked_add(o)) {
                        Some(frame) => self.spaces.real_phys(frame),
                        None => return Err(ObjError::Invalid),
                    };
                    let Some(id) = self.new_cnode(bits, records_pa) else { return Err(ObjError::Invalid) };
                    (id, false, Rights::READ.union(Rights::WRITE))
                }
                RetypeKind::Untyped { .. } => {
                    (self.hdr_untyped_id(hloc).unwrap_or(0), true, Rights::READ.union(Rights::WRITE).union(Rights::MAP).union(Rights::GRANT))
                }
            };
            let new_obj = Obj { parent: None, is_untyped, cnode: matches!(kind, RetypeKind::CNode { .. }), payload, first: start, frames: each, pad, mark: 0, hdr: 0, hframe: 0, born: 0, dq: 0, first_child: 0, next: 0, prev: 0, revoking: false, dead: false, keeper_seen: false, destroy_queued: false, stranded: false, dq_gen: 0, rev_cursor: 0, rm_cursor: 0 };
            // filed with no parent word: linking it under `id` (the ring) sets the parent word. An id that could not be formed (0) or does not name the reserved slot is refused here.
            *clean = false; // the first header write: from here a failure is clean only if every write is taken back
            let filed = self.o.objs.insert_at(&mut self.spaces, hloc, cid, &new_obj);
            let linked = filed.is_ok() && self.o.objs.append_child(&mut self.spaces, id, cid);
            if filed.is_err() || !linked {
                // ALL OR NOTHING for the headers: a refused write (the object memory failed part-way) takes back this object's header (filed but not linked would look like a ROOT) and every header this call
                // made before it, youngest first. CNODE-HDR-1 (b): a CNode this call registered is unregistered too (`rollback_cnode`: its header in its frames, its table entry, its index), so a refused
                // retype leaves nothing behind (HEADER-PLACEMENT-1). The state of the other kinds that lives outside the table (a ring, a scheduling context) is still the platform fault's to clean up (the scrubber).
                let mut undone = true;
                if filed.is_ok() {
                    undone &= self.o.objs.remove(&mut self.spaces, &cid).is_some();
                }
                self.rollback_cnode(cid, filed.is_ok());
                undone &= self.undo_made(&new_ids, new_n);
                *clean = undone;
                return Err(ObjError::Exhausted);
            }
            let (kind_out, object_out) = match payload {
                Payload::Task(tid) => (ObjKind::Task, tid),
                Payload::Notification(n) => (ObjKind::Notification, n),
                Payload::SchedContext(sid) => (ObjKind::Task, sid),
                Payload::Endpoint(o) => (ObjKind::Endpoint, o),
                Payload::SignalSlot(s) => (ObjKind::Notification, s),
                Payload::IoSpace(s) => (ObjKind::Device, s),
                Payload::Ept(e) => (ObjKind::Memory, e),
                // F22a via `cs_retype` (the gate): the capability that lands in the slot IS the VCPU capability (kind Task), not an object capability that must be converted; the kernel API `retype`
                // mints the object capability from `cid` and is unaffected.
                Payload::Vcpu(vid) => (ObjKind::Task, vid),
                Payload::None | Payload::BigFrame(_) | Payload::AsidPool | Payload::AsidControl | Payload::Ring | Payload::EptTable(_) => (ObjKind::Memory, cid),
            };
            // MAX_RETYPE objects at most (count <= MAX_RETYPE was checked before anything was written), so the record and the push always fit. A full list is still refused BY NAME (`Invalid`), never truncated:
            // every object this call made, this one included (it is filed and linked), is taken back first, as at the refused filing above.
            let recorded = match new_ids.get_mut(new_n) {
                Some(slot) => {
                    *slot = cid;
                    new_n += 1;
                    true
                }
                None => false,
            };
            let pushed = caps.push(Made { cid, rights, kind: kind_out, object: object_out });
            // CAP-REUSE-1: a Memory object reserves its epoch slot HERE, in the creating call, before the retype returns; a table that cannot give it refuses the retype, taking this object and the ones before it
            // back (counted `Limit::EpochSlots`).
            let reserved = kind_out != ObjKind::Memory || self.cap_authority.reserve_object(ObjKind::Memory, object_out);
            if !reserved {
                self.lim.refused(Limit::EpochSlots);
            }
            if !recorded || !pushed || !reserved {
                let mut undone = true;
                // PLANT (feature `plant_made_full_no_rollback`, tests only, never shipped): the refusal leaves every object this call made in place; tests/retype_made_cap.rs convicts it.
                let keep = cfg!(feature = "plant_made_full_no_rollback");
                undone &= self.undo_made(&new_ids, if keep { 0 } else { new_n });
                if (!recorded || !reserved) && !keep {
                    undone &= self.o.objs.unlink_child(&mut self.spaces, cid);
                    undone &= self.o.objs.remove(&mut self.spaces, &cid).is_some();
                    self.rollback_cnode(cid, true);
                }
                *clean = undone;
                return Err(if reserved { ObjError::Invalid } else { ObjError::Exhausted });
            }
            start = start.saturating_add(each);
        }
        if let Some(mut o) = self.o.objs.get_mut(&mut self.spaces, &id) {
            o.mark = o.mark.saturating_add(need);
            if release_on_ok {
                o.stranded = false;
            }
        }
        Ok(caps)
    }

    /// SELFHEAL-RETYPE-OVERLAP-1: mark the untyped `id` as being written (the flag `stranded`, in its own integrity-covered record) BEFORE a retype writes its first header. A retype refused part-way can
    /// leave a header that names `id` as parent but is not in its ring (the undo of a cut link edit can be refused too; the tiling guard cannot see it: the ring and the watermark agree). Because the mark
    /// is already there, the refusal needs no write. `false` (nothing marked) when the record does not take the write.
    fn strand_begin(&mut self, id: u64) -> bool {
        // PLANT (feature `plant_strand_mark_skipped`): the mark is never set
        if cfg!(feature = "plant_strand_mark_skipped") {
            return true;
        }
        if let Some(mut o) = self.o.objs.get_mut(&mut self.spaces, &id) {
            o.stranded = true;
        }
        // a refused write is counted, not reported: read the record back
        self.o.objs.get(&self.spaces, &id).is_some_and(|o| o.stranded)
    }

    /// **THE TILING GUARD OF A RETYPE** (SELFHEAL-RETYPE-OVERLAP-1): whether the untyped `id` (its `first`, `mark`, `frames`, `hdr` read by the caller) tiles: the youngest child ends exactly at
    /// `first + mark` (no child: the watermark is 0) and the watermark plus the header frames fit the region. O(1): `last_child` is the oldest child's `prev`, two header reads, and one read of the youngest.
    pub(crate) fn region_tiled(&self, id: u64, first: usize, mark: usize, frames: usize, hdr: usize) -> bool {
        if mark.saturating_add(hdr) > frames {
            return false;
        }
        let end = match self.o.objs.last_child(&self.spaces, &id) {
            Some(c) => {
                // the youngest is the oldest child's `prev`: that word can be STALE (a ring edit cut after the new child's own words, before the oldest's `prev` was moved), naming an older child that
                // still looks like the end. The ring must CLOSE at it: the youngest's `next` is the oldest (O(1), one more header read), else the ring is damaged and the region does not tile.
                let (Some(cv), Some(pv)) = (self.o.objs.view_of(&self.spaces, c), self.o.objs.view_of(&self.spaces, id)) else { return false };
                if cv.next != pv.first_child {
                    return false;
                }
                match self.o.objs.get(&self.spaces, &c) {
                    Some(c) => c.first.saturating_add(c.frames),
                    None => return false,
                }
            }
            None => first,
        };
        end == first.saturating_add(mark)
    }

    /// The REAL physical address of a retyped frame (needs READ): the model address `retyped_frame_phys` names, mapped through the regions the kernel was built over (identity for the default arena).
    pub fn frame_real_phys(&self, cap: &SealedCap) -> Option<u64> {
        self.retyped_frame_phys(cap).map(|m| self.spaces.real_phys_dev(m))
    }

    /// The physical address of a retyped frame (needs READ). `None` for anything that is not a live frame capability.
    pub fn retyped_frame_phys(&self, cap: &SealedCap) -> Option<u64> {
        let id = self.obj_cap(cap, Rights::READ, false).ok()?;
        let o = self.o.objs.get(&self.spaces, &id)?;
        if o.cnode || o.payload != Payload::None {
            return None;
        }
        Some(FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE)))
    }

    /// Write one word into a retyped frame (needs WRITE). `false` on a refusal.
    pub fn retyped_frame_write(&mut self, cap: &SealedCap, word: u64) -> bool {
        match self.obj_cap(cap, Rights::WRITE, false) {
            Ok(id) if !self.frame_id_frozen(id) => {}
            _ => return false,
        }
        match self.retyped_frame_phys(cap) {
            Some(p) => self.spaces.frame_tab.word_set(p, word),
            None => false,
        }
    }

    /// Read the word of a retyped frame (needs READ): `0` when nothing was written since the frame was last scrubbed.
    pub fn retyped_frame_read(&self, cap: &SealedCap) -> Option<u64> {
        let p = self.retyped_frame_phys(cap)?;
        Some(self.spaces.frame_tab.word_get(p))
    }

    /// Frames still free in an untyped (needs READ).
    pub fn untyped_free_frames(&self, cap: &SealedCap) -> Option<usize> {
        let id = self.obj_cap(cap, Rights::READ, true).ok()?;
        let o = self.o.objs.get(&self.spaces, &id)?;
        Some(o.free())
    }

    /// The header frames an untyped currently holds (the frames its children's headers live in), and its watermark in frames (needs READ). A diagnostic of the reclaim accounting: `free = frames - header - mark`.
    pub fn untyped_header_and_mark(&self, cap: &SealedCap) -> Option<(usize, usize)> {
        let id = self.obj_cap(cap, Rights::READ, true).ok()?;
        let o = self.o.objs.get(&self.spaces, &id)?;
        Some((o.hdr, o.mark))
    }

    /// How many objects (at any depth) were made from an untyped and are alive (needs READ).
    pub fn untyped_descendants(&self, cap: &SealedCap) -> Option<usize> {
        let id = self.obj_cap(cap, Rights::READ, true).ok()?;
        Some(self.o.count_descendants(&self.spaces, id))
    }

    /// Destroy what an object IS (not its place in the tree): every mapping of a frame, its words, a CNode and what it holds, a task, a notification.
    /// Returns `false` when the object CANNOT die yet: an IO space whose backend refuses a step of its destruction (a device it will not release, a window it will not close). Such an object stays alive with its
    /// frames still charged to its parent, so the parent cannot reissue memory in which the kernel still keeps the space's records (review F1: the refusal used to be dropped and the frames came back).
    /// The caller leaves the object as it is; a later revoke step or capability deletion tries again.
    fn destroy_object_state(&mut self, cur: u64) -> bool {
        if !self.destroy_state_a(cur) {
            return false;
        }
        self.table_frame_died(cur);
        self.destroy_state_b(cur)
    }

    /// R11: the first half of [`Kernel::destroy_object_state`], up to the death of a table frame's tree: the IO-space and EPT-table gates and the leave of every IO space. `false`: the object cannot die yet.
    fn destroy_state_a(&mut self, cur: u64) -> bool {
        if !self.destroy_state_a1(cur) {
            return false;
        }
        self.destroy_state_a2(cur);
        true
    }

    /// R13 (SIDECAR-A-SPLIT-1): the PAYLOAD gates of [`Kernel::destroy_state_a`] (an IO space destroy, an EPT table may_die): unreachable for a plain frame object. `false`: the object cannot die yet.
    fn destroy_state_a1(&mut self, cur: u64) -> bool {
        // an IO space is destroyed FIRST and can refuse: nothing else of the object is touched until the backend has let go (a space already destroyed by `iospace_destroy` is simply gone: proceed)
        #[cfg(not(feature = "plant_f7_iospace_nodestroy"))]
        if let Some(Payload::IoSpace(s)) = self.o.objs.get(&self.spaces, &cur).map(|o| o.payload) {
            if self.io_space_slot(s).is_ok() && self.io_destroy_core(s).is_err() {
                return false;
            }
        }
        // an installed table of an IO space dies only when the backend has let go of every page under it (review F4)
        if let Some(Payload::EptTable(t)) = self.o.objs.get(&self.spaces, &cur).map(|o| o.payload) {
            if !self.hv_table_may_die(t) {
                return false;
            }
        }
        true
    }

    /// R13: the IO half of [`Kernel::destroy_state_a`]: a dying frame leaves every IO space BEFORE its memory can be reused (no device keeps a window onto memory that has been handed on), then its IO-mapped mark is cleared. A sidecar never needs it (`sidecar_io_mapped` refuses one that does).
    fn destroy_state_a2(&mut self, cur: u64) {
        // F20: a dying frame leaves every IO space BEFORE its memory can be reused (no device keeps a window onto memory that has been handed on).
        self.iospace_drop_frame(cur);
        // PLANT `plant_io_mark_kept`: the IO-mapped mark survives the frame death (a later sidecar on that frame would be refused for ever)
        if !cfg!(feature = "plant_io_mark_kept") {
            if let Ok((_, phys, _)) = self.frame_obj_by_id(cur) {
                self.spaces.frame_tab.io_unmark(phys);
            }
        }
    }

    /// R11: the second half of [`Kernel::destroy_object_state`], after the death of a table frame's tree: every mapping of the frame, its words, a CNode's teardown and the payload's own. `false`: the object stays alive and charged.
    fn destroy_state_b(&mut self, cur: u64) -> bool {
        if !self.destroy_state_b1(cur) {
            return false;
        }
        self.destroy_state_b2(cur);
        true
    }

    /// R13 (SIDECAR-B-SPLIT-1): the FRAME half of [`Kernel::destroy_state_b`]: every mapping of the frame, every guest mapping, and the scrub of its words. What a plain frame object (a sidecar) needs. `false`: the object stays alive and charged.
    fn destroy_state_b1(&mut self, cur: u64) -> bool {
        if !self.unmap_frame_everywhere(cur) {
            return false; // U-C: the frame's mapping chain is not empty yet: the object stays alive and charged, and the next step continues
        }
        // F29B `frame_death_scan`: every guest (EPT) mapping of the frame goes with it (B14), a bounded step at a time; while positions remain the object stays alive and charged and the next step continues
        let frame = self.frame_obj_by_id(cur).ok().map(|(_, phys, size)| (phys, size.bytes()));
        if !self.hv_frame_death_step(cur, frame) {
            return false;
        }
        // A sub-region holds no words of its own: every frame in it belongs to an object made from it, scrubbed when that object went. Skipping it keeps the cost of
        // destroying one object independent of how big the region it is.
        if !self.o.objs.get(&self.spaces, &cur).is_some_and(|o| o.is_untyped) {
            self.scrub_object(cur);
        }
        true
    }

    /// R13 (SIDECAR-B-SPLIT-1): the PAYLOAD half of [`Kernel::destroy_state_b`]: a CNode's teardown and the payload's own (task, notification, ASID pool, scheduling context, endpoint, ring, VCPU, EPT ...). A plain frame object has none of it: [`Kernel::kill_sidecar_object`] never calls this and refuses an object that needs it.
    fn destroy_state_b2(&mut self, cur: u64) {
        if self.o.objs.get(&self.spaces, &cur).is_some_and(|o| o.cnode) {
            self.begin_destroy_cnode(cur);
        }
        match self.o.objs.get(&self.spaces, &cur).map(|o| o.payload) {
            Some(Payload::Task(tid)) => {
                // a retired task releases the scheduling context bound to it (the context stays, unbound): `retire_task` -> `sc_settle_retiring` unbinds every context it OWNS
                self.retire_task(tid);
            }
            Some(Payload::Notification(n)) => self.destroy_notification(n),
            Some(Payload::AsidPool) => self.destroy_asid_pool(cur),
            Some(Payload::AsidControl) => self.o.asid.clear_control(&mut self.spaces.obj_ram, cur),
            Some(Payload::SchedContext(sid)) => self.destroy_sched_context(sid),
            Some(Payload::Endpoint(o)) => {
                self.revoke_badged_object(o);
            }
            Some(Payload::SignalSlot(s)) => self.signal_slot_remove(s),
            // PLANT (`plant_f7_ept_nodestroy`): the EPT outlives the untyped it was made from.
            #[cfg(not(feature = "plant_f7_ept_nodestroy"))]
            Some(Payload::Ept(e)) => self.hv_destroy_ept(e),
            // PLANT (`plant_f7_iospace_nodestroy`): the IO space outlives the untyped it was made from.
            #[cfg(not(feature = "plant_f7_iospace_nodestroy"))]
            Some(Payload::IoSpace(_)) => {} // destroyed above, before anything else of the object was touched
            Some(Payload::Ring) => {
                if let Some(frame) = self.o.rings.remove(&cur) {
                    self.ring_scrub(frame);
                }
            }
            // PLANT (`plant_hv_retype_nodestroy`): the VCPU outlives the untyped it was made from -- revoking the region leaves it (and every capability to it) alive.
            #[cfg(not(feature = "plant_hv_retype_nodestroy"))]
            Some(Payload::Vcpu(vid)) => self.hv_destroy_vcpu(vid),
            Some(Payload::EptTable(t)) => self.hv_destroy_table(t),
            _ => {}
        }
    }

    /// R13: whether the frame object `id` carries the IO-mapped mark (it has been mapped into an IO space since it last died): a sidecar is capability-less and never does. PLANT `plant_sidecar_io_ignored`: no sidecar is thought to be IO-mapped.
    fn sidecar_io_mapped(&self, id: u64) -> bool {
        if cfg!(feature = "plant_sidecar_io_ignored") {
            return false;
        }
        match self.o.objs.get(&self.spaces, &id) {
            Some(o) => self.spaces.frame_tab.io_marked(FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE))),
            None => false,
        }
    }

    /// R13: whether the object `id` needs the payload half of the teardown (a CNode, or a payload other than none / a big frame): a sidecar never does. PLANT `plant_sidecar_payload_ignored`: no object is thought to need it, so a sidecar that is a notification is killed without its payload teardown.
    fn sidecar_needs_payload_teardown(&self, id: u64) -> bool {
        if cfg!(feature = "plant_sidecar_payload_ignored") {
            return false;
        }
        match self.o.objs.get(&self.spaces, &id) {
            Some(o) => o.cnode || !matches!(o.payload, Payload::None | Payload::BigFrame(_)),
            None => false,
        }
    }

    /// A scheduling context is being destroyed: its task (if any) is unthrottled and the context leaves the table.
    fn destroy_sched_context(&mut self, sid: u64) {
        self.cap_authority.release_object(ObjKind::Task, sid); // death of a scheduling context: free its epoch slot (`epochs.rs`)
        // a context made before the seal by the heap creator owns an allocator frame: read it BEFORE the record goes, give it back after (scrubbed with the record)
        let owned = self.o.scs.owned_frame(&self.spaces.obj_ram, sid);
        if let Some(s) = self.o.scs.remove(&mut self.spaces.obj_ram, &sid) {
            if let Some(t) = s.task {
                self.o.sc_of.remove(&t);
            }
            if let Some(frame) = owned {
                let _ = self.spaces.free_frame(frame);
            }
        }
    }

    /// CNODE-HDR-1 (a): whether the object table still files a header (a live CNode's, or a destroyed one's tombstone) under CNode table index `idx`.
    pub(crate) fn cn_header_filed(&self, idx: u16) -> bool {
        self.o.objs.cn_filed(idx)
    }

    /// CNODE-HDR-1 (a): one notice that a CNode's header left the object table (the table index it was filed under), `None` when there is none.
    pub(crate) fn take_cn_gone_notice(&mut self) -> Option<u16> {
        self.o.objs.take_cn_gone()
    }

    /// The last child of `o` and whether it is a tombstone; `None` when `o` has no children.
    pub(crate) fn last_child(&self, o: u64) -> Option<(u64, bool)> {
        let c = self.o.objs.last_child(&self.spaces, &o)?;
        Some((c, self.o.objs.get(&self.spaces, &c).is_none_or(|x| x.dead)))
    }

    /// Remove the tombstone at the end of `p`'s children (and the tombstones under it) and lower the watermark by its frames, removing at most `budget` objects (DISPOSE-SHAPE-1; coordinator ruling U-B2:
    /// SUBTREE_STEP_NODES per call). `Some(n)` = the tail is gone after n removals; `None` = the budget ran out first: the tombstone STAYS LINKED (with what is left under it, every node already removed
    /// was unlinked first) and the next call carries on, so the tree is the cursor and no progress channel is needed. The watermark falls only when the tombstone itself is gone.
    pub(crate) fn pop_dead_tail_one(&mut self, p: u64, budget: usize) -> Option<usize> {
        let Some(last) = self.o.objs.last_child(&self.spaces, &p) else { return Some(0) };
        let frames = self.o.objs.get(&self.spaces, &last).map_or(0, |lo| lo.frames);
        // everything under `last` first (a stackless post-order walk, objtab.rs: no `Vec` of pending nodes), within the budget
        let (done, removed) = self.o.objs.remove_subtree_step(&mut self.spaces, last, false, budget);
        if !done {
            return None;
        }
        // `last` itself leaves its parent's ring, then its header goes
        self.o.objs.unlink_child(&mut self.spaces, last);
        self.o.objs.remove(&mut self.spaces, &last);
        if let Some(mut po) = self.o.objs.get_mut(&mut self.spaces, &p) {
            po.mark = po.mark.saturating_sub(frames);
        }
        Some(removed.saturating_add(1))
    }

    /// Whether the untyped `o` has a live object made from it.
    pub(crate) fn has_live_children(&self, o: u64) -> bool {
        // PLANT (feature `plant_f29_derive_allocates`): the allocating children list is built again first, as before F29-CNODE (black_box: opt-2 would delete the unused Vec)
        #[cfg(feature = "plant_f29_derive_allocates")]
        {
            let _ = core::hint::black_box(self.o.objs.children(&self.spaces, &o));
        }
        self.o.objs.has_live_child(&self.spaces, &o)
    }

    /// The frames object `o` was charged (0 when there is no such object): what bounds the slots a CNode whose header cannot be read can have.
    pub(crate) fn object_frames(&self, o: u64) -> usize {
        self.o.objs.get(&self.spaces, &o).map_or(0, |x| x.frames)
    }

    /// Whether the object exists and is not destroyed.
    pub(crate) fn object_alive(&self, o: u64) -> bool {
        self.o.objs.get(&self.spaces, &o).is_some_and(|x| !x.dead)
    }

    /// **Destroy one object** whose last capability is gone: its state is destroyed and it becomes a tombstone (its frames stay accounted to its parent,
    /// so the tiling holds); trailing tombstones are then reclaimed, so the parent's watermark falls when the newest objects are the ones that die. Idempotent.
    pub(crate) fn kill_object(&mut self, o: u64) {
        if !self.kill_live(o) {
            return;
        }
        if !self.destroy_object_state(o) {
            return; // an IO space the backend will not release stays alive (and charged) until it does
        }
        self.finish_kill(o);
    }

    /// **R11 (KILL-SIDECAR-SPLIT-1): the kill of a SIDECAR frame object, the one `dispose_with` makes for each sidecar of a dying tree.** The same teardown as [`Kernel::kill_object`] (`destroy_state_a`, `destroy_state_b` and `finish_kill`, shared: no
    /// logic is copied) WITHOUT the one step between them, `table_frame_died`, which disposes the tree a dying TABLE frame backed. A sidecar owns no table, so that step is a no-op for it; leaving it out is what breaks the static cycle
    /// `kill_object -> destroy_object_state -> table_frame_died -> dispose_inner -> dispose_with -> kill_object` the WCET analyser refuses as recursion. FAIL CLOSED: a sidecar that DOES own a table is a fault (counted), killed no further
    /// (it stays live and charged, so its memory is not reissued) and the answer is `false`, on which `dispose_with` refuses to complete. `true`: the sidecar is gone, or was already, or its teardown is still pending (as for `kill_object`).
    pub(crate) fn kill_sidecar_object(&mut self, o: u64) -> bool {
        if !self.kill_live(o) {
            return true;
        }
        if self.sidecar_holds_table(o) || self.sidecar_needs_payload_teardown(o) || self.sidecar_io_mapped(o) {
            self.obj_fault();
            return false;
        }
        // R13 (SIDECAR-A-SPLIT-1): no payload gates and no IO sweep (a sidecar carries neither: refused above), and a leaf-only reclaim (the whole dead tail is reclaimed once by `dispose_with` after its sidecar loop)
        if !self.destroy_state_b1(o) {
            return true; // as `kill_object`: the object stays alive and charged until its teardown can finish
        }
        self.finish_kill_leaf(o);
        true
    }

    /// Whether `o` is a live object that can be killed (not gone, not already dead).
    fn kill_live(&self, o: u64) -> bool {
        !self.o.objs.get(&self.spaces, &o).is_none_or(|x| x.dead)
    }

    /// Whether the frame object `id` backs a page table of some space (the question `table_frame_died` asks before it disposes that space). PLANT `plant_sidecar_owns_table`: every sidecar claims to own one.
    fn sidecar_holds_table(&self, id: u64) -> bool {
        if cfg!(feature = "plant_sidecar_owns_table") {
            return true;
        }
        #[cfg(test)]
        if FORCE_SIDECAR_TABLE.with(|f| f.get()) {
            return true;
        }
        let Some(phys) = self.o.objs.get(&self.spaces, &id).filter(|o| !o.is_untyped && !o.cnode).map(|o| FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE))) else { return false };
        self.table_owner(phys).is_some()
    }

    /// The end of a kill, shared by both entries: the death is logged (tests), the object's revocation-epoch slot is freed, it is marked dead and the tombstones at the end of its parent's children are reclaimed.
    fn finish_kill(&mut self, o: u64) {
        let Some(p) = self.mark_dead(o) else { return };
        self.reclaim_dead_tail(p);
    }

    /// R13 (SIDECAR-A-SPLIT-1): the end of a SIDECAR kill: the death (`mark_dead`, shared), then ONE leaf tombstone at the end of the parent children is reclaimed (`reclaim_dead_leaf_tail`); `dispose_with` reclaims the whole dead tail once after its sidecar loop.
    fn finish_kill_leaf(&mut self, o: u64) {
        let Some(p) = self.mark_dead(o) else { return };
        self.reclaim_dead_leaf_tail(p);
    }

    /// The death itself, shared by both entries: it is logged (tests), the revocation-epoch slot of the object is freed and it is marked dead. The parent, if any.
    fn mark_dead(&mut self, o: u64) -> Option<u64> {
        #[cfg(test)]
        self.log_kill(o);
        self.cap_authority.release_object(ObjKind::Memory, o); // death: free the object's revocation-epoch slot and raise the floor (`epochs.rs`)
        self.o.objs.get_mut(&mut self.spaces, &o).and_then(|mut x| {
            x.dead = true;
            x.parent
        })
    }

    /// R13: reclaim at most ONE tombstone at the end of the children of `p`, and only a LEAF (a dead object with no children under it and no CNode teardown pending): what a sidecar kill leaves. A longer dead tail, or one with a subtree, stays linked for the next full reclaim (`reclaim_dead_tail`: any later kill under `p`, the revoke step, the one call of `dispose_with` after its sidecar loop).
    fn reclaim_dead_leaf_tail(&mut self, p: u64) {
        let Some((c, true)) = self.last_child(p) else { return };
        if self.cnode_teardown_pending(c) || self.o.objs.last_child(&self.spaces, &c).is_some() {
            return;
        }
        let frames = self.o.objs.get(&self.spaces, &c).map_or(0, |lo| lo.frames);
        self.o.objs.unlink_child(&mut self.spaces, c);
        self.o.objs.remove(&mut self.spaces, &c);
        if let Some(mut po) = self.o.objs.get_mut(&mut self.spaces, &p) {
            po.mark = po.mark.saturating_sub(frames);
        }
    }

    /// Whether `c` is a CNode whose slots are still being torn down: its header and its records live in ITS frames, so those frames must not be handed to another object until the queued
    /// teardown (`Work::CnodeSlots`) has unregistered it (review of sched_2b2d, finding 1).
    pub(crate) fn cnode_teardown_pending(&self, c: u64) -> bool {
        self.o.objs.get(&self.spaces, &c).is_some_and(|x| x.cnode) && self.cn_live(c)
    }

    /// Reclaim the tombstones at the end of `p`'s children, except a CNode that is still being torn down (it stays, its frames stay charged, until its teardown finishes).
    /// PLANT (feature `plant_cnode_frames_reclaimed_early`): a CNode's tombstone is reclaimed at once, as before the records moved into the CNode's frames.
    pub(crate) fn reclaim_dead_tail(&mut self, p: u64) {
        // DISPOSE-SHAPE-1: at most SUBTREE_STEP_NODES objects removed per call; a tail larger than that is left linked and the NEXT reclaim (any later kill under `p`, the revoke step, the Expand work item) continues it
        // PLANT `plant_leftover_tail_unreclaimed`: the full reclaim never runs (a dead tail left by a sidecar kill is never reclaimed: capacity lost)
        if cfg!(feature = "plant_leftover_tail_unreclaimed") {
            return;
        }
        let mut budget = objtab::SUBTREE_STEP_NODES;
        while budget > 0 {
            let reclaim = match self.last_child(p) {
                Some((c, true)) => cfg!(feature = "plant_cnode_frames_reclaimed_early") || !self.cnode_teardown_pending(c),
                _ => false,
            };
            if !reclaim {
                break;
            }
            match self.pop_dead_tail_one(p, budget) {
                Some(n) => budget = budget.saturating_sub(n.max(1)),
                None => break,
            }
        }
    }

    /// The untyped an object was made from.
    pub(crate) fn object_parent(&self, o: u64) -> Option<u64> {
        self.o.objs.get(&self.spaces, &o).and_then(|x| x.parent)
    }

    fn scrub_object(&mut self, id: u64) {
        let Some(o) = self.o.objs.get(&self.spaces, &id) else { return };
        let (first, frames) = (o.first, o.frames);
        for f in first..first.saturating_add(frames) {
            let phys = FRAME_ARENA_BASE.saturating_add((f as u64).saturating_mul(FRAME_SIZE));
            self.spaces.frame_tab.word_clear(phys);
            // F23 U5: held (re-scrubbed when the shootdown completes) so a store through a translation another core still caches cannot outlive the scrub
            self.spaces.hold_frame(phys, false);
        }
    }

    /// **PREEMPTIBLE REVOKE (SEL4-FEATURES-1 #7).** Delete up to `budget` objects made from the untyped `ut` (children before their
    /// parents, deepest first) and return. The first call puts the untyped in the `revoking` state, so no new object can be made
    /// while the revoke is under way; the call that deletes the last object also resets the watermark to zero and ends the state.
    /// Every deleted frame is scrubbed, and the watermark falls with each deletion. The capability for `ut` itself stays valid. Needs WRITE; `budget` must be at least 1.
    pub fn revoke_untyped_step(&mut self, ut: &SealedCap, budget: usize) -> Result<RevokeStep, ObjError> {
        let id = self.obj_cap(ut, Rights::WRITE, true)?;
        if budget == 0 {
            return Err(ObjError::Invalid);
        }
        if let Some(mut o) = self.o.objs.get_mut(&mut self.spaces, &id) {
            o.revoking = true;
        }
        let mut deleted = 0usize; // things destroyed in this step
        let mut work = 0usize; // budget units charged: `deleted` plus the scan cost and the mapping-record unlinks (REVOKE-DELETED-SPLIT-1)
        let _ = self.hv_take_scan_cost(); // work done outside a step is not this step's
        let mut resume: Option<u64> = self.o.objs.rev_resume(&self.spaces, id);
        self.o.objs.rev_keep(&mut self.spaces, id, None);
        while work < budget {
            // Destruction already queued (a destroyed CNode's capabilities, objects that lost their last capability) is paid for first, one unit each.
            if self.step_work() {
                deleted = deleted.saturating_add(1);
                work = work.saturating_add(1);
                continue;
            }
            // Follow the last child down to a leaf: that leaf has no children of its own, so deleting it orphans nothing. DISPOSE-SHAPE-1: every descent step is charged against the step's budget, and a descent
            // the budget cuts short is KEPT (the guarded cursor, validated on resume) so the next call goes on from there; after a deletion the next descent starts at the parent, not at the root.
            let mut cur = resume.take().unwrap_or(id);
            let mut paused = false;
            while let Some(c) = self.o.objs.last_child(&self.spaces, &cur) {
                cur = c;
                work = work.saturating_add(1);
                if work >= budget {
                    paused = true;
                    break;
                }
            }
            if paused {
                self.o.objs.rev_keep(&mut self.spaces, id, Some(cur));
                break;
            }
            if cur == id {
                break;
            }
            // A node may only be deleted as the YOUNGEST child of its parent (`unlink_child` and the watermark assume it). A node reached by the descent is; a node a KEPT CURSOR names may not be any more: a younger
            // sibling can have been retyped into its parent (a nested region is not itself under revoke) since the descent stopped. Then the descent goes on from the parent, which reaches the younger one first
            // (found by the model's refinement trace: the tiling broke, `child starts at 1 but the tiling is at 0`). PLANT (feature `plant_rev_cursor_no_youngest_check`, tests only, never shipped): not checked.
            #[cfg(not(feature = "plant_rev_cursor_no_youngest_check"))]
            if let Some(p) = self.o.objs.get(&self.spaces, &cur).and_then(|o| o.parent) {
                if self.o.objs.last_child(&self.spaces, &p) != Some(cur) {
                    resume = Some(p);
                    continue;
                }
            }
            if !self.o.objs.get(&self.spaces, &cur).is_some_and(|o| o.dead) {
                if !self.destroy_object_state(cur) {
                    // the backend will not release this IO space yet, or the frame's mapping chain is not empty yet: the revoke WAITS (the step reports it as remaining), nothing is freed; the records
                    // unlinked so far are this step's work
                    work = work.saturating_add(usize::try_from(core::mem::take(&mut self.o.map_unlink_work)).unwrap_or(usize::MAX));
                    // F29B: the positions the frame-death scan spent this step are paid out of the same budget
                    work = work.saturating_add(self.hv_take_scan_cost());
                    break;
                }
                // HEAP-1 E3: a frame's death scanned the guest-address trees; that work is paid for out of the step's budget (one unit per installed table visited)
                work = work.saturating_add(self.hv_take_scan_cost());
            }
            work = work.saturating_add(usize::try_from(core::mem::take(&mut self.o.map_unlink_work)).unwrap_or(usize::MAX));
            // Every capability in a slot that names this object goes with it (B-INVOKE: one revoke reaches the slot tree too).
            while !self.drop_born_nodes(cur) {} // the host API drops every capability before the header goes (the unit of `drop_born_nodes` repeated: a call that answers false deleted one)
            let (parent, cframes) = self.o.objs.get(&self.spaces, &cur).map(|o| (o.parent, o.frames.saturating_add(o.pad))).unwrap_or((None, 0));
            // `cur` is the youngest child of its parent: it leaves the ring, then its header goes
            self.o.objs.unlink_child(&mut self.spaces, cur);
            self.o.objs.remove(&mut self.spaces, &cur);
            resume = parent; // the next leaf is under this one's parent: no descent from the root again
            if let Some(mut p) = parent.and_then(|p| self.o.objs.get_mut(&mut self.spaces, &p)) {
                // The watermark falls in step with the children, so the tiling invariant holds between steps too.
                p.mark = p.mark.saturating_sub(cframes);
            }
            deleted = deleted.saturating_add(1);
            work = work.saturating_add(1);
        }
        // the budget ended right after a deletion: the next descent starts at that leaf's parent, KEPT like a cut-short descent (without it a budget of 1 re-descended the whole chain after every deletion: quadratic
        // in the depth). The region itself is not a cursor (a descent from it is the default).
        if let Some(p) = resume.filter(|p| *p != id) {
            self.o.objs.rev_keep(&mut self.spaces, id, Some(p));
        }
        // DISPOSE-SHAPE-1: the count visits at most SUBTREE_STEP_NODES nodes; an INCOMPLETE count is a lower bound (reported as at least 1 more, never as 0), so `remaining` is exact up to the step budget
        // and 'more to do' above it (the ABI returns it as a count; nonzero still means 'call again').
        let (counted, complete) = self.o.objs.count_live_descendants_bounded(&self.spaces, id, objtab::SUBTREE_STEP_NODES);
        let left = (if complete { counted } else { counted.max(1) }).saturating_add(self.pending_destruction());
        if left == 0 {
            // Only tombstones can remain: they go, SUBTREE_STEP_NODES at a time; a tree larger than one step's budget makes this call report More and the next call goes on (the tree is the cursor)
            if !self.o.objs.remove_subtree_step(&mut self.spaces, id, false, objtab::SUBTREE_STEP_NODES).0 {
                return Ok(RevokeStep::More { deleted, work: work.saturating_add(objtab::SUBTREE_STEP_NODES), remaining: 1 });
            }
            if let Some(mut o) = self.o.objs.get_mut(&mut self.spaces, &id) {
                o.first_child = 0;
                o.mark = 0;
                o.revoking = false;
            }
            // the region holds nothing now: its header frames go back (only when every one of them is empty)
            self.hdr_release_all(id);
            Ok(RevokeStep::Done { deleted, work })
        } else {
            Ok(RevokeStep::More { deleted, work, remaining: left })
        }
    }

    /// Give a ROOT untyped's frames back to the allocator (scrubbed) and delete it. Needs WRITE; refused (`Invalid`) for a region that
    /// still has objects made from it, one that is mid-revoke, or one that was split off a parent.
    pub fn destroy_root_untyped(&mut self, ut: &SealedCap) -> Result<usize, ObjError> {
        let id = match self.obj_cap(ut, Rights::WRITE, true) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let (parent, children, revoking, first, frames, hdr) = match self.o.objs.get(&self.spaces, &id) {
            Some(o) => (o.parent, usize::from(self.o.objs.has_children(&self.spaces, &id)), o.revoking, o.first, o.frames, o.hdr),
            None => return Err(ObjError::Denied),
        };
        if parent.is_some() || children != 0 || revoking {
            return Err(ObjError::Invalid);
        }
        // R15-H3: a counted `for` of DISPOSE_LIST_MAX (= MEM_MAX_FRAMES: a region holds at most one frame per arena frame), left at `frames` (it was `for f in first..first.saturating_add(frames)`)
        for k in 0..crate::DISPOSE_LIST_MAX {
            if k >= frames {
                break;
            }
            let f = first.saturating_add(k);
            let phys = FRAME_ARENA_BASE.saturating_add((f as u64).saturating_mul(FRAME_SIZE));
            let _ = self.spaces.free_frame(phys);
        }
        self.o.objs.remove(&mut self.spaces, &id);
        // the region's header frames go with it: its own header was in the first of them (HEADER-FRAMES-TOP-1), and every other one is empty (no child is left)
        // R15-H3: a counted `for` of DISPOSE_LIST_MAX, left at `hdr` (the header frames are frames of the region: `mark + hdr <= frames`)
        for k in 0..crate::DISPOSE_LIST_MAX {
            if k >= hdr {
                break;
            }
            let idx = first.saturating_add(frames).saturating_sub(1).saturating_sub(k);
            let pa = self.spaces.real_phys(FRAME_ARENA_BASE.saturating_add((idx as u64).saturating_mul(FRAME_SIZE)));
            self.o.objs.release_frame(&mut self.spaces, pa);
        }
        Ok(frames)
    }

    /// **AUDIT OBSERVATION**: check every structural invariant of the untyped tree, naming the first one broken.
    ///   1. a watermark never exceeds its region;
    ///   2. a region's children tile `[first, first + mark)` exactly, in order, each naming it as parent;
    ///   3. every non-root object lies in its parent's handed-out part (follows from 2) and exists;
    ///   4. root regions are pairwise disjoint;
    ///   5. the roots' frames are all accounted for as used in the allocator.
    pub fn untyped_invariants(&self) -> Result<(), String> {
        let mut roots: Vec<(usize, usize)> = Vec::new();
        for id in self.o.objs.ids(&self.spaces) {
            let Some(o) = self.o.objs.get(&self.spaces, &id) else { continue };
            let kids = self.o.objs.children(&self.spaces, &id);
            if o.mark > o.frames {
                return Err(format!("object {id:#x}: watermark {} exceeds its {} frames", o.mark, o.frames));
            }
            // HEADER-FRAMES-TOP-1: the header frames at the top never overlap the children's tiling, and only an untyped has them
            #[cfg(not(feature = "plant_hdr_invariant_skipped"))]
            if o.mark.saturating_add(o.hdr) > o.frames || (!o.is_untyped && o.hdr != 0) {
                return Err(format!("object {id:#x}: watermark {} + {} header frames exceed its {} frames (or a non-untyped holds header frames)", o.mark, o.hdr, o.frames));
            }
            if !o.is_untyped && (!kids.is_empty() || o.mark != 0) {
                return Err(format!("frame object {id:#x} has children or a watermark"));
            }
            let mut at = o.first;
            for &c in &kids {
                let Some(co) = self.o.objs.get(&self.spaces, &c) else { return Err(format!("object {id:#x} lists missing child {c:#x}")) };
                if co.parent != Some(id) {
                    return Err(format!("child {c:#x} does not name {id:#x} as its parent"));
                }
                if co.first.saturating_sub(co.pad) != at {
                    return Err(format!("child {c:#x} starts at {} (padding {}) but the tiling is at {at}", co.first, co.pad));
                }
                at = co.first.saturating_add(co.frames);
            }
            if !kids.is_empty() && at != o.first.saturating_add(o.mark) {
                return Err(format!("object {id:#x}: children end at {at}, watermark says {}", o.first.saturating_add(o.mark)));
            }
            if kids.is_empty() && o.mark != 0 {
                return Err(format!("object {id:#x}: watermark {} with no children", o.mark));
            }
            // a device region is not RAM: the allocator holds none of its frames
            if o.parent.is_none() && !self.spaces.is_device(FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE))) {
                roots.push((o.first, o.frames));
            }
        }
        roots.sort_unstable();
        for w in roots.windows(2) {
            if w[0].0.saturating_add(w[0].1) > w[1].0 {
                return Err(format!("root regions overlap: {:?} and {:?}", w[0], w[1]));
            }
        }
        let total: usize = roots.iter().map(|r| r.1).sum();
        if total > self.spaces.pmm.used() {
            return Err(format!("roots hold {total} frames but the allocator reports {} used", self.spaces.pmm.used()));
        }
        Ok(())
    }

    // ═══════════════════════════════════════════ scheduling contexts (MCS budget) ═══════════════════════════════════════════

    /// **Create a scheduling context**: at most `budget` dispatches in each aligned window of `period` clock ticks
    /// (`0 < budget <= period`). Needs the schedule authority (the same capability that installs a partition schedule).
    pub fn create_sched_context(&mut self, auth: &SealedCap, budget: u64, period: u64) -> Result<SealedCap, ObjError> {
        if !self.schedule_authority(auth) {
            return Err(ObjError::Denied);
        }
        // Once object creation is sealed (B1) a scheduling context exists only if retyped out of an untyped region.
        if self.creation_sealed() {
            return Err(ObjError::Denied);
        }
        if budget == 0 || period == 0 || budget > period || self.o.scs.len() >= MAX_SCHED_CONTEXTS {
            return Err(ObjError::Invalid);
        }
        // F6/F7 gap 1: a context made before the seal has no region to be charged to, so it takes ONE FRAME from the frame allocator (as `create_root_untyped` carves its region from it) and its
        // record lives there; the frame is counted in use like any other and goes back, scrubbed, when the context is destroyed. No allocator frame: `Exhausted`, nothing created.
        let Some(frame) = self.spaces.alloc_frame() else { return Err(ObjError::Exhausted) };
        self.o.next_sc = self.o.next_sc.saturating_add(1);
        let id = SCHED_CONTEXT_BASE | self.o.next_sc;
        let pa = self.spaces.real_phys(frame);
        if self.o.scs.insert_at(&mut self.spaces.obj_ram, id, Sc::full(budget, period, self.o.clock), pa, Some(frame)).is_err() {
            let _ = self.spaces.free_frame(frame);
            return Err(ObjError::Exhausted);
        }
        Ok(self.cap_authority.mint(ObjKind::Task, id, Rights::READ.union(Rights::WRITE)))
    }

    /// **CONFIGURE a scheduling context's budget and period** (F10 SchedControl, seL4 `SchedControl_Configure`): the ONLY way to give a context CPU time once object creation is
    /// sealed. `ctl` must be the schedule authority with WRITE (the same capability that installs a partition schedule and creates heap contexts: here it is the SchedControl);
    /// `sc` a scheduling-context capability with WRITE. `0 < budget <= period`, else `Invalid`. The refill queue restarts full from now (seL4 resets refills on configure); the
    /// binding (owner, running task, notification) is kept. `Denied` without the authority: nothing changes.
    pub fn configure_sched_context(&mut self, ctl: &SealedCap, sc: &SealedCap, budget: u64, period: u64) -> Result<(), ObjError> {
        self.configure_sched_context_on(ctl, sc, 0, budget, period)
    }

    /// **CONFIGURE a scheduling context ON A CORE** (F10 per-core SchedControl, seL4 `SchedControl_Configure` on that core's SchedControl): as [`Kernel::configure_sched_context`], and
    /// the context runs only on `core` from now on (a task on it is dispatched by no other core). `Invalid` for a core this kernel does not schedule (`core_count`).
    pub fn configure_sched_context_on(&mut self, ctl: &SealedCap, sc: &SealedCap, core: u64, budget: u64, period: u64) -> Result<(), ObjError> {
        if !self.schedule_authority(ctl) {
            return Err(ObjError::Denied);
        }
        let sid = self.sc_of_cap(sc)?;
        self.sc_configure(sid, core, budget, period)
    }

    /// The core scheduling context `sid` was configured on (`None`: any core).
    pub fn sched_context_core(&self, sid: u64) -> Option<u64> {
        self.o.scs.get(&self.spaces.obj_ram, &sid).and_then(|s| s.core)
    }

    /// The body of a configure, the authority already shown: `Invalid` for a bad budget or period or an unknown context.
    pub(crate) fn sc_configure(&mut self, sid: u64, core: u64, budget: u64, period: u64) -> Result<(), ObjError> {
        if budget == 0 || period == 0 || budget > period {
            return Err(ObjError::Invalid);
        }
        if usize::try_from(core).map_or(true, |c| c >= self.core_count()) {
            return Err(ObjError::Invalid);
        }
        let now = self.o.clock;
        let Some(mut s) = self.o.scs.get_mut(&mut self.spaces.obj_ram, &sid) else { return Err(ObjError::Invalid) };
        let fresh = Sc::full(budget, period, now);
        s.budget = fresh.budget;
        s.period = fresh.period;
        s.refills = fresh.refills;
        s.nrefill = fresh.nrefill;
        s.core = Some(core);
        Ok(())
    }

    /// **The time a scheduling context consumed since it was last asked, and reset** (F10, seL4 `SchedContext_Consumed`): `sc` is a scheduling-context capability with WRITE (the
    /// read resets the count). `Denied` for anything else.
    pub fn sched_context_consumed(&mut self, sc: &SealedCap) -> Result<u64, ObjError> {
        let sid = self.sc_of_cap(sc)?;
        self.sc_take_consumed(sid)
    }

    /// The body of the consumed read: the count, and it starts again from zero.
    pub(crate) fn sc_take_consumed(&mut self, sid: u64) -> Result<u64, ObjError> {
        let Some(mut s) = self.o.scs.get_mut(&mut self.spaces.obj_ram, &sid) else { return Err(ObjError::Invalid) };
        let c = s.consumed;
        s.consumed = 0;
        Ok(c)
    }

    /// **YIELD TO the task running on a scheduling context** (F10, seL4 `SchedContext_YieldTo`): `sc` is that context's capability with WRITE. The task it runs (its holder) must be in
    /// the priority tier, in the caller's scheduling partition (SCHED-DOMAIN-1: a yield never moves time across partitions), and at a priority the caller could have given it (at most
    /// the caller's maximum controlled priority, seL4's rule). The next priority-tier decision then runs it first among the tasks at the priority it serves; a higher priority still
    /// comes first. `Denied` for the capability, the priority or the partition; `Invalid` for a context that runs nothing, a task outside the tier, or the caller itself.
    pub fn sched_context_yield_to(&mut self, caller: u64, sc: &SealedCap) -> SysResult {
        let Ok(sid) = self.sc_of_cap(sc) else { return SysResult::Denied };
        self.sc_yield_to(caller, sid)
    }

    /// The body of a yield-to, the context capability already checked.
    pub(crate) fn sc_yield_to(&mut self, caller: u64, sid: u64) -> SysResult {
        let Some(target) = self.sched_context_holder(sid) else { return SysResult::Invalid };
        if target == caller || !self.tasks.contains_key(&caller) {
            return SysResult::Invalid;
        }
        let Some(prio) = self.task_priority(target) else { return SysResult::Invalid };
        let Some(mcp) = self.task_mcp(caller) else { return SysResult::Invalid };
        if prio > mcp {
            return SysResult::Denied;
        }
        if self.sched_partition_of(caller) != self.sched_partition_of(target) {
            return SysResult::Denied;
        }
        self.o.yield_to = Some(target);
        SysResult::Ok(0)
    }

    /// The task the next priority-tier decision is asked to run first, if any.
    pub fn yield_to_pending(&self) -> Option<u64> {
        self.o.yield_to
    }

    /// The budget of scheduling context `sid` (0 while unconfigured).
    pub fn sched_context_budget(&self, sid: u64) -> Option<u64> {
        self.o.scs.get(&self.spaces.obj_ram, &sid).map(|s| s.budget)
    }

    /// Is the scheduling context `sid` configured (has a budget)? An unconfigured context grants no time.
    pub fn sched_context_configured(&self, sid: u64) -> bool {
        self.o.scs.get(&self.spaces.obj_ram, &sid).is_some_and(|s| s.budget != 0)
    }

    fn sc_of_cap(&self, cap: &SealedCap) -> Result<u64, ObjError> {
        if !self.cap_verify(cap) || cap.kind() != ObjKind::Task || !cap.allows(Rights::WRITE) {
            return Err(ObjError::Denied);
        }
        let id = cap.object();
        if self.o.scs.contains_key(&self.spaces.obj_ram, &id) {
            Ok(id)
        } else {
            Err(ObjError::Denied)
        }
    }

    /// **Bind** a scheduling context to a task (WRITE on both capabilities). A context serves one task and a task has one context.
    pub fn bind_sched_context(&mut self, sc: &SealedCap, task: &SealedCap) -> Result<(), ObjError> {
        let sid = self.sc_of_cap(sc)?;
        if !self.cap_verify(task) || task.kind() != ObjKind::Task || !task.allows(Rights::WRITE) {
            return Err(ObjError::Denied);
        }
        self.bind_sc_ids(sid, task.object())
    }

    /// Whether `id` names a live untyped region.
    pub(crate) fn is_untyped_object(&self, id: u64) -> bool {
        self.o.objs.get(&self.spaces, &id).is_some_and(|o| o.is_untyped && !o.dead)
    }

    /// The notification a (live) notification OBJECT holds; `None` for any other object or a destroyed one.
    pub(crate) fn notification_of_object(&self, id: u64) -> Option<u64> {
        match self.o.objs.get(&self.spaces, &id) {
            Some(o) if !o.dead => match o.payload {
                Payload::Notification(n) => Some(n),
                _ => None,
            },
            _ => None,
        }
    }

    /// The scheduling-context capability (kind Task, READ|WRITE) for a retyped scheduling-context OBJECT capability (needs READ and WRITE on it); `None` for anything else.
    pub fn sched_context_cap(&self, obj: &SealedCap) -> Option<SealedCap> {
        let id = self.obj_cap(obj, Rights::READ.union(Rights::WRITE), false).ok()?;
        match self.o.objs.get(&self.spaces, &id)?.payload {
            Payload::SchedContext(sid) => Some(self.cap_authority.mint(ObjKind::Task, sid, Rights::READ.union(Rights::WRITE))),
            _ => None,
        }
    }

    /// **The VCPU capability** (kind Task, READ|WRITE) for a retyped VCPU OBJECT capability (needs READ and WRITE on it); `None` for anything else or a destroyed object.
    pub fn vcpu_cap(&self, obj: &SealedCap) -> Option<SealedCap> {
        let id = self.obj_cap(obj, Rights::READ.union(Rights::WRITE), false).ok()?;
        match self.o.objs.get(&self.spaces, &id)?.payload {
            Payload::Vcpu(vid) => Some(self.cap_authority.mint(ObjKind::Task, vid, Rights::READ.union(Rights::WRITE))),
            _ => None,
        }
    }

    /// Whether the scheduling context exists, and how many do.
    pub fn sched_context_exists(&self, sid: u64) -> bool {
        self.o.scs.contains_key(&self.spaces.obj_ram, &sid)
    }
    /// The address of the frame a scheduling context's state is kept in: the frame a retype charged for it, or a slot of the kernel's reserved block for a context the pre-seal heap
    /// creator made. `None` for no such context.
    pub fn sched_context_frame(&self, sid: u64) -> Option<u64> {
        self.o.scs.addr_of(&self.spaces.obj_ram, sid)
    }

    /// Whether the scheduling context's record is in its own charged frame (a retyped context), not in the kernel's reserved block.
    pub fn sched_context_in_charged_frame(&self, sid: u64) -> bool {
        self.o.scs.in_charged_frame(&self.spaces.obj_ram, sid)
    }

    pub fn sched_context_count(&self) -> usize {
        self.o.scs.len()
    }

    /// F29-LIMITS-1: bind `task` to `sid` in the FIXED-CAPACITY table (at most [`MAX_SCHED_CONTEXTS`] entries); a full table is REFUSED and COUNTED (`Limit::ScBindings`).
    pub(crate) fn sc_of_insert(&mut self, task: u64, sid: u64) -> bool {
        if self.o.sc_of.insert(task, sid).is_err() {
            self.lim.refused(Limit::ScBindings);
            return false;
        }
        true
    }

    /// The body of bind, on ids (the authority was established by the caller).
    pub(crate) fn bind_sc_ids(&mut self, sid: u64, tid: u64) -> Result<(), ObjError> {
        if !self.tasks.contains_key(&tid) {
            return Err(ObjError::Invalid);
        }
        if self.o.scs.get(&self.spaces.obj_ram, &sid).map(|s| s.task.is_some()).unwrap_or(true) || self.o.sc_of.contains_key(&tid) {
            return Err(ObjError::Invalid);
        }
        if !self.sc_of_insert(tid, sid) {
            return Err(ObjError::Exhausted);
        }
        if let Some(mut s) = self.o.scs.get_mut(&mut self.spaces.obj_ram, &sid) {
            s.task = Some(tid);
            s.owner = Some(tid);
        }
        Ok(())
    }

    /// **Unbind** a scheduling context from its task; the task is unthrottled again.
    pub fn unbind_sched_context(&mut self, sc: &SealedCap) -> Result<(), ObjError> {
        let sid = self.sc_of_cap(sc)?;
        self.unbind_sc_ids(sid)
    }

    /// The body of unbind, on an id.
    pub(crate) fn unbind_sc_ids(&mut self, sid: u64) -> Result<(), ObjError> {
        // the holder loses it wherever it is (a donated context is taken back from the server too), and the context no longer belongs to anyone
        let task = self.o.scs.get_mut(&mut self.spaces.obj_ram, &sid).and_then(|mut s| {
            s.owner = None;
            s.task.take()
        });
        match task {
            Some(t) => {
                self.o.sc_of.remove(&t);
                Ok(())
            }
            None => Err(ObjError::Invalid),
        }
    }

    /// Budget usable by `task` now (the ticks its refill queue has released at the kernel clock), or `None` when it has no scheduling context.
    pub fn sched_context_remaining(&self, task: u64) -> Option<u64> {
        self.o.sc_of.get(&task).and_then(|s| self.o.scs.get(&self.spaces.obj_ram, s)).map(|s| s.available(self.o.clock))
    }

    /// **The scheduling clock.** The timer path calls this with the ticks that elapsed. Time a context spent comes back ONE PERIOD AFTER IT WAS SPENT (the sporadic-server
    /// refill queue, `synthyrion_sched_rt::sporadic`), not at an aligned window boundary: the old aligned window let a task spend its whole budget at the end of one window and again at the
    /// start of the next, `2 * budget` inside one period. Advancing the clock is therefore all there is to do: the queues release by comparing their stamps with it. It is separate from
    /// dispatch on purpose: how often a task ran and how much time passed are different facts.
    pub fn sched_context_advance(&mut self, ticks: u64) {
        self.o.clock = self.o.clock.saturating_add(ticks);
    }
}

impl Kernel {
    /// The physical address of the first frame of an untyped region (needs READ): the base the region's frames are counted from.
    pub fn untyped_phys(&self, cap: &SealedCap) -> Option<u64> {
        let id = self.obj_cap(cap, Rights::READ, true).ok()?;
        let o = self.o.objs.get(&self.spaces, &id)?;
        Some(self.spaces.real_phys(FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE))))
    }
}

// ═══════════════════════════════════════════ donation over call, passive servers (F10 MCS 2/n) ═══════════════════════
//
// seL4 MCS: a server with no scheduling context of its own is PASSIVE; the scheduling context of a CALLER is DONATED to it for as long as it serves that call, so the
// server runs on (and is charged to, and is throttled by) its client's budget, and the context goes back when the call is answered. Here:
//   * a context has an OWNER (the bound task) and a HOLDER (`Sc::task`, the task running on it; `sc_of` maps the holder to it): the same task until a donation;
//   * `sc_donate(from, to)` moves the holder (the donor stops running on it: it is blocked in the call), only to a task that runs on no context;
//   * `sc_return(sid, to)` gives it back when the call is answered or aborted; if the task it should return to is gone, it goes to the owner, and if neither can take
//     it the context is left unbound (never stranded on a server);
//   * `sc_settle_retiring(id)` runs as a task leaves: a context it OWNS is unbound wherever it runs (a server loses the dead client's budget), and a context it only
//     HOLDS is returned by the call-abort path that already wakes the caller.
// A passive task with no context is never dispatched (`sc_ok`).
impl Kernel {
    /// **Mark a task passive (or not), under the schedule authority.** A passive task is dispatched only while it runs on a scheduling context, which a call donates.
    /// `Denied` without the authority, `Invalid` for an unknown task, otherwise `Ok(1)` if it was passive before and `Ok(0)` if not.
    pub fn set_task_passive(&mut self, auth: &SealedCap, task: u64, passive: bool) -> SysResult {
        if !self.schedule_authority(auth) {
            return SysResult::Denied;
        }
        if !self.tasks.contains_key(&task) {
            return SysResult::Invalid;
        }
        let was = match self.tasks.get_mut(&task) {
            Some(t) => t.update_core(&mut self.spaces.obj_ram, |p| core::mem::replace(&mut p.passive, passive)),
            None => return SysResult::Invalid,
        };
        // PLANT (`plant_task_passive_heap`, never shipped): the mark is also kept on the kernel heap again, which tests/task_sched_state_in_frame.rs convicts
        #[cfg(feature = "plant_task_passive_heap")]
        core::mem::forget(alloc::boxed::Box::new([task; 4]));
        SysResult::Ok(was as u64)
    }

    /// Whether `task` is FRESH (made by `retype`, not yet admitted by the spawn authority): a mark of its own core record.
    pub(crate) fn task_fresh(&self, task: u64) -> bool {
        match self.tasks.get(&task) {
            Some(t) => t.core(&self.spaces.obj_ram).fresh,
            None => false,
        }
    }

    /// Whether `task` is passive.
    pub fn task_passive(&self, task: u64) -> bool {
        match self.tasks.get(&task) {
            Some(t) => t.core(&self.spaces.obj_ram).passive,
            None => false,
        }
    }

    /// The task running on scheduling context `sid` now, if it exists and is bound.
    pub fn sched_context_holder(&self, sid: u64) -> Option<u64> {
        self.o.scs.get(&self.spaces.obj_ram, &sid).and_then(|s| s.task)
    }

    /// The task scheduling context `sid` belongs to (where a donation returns to), if it exists and is bound.
    pub fn sched_context_owner(&self, sid: u64) -> Option<u64> {
        self.o.scs.get(&self.spaces.obj_ram, &sid).and_then(|s| s.owner)
    }

    /// The scheduling context `task` runs on now, if any.
    pub fn sched_context_of_task(&self, task: u64) -> Option<u64> {
        self.o.sc_of.get(&task).copied().filter(|s| self.o.scs.contains_key(&self.spaces.obj_ram, s))
    }

    /// Whether `task` runs on a scheduling context.
    pub(crate) fn sc_runs_on(&self, task: u64) -> bool {
        self.o.sc_of.contains_key(&task)
    }

    /// A scheduling context's id from its sequence number (the number a reply slot records: `0` is "none", and the first context is `1`).
    pub(crate) const fn sc_id(seq: u32) -> u64 {
        SCHED_CONTEXT_BASE | seq as u64
    }

    /// The sequence number of a scheduling-context id, if it has one a reply slot can record (always, short of four billion contexts ever created).
    fn sc_seq(sid: u64) -> Option<u32> {
        if sid & SCHED_CONTEXT_BASE == 0 {
            return None;
        }
        u32::try_from(sid & !SCHED_CONTEXT_BASE).ok().filter(|n| *n != 0)
    }

    /// Donate the context `from` runs on to `to`, which must run on none. Returns the context's sequence number (what the call's reply slot records: the slot must not grow, the
    /// task object that holds it is charged as frames).
    pub(crate) fn sc_donate(&mut self, from: u64, to: u64) -> Option<u32> {
        if from == to || self.o.sc_of.contains_key(&to) || !self.tasks.contains_key(&to) {
            return None;
        }
        let sid = *self.o.sc_of.get(&from)?;
        let seq = Self::sc_seq(sid)?; // a context whose number a reply slot cannot record is not donated
        let mut sc = self.o.scs.get_mut(&mut self.spaces.obj_ram, &sid)?;
        self.o.sc_of.remove(&from);
        if self.o.sc_of.insert(to, sid).is_err() {
            // F29: unreachable (the removal above freed a slot), but a full table is a COUNTED refusal and puts the old binding back
            self.lim.refused(Limit::ScBindings);
            let _ = self.o.sc_of.insert(from, sid);
            return None;
        }
        sc.task = Some(to); // `sc_of` and `Sc::task` are always updated together, so the task `from` runs on is the one that holds it
        Some(seq)
    }

    /// Whether `t` exists and runs on no scheduling context (so a returned context can bind to it).
    fn sc_target_free(&self, t: u64) -> bool {
        self.tasks.contains_key(&t) && !self.o.sc_of.contains_key(&t)
    }

    /// Give context `sid` back to `to` (a call was answered or aborted) from `from`, the task the call donated it to.
    ///   * When `to` is the context's OWNER this is the root of the donation chain: the answered client gets its context back from WHOEVER holds it (a middle server that answers
    ///     its own client while the next server down still runs on the context cuts the chain there).
    ///   * Otherwise (a nested slot: `to` is a server) it acts ONLY while `from` still holds the context: if it has moved on, a late answer from `from` must not take it from
    ///     whoever runs on it now.
    /// An unbound context (no owner, no holder) is not returned anywhere. If `to` is gone or already runs on another context the context goes to its owner; if neither can take it,
    /// it is left unbound.
    pub(crate) fn sc_return(&mut self, sid: u64, from: u64, to: u64) {
        let Some(sc) = self.o.scs.get(&self.spaces.obj_ram, &sid) else { return };
        let (owner, holder) = (sc.owner, sc.task);
        if owner != Some(to) && holder != Some(from) {
            return;
        }
        if let Some(h) = holder {
            self.o.sc_of.remove(&h);
        }
        // a task can take the context when it exists and runs on none (a method, not a closure: the WCET bound reads functions, and a closure called through `Fn::call` has no cost row)
        let target = if self.sc_target_free(to) {
            Some(to)
        } else {
            match owner {
                Some(o) if self.sc_target_free(o) => Some(o),
                _ => None,
            }
        };
        // F29: the binding goes into the fixed table first; a full table (unreachable while a context has one holder) leaves the context unbound, counted.
        let target = match target {
            Some(t) => match self.o.sc_of.insert(t, sid) {
                Ok(_) => Some(t),
                Err(_) => {
                    self.lim.refused(Limit::ScBindings);
                    None
                }
            },
            None => None,
        };
        if let Some(mut sc) = self.o.scs.get_mut(&mut self.spaces.obj_ram, &sid) {
            match target {
                Some(t) => {
                    sc.task = Some(t);
                }
                None => {
                    sc.task = None;
                    sc.owner = None;
                }
            }
        }
    }

    /// **Bind a scheduling context to a notification (F10 MCS 4/n), under the schedule authority.** A passive task woken by a signal on `notif` (as a waiter, or as the task
    /// the notification is bound to) then runs on, is charged to and is throttled by THIS context until it waits again: seL4 MCS notification-side donation. The context
    /// must belong to nobody (no owner, no holder, not bound to a notification already) and the notification must exist and have no context yet. `Denied` without the
    /// authority; `Invalid` otherwise.
    pub fn bind_sched_context_notification(&mut self, auth: &SealedCap, sid: u64, notif: u64) -> SysResult {
        if !self.schedule_authority(auth) {
            return SysResult::Denied;
        }
        if self.notification_word(notif).is_none() || notif == u64::MAX {
            return SysResult::Invalid;
        }
        if !self.o.scs.get(&self.spaces.obj_ram, &sid).is_some_and(|s| s.task.is_none() && s.owner.is_none() && s.notif.is_none()) {
            return SysResult::Invalid;
        }
        // a context already bound to `notif` refuses a second; a scan that cannot answer (the typed refusal, never reached while the list holds as many ids as the table) refuses too
        if self.o.scs.members_where(&self.spaces.obj_ram, 6, notif.wrapping_add(1)).map_or(true, |l| !l.is_empty()) {
            return SysResult::Invalid;
        }
        if let Some(mut s) = self.o.scs.get_mut(&mut self.spaces.obj_ram, &sid) {
            s.notif = Some(notif);
        }
        SysResult::Ok(0)
    }

    /// The notification scheduling context `sid` is bound to, if it exists and is bound to one.
    pub fn sched_context_notification(&self, sid: u64) -> Option<u64> {
        self.o.scs.get(&self.spaces.obj_ram, &sid).and_then(|s| s.notif)
    }

    /// A signal on `n` woke `task`: if `task` is PASSIVE and runs on no context, lend it the context bound to `n` (if there is one and nobody holds it).
    pub(crate) fn sc_lend_notification(&mut self, n: u64, task: u64) {
        if n == u64::MAX || !self.task_passive(task) || self.o.sc_of.contains_key(&task) || !self.tasks.contains_key(&task) {
            return;
        }
        let Some(sid) = self.o.scs.members_where(&self.spaces.obj_ram, 6, n.wrapping_add(1)).ok().and_then(|l| l.get(0)) else { return };
        if !self.o.scs.get(&self.spaces.obj_ram, &sid).is_some_and(|s| s.task.is_none()) {
            return;
        }
        if !self.sc_of_insert(task, sid) {
            return;
        }
        if let Some(mut s) = self.o.scs.get_mut(&mut self.spaces.obj_ram, &sid) {
            s.task = Some(task);
        }
    }

    /// `task` waits again (it blocks in `wait`) or leaves: a notification-bound context it runs on goes back to its notification, unheld. A context that does not read is left as it
    /// is (it grants no time: `sc_ok` is fail-closed).
    pub(crate) fn sc_release_notification(&mut self, task: u64) {
        let Some(sid) = self.o.sc_of.get(&task).copied() else { return };
        if !self.o.scs.get(&self.spaces.obj_ram, &sid).is_some_and(|s| s.notif.is_some() && s.owner.is_none()) {
            return;
        }
        self.o.sc_of.remove(&task);
        if let Some(mut s) = self.o.scs.get_mut(&mut self.spaces.obj_ram, &sid) {
            s.task = None;
        }
    }

    /// Notification `n` is destroyed: the context bound to it is released from whoever runs on it and is bound to nothing.
    pub(crate) fn sc_notification_destroyed(&mut self, n: u64) {
        if n == u64::MAX {
            return;
        }
        let Ok(bound) = self.o.scs.members_where(&self.spaces.obj_ram, 6, n.wrapping_add(1)) else { return };
        for i in 0..bound.len() {
            let Some(sid) = bound.get(i) else { break };
            let holder = self.o.scs.get(&self.spaces.obj_ram, &sid).and_then(|s| s.task);
            if let Some(h) = holder {
                self.o.sc_of.remove(&h);
            }
            if let Some(mut s) = self.o.scs.get_mut(&mut self.spaces.obj_ram, &sid) {
                s.task = None;
                s.notif = None;
            }
        }
    }

    /// A task is leaving the system: every context it OWNS is unbound wherever it runs (a server that was running on the dead client's budget loses it).
    pub(crate) fn sc_settle_retiring(&mut self, id: u64) {
        self.sc_release_notification(id);
        // the contexts whose OWNER is `id`: scalar word 5 of the guarded record holds the owner plus one (`objects/objguard.rs`)
        // (`u64::MAX` plus one wraps to 0, the word of an UNOWNED context: no task has that id, and it must never select the unowned ones)
        let owned = if id == u64::MAX { Ok(crate::framemap::IdList::new()) } else { self.o.scs.members_where(&self.spaces.obj_ram, 5, id.wrapping_add(1)) };
        if let Ok(owned) = owned {
            // F29-HEAL 2b-iii part B (U3): a COUNTED pass over the list's CAPACITY (`MAX_SCHED_CONTEXTS`, the store's), a `len` break: at most MAX_SCHED_CONTEXTS unbinds, none beyond the ids found.
            for i in 0..MAX_SCHED_CONTEXTS {
                if i >= owned.len() {
                    break;
                }
                if let Some(sid) = owned.get(i) {
                    // PLANT (`plant_sc_settle_skips_unbind`): the owned context is left bound to the retired task.
                    if !cfg!(feature = "plant_sc_settle_skips_unbind") {
                        let _ = self.unbind_sc_ids(sid);
                    }
                }
            }
        }
    }
}

// ═══════════════════════════════════════════ strict priorities with a maximum controlled priority (SCHED-PRIO-1) ═══════════════════════════════════════════

/// **THE PRIORITY-TIER DECISION** (a pure function, so a timer ISR and the model checks use the same one). Each candidate is
/// `(priority, eligible, stamp)`: `priority` is `None` for a task outside the tier, `eligible` means runnable, not throttled and in the
/// window's partition, `stamp` is when it last ran (lower = longer ago). The answer is the eligible task with the HIGHEST priority; among
/// equal priorities the lowest stamp (round robin), then the lowest index. `None` when no eligible task holds a priority.
pub fn priority_next(cands: &[(Option<u8>, bool, u64)]) -> Option<usize> {
    let mut best: Option<(u8, u64, usize)> = None;
    for (i, &(prio, eligible, stamp)) in cands.iter().enumerate() {
        let (true, Some(p)) = (eligible, prio) else { continue };
        let better = match best {
            None => true,
            Some((bp, bs, _)) => p > bp || (p == bp && stamp < bs),
        };
        if better {
            best = Some((p, stamp, i));
        }
    }
    best.map(|(_, _, i)| i)
}

/// **PRIORITY INHERITANCE OVER CALL (F10 PI, the pure decision).** `own[i]` is task `i`'s own priority (`None`: outside the priority tier), `partition[i]` its
/// scheduling partition, `calls` the `(caller, receiver)` edges of every call whose caller is still blocked in it. The answer is each task's EFFECTIVE priority: the
/// highest of its own and that of every task blocked in a call to it, TRANSITIVELY (a server that is itself blocked calling another server passes on what it
/// inherited), and only along edges inside ONE partition (SCHED-DOMAIN-1: a partition's ready set and priorities never decide what another partition runs).
/// `None < Some(_)`, so a best-effort server called by a prioritised client joins the tier at the client's priority while it serves. Edges naming an index out of range
/// are ignored. Relaxation to the fixed point: each pass can only raise a value, and after `k` passes every value is at least the maximum over call chains of
/// length `k`; a simple chain has fewer than `own.len()` edges, so `own.len()` passes reach the fixed point (cycles included).
pub fn inherited_priorities(own: &[Option<u8>], partition: &[u64], calls: &[(usize, usize)]) -> Vec<Option<u8>> {
    let mut eff = own.to_vec();
    for _ in 0..own.len() {
        let mut changed = false;
        for &(c, r) in calls {
            let (Some(&pc), Some(&pr), Some(&v)) = (partition.get(c), partition.get(r), eff.get(c)) else { continue };
            if pc != pr {
                continue;
            }
            if let Some(e) = eff.get_mut(r) {
                if v > *e {
                    *e = v;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    eff
}

impl Kernel {
    /// **Every task's effective priority (F10 PI)**: `(ids, effective priority, partition)` in task-id order, from [`inherited_priorities`] over the live call edges.
    pub(crate) fn priority_view(&self) -> (Vec<u64>, Vec<Option<u8>>, Vec<u64>) {
        let ids: Vec<u64> = self.tasks.keys().copied().collect();
        let own: Vec<Option<u8>> = self.tasks.values().map(|t| t.core(&self.spaces.obj_ram).prio).collect();
        let parts: Vec<u64> = self
            .tasks
            .values()
            .map(|t| t.x(&self.spaces.obj_ram).sched_partition.unwrap_or(if t.core(&self.spaces.obj_ram).aspace_root == 0 { KERNEL_ASPACE_ROOT } else { t.core(&self.spaces.obj_ram).aspace_root }))
            .collect();
        let edges: Vec<(usize, usize)> =
            self.call_edges().into_iter().filter_map(|(c, r)| Some((ids.binary_search(&c).ok()?, ids.binary_search(&r).ok()?))).collect();
        let eff = inherited_priorities(&own, &parts, &edges);
        (ids, eff, parts)
    }

    /// A task's EFFECTIVE priority (F10 PI): its own, raised by every task blocked in a call to it within its partition, transitively. `None`: outside the tier or no such task.
    pub fn effective_priority(&self, id: u64) -> Option<u8> {
        let (ids, eff, parts) = self.priority_view();
        let mut found = None;
        for ((&t, &p), _) in ids.iter().zip(eff.iter()).zip(parts.iter()) {
            if t == id {
                found = p;
            }
        }
        found
    }

    /// **Set a task's maximum controlled priority under the schedule authority** (the boot-time act: the root of the MCP tree). `Denied`
    /// without the authority, `Invalid` for an unknown task, otherwise `Ok(previous MCP)`.
    pub fn set_task_mcp_sealed(&mut self, auth: &SealedCap, task: u64, mcp: u8) -> SysResult {
        if !self.schedule_authority(auth) {
            return SysResult::Denied;
        }
        match self.tasks.get_mut(&task) {
            Some(t) => SysResult::Ok(u64::from(t.update_x(&mut self.spaces.obj_ram, |p| core::mem::replace(&mut p.mcp, mcp)))),
            None => SysResult::Invalid,
        }
    }

    /// The common check of the two calls below: `authority_cap` is a verified TASK capability with WRITE naming `authority_task` (so a task
    /// cannot borrow another task's MCP), `target_cap` the same for the target, both tasks exist. Returns `(target, authority's MCP)`.
    fn mcp_gate(&self, authority_task: u64, authority_cap: &SealedCap, target_cap: &SealedCap) -> Result<(u64, u8), SysResult> {
        let ok = |c: &SealedCap| self.cap_verify(c) && c.kind() == ObjKind::Task && c.allows(Rights::WRITE);
        if !ok(authority_cap) || !ok(target_cap) || authority_cap.object() != authority_task {
            return Err(SysResult::Denied);
        }
        let target = target_cap.object();
        match (self.tasks.get(&authority_task), self.tasks.contains_key(&target)) {
            (Some(a), true) => Ok((target, a.x(&self.spaces.obj_ram).mcp)),
            _ => Err(SysResult::Invalid),
        }
    }

    /// **Set a task's priority (seL4 `TCB_SetPriority`).** `authority_task` presents its own TASK capability and a TASK capability for
    /// `target`; the priority conferred may not exceed the authority's maximum controlled priority (`Denied` otherwise, nothing changes).
    /// The task joins the strict-priority tier, which runs before the best-effort stride tier and after the real-time (EDF) tier.
    pub fn set_task_priority(&mut self, authority_task: u64, authority_cap: &SealedCap, target_cap: &SealedCap, prio: u8) -> SysResult {
        let (target, mcp) = match self.mcp_gate(authority_task, authority_cap, target_cap) {
            Ok(x) => x,
            Err(e) => return e,
        };
        if prio > mcp {
            return SysResult::Denied;
        }
        // PLANT (`plant_sched_prio_writer_dropped`): this writer of the priority does nothing
        if let Some(t) = self.tasks.get_mut(&target).filter(|_| !cfg!(feature = "plant_sched_prio_writer_dropped")) {
            t.update_core(&mut self.spaces.obj_ram, |p| p.prio = Some(prio));
        }
        SysResult::Ok(u64::from(prio))
    }

    /// **Set another task's maximum controlled priority (seL4 `TCB_SetMCPriority`)**: the value may not exceed the authority's own MCP, so
    /// authority over priorities only ever narrows down a delegation chain.
    pub fn set_task_mcp(&mut self, authority_task: u64, authority_cap: &SealedCap, target_cap: &SealedCap, mcp: u8) -> SysResult {
        let (target, amcp) = match self.mcp_gate(authority_task, authority_cap, target_cap) {
            Ok(x) => x,
            Err(e) => return e,
        };
        if mcp > amcp {
            return SysResult::Denied;
        }
        if let Some(t) = self.tasks.get_mut(&target) {
            t.update_x(&mut self.spaces.obj_ram, |p| p.mcp = mcp);
        }
        SysResult::Ok(u64::from(mcp))
    }

    /// Return a task to the best-effort tier (no priority), under the schedule authority.
    pub fn clear_task_priority_sealed(&mut self, auth: &SealedCap, task: u64) -> SysResult {
        if !self.schedule_authority(auth) {
            return SysResult::Denied;
        }
        match self.tasks.get_mut(&task) {
            Some(t) => {
                t.update_core(&mut self.spaces.obj_ram, |p| p.prio = None);
                SysResult::Ok(0)
            }
            None => SysResult::Invalid,
        }
    }

    /// A task's priority (`None`: not in the priority tier, or no such task) and maximum controlled priority.
    pub fn task_priority(&self, id: u64) -> Option<u8> {
        self.tasks.get(&id).and_then(|t| t.core(&self.spaces.obj_ram).prio)
    }
    pub fn task_mcp(&self, id: u64) -> Option<u8> {
        self.tasks.get(&id).map(|t| t.x(&self.spaces.obj_ram).mcp)
    }

    /// **F29 S2: the partition a task runs in, as the priority tier sees it**: its scheduling partition, else its box's address-space root, else [`KERNEL_ASPACE_ROOT`] (the one definition
    /// `priority_view` and the dispatch share).
    fn pi_partition(&self, t: &Task) -> u64 {
        let c = t.core(&self.spaces.obj_ram);
        t.x(&self.spaces.obj_ram).sched_partition.unwrap_or(if c.aspace_root == 0 { KERNEL_ASPACE_ROOT } else { c.aspace_root })
    }

    /// **F29 S2: can the priority tier run this task now?** Runnable, not real-time, within its scheduling-context budget, and inside the window's partition when one is given.
    fn pi_eligible(&self, id: u64, t: &Task, part: u64, partition: Option<u64>) -> bool {
        let c = t.core(&self.spaces.obj_ram);
        c.runnable && c.rt.is_none() && self.o.sc_ok(&self.spaces.obj_ram, id, c.passive) && partition.is_none_or(|p| p == part)
    }

    /// **F29 S2: the steps a chain walk may take.** A call chain is a path in a graph whose every task has at most ONE outgoing edge, so it visits at most `MAX_TASKS` distinct tasks
    /// before it ends or repeats (a cycle); `MAX_TASKS` visits therefore cover every task a walk can ever reach (a repeat only revisits). PLANT (`plant_f29_s2_truncate`): a walk that gives up after 32 steps (a chain-truncating cap): a deep
    /// chain then lends nothing past the cap (the equivalence test must convict it).
    const PI_WALK_STEPS: usize = if cfg!(feature = "plant_f29_s2_truncate") { 32 } else { crate::MAX_TASKS };

    /// **F29 S2: the priority tier's decision, with NO collection built** (allocation-free; `pick_priority` and the audit hook `priority_pick_walk` call it). The decision is the one
    /// `priority_view` + `priority_next` took: the eligible task with the highest EFFECTIVE priority (its own, raised by every task blocked in a call chain that reaches it, inside one
    /// partition: PI-BOUND-1 keeps the transitive semantics exactly), ties to the lowest `stamp` (round robin), then the lowest id.
    ///
    /// Why a walk gives the same answer as the fixed point: a task's effective priority is the highest OWN priority among the tasks whose call chain reaches it (itself included) with
    /// the whole chain in its partition. So instead of building `eff[]`, walk the chain of every task that has an own priority `p`, and offer `(p, stamp, id)` for every task
    /// the chain reaches: the best offer over all walks is the best `(effective priority, stamp, id)` over all tasks, because a task's tie key `(stamp, id)` does not depend on which
    /// chain reached it and a smaller `p` offered to the same task is always beaten by the larger one. COST: one walk per task, each at most [`Kernel::PI_WALK_STEPS`] steps, so at most
    /// `MAX_TASKS * MAX_TASKS` steps in the worst case (a chain of every task), and ONE step per task when nothing is blocked in a call (the normal case).
    fn pi_decide(&self, partition: Option<u64>) -> Option<(u8, u64)> {
        // PLANT (`plant_f29_s2_heap`): a leaked allocation per call (the zero-heap test must convict it).
        if cfg!(feature = "plant_f29_s2_heap") {
            core::mem::forget(core::hint::black_box(alloc::vec![0u64; 64]));
        }
        let mut best: Option<(u8, u64, u64)> = None; // (priority, stamp, id)
        for (&sid, st) in self.tasks.iter() {
            let Some(p) = st.core(&self.spaces.obj_ram).prio else { continue };
            let part = self.pi_partition(st);
            let (mut at, mut cur) = (sid, st);
            for _ in 0..Self::PI_WALK_STEPS {
                if self.pi_eligible(at, cur, part, partition) {
                    let stamp = cur.core(&self.spaces.obj_ram).stamp;
                    let better = match best {
                        None => true,
                        Some((bp, bs, bi)) => p > bp || (p == bp && (stamp < bs || (stamp == bs && at < bi))),
                    };
                    if better {
                        best = Some((p, stamp, at));
                    }
                }
                let Some(next) = self.pi_next(at) else { break };
                let Some(nt) = self.tasks.get(&next) else { break };
                // inheritance never crosses a partition (SCHED-DOMAIN-1). PLANT (`plant_f29_s2_partition`): the check dropped.
                if !cfg!(feature = "plant_f29_s2_partition") && self.pi_partition(nt) != part {
                    break;
                }
                at = next;
                cur = nt;
            }
        }
        best.map(|(p, _, id)| (p, id))
    }

    /// **F29 S2: a task's effective priority, with no collection built**: its own, raised by every chain that reaches it inside its partition (the same walk as [`Kernel::pi_decide`], asked
    /// for one task). Used by `YieldTo`, which compares the yielded-to task's effective priority with the winner's.
    fn pi_effective(&self, y: u64) -> Option<u8> {
        let Some(yt) = self.tasks.get(&y) else { return None };
        let ypart = self.pi_partition(yt);
        let mut best = yt.core(&self.spaces.obj_ram).prio;
        for (&sid, st) in self.tasks.iter() {
            let Some(p) = st.core(&self.spaces.obj_ram).prio else { continue };
            if self.pi_partition(st) != ypart {
                continue;
            }
            let mut at = sid;
            for _ in 0..Self::PI_WALK_STEPS {
                if at == y {
                    // the highest of the two (no `Option::max`: a callee the table would need a row for)
                    match best {
                        Some(b) if b >= p => {}
                        _ => best = Some(p),
                    }
                    break;
                }
                let Some(next) = self.pi_next(at) else { break };
                let Some(nt) = self.tasks.get(&next) else { break };
                if self.pi_partition(nt) != ypart {
                    break;
                }
                at = next;
            }
        }
        best
    }

    /// **AUDIT HOOK, the specification the walk is proved against: the OLD decision** (`priority_view` builds every task's effective priority from the live call edges, `priority_next` picks):
    /// the task the priority tier would run, with no side effect and no YieldTo. It allocates (that is why the dispatch no longer calls it); the equivalence tests run it beside
    /// [`Kernel::priority_pick_walk`] over generated worlds.
    pub fn priority_pick_spec(&self, partition: Option<u64>) -> Option<u64> {
        let (ids, eff, parts) = self.priority_view();
        let mut cands: Vec<(Option<u8>, bool, u64)> = Vec::with_capacity(ids.len());
        for ((&id, &prio), &part) in ids.iter().zip(eff.iter()).zip(parts.iter()) {
            let (passive, stamp) = match self.tasks.get(&id) {
                Some(t) => {
                    let c = t.core(&self.spaces.obj_ram);
                    (c.passive, c.stamp)
                }
                None => (false, 0),
            };
            let eligible = self.tasks.get(&id).is_some_and(|t| t.core(&self.spaces.obj_ram).runnable && t.core(&self.spaces.obj_ram).rt.is_none()) && self.o.sc_ok(&self.spaces.obj_ram, id, passive) && partition.is_none_or(|p| p == part);
            cands.push((prio, eligible, stamp));
        }
        let pick = priority_next(&cands)?;
        ids.get(pick).copied()
    }

    /// AUDIT HOOK: the walk's decision (the task the priority tier would run, before YieldTo), for the equivalence tests.
    pub fn priority_pick_walk(&self, partition: Option<u64>) -> Option<u64> {
        self.pi_decide(partition).map(|(_, id)| id)
    }

    /// AUDIT HOOK: the walk's effective priority of one task (`effective_priority` is the specification, via the fixed point).
    pub fn priority_effective_walk(&self, id: u64) -> Option<u8> {
        self.pi_effective(id)
    }

    /// Dispatch from the priority tier: the highest-priority eligible task (see [`priority_next`]), restricted to `partition` when one is
    /// given. Real-time tasks are never in this tier. Charges the task's scheduling context and counts the quantum.
    pub(crate) fn pick_priority(&mut self, partition: Option<u64>) -> Option<u64> {
        // F10 PI: the tier orders by EFFECTIVE priority (own, raised by the tasks blocked in a call to it inside its partition, transitively): F29 S2 walks the call chains, no collection.
        let (best_prio, mut id) = match self.pi_decide(partition) {
            Some(b) => b,
            None => return None,
        };
        // F10 YieldTo: a task yielded to runs FIRST among the tasks at the priority being served (the head of its priority queue, as seL4 places it); never ahead of a higher priority
        if let Some(y) = self.o.yield_to.take() {
            if let Some(yt) = self.tasks.get(&y) {
                let ypart = self.pi_partition(yt);
                if self.pi_eligible(y, yt, ypart, partition) && matches!(self.pi_effective(y), Some(e) if e == best_prio) {
                    id = y;
                }
            }
        }
        self.o.prio_clock = self.o.prio_clock.saturating_add(1);
        self.sc_charge_task(id);
        let clock = self.o.prio_clock;
        if let Some(t) = self.tasks.get_mut(&id) {
            t.update_core(&mut self.spaces.obj_ram, |p| {
                p.ran = p.ran.saturating_add(1);
                p.stamp = clock; // the round-robin stamp (F6F7: a full word in the task's own core, was `KernelO::stamps`)
            });
        }
        Some(id)
    }
}

// ═══════════════════════════════════════════ executable mappings and W^X (KERNEL-EXEC-MAP-1) ═══════════════════════════════════════════
//
// Until now the kernel mapped only DATA pages (`MapMemory` installs `WRITABLE | NO_EXECUTE`), so no task could ever execute anything it was handed. The
// loader needs to: code arrives in a retyped frame, the trusted loader writes it, DROPS THE WRITE RIGHT, and maps it executable. The rules, enforced in the
// mapping call itself and not only in page-table bits:
//   1. executable mappings need the MAP-EXEC authority (a capability with MAP and EXECUTE on [`EXEC_MAP_OBJECT`]) that only the boot code mints; an
//      unprivileged task holds none and cannot derive one (attenuation only removes rights);
//   2. a frame is never writable and executable at once: a request for both is refused, a writable mapping of a frame that is mapped executable is
//      refused, an executable mapping of a frame that has a writable mapping is refused;
//   3. a frame must LOSE its write right (`freeze_frame`) before it can be mapped executable, and a frozen frame can never be mapped writable.

/// The object a map-exec authority names: kind [`ObjKind::Task`], object `u64::MAX - 2`.
pub const EXEC_MAP_OBJECT: u64 = u64::MAX - 2;

/// Why a frame mapping was refused. A refused call changes nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MapError {
    /// A capability does not verify, lacks the right, or the task may not map (unknown, or parked awaiting placement).
    Denied,
    /// A malformed request: unaligned or non-canonical address, a frame capability that is not a frame.
    Invalid,
    /// The virtual address already holds a page.
    Occupied,
    /// The region has too few free frames for the request (nothing was mapped, nothing was charged).
    Exhausted,
    /// Writable and executable at once, or one while the frame is mapped the other way.
    WriteXorExecute,
    /// Executable mapping of a frame that still has its write right.
    NotFrozen,
    /// Writable mapping of a frame whose write right was dropped.
    Frozen,
    /// F7 step 3a: a page-table entry on the way to the range could not be trusted and could not be repaired (the space is suspect / poisoned): refused, nothing changed.
    Corrupt,
    /// B13: a large frame would overlap a FROZEN mapping (immutable executable code): refused by its own name, so a writable large frame cannot make frozen code writable.
    FrozenOverlap,
    /// TIME-PROT-1: the frame's LLC colour is not one the target's domain owns (see `timeprot.rs`).
    WrongColour,
}

impl Kernel {
    /// **Mint the map-exec authority** (kind Task, object [`EXEC_MAP_OBJECT`]): what lets the trusted loader map a frozen frame executable. Boot code only;
    /// the rights it carries must include MAP and EXECUTE to be honoured.
    pub fn sealed_exec_map_cap(&self, rights: Rights) -> SealedCap {
        self.cap_authority.mint(ObjKind::Task, EXEC_MAP_OBJECT, rights)
    }

    fn exec_map_authority(&self, cap: &SealedCap) -> bool {
        self.cap_verify(cap)
            && cap.kind() == ObjKind::Task
            && cap.object() == EXEC_MAP_OBJECT
            && cap.allows(Rights::MAP.union(Rights::EXECUTE))
    }

    /// A live frame object (not an untyped, not a CNode) with `need` on the capability: `(object id, physical address)`.
    /// Like `frame_of` but also accepts a 2 MiB / 1 GiB frame object, and says its size.
    pub(crate) fn frame_obj(&self, cap: &SealedCap, need: Rights) -> Result<(u64, u64, synthyrion_vmm::bigpage::PageSize), MapError> {
        let id = self.obj_cap(cap, need, false).map_err(|_| MapError::Denied)?;
        self.frame_obj_by_id(id)
    }

    /// The frame object `id` (the authority was established by the caller): `(id, physical address, size)`. `Denied` for a dead object, `Invalid` for one that is not a frame.
    /// The by-pointer forms (`cs_iospace_map`) resolve the capability in the caller's CSpace and come here.
    /// The frame object whose first byte is at MODEL address `phys` (a 4 KiB or large frame), found by scanning the objects; `None` when no live frame starts there. Used where a leaf's host
    /// address must be turned back into the frame it maps (binding an IO space to a guest that already has pages): rare, not a hot path.
    pub(crate) fn frame_obj_by_phys(&self, phys: u64) -> Option<u64> {
        // R15-H3: one counted walk of the header frames (`ObjMap::frame_id_at_phys`): the smallest matching id, which is the one the ascending `ids()` walk it replaces met first
        // exact for <= RECOVER_MAX unnameable slots; above that the smallest id is not certain, so the answer is NONE (the caller treats it as "no frame object there": refused), the faults counted by the scan
        // PLANT (`plant_r15_recover_partial`): the partial answer is returned instead
        let (best, complete) = self.o.objs.frame_id_at_phys(&self.spaces, phys);
        if complete || cfg!(feature = "plant_r15_recover_partial") {
            best
        } else {
            None
        }
    }

    /// The REAL physical address of the 4 KiB frame object `id` -- alive or dying (the object destroyer asks while it is going) -- or `None` for anything that is not a plain 4 KiB frame.
    pub(crate) fn frame_real_pa(&self, id: u64) -> Option<u64> {
        let o = self.o.objs.get(&self.spaces, &id)?;
        if o.is_untyped || o.cnode || !matches!(o.payload, Payload::None) {
            return None;
        }
        let model = FRAME_ARENA_BASE.checked_add((o.first as u64).checked_mul(FRAME_SIZE)?)?;
        Some(self.spaces.real_phys(model))
    }

    pub(crate) fn frame_obj_by_id(&self, id: u64) -> Result<(u64, u64, synthyrion_vmm::bigpage::PageSize), MapError> {
        match self.o.objs.get(&self.spaces, &id) {
            Some(o) if o.dead || o.is_untyped => Err(MapError::Denied), // a region of untyped memory is not a frame (the sealed form refuses it in `obj_cap`)
            Some(o) if !o.cnode => {
                let phys = FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE));
                match o.payload {
                    Payload::None => Ok((id, phys, synthyrion_vmm::bigpage::PageSize::K4)),
                    Payload::BigFrame(s) => Ok((id, phys, s)),
                    _ => Err(MapError::Invalid),
                }
            }
            _ => Err(MapError::Invalid),
        }
    }


    /// Whether a leaf directly under the child table of the range `[virt, virt + size)` points at a FROZEN frame: a counted loop of at most 512 entries (the analyser reads loops, not iterator chains
    /// with closures). Only the entries directly under the range are looked at; a deeper frozen leaf is refused as plain `Occupied`.
    fn child_leaf_frozen(&self, root: u64, virt: u64, size: synthyrion_vmm::bigpage::PageSize) -> bool {
        let Some(sp) = self.spaces.space(root) else { return false };
        let Some(t) = sp.child_table(virt, size) else { return false };
        for i in 0..512usize {
            if let Some(pa) = sp.child_leaf_pa(t, i, size) {
                if self.spaces.frame_tab.frozen(pa) {
                    return true;
                }
            }
        }
        false
    }

    /// **Drop a frame's write right** (needs WRITE on the capability). Refused while the frame has a writable mapping (`WriteXorExecute`: the write right
    /// cannot be dropped out from under a live writer without unmapping it first). Irreversible until the object is deleted: the frame keeps its contents,
    /// `retyped_frame_write` and every writable mapping of it are refused from now on.
    pub fn freeze_frame(&mut self, frame: &SealedCap) -> Result<(), MapError> {
        let id = self.obj_cap(frame, Rights::WRITE, false).map_err(|_| MapError::Denied)?;
        self.freeze_frame_id(id)
    }

    /// The body of [`Kernel::freeze_frame`] on a frame object id (the WRITE authority was established by the caller: the sealed form above, or the by-pointer gate row 146).
    pub(crate) fn freeze_frame_id(&mut self, id: u64) -> Result<(), MapError> {
        let (id, phys, _) = self.frame_obj_by_id(id)?;
        // DEVICE-FRAME-1: a device frame has no frame-table entry (its address is outside the arena), so a freeze would report success and freeze nothing: it is refused instead
        if self.spaces.is_device(phys) {
            return Err(MapError::Denied);
        }
        if cfg!(feature = "plant_vspace_freeze_noop") {
            return Ok(()); // PLANT: the call reports success and freezes nothing
        }
        if self.map_rec_counts(phys).0 != 0 || self.iospace_frame_device_writable(id) {
            return Err(MapError::WriteXorExecute); // a CPU writer, or a device that can write it by DMA (F20)
        }
        // U-B: the flag lives on the frame table entry of the object's first frame (a frame frozen is never writable again until the object is deleted and scrubbed)
        if !self.spaces.frame_tab.set_frozen(phys, true) {
            return Err(MapError::Invalid); // the frame has no table entry: the flag did not take, so the freeze did not happen
        }
        Ok(())
    }

    /// Whether a frame object has lost its write right (needs READ); `None` for anything that is not a live frame capability.
    pub fn frame_frozen(&self, frame: &SealedCap) -> Option<bool> {
        let (_, phys, _) = self.frame_obj(frame, Rights::READ).ok()?;
        Some(self.spaces.frame_tab.frozen(phys))
    }

    /// Whether the frame object `id` has been frozen (made executable-eligible; never writable again).
    pub(crate) fn frame_id_frozen(&self, id: u64) -> bool {
        match self.o.objs.get(&self.spaces, &id) {
            Some(o) if !o.is_untyped && !o.cnode && matches!(o.payload, Payload::None | Payload::BigFrame(_)) => self.spaces.frame_tab.frozen(FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE))),
            _ => false,
        }
    }

    /// How many LIVE mappings a frame has that are writable and that are executable (needs READ): `(writable, executable)`.
    pub fn frame_mapping_counts(&self, frame: &SealedCap) -> Option<(usize, usize)> {
        let (id, phys, _) = self.frame_obj(frame, Rights::READ).ok()?;
        let _ = id;
        let (w, x) = self.map_rec_counts(phys);
        Some((usize::try_from(w).unwrap_or(usize::MAX), usize::try_from(x).unwrap_or(usize::MAX)))
    }

    /// **Map a retyped frame into a task's address space** at `virt`. `write` needs WRITE on the frame capability and a frame that has not been frozen;
    /// `exec` needs the map-exec authority in `exec_auth` and a frame that HAS been frozen. Both at once is `WriteXorExecute`, always. The page is
    /// installed `PRESENT | USER`, plus `WRITABLE` for a writable mapping and minus `NO_EXECUTE` for an executable one, so the page-table bits agree with
    /// the rule the call enforced. The mapping holds a reference on the frame, so unmapping it never frees memory the untyped still owns.
    pub fn map_frame(&mut self, task: u64, frame: &SealedCap, virt: u64, write: bool, exec: bool, exec_auth: Option<&SealedCap>) -> Result<(), MapError> {
        if write && exec {
            return Err(MapError::WriteXorExecute);
        }
        let (id, phys, _) = self.frame_obj(frame, Rights::MAP)?;
        self.map_frame_inner(task, id, phys, frame.allows(Rights::WRITE), virt, write, exec, exec_auth)
    }

    /// **MAP by pointer** (seL4 `Page_Map`): the frame capability is the one `(cptr, depth)` names in `task`'s own CSpace (a `Memory` capability with MAP; WRITE
    /// for a writable mapping); the page goes into `target`'s address space. Every rule of [`Kernel::map_frame`] applies unchanged.
    #[allow(clippy::too_many_arguments)] // arguments mirror the seL4 operation's own parameter list; a parameter struct would only rename them
    pub fn cs_map_frame(&mut self, task: u64, cptr: u64, depth: u8, target: u64, virt: u64, write: bool, exec: bool, exec_auth: Option<&SealedCap>) -> Result<(), MapError> {
        if write && exec {
            return Err(MapError::WriteXorExecute);
        }
        #[cfg(not(feature = "plant_noroot_map"))]
        let held = self.cs_cap(task, cptr, depth);
        #[cfg(feature = "plant_noroot_map")]
        let held = self.cs_cap_any_task(task, cptr, depth); // PLANT: see cs_cap_any_task
        let (kind, object, rights, _) = held.map_err(|_| MapError::Denied)?;
        if kind != ObjKind::Memory || !rights.contains(Rights::MAP) {
            return Err(MapError::Denied);
        }
        let phys = match self.o.objs.get(&self.spaces, &object) {
            Some(o) if !o.dead && !o.is_untyped && !o.cnode && matches!(o.payload, Payload::None | Payload::BigFrame(_)) => FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE)),
            Some(o) if o.dead => return Err(MapError::Denied),
            _ => return Err(MapError::Invalid),
        };
        self.map_frame_inner(target, object, phys, rights.contains(Rights::WRITE), virt, write, exec, exec_auth)
    }

    /// The shared body of `map_frame` and `cs_map_frame`; both refuse `write && exec` BEFORE resolving the frame, so it is not asked again here.
    /// **ANONYMOUS MEMORY, charged to a named region** (F6/F7-d). Map `len` bytes of fresh, zeroed, writable, never-executable memory at `virt` in `task`'s address space, taking every frame from
    /// the untyped region `ut` (needs WRITE): they are retyped Frame objects, charged to it, unmapped and scrubbed when the region is revoked. All or nothing: a range that is not page
    /// aligned, not canonical or already mapped is refused, a request over [`MAX_MAP_PAGES`] pages is `Invalid`, a region with too few free frames is `Exhausted`, and a refusal maps
    /// and charges nothing. This replaces `MapMemory` mode 0 (anonymous), which takes frames from the allocator uncharged and is closed by `seal_object_creation`.
    pub fn map_anonymous_from(&mut self, task: u64, ut: &SealedCap, virt: u64, len: u64) -> Result<(), MapError> {
        let id = self.obj_cap(ut, Rights::WRITE, true).map_err(|_| MapError::Denied)?;
        self.map_anon_ids(task, id, virt, len)
    }

    /// The body of [`Kernel::map_anonymous_from`] on a region id (the authority was established by the caller).
    pub(crate) fn map_anon_ids(&mut self, task: u64, id: u64, virt: u64, len: u64) -> Result<(), MapError> {
        let root = match self.tasks.get(&task) {
            Some(t) if !t.core(&self.spaces.obj_ram).awaiting_placement => {
                if t.core(&self.spaces.obj_ram).aspace_root == 0 {
                    KERNEL_ASPACE_ROOT
                } else {
                    t.core(&self.spaces.obj_ram).aspace_root
                }
            }
            _ => return Err(MapError::Denied),
        };
        let pages = self.check_free_range(root, virt, len, false).map_err(|e| match e { SysResult::Denied => MapError::Occupied, SysResult::WouldBlock => MapError::Exhausted, _ => MapError::Invalid })? as usize;
        // charge every frame first (a region too small fails here, before anything is mapped)
        let hdr_mark = self.hdr_mark(id); // ANON-LEAK-FIX-1: the header frames the region holds NOW, so a refusal can give back the ones this call carves
        let mut made: Vec<(u64, u64)> = Vec::with_capacity(pages);
        let mut left = pages;
        while left > 0 {
            let n = left.min(MAX_RETYPE);
            match self.retype_in_domain(id, RetypeKind::Frame, n, Some(root)) {
                Ok(v) => made.extend(v.iter().filter_map(|m| self.o.objs.get(&self.spaces, &m.cid).map(|o| (m.cid, FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE)))))),
                Err(e) => {
                    self.anon_undo(id, &made, hdr_mark);
                    return Err(match e {
                        ObjError::Exhausted | ObjError::Revoking => MapError::Exhausted,
                        ObjError::Denied => MapError::Denied,
                        ObjError::Invalid => MapError::Invalid,
                    });
                }
            }
            left -= n;
        }
        for (i, (cid, phys)) in made.iter().enumerate() {
            let v = virt.saturating_add((i as u64).saturating_mul(FRAME_SIZE));
            if let Err(e) = self.map_frame_inner(task, *cid, *phys, true, v, true, false, None) {
                // unreachable after the range check; undo rather than leak if it ever happens
                self.anon_undo(id, &made, hdr_mark);
                return Err(e);
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)] // arguments mirror the seL4 operation's own parameter list; a parameter struct would only rename them
    fn map_frame_inner(&mut self, task: u64, id: u64, phys: u64, may_write: bool, virt: u64, write: bool, exec: bool, exec_auth: Option<&SealedCap>) -> Result<(), MapError> {
        let size = match self.o.objs.get(&self.spaces, &id).map(|o| o.payload) {
            Some(Payload::BigFrame(sz)) => sz,
            _ => synthyrion_vmm::bigpage::PageSize::K4,
        };
        if write && !may_write {
            return Err(MapError::Denied);
        }
        // DEVICE-FRAME-1: a device frame is for GUEST spaces (EPT / NPT / stage-2, mapped uncached and never executable). A CPU page-table entry carries no memory-type bits here and its
        // address would be the frame's MODEL address, so mapping one into a task is refused on every path (data, big and executable alike).
        if self.spaces.is_device(phys) {
            return Err(MapError::Denied);
        }
        if !self.colour_allows(task, phys) {
            return Err(MapError::WrongColour);
        }
        if self.table_owner(phys).is_some() {
            return Err(MapError::Denied); // a donated page-table page is never a data mapping
        }
        let frozen = self.spaces.frame_tab.frozen(phys);
        // U-C: the W^X questions are two reads of the frame's table entry (writer and executor counters), not a scan of its mappings
        let (live_writers, live_executors) = self.map_rec_counts(phys);
        if write {
            if frozen {
                return Err(MapError::Frozen);
            }
            if live_executors != 0 {
                return Err(MapError::WriteXorExecute);
            }
        }
        if exec {
            match exec_auth {
                Some(a) if self.exec_map_authority(a) => {}
                _ => return Err(MapError::Denied),
            }
            if !frozen && !cfg!(feature = "plant_vspace_wx") {
                return Err(MapError::NotFrozen);
            }
            // F20: a frame some device can WRITE is never executable by the CPU (DMA cannot author code that then runs).
            if self.iospace_frame_device_writable(id) {
                return Err(MapError::WriteXorExecute);
            }
            if live_writers != 0 && !cfg!(feature = "plant_vspace_wx") {
                return Err(MapError::WriteXorExecute); // PLANT `plant_vspace_wx`: an executable mapping over a live writable one
            }
        }
        let root = match self.tasks.get(&task) {
            Some(t) if !t.core(&self.spaces.obj_ram).awaiting_placement => {
                if t.core(&self.spaces.obj_ram).aspace_root == 0 {
                    KERNEL_ASPACE_ROOT
                } else {
                    t.core(&self.spaces.obj_ram).aspace_root
                }
            }
            _ => return Err(MapError::Denied),
        };
        if !synthyrion_vmm::is_canonical(virt) || virt & (size.bytes() - 1) != 0 {
            return Err(MapError::Invalid);
        }
        // F28d step 4: on a real-memory kernel a legacy tree is born / topped up IN THE TABLE WINDOW before this map (arena frames); a refusal is named (`Exhausted`, counted), never a heap table
        let spare = usize::from(!self.map_rec_room_for_map(root)); // a spare supply frame only when the map would otherwise draw a record frame (2 records)
        self.spaces.pool_domain = self.window_pool_domain(root);
        if self.spaces.legacy_window_prepare(root, virt, 1, spare, 0).is_err() {
            return Err(MapError::Exhausted);
        }
        if matches!(size, synthyrion_vmm::bigpage::PageSize::K4) {
            if let Some(sp) = self.spaces.space(root) {
                if sp.translate(virt).is_some() {
                    return Err(MapError::Occupied);
                }
            }
        } else {
            // B13 / F7 step 3a: a large frame is checked against the ONE range it would cover (`range_occupancy`: at most 4 table levels and one scan of 512 entries, however many mappings the space has,
            // and no cap on that number): alignment, W^X, overlap, and overlap with a FROZEN mapping by its own name.
            let new = synthyrion_vmm::bigpage::Map { va: virt, pa: phys, size, write, exec, frozen: false };
            // an entry that fails its check word is repaired and the range asked again ONCE; still unreadable is `Corrupt`, never a blanket `Occupied`
            let occ = self.spaces.edit(root, |sp| sp.range_occupancy_healing(virt, size)).unwrap_or(synthyrion_vmm::Occupancy::Free);
            match occ {
                synthyrion_vmm::Occupancy::Unreadable => return Err(MapError::Corrupt),
                synthyrion_vmm::Occupancy::Invalid => return Err(MapError::Invalid),
                _ => {}
            }
            // U-B: a leaf is frozen when the frame it points at is (the flag on that frame's table entry), not when a recorded mapping address says so
            let frozen = match occ {
                synthyrion_vmm::Occupancy::Leaf { pa, .. } => self.spaces.frame_tab.frozen(pa),
                synthyrion_vmm::Occupancy::Children(_) => self.child_leaf_frozen(root, virt, size),
                _ => false,
            };
            #[cfg(feature = "plant_big_map_nocheck")]
            let _ = (&occ, &new, frozen); // the plant: the large mapping is not checked against the space
            #[cfg(not(feature = "plant_big_map_nocheck"))]
            if let Err(e) = synthyrion_vmm::bigpage::check_range(&new, &occ, frozen) {
                return Err(big_error_to_map_error(e));
            }
        }
        let mut flags = synthyrion_vmm::PRESENT | synthyrion_vmm::USER;
        if write || (exec && cfg!(feature = "plant_childcode_wx")) || cfg!(feature = "plant_charged_ro_leaf_writable") {
            flags |= synthyrion_vmm::WRITABLE; // PLANT `plant_childcode_wx`: an executable leaf is also writable; PLANT `plant_charged_ro_leaf_writable` (replaces the loader-side `rootas_plant_rowrite`): a read-only leaf is written writable
        }
        if !exec {
            flags |= synthyrion_vmm::NO_EXECUTE;
        }
        // LLC-2: the tables this mapping allocates come from the mapping domain's colours (refused, nothing written, when its pool cannot cover them).
        let leaf_level = match size {
            synthyrion_vmm::bigpage::PageSize::K4 => 1,
            synthyrion_vmm::bigpage::PageSize::M2 => 2,
            synthyrion_vmm::bigpage::PageSize::G1 => 3,
        };
        if !self.reserve_tables_with(root, virt, 1, leaf_level, 2) {
            return Err(MapError::Exhausted);
        }
        // L1: the PML4 slots the kernel fills itself (the supervisor half, a space's boot image) are never a user mapping
        if self.virt_in_half(root, virt) {
            return Err(MapError::Invalid);
        }
        // F24 charged tables: a space whose tables come from donated frames refuses a map the donated frames cannot cover (EXHAUSTED, nothing installed). U-C: when the mapper has no free mapping record,
        // the donated frames must ALSO cover the next record frame (one more than the tables), so the refusal comes BEFORE any table is built: a map is never half installed, its tables taken and
        // only its record refused. (No arithmetic: `have == need` with a record frame still to draw is the one extra case.)
        let rec_frame_needed = !self.map_rec_room_for_map(root);
        if let Some(sp) = self.spaces.space(root) {
            if let Some(have) = sp.table_supply_len() {
                let need = if matches!(size, synthyrion_vmm::bigpage::PageSize::K4) { sp.tables_needed(virt, 1) } else { sp.tables_needed(virt, leaf_level) };
                if have < need || (rec_frame_needed && have == need && !cfg!(feature = "plant_uc_record_from_arena") && !cfg!(feature = "plant_uc2a_no_donation_check")) {
                    return Err(MapError::Exhausted);
                }
            }
        }
        // U-C: the mapping record is drawn from the mapper's own charged record frames; with none to be had the map is refused BEFORE anything is installed. HEAP-UC 2a F2: a map takes TWO records (the
        // frame-chain record and the task's region record), so `rec_frame_needed` above and this check ask for both
        if !self.map_rec_available(root) {
            return Err(MapError::Exhausted);
        }
        let installed = if matches!(size, synthyrion_vmm::bigpage::PageSize::K4) { self.spaces.edit(root, |sp| sp.map(virt, phys, flags)) } else { self.spaces.edit(root, |sp| sp.map_large(virt, phys, flags, size)) };
        if !matches!(installed, Some(Ok(_))) {
            return Err(MapError::Invalid); // a map the tree refused, or no tree to map into: refused, nothing stored
        }
        // U-C: the record goes on the frame's chain and the writer / executor counters rise. A record that cannot be had after all (the object memory refused a word) undoes the leaf: nothing is left half mapped.
        if !self.map_rec_insert(root, phys, virt, size, write, exec) {
            let _ = if matches!(size, synthyrion_vmm::bigpage::PageSize::K4) { self.spaces.edit(root, |sp| sp.unmap(virt)) } else { self.spaces.edit(root, |sp| sp.unmap_large(virt, size)) };
            return Err(MapError::Exhausted);
        }
        // HEAP-UC 2a: the task's region record (the mapping is recorded at ITS size: 4 KiB, 2 MiB, 1 GiB). Refused after the chain record went in (the object memory refused a word, or the length cannot be recorded): the
        // chain record and the leaf are undone, nothing is left half mapped.
        #[cfg(not(feature = "plant_large_maps_unrecorded"))]
        let record = true;
        #[cfg(feature = "plant_large_maps_unrecorded")]
        let record = matches!(size, synthyrion_vmm::bigpage::PageSize::K4);
        if record && !self.region_add(task, root, virt, if matches!(size, synthyrion_vmm::bigpage::PageSize::K4) { FRAME_SIZE } else { size.bytes() }) {
            let _ = self.map_rec_remove(phys, root, virt);
            let _ = if matches!(size, synthyrion_vmm::bigpage::PageSize::K4) { self.spaces.edit(root, |sp| sp.unmap(virt)) } else { self.spaces.edit(root, |sp| sp.unmap_large(virt, size)) };
            return Err(MapError::Exhausted);
        }
        if matches!(size, synthyrion_vmm::bigpage::PageSize::K4) {
            // The object's own hold on the frame: the first mapping pins it, so releasing every mapping leaves one reference (the object's) and
            // `release_frame` never reaches the free path for memory the untyped owns.
            self.spaces.frame_tab.hold_if_none(phys);
            self.spaces.note_ref(phys);
        }
        self.table_changed(root); // L2: the hardware tables follow the tree per map
        Ok(())
    }

    /// A frame object is being deleted: remove every mapping of it from every address space and drop the object's hold, so no page table points at
    /// memory that is about to be scrubbed and re-issued.
    /// **Incremental (U-C):** at most `MAP_UNLINK_BUDGET` records of the frame's chain are removed per call (each one a leaf unmapped, a record unlinked, the counters down); `false` means the chain still
    /// holds records and the object must stay alive until a later revoke step or capability deletion calls again (the frame is never reissued while a leaf may still point at it). The work is counted in
    /// `map_unlink_work` for the revoke step to charge.
    fn unmap_frame_everywhere(&mut self, id: u64) -> bool {
        let Some(o) = self.o.objs.get(&self.spaces, &id) else { return true };
        if o.is_untyped || o.cnode {
            return true;
        }
        let size = match o.payload {
            Payload::None => synthyrion_vmm::bigpage::PageSize::K4,
            Payload::BigFrame(s) => s,
            _ => return true,
        };
        let phys = FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE));
        let mut done = 0usize;
        while done < MAP_UNLINK_BUDGET {
            let Some(MapRec { root, virt, .. }) = self.map_rec_pop(phys) else { break };
            done = done.saturating_add(1); // case (a): done < MAP_UNLINK_BUDGET (256)
            self.o.map_unlink_work = self.o.map_unlink_work.saturating_add(1);
            let gone = self
                .spaces
                .edit(root, |s| {
                    let live = s.translate(virt).is_some_and(|(p, _)| p & !size.bytes().saturating_sub(1) == phys);
                    if live {
                        let _ = if matches!(size, synthyrion_vmm::bigpage::PageSize::K4) { s.unmap(virt) } else { s.unmap_large(virt, size) };
                    }
                    live
                })
                .unwrap_or(false);
            if gone {
                // F21 U2: the frame is going: the TLB must lose its translation (queued for the arch layer)
                #[cfg(not(feature = "plant_tlb_frame_delete_unrecorded"))]
                self.o.asid.note_unmap(&mut self.spaces.obj_ram, root, virt);
            }
        }
        if self.spaces.frame_tab.chain_head(phys) != 0 {
            return false;
        }
        self.spaces.frame_tab.clear_refs(phys);
        // the frame object is gone: its flag goes with it, so the frame can be issued again unfrozen
        #[cfg(not(feature = "plant_f29_frozen_flag_kept"))]
        self.spaces.frame_tab.set_frozen(phys, false);
        true
    }
}

// ═══════════════════════════════════════════ non-interference needs the partitioned scheduler (SCHED-DOMAIN-1) ═══════════════════════════════════════════
//
// PROOF-LEAN found that the GLOBAL scheduler (`schedule_2tier`: the best ready thread of ALL threads) is not non-interfering: which thread runs depends on other
// partitions' ready sets and priorities, a timing channel no policy removes. `schedule_partitioned` is (only the window owner's tasks run, the core idles
// rather than lending the window, each partition has its own virtual time), but it falls back to the global scheduler when no partition schedule is installed.
// So the claim is made precise rather than hoped for: [`Kernel::domain_isolation`] says which of three states the kernel is in, the non-interference claim
// holds only in the first two, and [`Kernel::arm_domain_isolation`] makes the third state unreachable.

/// Which scheduling-isolation state the kernel is in. Every status report that mentions non-interference must name it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DomainIsolation {
    /// A partition schedule is installed: dispatch is per-window, per-partition. The non-interference claim applies.
    Partitioned,
    /// No schedule, but every admitted task is in ONE partition: there is nobody to interfere with. The claim applies (vacuously) until a second partition appears.
    SingleDomain,
    /// No schedule and tasks of two or more partitions are admitted: the global scheduler decides between them and leaks timing across partitions.
    /// The non-interference claim does NOT apply.
    Unprotected,
}

impl Kernel {
    /// The scheduling partition of every ADMITTED task (a task parked awaiting placement has no partition yet).
    ///
    /// **R15-H3**: it answers the one question every caller asked of the old `BTreeSet` this returned (`live_partitions`: filter, map, collect, then `len()` or `insert` + `len()`): whether the live partitions
    /// together with `joining` (when given) are MORE THAN ONE distinct partition. ONE pass over the task table with an early return, no set built (the set allocated): `first` starts at `joining`, and a
    /// partition different from it ends the pass.
    pub(crate) fn live_partitions_differ(&self, joining: Option<u64>) -> bool {
        let mut first: Option<u64> = joining;
        for t in self.tasks.values() {
            if t.core(&self.spaces.obj_ram).awaiting_placement {
                continue;
            }
            let p = match t.x(&self.spaces.obj_ram).sched_partition {
                Some(p) => p,
                None => {
                    if t.core(&self.spaces.obj_ram).aspace_root == 0 {
                        KERNEL_ASPACE_ROOT
                    } else {
                        t.core(&self.spaces.obj_ram).aspace_root
                    }
                }
            };
            match first {
                None => first = Some(p),
                Some(f) if f != p => return true,
                Some(_) => {}
            }
        }
        false
    }

    /// The partitions the admitted tasks would be in with NO scheduling-partition override (what is left once the schedule is reset: every override names a window owner).
    #[cfg(test)]
    pub(crate) fn home_partitions(&self) -> BTreeSet<u64> {
        self.tasks.values().filter(|t| !t.core(&self.spaces.obj_ram).awaiting_placement).map(|t| if t.core(&self.spaces.obj_ram).aspace_root == 0 { KERNEL_ASPACE_ROOT } else { t.core(&self.spaces.obj_ram).aspace_root }).collect()
    }

    /// The SET of live partitions: the REFERENCE the allocation-free [`Kernel::live_partitions_differ`] replaced (test only; the differential test compares them).
    #[cfg(test)]
    pub(crate) fn live_partitions(&self) -> BTreeSet<u64> {
        self.tasks
            .values()
            .filter(|t| !t.core(&self.spaces.obj_ram).awaiting_placement)
            .map(|t| t.x(&self.spaces.obj_ram).sched_partition.unwrap_or(if t.core(&self.spaces.obj_ram).aspace_root == 0 { KERNEL_ASPACE_ROOT } else { t.core(&self.spaces.obj_ram).aspace_root }))
            .collect()
    }

    /// Whether the admitted tasks would be in MORE THAN ONE partition with no scheduling-partition override: the only question the reset asks of [`Kernel::home_partitions`], answered with one pass over
    /// the task table and an early return, no set built (F29 U1). PLANT (`plant_f29_home_one_partition_always_false`): it always answers no.
    pub(crate) fn more_than_one_home_partition(&self) -> bool {
        if cfg!(feature = "plant_f29_home_one_partition_always_false") {
            return false;
        }
        let mut first: Option<u64> = None;
        for t in self.tasks.values() {
            if t.core(&self.spaces.obj_ram).awaiting_placement {
                continue;
            }
            let p = if t.core(&self.spaces.obj_ram).aspace_root == 0 { KERNEL_ASPACE_ROOT } else { t.core(&self.spaces.obj_ram).aspace_root };
            match first {
                None => first = Some(p),
                Some(f) if f != p => return true,
                Some(_) => {}
            }
        }
        false
    }

    /// **The state the non-interference claim depends on.** See [`DomainIsolation`].
    pub fn domain_isolation(&self) -> DomainIsolation {
        if !self.partition_schedule.is_empty() {
            DomainIsolation::Partitioned
        } else if !self.live_partitions_differ(None) {
            DomainIsolation::SingleDomain
        } else {
            DomainIsolation::Unprotected
        }
    }

    /// Whether admitting a task into `joining` would put the kernel in the `Unprotected` state, given that isolation is armed.
    pub(crate) fn would_split_domains(&self, joining: u64) -> bool {
        if !self.o.isolation_armed || !self.partition_schedule.is_empty() {
            return false;
        }
        // PLANT (`plant_would_split_ignores_live`): the live partitions are ignored, so a second partition is never seen
        if cfg!(feature = "plant_would_split_ignores_live") {
            return false;
        }
        self.live_partitions_differ(Some(joining))
    }

    /// Whether isolation is armed.
    pub fn domain_isolation_armed(&self) -> bool {
        self.o.isolation_armed
    }

    /// **Arm domain isolation** (needs the schedule authority; ONE-WAY; the boot path of a multi-domain system does this, B16). From now on, while no partition
    /// schedule is installed, an operation that would admit a task into a SECOND partition (`place_authorized`, an unconfined `spawn_authorized`, the legacy
    /// `spawn_weighted`) is refused, and a schedule that has tasks of several partitions cannot be reset. `Denied` without the authority; `Invalid` when the kernel
    /// is already `Unprotected` (arming cannot repair a violated configuration).
    pub fn arm_domain_isolation(&mut self, auth: &SealedCap) -> Result<(), SysResult> {
        if !self.schedule_authority(auth) {
            return Err(SysResult::Denied);
        }
        if self.domain_isolation() == DomainIsolation::Unprotected {
            return Err(SysResult::Invalid);
        }
        self.o.isolation_armed = true;
        Ok(())
    }
}

// ═══════════════════════════════════════════ kernel objects charged to untyped memory (B1) ═══════════════════════════════════════════
//
// seL4 has no kernel allocator: every kernel object is carved from an untyped region the user pays for. Here `retype` now makes TASKS and NOTIFICATIONS
// (and CNodes, frames, untypeds) that way, and `seal_object_creation` closes the ungated heap paths for them, so that afterwards no task or notification
// exists that was not charged to a region, and revoking the region deletes them (a task is retired, a notification destroyed).
//
// What is NOT yet covered, at the granularity of the mechanism: the object's STATE (the task row, the notification word, the wait queue) still lives in the
// kernel's `BTreeMap`s: the region is charged one frame for it but is not the memory behind it; scheduling contexts, badged-endpoint table entries, reply
// slots, signal slots and message queues are still created from the kernel heap. Removing the allocator altogether is the remaining work.

impl Kernel {
    /// Whether the ungated heap creators are closed.
    pub fn object_creation_sealed(&self) -> bool {
        self.o.sealed
    }

    pub(crate) fn creation_sealed(&self) -> bool {
        self.o.sealed
    }

    /// **Seal object creation** (needs the spawn authority; ONE-WAY, there is no unseal). Afterwards `spawn_weighted` / `spawn` / `spawn_rt` return 0,
    /// `spawn_authorized` / `spawn_authorized_rt` are `Denied` and `create_notification` returns 0: a task or notification can only come from `retype`.
    pub fn seal_object_creation(&mut self, auth: &SealedCap) -> Result<(), SysResult> {
        if !self.spawn_authority(auth) {
            return Err(SysResult::Denied);
        }
        self.o.sealed = true;
        Ok(())
    }

    /// The task a retyped task object holds (needs READ on the object capability); `None` for anything else.
    pub fn retyped_task_id(&self, cap: &SealedCap) -> Option<u64> {
        let id = self.obj_cap(cap, Rights::READ, false).ok()?;
        match self.o.objs.get(&self.spaces, &id)?.payload {
            Payload::Task(t) => Some(t),
            _ => None,
        }
    }

    /// F8: a bound task is configured: it can no longer be admitted (`admit_task_object` needs it fresh).
    pub(crate) fn o_fresh_remove(&mut self, tid: u64) {
        if let Some(t) = self.tasks.get_mut(&tid) {
            t.update_core(&mut self.spaces.obj_ram, |p| p.fresh = false);
        }
    }

    /// Whether `tid` is the task of a LIVE retyped task object (made out of an untyped region), as opposed to a boot-spawned task. F8: only such a task's address space may be named by a VSpace bind.
    pub(crate) fn is_retyped_task(&self, tid: u64) -> bool {
        // R15-H3: one counted walk of the header frames (`ObjMap::retyped_task_filed`), where it was `ids().into_iter().any(closure)` (an id list built, sorted and walked)
        // a FOUND task is certain; "not found" from a scan that met more than RECOVER_MAX unnameable slots is uncertain and answers `false` too (the operation it guards is refused): fail-closed, and the
        // faults were counted by the scan. Exact for <= RECOVER_MAX unnameable slots.
        let (found, _complete) = self.o.objs.retyped_task_filed(&self.spaces, tid);
        found
    }

    /// The table id a retyped paging-structure table object holds (needs MAP on the object capability); `None` for anything else.
    pub(crate) fn retyped_ept_table_id(&self, cap: &SealedCap) -> Option<u64> {
        let id = self.obj_cap(cap, Rights::MAP, false).ok()?;
        // a plain match on the header copy (the WCET analysis of ept_install_table reads this path)
        match self.o.objs.get(&self.spaces, &id) {
            Some(o) => match o.payload {
                Payload::EptTable(t) => Some(t),
                _ => None,
            },
            None => None,
        }
    }

    /// The notification a retyped notification object holds (needs READ on the object capability); `None` for anything else.
    pub fn retyped_notification(&self, cap: &SealedCap) -> Option<u64> {
        let id = self.obj_cap(cap, Rights::READ, false).ok()?;
        match self.o.objs.get(&self.spaces, &id)?.payload {
            Payload::Notification(n) => Some(n),
            _ => None,
        }
    }

    /// **Admit a retyped task** (needs the spawn authority): the task was born parked and confined; the holder of the authority (L1, after verifying the
    /// artifact) gives the verdict. `requires_sandbox = false` releases it (no address space needed, an unconfined first-party task); `true` leaves it
    /// parked for `place_authorized`. `Invalid` for a task that was not retyped or has already been admitted.
    pub fn admit_task_object(&mut self, auth: &SealedCap, task: u64, requires_sandbox: bool) -> Result<(), SysResult> {
        if !self.spawn_authority(auth) {
            return Err(SysResult::Denied);
        }
        if !self.task_fresh(task) {
            return Err(SysResult::Invalid);
        }
        // SCHED-DOMAIN-1: releasing a task unconfined puts it in the kernel partition.
        if !requires_sandbox && self.would_split_domains(KERNEL_ASPACE_ROOT) {
            return Err(SysResult::Denied);
        }
        if let Some(t) = self.tasks.get_mut(&task) {
            t.update_core(&mut self.spaces.obj_ram, |p| p.fresh = false);
            t.update_core(&mut self.spaces.obj_ram, |p| p.requires_sandbox = requires_sandbox);
            t.update_core(&mut self.spaces.obj_ram, |p| p.awaiting_placement = requires_sandbox);
        }
        Ok(())
    }

    /// A frame object that may become a page-table page: a live 4 KiB frame that is not already one, not frozen, not mapped anywhere and not writable by a device. Returns its model address.
    fn table_candidate(&self, id: u64) -> Result<u64, SysResult> {
        let (id, phys, size) = self.frame_obj_by_id(id).map_err(|_| SysResult::Denied)?;
        if size != synthyrion_vmm::bigpage::PageSize::K4 || self.table_owner(phys).is_some() || self.spaces.frame_tab.frozen(phys) || self.spaces.is_device(phys) {
            return Err(SysResult::Invalid);
        }
        if self.spaces.frame_tab.map_count(phys) != 0 || self.iospace_frame_device_writable(id) {
            return Err(SysResult::Invalid);
        }
        Ok(phys)
    }

    /// **F24 root path: give an admitted, confined task an address space of its OWN, its root table a frame the caller retyped** (row 142; the schedule authority and the frame's WRITE right are checked
    /// by the gate). The new tree's root IS that frame (its model address is the root, its real address the CR3), so the root table is charged to the untyped it was retyped from; the space is born in
    /// SUPPLIED mode: every further table page must be donated with [`Kernel::vspace_donate_table`] (a map the donated frames cannot cover is `Exhausted`). `Invalid`: the task does not exist, is still
    /// fresh, is not parked awaiting placement, the frame cannot be a table page, or its root is already a tree. `Err(Denied, root)`: placing it would put a second partition into an armed,
    /// unscheduled kernel (the caller installs a partition schedule naming `root`, then calls again). A refusal changes nothing. Returns the root.
    pub(crate) fn vspace_place_task(&mut self, task: u64, pml4_frame: u64) -> Result<u64, (SysResult, u64)> {
        let Some(t) = self.tasks.get(&task) else { return Err((SysResult::Invalid, 0)) };
        let tc = t.core(&self.spaces.obj_ram);
        if tc.fresh || !tc.awaiting_placement {
            return Err((SysResult::Invalid, 0));
        }
        let root = if cfg!(feature = "plant_vspace_shares_root") {
            KERNEL_ASPACE_ROOT // PLANT: the child is put into the kernel's own tree
        } else {
            match self.table_candidate(pml4_frame) {
                Ok(phys) => phys,
                Err(e) => return Err((e, 0)),
            }
        };
        if !cfg!(feature = "plant_vspace_shares_root") && self.spaces.space(root).is_some() {
            return Err((SysResult::Invalid, root));
        }
        if !cfg!(feature = "plant_vspace_no_split_check") && self.would_split_domains(root) {
            return Err((SysResult::Denied, root));
        }
        // F7 step 3b-3a: with a table window attached the tree is born CHARGED in it (the root table and its sidecar are two frames of the root's untyped); a kernel that requires a window and has none REFUSES. Both are
        // decided, and the room checked, before anything changes. `WouldBlock` is how this refusal says EXHAUSTED (the gate row reports it so).
        let in_window = match self.table_mode() {
            Ok(m) => m,
            Err(_) => return Err((SysResult::Invalid, 0)),
        };
        if in_window && (!self.sidecar_room_one(pml4_frame) || !self.spaces.table_emu_room(1)) {
            return Err((SysResult::WouldBlock, 0));
        }
        if in_window {
            let side = self.predict_sidecar(pml4_frame);
            if !self.spaces.window_covers(root, side) {
                return Err((SysResult::WouldBlock, 0)); // the window does not cover the pair: nothing was carved, nothing placed
            }
        }
        // BYROOT-1 unit 3/3: a root the table has no room for is refused BEFORE anything changes (`WouldBlock` is how this call says EXHAUSTED)
        if !cfg!(feature = "plant_vspace_shares_root") && !self.spaces.roots.has_room_for(root) {
            return Err((SysResult::WouldBlock, 0));
        }
        if !self.place_inner(task, root) {
            return Err((SysResult::Invalid, 0));
        }
        if in_window && !cfg!(feature = "plant_vspace_shares_root") {
            let carved = self.carve_sidecar(pml4_frame);
            let staged = match carved {
                Ok(sidecar) => self.spaces.stage_root(root, sidecar),
                Err(_) => false,
            };
            if !staged {
                return Err((SysResult::WouldBlock, 0)); // unreachable after the room checks above; the placement is left as the checks found it
            }
        }
        if !cfg!(feature = "plant_vspace_shares_root") {
            // F7: the tree is CHARGED -- its root table is the frame the caller retyped; declared before the tree exists so the census records it as charged, not heap-born
            if !self.spaces.charge_root(root) || self.spaces.ensure_tree(root).is_err() {
                return Err((SysResult::WouldBlock, 0)); // unreachable after the room check above; the refusal is typed anyway
            }
            // PLANT (`plant_vspace_table_uncharged`): the space is not put into SUPPLIED mode, so its tables come from the kernel's own bump source and are charged to nobody
            if !cfg!(feature = "plant_vspace_table_uncharged") && self.spaces.edit(root, |sp| sp.use_table_supply()).is_none() {
                return Err((SysResult::WouldBlock, 0));
            }
        }
        if !cfg!(feature = "plant_vspace_shares_root") {
            // F29 R15: the arch record is allocated once at build (`KernelO::sized`), never lazily on this gate path (`is_charged` reads the root table's birth class)
            #[cfg(feature = "plant_charged_forever")]
            if let Some(a) = self.o.arch.as_mut() {
                a.charged_forever |= 1u64 << ((root >> 12) & 63);
            }
        }
        self.table_changed(root); // L1/L2: the new root table (supervisor half included) reaches the hardware tables
        Ok(root)
    }

    /// **Donate a retyped frame as a page-table page of `task`'s own space** (row 148). The frame must be a free 4 KiB frame ([`Kernel::table_candidate`]); it joins the space's table supply and is a table page
    /// from now on (never mapped as data). `Invalid` for a task with no space of its own or a frame that cannot be a table page. Revoking the untyped it came from destroys the space (the tasks in it are parked).
    pub(crate) fn vspace_donate_table(&mut self, task: u64, frame: u64) -> Result<(), SysResult> {
        let Some(root) = self.own_space_root(task) else { return Err(SysResult::Invalid) };
        let phys = self.table_candidate(frame)?;
        // F7 step 3b-3a: a CHARGED tree keeps this table in the table window and charges its sidecar frame to the same untyped. Refused (`WouldBlock`, which the gate row reports as EXHAUSTED) with nothing
        // changed when the untyped has no frame left for the sidecar or the emulation's bound is reached.
        let charged = match self.spaces.space(root) {
            Some(sp) => sp.store().is_charged(),
            None => false,
        };
        if charged {
            if !self.sidecar_room_one(frame) || !self.spaces.table_emu_room(1) {
                return Err(SysResult::WouldBlock);
            }
            let side = self.predict_sidecar(frame);
            let covers = crate::tablemem::BUG_NO_COVERS || self.spaces.space(root).is_some_and(|sp| sp.can_provide_table_frame(phys, side));
            if !covers {
                self.spaces.win.refusals = self.spaces.win.refusals.saturating_add(1);
                return Err(SysResult::WouldBlock); // the window does not cover the pair: nothing was carved
            }
            let Ok(sidecar) = self.carve_sidecar(frame) else { return Err(SysResult::WouldBlock) };
            let given = if crate::tablemem::BUG_SIDECAR_DROPPED { phys } else { sidecar };
            if !self.spaces.edit(root, |sp| sp.provide_table_frame(phys, given)).unwrap_or(false) {
                self.spaces.win.refusals = self.spaces.win.refusals.saturating_add(1);
                return Err(SysResult::WouldBlock);
            }
            self.spaces.table_emu_frames = self.spaces.table_emu_frames.saturating_add(1);
        }
        if self.spaces.edit(root, |sp| sp.add_table_frames(&[phys])).is_none() {
            return Err(SysResult::WouldBlock);
        }
        #[cfg(not(feature = "plant_f28d_owner_hook_dropped"))]
        self.spaces.note_table_frames(root, &[phys]);
        Ok(())
    }

    /// Whether charged tables are made now: `Ok(true)` with a window attached, `Ok(false)` (heap tables) with none, and `NoTableWindow` when this kernel REQUIRES a window (it is built over real memory) and has none.
    pub(crate) fn table_mode(&self) -> Result<bool, crate::tablemem::TableError> {
        if self.spaces.table_window {
            return Ok(true);
        }
        #[cfg(not(feature = "plant_table_window_required_ignored"))]
        if self.spaces.table_window_required && !self.spaces.mem_map.is_empty() {
            return Err(crate::tablemem::TableError::NoTableWindow);
        }
        Ok(false)
    }

    /// Whether the untyped each of the frame objects `ids` came from has a free frame for ONE sidecar per listed frame (the frames charged together to one untyped are summed): a charge that would not fit is
    /// found BEFORE anything is changed.
    pub(crate) fn sidecar_room(&self, ids: &[u64]) -> bool {
        if cfg!(feature = "plant_sidecar_uncharged") {
            return true; // the plant: nobody checks the sidecar's room, so a donation the untyped cannot pay for is accepted
        }
        for (k, id) in ids.iter().enumerate() {
            let Some(parent) = self.o.objs.get(&self.spaces, id).and_then(|o| o.parent) else { return false };
            if ids.iter().take(k).any(|j| self.o.objs.get(&self.spaces, j).and_then(|o| o.parent) == Some(parent)) {
                continue; // this untyped was already counted with the first frame that came from it
            }
            let need = ids.iter().filter(|j| self.o.objs.get(&self.spaces, j).and_then(|o| o.parent) == Some(parent)).count();
            match self.o.objs.get(&self.spaces, &parent) {
                Some(u) if !u.dead && !u.revoking && u.free() >= need && !self.spaces.holds_region(u.first, u.frames) => {}
                _ => return false,
            }
        }
        true
    }

    /// **R15-H3: [`Kernel::sidecar_room`] for ONE frame object**, the form the gate's paths ask (`sidecar_room(&[id])`): a list of one has nothing counted before it and the one frame is the only one charged to
    /// its untyped, so the answer is whether that untyped is alive, not revoking, holds no region of its own and has one free frame. No loop and no adaptor; the test
    /// `sidecar_room_one_is_sidecar_room_of_a_list_of_one` holds it equal to the general form over every frame object of a kernel.
    pub(crate) fn sidecar_room_one(&self, id: u64) -> bool {
        if cfg!(feature = "plant_sidecar_uncharged") {
            return true; // the plant: nobody checks the sidecar's room, so a donation the untyped cannot pay for is accepted
        }
        let parent = match self.o.objs.get(&self.spaces, &id) {
            Some(o) => match o.parent {
                Some(p) => p,
                None => return false,
            },
            None => return false,
        };
        match self.o.objs.get(&self.spaces, &parent) {
            Some(u) => !u.dead && !u.revoking && u.free() >= 1 && !self.spaces.holds_region(u.first, u.frames),
            None => false,
        }
    }

    /// The model address the next frame carved from the untyped `id` came from will have (its first frame plus its watermark): where the sidecar of that frame object will land. A PREDICTION used to ask the window
    /// whether it covers the pair BEFORE anything is carved; `carve_sidecar` returns the real address.
    pub(crate) fn predict_sidecar(&self, id: u64) -> u64 {
        match self.o.objs.get(&self.spaces, &id).and_then(|o| o.parent).and_then(|p| self.o.objs.get(&self.spaces, &p)) {
            Some(u) => FRAME_ARENA_BASE.saturating_add((u.first.saturating_add(u.mark) as u64).saturating_mul(FRAME_SIZE)),
            None => 0,
        }
    }

    /// RECLAIM-SIDECAR-1: the live capability-less frame object that is the sidecar at `side` (a frame address), found by ONE index into the frame table and CHECKED (it must be alive, a plain single frame,
    /// and start at `side`: a recorded id that names a dead or reused header is refused, never acted on). `None` for an arena-drawn sidecar (the legacy path: no object).
    pub(crate) fn sidecar_object(&self, side: u64) -> Option<u64> {
        let id = self.spaces.frame_tab.obj_of(side)?;
        let o = self.o.objs.get(&self.spaces, &id)?;
        let starts = FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE));
        (!o.dead && !o.is_untyped && !o.cnode && o.frames == 1 && matches!(o.payload, Payload::None) && starts == side).then_some(id)
    }

    /// **Carve the SIDECAR frame of the table frame object `id` from the untyped it came from** (the same region: charged to it, destroyed with it). A plain frame object with no capability, so nothing can map or retype it.
    pub(crate) fn carve_sidecar(&mut self, id: u64) -> Result<u64, crate::tablemem::TableError> {
        if cfg!(feature = "plant_sidecar_uncharged") {
            return Ok(0); // the plant: the sidecar is never carved, so it is charged to nobody
        }
        let Some(parent) = self.o.objs.get(&self.spaces, &id).and_then(|o| o.parent) else { return Err(crate::tablemem::TableError::Exhausted) };
        match self.retype_in(parent, RetypeKind::Frame, 1) {
            Ok(made) => match made.first() {
                Some(m) => match self.frame_obj_by_id(m.cid) {
                    Ok((_, phys, _)) => {
                        // RECLAIM-SIDECAR-1: the sidecar's object id is recorded beside its frame (the frame table's w1), so its death is one index and not a scan of the object table
                        // R13 (SIDECAR-A-SPLIT-1): a frame becomes a sidecar only with its IO-mapped mark CLEAR (every death clears it, `destroy_state_a2`; a fresh frame never had it): the sidecar kill skips the IO sweep on that promise. A marked frame is a counted fault and no sidecar (the frame object just made stays charged and live: nothing is reissued).
                        // PLANT `plant_carve_ignores_io_mark`: the check is skipped.
                        if !cfg!(feature = "plant_carve_ignores_io_mark") && self.spaces.frame_tab.io_marked(phys) {
                            self.obj_fault();
                            return Err(crate::tablemem::TableError::Exhausted);
                        }
                        let _ = self.spaces.frame_tab.set_obj(phys, m.cid);
                        Ok(phys)
                    }
                    Err(_) => Err(crate::tablemem::TableError::Exhausted),
                },
                None => Err(crate::tablemem::TableError::Exhausted),
            },
            Err(_) => Err(crate::tablemem::TableError::Exhausted),
        }
    }

    /// **Boot: give an UNCONFINED task (the root task) an address space of its own** (the schedule authority, as the boot holds it). `pml4` is a frame object retyped from the task's untyped memory (the root
    /// table; its model address is the new root) and `tables` are further such frames, donated as the space's table pages. The task leaves the kernel's tree for its own; from then on its mappings (rows 143 / 92
    /// with the task itself as the target) are recorded in that tree and the arch layer's executor loads its real root at every dispatch. `Denied` without the authority; `Invalid` for a task that is
    /// unknown, confined, parked or already in a space of its own, or a frame that cannot be a table page. All or nothing.
    pub fn boot_give_space(&mut self, auth: &SealedCap, task: u64, pml4: u64, tables: &[u64], image_half: &[(usize, u64)]) -> Result<u64, SysResult> {
        if !self.schedule_authority(auth) && !cfg!(feature = "plant_boot_space_noauth") {
            return Err(SysResult::Denied);
        }
        match self.tasks.get(&task) {
            Some(t) if t.core(&self.spaces.obj_ram).aspace_root == 0 && !t.core(&self.spaces.obj_ram).awaiting_placement && !t.core(&self.spaces.obj_ram).requires_sandbox => {}
            _ => return Err(SysResult::Invalid),
        }
        let root = self.table_candidate(pml4)?;
        if self.spaces.space(root).is_some() || image_half.iter().any(|&(s, e)| s >= 512 || e & 1 == 0) {
            return Err(SysResult::Invalid);
        }
        // F29 map_frame D2: the boot image half is the root task's one space's half, at most IMAGE_HALF_MAX (512 PML4 slots) entries in ALL; a call that would take the total past it is refused before anything
        // changes. PLANT `plant_half_uncapped`: the cap is skipped.
        #[cfg(not(feature = "plant_half_uncapped"))]
        if self.o.arch.as_ref().map_or(0, |a| a.image_half.len()).saturating_add(image_half.len()) > crate::asidcs::IMAGE_HALF_MAX {
            return Err(SysResult::Invalid);
        }
        let mut phys = Vec::with_capacity(tables.len());
        for &f in tables {
            if f == pml4 || tables.iter().filter(|g| **g == f).count() != 1 {
                return Err(SysResult::Invalid);
            }
            phys.push((f, self.table_candidate(f)?));
        }
        // F7 step 3b-3a: in a table window the root table and every donated table also cost a sidecar frame of their own untyped; all or nothing, checked before anything changes
        let in_window = match self.table_mode() {
            Ok(m) => m,
            Err(_) => return Err(SysResult::Invalid),
        };
        if in_window {
            let mut all: Vec<u64> = Vec::with_capacity(tables.len().saturating_add(1));
            all.push(pml4);
            all.extend_from_slice(tables);
            if !self.sidecar_room(&all) || !self.spaces.table_emu_room(all.len()) {
                return Err(SysResult::WouldBlock);
            }
        }
        // BYROOT-1 unit 3/3: a root the table has no room for is refused BEFORE anything changes
        if !self.spaces.roots.has_room_for(root) {
            return Err(SysResult::WouldBlock);
        }
        if let Some(t) = self.tasks.get_mut(&task) {
            t.update_core(&mut self.spaces.obj_ram, |p| p.aspace_root = root);
        }
        if !self.spaces.charge_root(root) {
            return Err(SysResult::WouldBlock); // F7: charged -- the root table is a frame the caller retyped (unreachable after the room check above)
        }
        if in_window {
            if let Ok(sidecar) = self.carve_sidecar(pml4) {
                let _ = self.spaces.stage_root(root, sidecar);
            }
        }
        if self.spaces.ensure_tree(root).is_err() || self.spaces.edit(root, |sp| sp.use_table_supply()).is_none() {
            return Err(SysResult::WouldBlock);
        }
        for (f, p) in phys {
            if in_window {
                if let Ok(sidecar) = self.carve_sidecar(f) {
                    let given = if crate::tablemem::BUG_SIDECAR_DROPPED { p } else { sidecar };
                    let _ = self.spaces.edit(root, |sp| sp.provide_table_frame(p, given));
                    self.spaces.table_emu_frames = self.spaces.table_emu_frames.saturating_add(1);
                }
            }
            self.spaces.edit(root, |sp| sp.add_table_frames(&[p]));
            self.spaces.note_table_frames(root, &[p]);
        }
        let _ = self.o.arch.get_or_insert_with(Default::default); // as above
        #[cfg(feature = "plant_charged_forever")]
        if let Some(a) = self.o.arch.as_mut() {
            a.charged_forever |= 1u64 << ((root >> 12) & 63);
        }
        if !image_half.is_empty() {
            let a = self.o.arch.get_or_insert_with(Default::default);
            a.image_half.extend(image_half.iter().map(|&(s, e)| (root, s, e)));
        }
        self.table_changed(root);
        Ok(root)
    }

    /// A table frame object is dying: its space dies with it (no hardware table may outlive the memory that held it). The tree is torn down by the one disposal path the kernel has (`dispose_inner`): the
    /// tasks placed in it are reaped, its leaf frames released, its imported marks and shares dropped, its ASID left. A task whose page tables are gone cannot run, so it goes with them.
    fn table_frame_died(&mut self, id: u64) {
        let Some(phys) = self.o.objs.get(&self.spaces, &id).filter(|o| !o.is_untyped && !o.cnode).map(|o| FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE))) else { return };
        let Some(root) = self.table_owner(phys) else { return };
        if cfg!(feature = "plant_vspace_table_death_keeps_space") {
            return; // PLANT: the table frame is gone, its space and the tasks in it stay
        }
        let _ = self.dispose_inner(root); // U-C: the disposal unlinks every mapping record of the dying space
    }

    /// The root of the space that holds the model frame `phys` as a page-table page (its root table, a table it built, or a donated page waiting in its supply); `None` for a frame no space holds.
    pub(crate) fn table_owner(&self, phys: u64) -> Option<u64> {
        // F28d M3: one index (the frame table's owner column), then the ONE space it names is asked (a stale hint is refused by that space's own answer). PLANT `plant_f28d_owner_scan`: every space is asked again.
        #[cfg(feature = "plant_f28d_owner_scan")]
        return self.spaces.roots.born_roots().find(|r| self.spaces.space(*r).is_some_and(|sp| sp.holds_table_frame(phys)));
        #[cfg(not(feature = "plant_f28d_owner_scan"))]
        {
            // F28d M5: the owner column IS the answer (one frame-table read); no space is asked. It is set at tree birth and at each table-frame donation and cleared at dispose, and the differential test
            // `the_owner_column_answers_table_owner_and_equals_the_scan_at_every_step` holds it equal to the scan over a child's whole life. PLANT `plant_f28d_owner_hook_dropped`: a donation is not noted.
            self.spaces.frame_tab.table_owner_hint(phys)
        }
    }

    /// The REAL address of the root table of the tree `root` (the value for CR3): the real address of the frame the root task retyped as the root table.
    pub fn real_cr3(&self, root: u64) -> u64 {
        self.spaces.real_phys(root)
    }

    /// The hardware image of the tree `root`: for every table page the tree holds, `(real address of the page, [(entry index, real entry value)])`. The arch layer writes exactly this into the donated
    /// frames; a pointer entry's target and a leaf's frame are translated from the model address to the real one. Read from the tree's own tables.
    ///
    /// **BYROOT-OBSERVERS-1:** returns the image with the [`synthyrion_vmm::ReadHealth`] the reads observed (a tree this reads is read entry by entry).
    pub fn real_table_image(&self, root: u64) -> (Vec<(u64, Vec<(usize, u64)>)>, synthyrion_vmm::ReadHealth) {
        let Some(sp) = self.spaces.space(root) else { return (Vec::new(), synthyrion_vmm::ReadHealth::NONE) };
        let addr_mask = 0x000F_FFFF_FFFF_F000u64;
        let image = sp
            .table_frames()
            .into_iter()
            .map(|base| {
                let mut entries: Vec<(usize, u64)> = sp
                    .table_present_entries(base)
                    .into_iter()
                    .map(|(i, e)| (i, (e & !addr_mask) | (self.spaces.real_phys(e & addr_mask) & addr_mask)))
                    .collect();
                // L1: the root table also carries the supervisor half, built by the kernel from its FROZEN entries (never a slot the tree itself uses). The frozen half is the answer for its slots: whatever the store holds
                // there is replaced, so the dispatch check compares the hardware table with the frozen half and not with the store's own copy of it (F28d unit B: MEASURED on VM200, a half the kernel itself wrote
                // user-accessible was ACCEPTED at dispatch, `ran true, refusals 0`, because the image was built from that same store).
                if base == root {
                    for (slot, e) in self.half_entries(root) {
                        entries.retain(|(i, _)| *i != slot);
                        entries.push((slot, e));
                    }
                    entries.sort_unstable_by_key(|x| x.0);
                }
                (self.spaces.real_phys(base), entries)
            })
            .collect();
        (image, sp.health())
    }

    /// The root of the address space `task` runs in, if it is placed in one of its own (not the kernel's tree, not parked): what the arch layer builds real page tables for.
    pub fn own_space_root(&self, task: u64) -> Option<u64> {
        match self.tasks.get(&task) {
            Some(t) if !t.core(&self.spaces.obj_ram).awaiting_placement && t.core(&self.spaces.obj_ram).aspace_root != 0 && t.core(&self.spaces.obj_ram).aspace_root != KERNEL_ASPACE_ROOT => Some(t.core(&self.spaces.obj_ram).aspace_root),
            _ => None,
        }
    }

    /// Every 4 KiB leaf of the tree `root` as `(virtual address, REAL physical address, writable, executable)`, read from the tree's own tables: the list the arch layer turns into the hardware
    /// page tables (the kernel decides what is mapped where; the loader only executes it). A larger leaf is not listed (this root path maps 4 KiB frames).
    ///
    /// **BYROOT-OBSERVERS-1:** with the [`synthyrion_vmm::ReadHealth`] the walk observed.
    pub fn real_leaves(&self, root: u64) -> (Vec<(u64, u64, bool, bool)>, synthyrion_vmm::ReadHealth) {
        let Some(sp) = self.spaces.space(root) else { return (Vec::new(), synthyrion_vmm::ReadHealth::NONE) };
        let mut out = Vec::new();
        sp.for_each_leaf(&mut |va, pa, size, fl| {
            if size == synthyrion_vmm::bigpage::PageSize::K4 {
                out.push((va, self.spaces.real_phys(pa), fl & synthyrion_vmm::WRITABLE != 0, fl & synthyrion_vmm::NO_EXECUTE == 0));
            }
        });
        (out, sp.health())
    }
}

// ═══════════════════════════════════════════ B13: ASID pools, large frames and cache maintenance as objects ═══════════════════════════════════════════
//
// Lane X86-KERNEL, docs/kernel/SYNTHYRION_KERNEL_B13_ASID_LARGE_FRAMES_CACHE.md section 4 unit 1. The DECISIONS are `synthyrion_vmm::{asid, bigpage, cachemaint}` (host-tested against models,
// with their own plants); this block makes them kernel objects behind capabilities. What is NOT here, stated at the granularity of the mechanism: mapping a 2 MiB / 1 GiB frame
// (`map_frame` still refuses a large frame, `Invalid`: the page-table builder's PD / PDPT leaves are the arch unit), and the INSTRUCTIONS (`invpcid`, `clflush`, the CR3 write):
// the kernel answers WHAT to do, the arch layer does it.

/// What the arch layer does to the TLB at a switch to a task's address space (`Kernel::space_switch`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SpaceSwitch {
    /// The space holds hardware PCID `pcid`; do what `kind` says (`NoFlush` = load CR3 with bit 63 set).
    Pcid { pcid: u16, kind: synthyrion_vmm::asid::SwitchKind },
    /// The space has NO PCID: load it as PCID 0. `flush`: drop PCID 0's translations at the switch-in (always, except under the plant); `flush_all`: a full flush owed by a dead pool or a disposed space is paid now.
    Pcid0 { flush: bool, flush_all: bool },
}

/// Why a cache-maintenance call was refused. A refused call plans nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FlushError {
    /// The capability does not verify, lacks READ, or names an object that no longer exists.
    Denied,
    /// The capability is not a frame.
    Invalid,
    /// A zero-length range.
    Empty,
    /// The range leaves the frame, or wraps.
    OutOfFrame,
}

impl Kernel {
    /// The leaf size of a frame object (needs READ): 4 KiB for a plain frame, 2 MiB / 1 GiB for a large one. `None` for anything that is not a live frame capability.
    pub fn frame_size(&self, cap: &SealedCap) -> Option<synthyrion_vmm::bigpage::PageSize> {
        let id = self.obj_cap(cap, Rights::READ, false).ok()?;
        let o = self.o.objs.get(&self.spaces, &id)?;
        match o.payload {
            Payload::None if !o.cnode => Some(synthyrion_vmm::bigpage::PageSize::K4),
            Payload::BigFrame(s) => Some(s),
            _ => None,
        }
    }

    /// The physical (model) base of an untyped region (needs READ): where its first frame is, so a caller can reason about frame colours.
    pub fn untyped_base(&self, ut: &SealedCap) -> Option<u64> {
        let id = self.obj_cap(ut, Rights::READ, true).ok()?;
        let o = self.o.objs.get(&self.spaces, &id)?;
        Some(FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE)))
    }

    /// The physical base of a frame object of ANY size (needs READ).
    pub fn frame_base(&self, cap: &SealedCap) -> Option<u64> {
        self.frame_size(cap)?;
        let o = self.o.objs.get(&self.spaces, &cap.object())?;
        Some(FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE)))
    }

    /// A pool dies (its untyped was revoked, or it was deleted): its spaces lose it, its PCID range is free again, and a FULL TLB FLUSH is owed (`asid_flush_owed`; the next
    /// `asid_switch` of any space answers `FlushAll`). See `asidobj.rs` for the statement. Planted faults: `plant_asid_pool_delete_keeps` (the spaces stay assigned),
    /// `plant_asid_pool_delete_noflush` (no flush is owed).
    fn destroy_asid_pool(&mut self, id: u64) {
        let _released = self.o.asid.remove_pool(&mut self.spaces.obj_ram, id);
    }

    /// **Mint an ASID pool** (seL4 `ASIDControl_MakePool`): needs WRITE on the one ASID control and WRITE on the untyped the pool's object is charged to. The pool owns `pcids` hardware
    /// PCIDs (`1..=4095`), a range no other live pool shares. `Denied` for a capability that does not verify or lacks WRITE, `Invalid` for a control capability that is not the control, a bad PCID
    /// count or an untyped refusal, `Exhausted` when no free range of that size is left, the pool table is full, or the untyped has no room.
    /// Planted faults: `plant_asid_control_unchecked` (any WRITE capability mints), `plant_asid_ranges_overlap` (every pool starts at PCID 1).
    pub fn asid_pool_make(&mut self, control: &SealedCap, ut: &SealedCap, pcids: u16) -> Result<SealedCap, ObjError> {
        let cid = self.obj_cap(control, Rights::WRITE, false)?;
        #[cfg(not(feature = "plant_asid_control_unchecked"))]
        if self.o.objs.get(&self.spaces, &cid).map(|o| o.payload) != Some(Payload::AsidControl) || self.o.asid.control() != Some(cid) {
            return Err(ObjError::Invalid);
        }
        #[cfg(feature = "plant_asid_control_unchecked")]
        let _ = cid;
        if !(1..synthyrion_vmm::asid::PCID_COUNT as u16).contains(&pcids) {
            return Err(ObjError::Invalid);
        }
        let Some(base) = self.o.asid.alloc_range(&self.spaces.obj_ram, pcids) else { return Err(ObjError::Exhausted) };
        self.o.asid.make_next = Some(base);
        let made = self.retype(ut, RetypeKind::AsidPool { pcids }, 1);
        self.o.asid.make_next = None;
        // consumed by value (the single capability made), never dropped as a Vec: a drop is a census BLOCKED row
        match made {
            Ok(v) => v.into_iter().last().ok_or(ObjError::Invalid),
            Err(e) => Err(e),
        }
    }

    /// Whether a full TLB flush is owed (a pool died and no switch has answered `FlushAll` since).
    /// **What the arch layer does to the TLB when it switches to `task`'s address space** (F21 U2: the kernel decides, the arch layer executes). A space in a pool gets its PCID and the flush kind the
    /// pool decides; a space with NO PCID (never assigned, its pool died, or its pool is out of generations) runs as PCID 0 and the whole of PCID 0 is flushed at the switch-in, never a PCID another space
    /// could alias. A full flush that a dying pool or a disposed space owes is paid by THIS switch whichever kind it is. `Invalid` for a task that is not placed in an address space.
    /// Planted fault `plant_space_switch_stale_pcid`: a space with no PCID is loaded as PCID 0 WITHOUT a flush.
    /// F23 U5: REFUSED (`Invalid`) once per-core TLB tracking is on (`smp_tlb_enable`): the arch layer then names the core with `space_switch_on`. Planted fault `plant_shoot_global_switch_allowed`.
    pub fn space_switch(&mut self, task: u64) -> Result<SpaceSwitch, ObjError> {
        if self.o.asid.cores.on() && !cfg!(feature = "plant_shoot_global_switch_allowed") {
            return Err(ObjError::Invalid);
        }
        self.space_switch_global(task)
    }

    /// The pool's switch decision (U2), shared by `space_switch` and `space_switch_on`.
    pub(crate) fn space_switch_global(&mut self, task: u64) -> Result<SpaceSwitch, ObjError> {
        let root = match self.tasks.get(&task) {
            Some(t) if !t.core(&self.spaces.obj_ram).awaiting_placement => {
                if t.core(&self.spaces.obj_ram).aspace_root == 0 {
                    KERNEL_ASPACE_ROOT
                } else {
                    t.core(&self.spaces.obj_ram).aspace_root
                }
            }
            _ => return Err(ObjError::Invalid),
        };
        if let Ok(kind) = self.o.asid.switch(&mut self.spaces.obj_ram, root) {
            if let Some(s) = self.o.asid.of_space(&self.spaces.obj_ram, root) {
                return Ok(SpaceSwitch::Pcid { pcid: s.asid, kind });
            }
        }
        let owed = self.o.asid.pay_owed();
        #[cfg(feature = "plant_space_switch_stale_pcid")]
        return Ok(SpaceSwitch::Pcid0 { flush: false, flush_all: false });
        #[cfg(not(feature = "plant_space_switch_stale_pcid"))]
        Ok(SpaceSwitch::Pcid0 { flush: true, flush_all: owed })
    }

    /// The TLB invalidations the kernel owes the arch layer (every kernel path that removes a mapping of a live space queued one): copied into `out`, the queue cleared. `flush_all` says drop everything
    /// (the queue overflowed or `out` was too small). The arch layer calls this before it returns to user mode.
    pub fn take_tlb_invalidations(&mut self, out: &mut [TlbInval]) -> TlbDrain {
        self.o.asid.take(&mut self.spaces.obj_ram, out)
    }

    /// Whether `id` names THE live ASID control (an object that exists, is an ASID control, and is the one the kernel recognises).
    pub(crate) fn is_live_asid_control(&self, id: u64) -> bool {
        // F29 R15: a plain match and `matches!` (no `is_some_and` closure, no `Payload` equality call: the WCET table cannot cost them)
        let live = match self.o.objs.get(&self.spaces, &id) {
            Some(o) => !o.dead && matches!(o.payload, Payload::AsidControl),
            None => false,
        };
        live && self.o.asid.control() == Some(id)
    }

    pub fn asid_flush_owed(&self) -> bool {
        self.o.asid.flush_owed()
    }

    /// An address space was disposed: its pool assignment goes with it (kernel-internal).
    pub(crate) fn asid_space_disposed(&mut self, root: u64) {
        #[cfg(not(feature = "plant_asid_dispose_keeps"))]
        self.o.asid.drop_space(&mut self.spaces.obj_ram, root);
        #[cfg(feature = "plant_asid_dispose_keeps")]
        let _ = root;
    }

    /// **Assign an address space to an ASID pool** (seL4 `ASID_Pool_Assign`; needs WRITE on the pool). `Invalid` for a root that is not a live address space, for a
    /// capability that is not a pool, and for a space that already belongs to a pool (it keeps exactly one). No PCID is consumed by the assignment: the first `asid_switch` takes one.
    pub fn asid_assign(&mut self, pool: &SealedCap, vspace_root: u64) -> Result<(), ObjError> {
        let id = self.obj_cap(pool, Rights::WRITE, false)?;
        self.asid_assign_id(id, vspace_root)
    }

    /// The body of `asid_assign` on a pool OBJECT (the authority was established by the caller: the sealed form verified a capability, the by-pointer form `cs_asid_assign` looked one up in the caller's CSpace).
    pub(crate) fn asid_assign_id(&mut self, id: u64, vspace_root: u64) -> Result<(), ObjError> {
        if self.o.objs.get(&self.spaces, &id).map(|o| o.payload) != Some(Payload::AsidPool) {
            return Err(ObjError::Invalid);
        }
        if vspace_root == 0 || !self.spaces.has_space(vspace_root) {
            return Err(ObjError::Invalid);
        }
        self.o.asid.assign(&mut self.spaces.obj_ram, vspace_root, id)
    }

    /// **The switch decision** for the address space rooted at `vspace_root`, which the arch layer is about to load into CR3: what the TLB needs (`NoFlush` = load with bit 63
    /// set; `FlushAsid`; `FlushAll`). `Invalid` for a space that is not assigned to a live pool. Kernel-internal: the arch layer's context switch is the caller.
    pub fn asid_switch(&mut self, vspace_root: u64) -> Result<synthyrion_vmm::asid::SwitchKind, ObjError> {
        self.o.asid.switch(&mut self.spaces.obj_ram, vspace_root)
    }

    /// The PCID to invalidate when a mapping of the live address space `vspace_root` changed (`None`: nothing is cached for it, or it is not assigned).
    pub fn asid_unmap_invalidation(&self, vspace_root: u64) -> Option<u16> {
        self.o.asid.invalidation(&self.spaces.obj_ram, vspace_root)
    }

    /// The PCID and generation an assigned address space holds (`None` until its first switch).
    pub fn asid_of_space(&self, vspace_root: u64) -> Option<synthyrion_vmm::asid::SpaceAsid> {
        self.o.asid.of_space(&self.spaces.obj_ram, vspace_root)
    }

    fn flush_range(&self, frame: &SealedCap, off: u64, len: u64) -> Result<synthyrion_vmm::cachemaint::FlushPlan, FlushError> {
        let id = self.obj_cap(frame, Rights::READ, false).map_err(|_| FlushError::Denied)?;
        self.flush_range_id(id, off, len)
    }

    /// The body of `flush_range` on a frame OBJECT (READ was established by the caller).
    pub(crate) fn flush_range_id(&self, id: u64, off: u64, len: u64) -> Result<synthyrion_vmm::cachemaint::FlushPlan, FlushError> {
        let o = self.o.objs.get(&self.spaces, &id).ok_or(FlushError::Denied)?;
        let frame_len = match o.payload {
            Payload::None if !o.cnode => FRAME_SIZE,
            Payload::BigFrame(s) => s.bytes(),
            _ => return Err(FlushError::Invalid),
        };
        let base = FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE));
        synthyrion_vmm::cachemaint::flush_plan(base, frame_len, off, len, synthyrion_vmm::cachemaint::LINE).map_err(|e| match e {
            synthyrion_vmm::cachemaint::CacheError::Empty => FlushError::Empty,
            synthyrion_vmm::cachemaint::CacheError::OutOfFrame => FlushError::OutOfFrame,
        })
    }

    /// **Plan the cache flush of bytes `[off, off + len)` of a frame** (seL4 `Page_CleanInvalidate_Data`; needs READ on the FRAME capability): the lines the arch layer must
    /// `clflush`, always inside the frame. A range that leaves the frame is refused, because `clflush` of an address the caller can read is available at ring 3, so an
    /// unchecked range is a flush+reload primitive against whatever shares the line.
    pub fn frame_flush(&self, frame: &SealedCap, off: u64, len: u64) -> Result<synthyrion_vmm::cachemaint::FlushPlan, FlushError> {
        self.flush_range(frame, off, len)
    }

    /// **Plan the instruction-cache unification of bytes `[off, off + len)` of a frame** (seL4 `Page_Unify_Instruction`; needs READ on the FRAME capability). On x86 the instruction
    /// cache is coherent with data writes, so the arch work is the same line walk followed by a serialising instruction; the plan and its range check are the same as `frame_flush`.
    pub fn frame_unify(&self, frame: &SealedCap, off: u64, len: u64) -> Result<synthyrion_vmm::cachemaint::FlushPlan, FlushError> {
        self.flush_range(frame, off, len)
    }
}

// ═══════════════════════════════════════════ B13: unmapping a frame by its capability (seL4 `Page_Unmap`) ═══════════════════════════════════════════

/// What `frame_unmap` removed, so the arch layer can finish the job: the TLB entry to drop.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Unmapped {
    /// The address space (by root) the mapping was in.
    pub root: u64,
    /// The virtual base of the mapping.
    pub virt: u64,
    /// The leaf size that was removed (4 KiB, 2 MiB or 1 GiB).
    pub size: synthyrion_vmm::bigpage::PageSize,
    /// `Some(pcid)`: invalidate `(pcid, virt)` now (`invpcid` / `invlpg`); `None`: nothing is cached for this space (it holds no live PCID, so its next switch flushes).
    pub invalidate_asid: Option<u16>,
}

impl Kernel {
    /// **Remove one mapping of a frame, WITHOUT destroying the frame** (seL4 `Page_Unmap`; needs MAP on the FRAME capability). `task` names the address space and `virt` the base of the
    /// mapping, which must be one this frame was mapped at (`Invalid` otherwise: a frame capability cannot unmap somebody else's page). Works for 4 KiB, 2 MiB and 1 GiB frames. The page
    /// table entry is cleared, the mapping is forgotten everywhere it was recorded, the frame keeps its contents and can be mapped again, and the answer carries the PCID whose TLB entry the
    /// arch layer must invalidate (`asid_unmap_invalidation`): a mapping removed without the invalidation would stay usable from the TLB.
    pub fn frame_unmap(&mut self, frame: &SealedCap, task: u64, virt: u64) -> Result<Unmapped, MapError> {
        let (id, phys, size) = self.frame_obj(frame, Rights::MAP)?;
        self.frame_unmap_obj(id, phys, size, task, virt)
    }

    /// The body of `frame_unmap` on a frame OBJECT `(id, physical address, size)` (MAP was established by the caller).
    pub(crate) fn frame_unmap_obj(&mut self, id: u64, phys: u64, size: synthyrion_vmm::bigpage::PageSize, task: u64, virt: u64) -> Result<Unmapped, MapError> {
        let root = match self.tasks.get(&task) {
            Some(t) if !t.core(&self.spaces.obj_ram).awaiting_placement => {
                if t.core(&self.spaces.obj_ram).aspace_root == 0 {
                    KERNEL_ASPACE_ROOT
                } else {
                    t.core(&self.spaces.obj_ram).aspace_root
                }
            }
            _ => return Err(MapError::Denied),
        };
        let _ = id;
        let recorded = self.map_rec_has(phys, root, virt);
        let live = self.spaces.space(root).and_then(|s| s.translate(virt)).is_some_and(|(p, _)| size.bytes().checked_sub(1).is_some_and(|mask| p & !mask == phys));
        if !recorded || !live {
            return Err(MapError::Invalid);
        }
        #[cfg(not(feature = "plant_unmap_leaves_mapping"))]
        {
            let _ = self.spaces.edit(root, |space| if matches!(size, synthyrion_vmm::bigpage::PageSize::K4) { space.unmap(virt) } else { space.unmap_large(virt, size) });
        }
        if matches!(size, synthyrion_vmm::bigpage::PageSize::K4) {
            let _ = self.spaces.release_frame(phys);
        }
        // F21 U2: the task's own record goes for every size (a large mapping is recorded in `maps` too)
        let _ = self.region_remove(task, virt);
        let _ = self.map_rec_remove(phys, root, virt);
        #[cfg(not(feature = "plant_unmap_noinval"))]
        let invalidate_asid = self.asid_unmap_invalidation(root);
        // F21 U2: the same invalidation is queued for the arch layer to drain (a caller that ignores the returned PCID still gets it)
        #[cfg(not(feature = "plant_tlb_frame_unmap_unrecorded"))]
        self.o.asid.note_unmap(&mut self.spaces.obj_ram, root, virt);
        self.table_changed(root); // L2: the hardware tables follow the tree per unmap
        #[cfg(feature = "plant_unmap_noinval")]
        let invalidate_asid = None; // the plant: the TLB entry of the removed mapping survives
        Ok(Unmapped { root, virt, size, invalidate_asid })
    }
}

// ═══════════════════════════════════════════ F29 retire_task_cleanup: scheduling state keyed by a task id

impl Kernel {
    /// A retiring task leaves nothing keyed by its id in the scheduling tables (`passive` is cleared by `sc_settle_retiring`). Task ids are not reused today (a counter), but a leftover entry would attach to the next
    /// task that gets the id: a round-robin stamp, a "fresh, not yet admitted" mark, a scheduling-context binding, or a ring that serves submissions AS its owner.
    pub(crate) fn forget_task_state_o(&mut self, id: u64) {
        if let Some(sid) = self.o.sc_of.get(&id).copied() {
            if let Some(mut s) = self.o.scs.get_mut(&mut self.spaces.obj_ram, &sid) {
                if s.task == Some(id) {
                    s.task = None;
                }
            }
            self.o.sc_of.remove(&id);
        }
        self.ring_unbind_owner(id); // an unbound ring refuses `ring_enter` (INVALID), exactly as a ring made by a plain retype
    }


}

#[cfg(test)]
mod taskstate_hooks;

#[cfg(test)]
mod objid_tests;

#[cfg(test)]
mod subtree_tests;

#[cfg(test)]
mod idflip_tests;

#[cfg(test)]
mod revcursor_tests;

#[cfg(test)]
mod rmcursor_tests;

#[cfg(all(test, feature = "fault_injection"))]
mod dq_heal_tests;

#[cfg(test)]
mod dq_place_tests;

#[cfg(test)]
mod r15_h3_tests;

/// The `MapError` a refused big-page check answers with.
fn big_error_to_map_error(e: synthyrion_vmm::bigpage::BigError) -> MapError {
    match e {
        synthyrion_vmm::bigpage::BigError::Misaligned | synthyrion_vmm::bigpage::BigError::NotCanonical | synthyrion_vmm::bigpage::BigError::Exhausted => MapError::Invalid,
        synthyrion_vmm::bigpage::BigError::WriteExec => MapError::WriteXorExecute,
        synthyrion_vmm::bigpage::BigError::Overlap => MapError::Occupied,
        synthyrion_vmm::bigpage::BigError::FrozenOverlap => MapError::FrozenOverlap,
    }
}

impl Kernel {
    /// TEST HOOK (fault injection): set the header-frame count of the untyped `id`, as the header table will when it carves a frame from the top of the region.
    #[cfg(feature = "fault_injection")]
    pub fn hdr_set_for_test(&mut self, id: u64, hdr: usize) -> bool {
        match self.o.objs.get_mut(&mut self.spaces, &id) {
            Some(mut o) => {
                o.hdr = hdr;
                true
            }
            None => false,
        }
    }
}

#[cfg(all(test, feature = "fault_injection"))]
mod hdr_tests {
    use super::*;

    /// **HEADER-FRAMES-TOP-1 accounting: the header frames at the top of a region are not free, retype that would take them is `Exhausted` and creates NOTHING, and `mark + hdr <= frames` is an invariant.**
    /// Planted faults: `plant_hdr_free_ignored` (free ignores the header frames) -> the exhausted retype succeeds; `plant_hdr_invariant_skipped` -> the invariant accepts an over-full region. Both RED.
    #[test]
    fn header_frames_at_the_top_are_not_free_and_the_invariant_holds() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.hdr.top.v001...synt.microkernel.hdr.top.v001...");
        let ut = k.create_root_untyped(8).expect("a region");
        let id = k.obj_cap(&ut, Rights::READ, true).expect("the id");
        assert_eq!(k.untyped_free_frames(&ut), Some(7), "ROOT-HEADER-SELF-1: the root carved its own header frame from its top at construction");
        assert!(k.hdr_set_for_test(id, 3));
        assert_eq!(k.untyped_free_frames(&ut), Some(5), "free = region minus the 3 header frames");
        assert_eq!(k.untyped_invariants(), Ok(()));
        let objs_before = k.o.objs.len();
        assert_eq!(k.retype(&ut, RetypeKind::Frame, 6).map(|v| v.len()), Err(ObjError::Exhausted), "6 frames do not fit in 5 free");
        assert_eq!(k.o.objs.len(), objs_before, "an exhausted retype creates NOTHING");
        assert_eq!(k.untyped_free_frames(&ut), Some(5), "and charges nothing");

        assert_eq!(k.retype(&ut, RetypeKind::Frame, 5).map(|v| v.len()), Ok(5), "exactly the free frames fit");
        assert_eq!(k.untyped_free_frames(&ut), Some(0));
        assert_eq!(k.untyped_invariants(), Ok(()));
        assert!(k.hdr_set_for_test(id, 4), "a header count that overlaps the tiling");
        assert!(k.untyped_invariants().is_err(), "mark 5 + 4 header frames > 8 frames is caught");
    }
}

#[cfg(test)]
mod cost_tests {
    use super::*;

    /// The cost function: ceil(objects / 15), pinned at the edges, and the region size adds exactly the header frames.
    #[test]
    fn the_header_cost_function_is_a_ceiling_of_fifteen() {
        assert_eq!(HEADERS_PER_FRAME, 15);
        for (n, h) in [(0usize, 0usize), (1, 1), (14, 1), (15, 1), (16, 2), (30, 2), (31, 3), (4096, 274)] {
            assert_eq!(hdr_frames_for(n), h, "{n} objects");
            assert_eq!(region_frames_for(100, n), 100 + h);
        }
        assert_eq!(device_hdr_frames_for(4096), 274, "the root carries ceil(device frames / 15) for device children");
    }
}

// ═══════════════════════════════════════════ header frames (HEADER-FRAMES-TOP-1, DEVICE-HEADERS-ROOT-1) ══════════

impl Kernel {
    /// Whether the untyped `id` is a DEVICE region (its frames are device registers, never RAM).
    fn untyped_is_device(&self, id: u64) -> bool {
        self.o.objs.get(&self.spaces, &id).is_some_and(|o| self.spaces.is_device(FRAME_ARENA_BASE.saturating_add((o.first as u64).saturating_mul(FRAME_SIZE))))
    }

    /// The untyped whose TOP FRAMES hold the headers of what is made from `id`: `id` itself, or for a device region the header root (DEVICE-HEADERS-ROOT-1). `None` when `id` is unknown.
    fn hdr_space_of(&self, id: u64) -> Option<u64> {
        self.o.objs.get(&self.spaces, &id)?;
        if self.untyped_is_device(id) {
            return self.dev_header_root();
        }
        Some(id)
    }

    /// DEVICE-HEADERS-ROOT-1: the lowest-id non-device root untyped. A boot-time scan.
    pub(crate) fn dev_header_root(&self) -> Option<u64> {
        // flags bit 0 = untyped; a root names no parent; a device region's first frame is a device frame. A walk of the header frames, no allocation.
        self.o.objs.min_nondevice_root_id(&self.spaces)
    }

    /// Back the 4 KiB at physical `pa` as a header frame (zeroed) and link it into the chain.
    fn hdr_back_frame(&mut self, pa: u64) -> bool {
        // a window or the sorted emulation holds whatever was last written there: zero the frame (the dense host backing is zero when claimed)
        if !self.spaces.obj_ram.has_dense() {
            for w in 0..512u64 {
                if !self.spaces.obj_ram.write(pa.saturating_add(w.saturating_mul(8)), 0) {
                    return false;
                }
            }
        }
        self.o.objs.add_frame(&mut self.spaces, pa)
    }

    /// Carve ONE header frame from the top of the untyped `space` and make it the current header frame of `owner` (the same untyped, or a device region whose headers `space` holds).
    fn hdr_carve(&mut self, space: u64, owner: u64) -> Result<(), ObjError> {
        // PLANT (feature `plant_device_headers_in_device_region`): the header frame of a device region's child is carved from the DEVICE region's own top (device registers, not RAM)
        #[cfg(feature = "plant_device_headers_in_device_region")]
        let space = owner;
        let Some(sp) = self.o.objs.get(&self.spaces, &space) else { return Err(ObjError::Denied) };
        // PLANT (feature `plant_device_root_full_ignored`): a full region still carves a header frame (it overlaps the children's tiling)
        #[cfg(not(feature = "plant_device_root_full_ignored"))]
        if sp.free() == 0 {
            return Err(ObjError::Exhausted);
        }
        let idx = sp.first.saturating_add(sp.frames).saturating_sub(sp.hdr).saturating_sub(1);
        let model = FRAME_ARENA_BASE.saturating_add((idx as u64).saturating_mul(FRAME_SIZE));
        // a header frame is RAM: never a device region's frame
        #[cfg(not(feature = "plant_device_headers_in_device_region"))]
        if self.spaces.is_device(model) {
            return Err(ObjError::Invalid);
        }
        let pa = self.spaces.real_phys(model);
        if !self.hdr_back_frame(pa) {
            return Err(ObjError::Exhausted);
        }
        if let Some(mut o) = self.o.objs.get_mut(&mut self.spaces, &space) {
            o.hdr = o.hdr.saturating_add(1);
            if owner == space {
                o.hframe = pa;
            }
        }
        if owner != space {
            if let Some(mut o) = self.o.objs.get_mut(&mut self.spaces, &owner) {
                o.hframe = pa;
            }
        }
        Ok(())
    }

    /// RESERVE the slot the next header filed for `owner` takes: a free slot of its current header frame, carving a new frame from `space` when that frame is full or there is none. Nothing is
    /// written to the slot; the caller forms the object's id from the locator and files it with `ObjMap::insert_at`.
    fn hdr_reserve(&mut self, space: u64, owner: u64) -> Result<crate::objhdr::Loc, ObjError> {
        for _ in 0..4 {
            let frame = self.o.objs.get(&self.spaces, &owner).map_or(0, |x| x.hframe);
            match self.o.objs.reserve(&self.spaces, frame) {
                Ok(loc) => return Ok(loc),
                Err(crate::objstore::StoreErr::NeedFrame) => self.hdr_carve(space, owner)?,
                Err(_) => return Err(ObjError::Invalid),
            }
        }
        Err(ObjError::Exhausted)
    }

    /// The id of the next FRAME-window object, whose header takes the reserved slot `loc`: the creation counter (already advanced by the caller) and the slot's place. 0 when the id cannot be
    /// formed (the counter is past the id's sequence field, or the frame does not fit): `ObjMap::insert_at` refuses id 0, so the creation fails and nothing is truncated.
    fn hdr_frame_id(&self, loc: crate::objhdr::Loc) -> u64 {
        self.o.objs.id_for(&self.spaces, FRAME_OBJ_BASE, self.o.next_frame, loc).unwrap_or(0)
    }

    /// The id of the next UNTYPED-window object, whose header takes the reserved slot `loc`; the creation counter advances only when the id can be formed. `None`: refused.
    fn hdr_untyped_id(&mut self, loc: crate::objhdr::Loc) -> Option<u64> {
        let seq = self.o.next_untyped.checked_add(1)?;
        let id = self.o.objs.id_for(&self.spaces, UNTYPED_BASE, seq, loc)?;
        self.o.next_untyped = seq;
        Some(id)
    }

    /// Header frames the untyped `id` must carve to file `count` more headers: how many do not fit the slots left in its current header frame, as whole frames.
    fn hdr_frames_needed(&self, id: u64, count: usize) -> usize {
        let frame = self.o.objs.get(&self.spaces, &id).map_or(0, |o| o.hframe);
        let used = if frame == 0 { HEADERS_PER_FRAME as u32 } else { self.o.objs.frame_used(&self.spaces, frame).unwrap_or(HEADERS_PER_FRAME as u32) };
        let room = HEADERS_PER_FRAME.saturating_sub(used as usize);
        hdr_frames_for(count.saturating_sub(room))
    }

    /// ANON-LEAK-FIX-1: the header state of the region `id` (the untyped whose top frames hold its children's headers): `(space, header frames held, current header frame)`.
    fn hdr_mark(&self, id: u64) -> Option<(u64, usize, u64)> {
        let space = self.hdr_space_of(id)?;
        let hdr = self.o.objs.get(&self.spaces, &space)?.hdr;
        let hframe = self.o.objs.get(&self.spaces, &id)?.hframe;
        Some((space, hdr, hframe))
    }

    /// ANON-LEAK-FIX-1: **undo a failed anonymous mapping completely.** Destroy every object the call made, then give back the header frames it carved off the top of the region
    /// (the headers of `made` needed them; once the objects are gone nothing else sits in them), so a refusal charges the region nothing, as `map_anonymous_from` documents.
    /// A header frame that still holds a header (another object filed one in it) stays: it is not the failed call's to return.
    fn anon_undo(&mut self, id: u64, made: &[(u64, u64)], mark: Option<(u64, usize, u64)>) {
        for (cid, _) in made {
            self.kill_object(*cid);
        }
        let Some((space, hdr0, hframe0)) = mark else { return };
        let Some(o) = self.o.objs.get(&self.spaces, &space) else { return };
        if o.hdr <= hdr0 {
            return;
        }
        let (first, frames, hdr) = (o.first, o.frames, o.hdr);
        let pa_of = |k: usize, s: &Self| {
            let idx = first.saturating_add(frames).saturating_sub(1).saturating_sub(k);
            s.spaces.real_phys(FRAME_ARENA_BASE.saturating_add((idx as u64).saturating_mul(FRAME_SIZE)))
        };
        let carved: Vec<u64> = (hdr0..hdr).map(|k| pa_of(k, self)).collect();
        if carved.iter().any(|f| self.o.objs.frame_used(&self.spaces, *f).is_none_or(|u| u != 0)) {
            return;
        }
        for f in carved {
            self.o.objs.release_frame(&mut self.spaces, f);
        }
        if let Some(mut o) = self.o.objs.get_mut(&mut self.spaces, &space) {
            o.hdr = hdr0;
        }
        if let Some(mut o) = self.o.objs.get_mut(&mut self.spaces, &id) {
            o.hframe = hframe0;
        }
    }

    /// The physical address of header frame `k` (counted from the top) of a region whose first frame is `first` and which holds `frames` frames.
    fn hdr_frame_pa(&self, first: usize, frames: usize, k: usize) -> u64 {
        let idx = first.saturating_add(frames).saturating_sub(1).saturating_sub(k);
        self.spaces.real_phys(FRAME_ARENA_BASE.saturating_add((idx as u64).saturating_mul(FRAME_SIZE)))
    }

    /// The region `id` holds nothing now: give its header frames back, but only when EVERY releasable one is empty (a device region's headers may still sit in a root's frames); otherwise they stay
    /// (disclosed: a header frame stays until its region empties). A ROOT keeps the first frame it carved: its own header lives there.
    fn hdr_release_all(&mut self, id: u64) {
        let Some(o) = self.o.objs.get(&self.spaces, &id) else { return };
        let keep = usize::from(o.parent.is_none());
        if o.hdr <= keep {
            return;
        }
        // DESTROY-HEAP-1 kind B (U-B3): the header frames are counted, never listed: a first pass over `keep..hdr` asks whether EVERY one is empty (nothing is released until all are), a second pass releases them.
        // `hdr` is the number of header frames this region carved, bounded by its own frame count
        for k in keep..o.hdr {
            match self.o.objs.frame_used(&self.spaces, self.hdr_frame_pa(o.first, o.frames, k)) {
                Some(0) => {}
                _ => return,
            }
        }
        for k in keep..o.hdr {
            let f = self.hdr_frame_pa(o.first, o.frames, k);
            self.o.objs.release_frame(&mut self.spaces, f);
        }
        let top = self.hdr_frame_pa(o.first, o.frames, 0);
        if let Some(mut o) = self.o.objs.get_mut(&mut self.spaces, &id) {
            o.hdr = keep;
            o.hframe = if keep == 1 { top } else { 0 };
        }
    }
}

#[cfg(test)]
#[allow(deprecated)] // `Kernel::spawn`: the test needs bare tasks, as the first-party boot tasks are
mod partition_tests {
    use super::*;

    /// **`would_split_domains` and `domain_isolation` equal the old set logic** (`live_partitions` + insert, kept as the reference) over randomised task tables: tasks of several spaces, scheduling
    /// partition overrides, tasks awaiting placement, with and without isolation armed. Planted fault `plant_would_split_ignores_live` (never splits) -> RED.
    #[test]
    fn would_split_domains_equals_the_set_logic_on_random_task_tables() {
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = move |n: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % n
        };
        let mut splits = 0u32;
        let mut kept = 0u32;
        for round in 0..200 {
            let mut k = Kernel::with_secret(*b"synt.microkernel.split.referencesynt.microkernel.split.reference");
            let n = next(6);
            let ids: Vec<u64> = (0..n).map(|_| k.spawn()).collect();
            for id in &ids {
                let root = [0u64, 0x5000, 0x6000][next(3) as usize];
                let awaiting = next(5) == 0;
                k.tasks.get_mut(id).expect("task").update_core(&mut k.spaces.obj_ram, |c| {
                    c.aspace_root = root;
                    c.awaiting_placement = awaiting;
                });
                if next(4) == 0 {
                    let part = [KERNEL_ASPACE_ROOT, 0x5000, 0x7000][next(3) as usize];
                    k.tasks.get_mut(id).expect("task").update_x(&mut k.spaces.obj_ram, |x| x.sched_partition = Some(part));
                }
            }
            k.o.isolation_armed = next(4) != 0;
            let joining = [KERNEL_ASPACE_ROOT, 0x5000, 0x6000, 0x7000][next(4) as usize];
            let reference = {
                if !k.o.isolation_armed || !k.partition_schedule.is_empty() {
                    false
                } else {
                    let mut p = k.live_partitions();
                    p.insert(joining);
                    p.len() > 1
                }
            };
            assert_eq!(k.would_split_domains(joining), reference, "round {round}: tasks {n}, joining {joining:#x}");
            let iso = if k.live_partitions().len() <= 1 { DomainIsolation::SingleDomain } else { DomainIsolation::Unprotected };
            assert_eq!(k.domain_isolation(), iso, "round {round}");
            if reference {
                splits += 1;
            } else {
                kept += 1;
            }
        }
        assert!(splits > 10 && kept > 10, "both answers occur: {splits} / {kept}");
    }

    /// **`more_than_one_home_partition` answers exactly what the set of home partitions says** (`home_partitions`, the set the allocation-free question replaced, F29 U1): no task, tasks of one
    /// partition, of two, and a task awaiting placement (in no partition yet). Planted fault `plant_f29_home_one_partition_always_false` (it always answers no) -> RED.
    #[test]
    fn more_than_one_home_partition_is_the_size_of_the_home_partition_set() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.home.partition1synt.microkernel.home.partition1");
        let agree = |k: &Kernel| {
            assert_eq!(k.more_than_one_home_partition(), k.home_partitions().len() > 1, "the set is {:?}", k.home_partitions());
            k.home_partitions().len()
        };
        assert_eq!(agree(&k), 0, "no task, no partition");
        let (a, b, c) = (k.spawn(), k.spawn(), k.spawn());
        assert_eq!(agree(&k), 1, "three tasks of the kernel's own space are one partition");
        k.tasks.get_mut(&b).expect("b").update_core(&mut k.spaces.obj_ram, |c| c.aspace_root = 0x5000);
        assert_eq!(agree(&k), 2, "a task of another space is a second partition");
        assert!(k.more_than_one_home_partition());
        // a task awaiting placement is in no partition yet
        k.tasks.get_mut(&b).expect("b").update_core(&mut k.spaces.obj_ram, |c| c.awaiting_placement = true);
        assert_eq!(agree(&k), 1);
        k.tasks.get_mut(&c).expect("c").update_core(&mut k.spaces.obj_ram, |c| c.aspace_root = 0x5000);
        assert_eq!(agree(&k), 2, "tasks {a} and {c} are in different partitions");
        k.tasks.get_mut(&a).expect("a").update_core(&mut k.spaces.obj_ram, |c| c.aspace_root = 0x5000);
        assert_eq!(agree(&k), 1, "all placed tasks share one space again");
    }
}

#[cfg(test)]
std::thread_local! {
    /// TEST ONLY (R11): make every sidecar claim to own a table, to drive the fail-closed refusal of `kill_sidecar_object`.
    pub(crate) static FORCE_SIDECAR_TABLE: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    /// TEST ONLY (R11): how many times `dispose_inner` ran on this thread.
    pub(crate) static DISPOSE_CALLS: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
}

#[cfg(test)]
mod kill_sidecar_tests {
    use super::*;

    fn world() -> (Kernel, synthyrion_capauth::SealedCap) {
        let mut k = Kernel::with_secret(*b"synt.microkernel.sidecar.test.01synt.microkernel.sidecar.test.01");
        let rt = k.boot_root_task(&[12], &[], 6).expect("boot");
        (k, rt.untyped[0])
    }

    fn frame_id(k: &mut Kernel, root: &synthyrion_capauth::SealedCap) -> u64 {
        let cap = k.retype(root, RetypeKind::Frame, 1).expect("a frame").remove(0);
        k.obj_cap(&cap, Rights::READ, false).expect("its object id")
    }

    /// **R11 (KILL-SIDECAR-SPLIT-1): the sidecar kill is `kill_object` without the table step, and a sidecar kill never reaches `dispose_inner`.** On twin kernels one frame object is killed through each entry: the same result
    /// (dead, the same free frames). Plant `plant_sidecar_owns_table`: the sidecar claims a table and the kill is refused: RED.
    #[test]
    fn the_sidecar_kill_matches_kill_object_and_never_disposes() {
        let (mut a, ra) = world();
        let (mut b, rb) = world();
        let ia = frame_id(&mut a, &ra);
        let ib = frame_id(&mut b, &rb);
        a.kill_object(ia);
        DISPOSE_CALLS.with(|c| c.set(0));
        assert!(b.kill_sidecar_object(ib), "a plain frame object is a killable sidecar");
        assert_eq!(DISPOSE_CALLS.with(|c| c.get()), 0, "a sidecar kill never reaches dispose_inner");
        let dead = |k: &Kernel, id: u64| k.o.objs.get(&k.spaces, &id).is_none_or(|x| x.dead);
        assert!(dead(&a, ia) && dead(&b, ib), "both are dead");
        assert_eq!(a.frames_free(), b.frames_free(), "the same free frames");
    }

    /// **Fail closed**: a sidecar that owns a table is a counted fault, is NOT killed (it stays live and charged: its memory is not reissued) and the answer is `false`, on which `dispose_with` refuses to complete.
    #[test]
    fn a_sidecar_that_owns_a_table_is_refused_counted_and_stays_live() {
        let (mut k, root) = world();
        let id = frame_id(&mut k, &root);
        let before = k.spaces.obj_ram.faults();
        let free = k.frames_free();
        FORCE_SIDECAR_TABLE.with(|f| f.set(true));
        assert!(!k.kill_sidecar_object(id), "refused");
        FORCE_SIDECAR_TABLE.with(|f| f.set(false));
        assert_eq!(k.spaces.obj_ram.faults(), before + 1, "a fault is counted");
        assert!(k.o.objs.get(&k.spaces, &id).is_some_and(|x| !x.dead), "the object is still live: its memory is not reissued");
        assert_eq!(k.frames_free(), free, "and nothing was freed");
        assert!(k.kill_sidecar_object(id), "with no table claimed the same object dies normally");
    }

    /// **R13 (SIDECAR-B-SPLIT-1) fail closed**: a "sidecar" that is not a plain frame object (here a notification, one that needs its payload teardown) is a counted fault, is NOT killed (it stays live and charged, nothing freed) and the answer is `false`. Plant `plant_sidecar_payload_ignored` kills it without the teardown: RED.
    #[test]
    fn a_sidecar_that_needs_a_payload_teardown_is_refused_counted_and_stays_live() {
        let (mut k, root) = world();
        let cap = k.retype(&root, RetypeKind::Notification, 1).expect("a notification").remove(0);
        let id = k.obj_cap(&cap, Rights::READ, false).expect("its object id");
        let before = k.spaces.obj_ram.faults();
        let free = k.frames_free();
        assert!(!k.kill_sidecar_object(id), "refused");
        assert_eq!(k.spaces.obj_ram.faults(), before + 1, "a fault is counted");
        assert!(k.o.objs.get(&k.spaces, &id).is_some_and(|x| !x.dead), "the object is still live");
        assert_eq!(k.frames_free(), free, "and nothing was freed");
        let cn = k.retype(&root, RetypeKind::CNode { bits: 2 }, 1).expect("a cnode").remove(0);
        let cid = k.obj_cap(&cn, Rights::READ, false).expect("its object id");
        assert!(!k.kill_sidecar_object(cid), "a CNode is refused too");
        assert!(k.o.objs.get(&k.spaces, &cid).is_some_and(|x| !x.dead));
    }

    /// **R13 (SIDECAR-A-SPLIT-1) fail closed**: a sidecar frame that carries the IO-mapped mark (a device window may still reach it: unreachable for a capability-less sidecar) is a counted fault and is NOT killed, because the sidecar kill skips the IO sweep. Plant `plant_sidecar_io_ignored` kills it: RED.
    #[test]
    fn a_sidecar_that_is_io_mapped_is_refused_counted_and_stays_live() {
        let (mut k, root) = world();
        let id = frame_id(&mut k, &root);
        let (_, phys, _) = k.frame_obj_by_id(id).expect("the frame");
        let before = k.spaces.obj_ram.faults();
        k.spaces.frame_tab.io_mark(phys);
        assert!(!k.kill_sidecar_object(id), "refused");
        assert_eq!(k.spaces.obj_ram.faults(), before + 1, "a fault is counted");
        assert!(k.o.objs.get(&k.spaces, &id).is_some_and(|x| !x.dead), "the object is still live");
        k.spaces.frame_tab.io_unmark(phys);
        assert!(k.kill_sidecar_object(id), "with the mark cleared the same object dies normally");
    }

    /// **R13 (SIDECAR-A-SPLIT-1) no capacity is lost**: `dispose_with` kills sidecars under SEVERAL parents. Each sidecar kill reclaims at most one LEAF tombstone, and `dispose_with` reclaims the whole dead tail once, under the LAST sidecar's parent. The dead tombstones left under the OTHER parents are reclaimed by the next NORMAL reclaim path of that parent: `finish_kill` of any later `kill_object` under it (objects.rs), the destroy queue drain (cspace/destroyq.rs) or the revoke / delete step (cspace.rs), each calling `reclaim_dead_tail`; the test uses the first. Afterwards no child is left and the watermark of every parent is back to zero. Plant `plant_leftover_tail_unreclaimed` (the full reclaim never runs): RED.
    #[test]
    fn dead_tails_left_under_other_parents_are_reclaimed_by_the_next_normal_reclaim() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.sidecar.test.01synt.microkernel.sidecar.test.01");
        let root = k.create_root_untyped(256).expect("a root");
        let mut parents = Vec::new();
        for _ in 0..3 {
            let cap = k.retype(&root, RetypeKind::Untyped { frames: 4 }, 1).unwrap_or_else(|e| panic!("untyped retype: {e:?}")).remove(0);
            let id = k.obj_cap(&cap, Rights::READ, true).expect("its object id");
            let kids: Vec<u64> = k.retype(&cap, RetypeKind::Frame, 3).expect("three frames").iter().map(|c| k.obj_cap(c, Rights::READ, false).expect("a frame id")).collect();
            parents.push((cap, id, kids));
        }
        // the sidecar loop of one dispose_with: middle, first, then the tail child of each parent
        for (_, _, kids) in &parents {
            for i in [1usize, 0, 2] {
                assert!(k.kill_sidecar_object(kids[i]), "a plain frame object is a killable sidecar");
            }
        }
        // dispose_with's ONE full reclaim, under the LAST sidecar's parent
        let last = parents[2].1;
        k.reclaim_dead_tail(last);
        let tail_dead = |k: &Kernel, p: u64| matches!(k.last_child(p), Some((_, true)));
        assert!(tail_dead(&k, parents[0].1) && tail_dead(&k, parents[1].1), "dead tombstones are left under the other parents (the test is not vacuous)");
        assert!(k.last_child(last).is_none(), "the last parent's tail was reclaimed whole");
        // the next normal reclaim path of each other parent: a later kill_object under it
        for (cap, id, _) in parents.iter().take(2) {
            let fresh = k.retype(cap, RetypeKind::Frame, 1).expect("a fresh frame").remove(0);
            let fid = k.obj_cap(&fresh, Rights::READ, false).expect("its id");
            k.kill_object(fid);
            assert!(k.last_child(*id).is_none(), "every leftover tombstone under the parent is reclaimed");
        }
        for (_, id, _) in &parents {
            assert_eq!(k.o.objs.get(&k.spaces, id).map(|o| o.mark), Some(0), "no capacity is permanently lost: the watermark of every parent is back to zero");
        }
    }

    /// **R13 (SIDECAR-A-SPLIT-1) the IO-mapped mark never outlives the frame**: the mark is conservative (set when a frame is mapped into an IO space; an unmap of one of several mappings does not clear it: it is a hint that a sweep is needed, not a count). It is cleared by the one place a frame role can change, its DEATH (`destroy_state_a2`, after the IO sweep), so a frame that was IO-mapped and then died is a clean sidecar frame afterwards. Plant `plant_io_mark_kept`: RED.
    #[test]
    fn the_io_mark_is_cleared_when_the_frame_dies() {
        let (mut k, root) = world();
        let id = frame_id(&mut k, &root);
        let (_, phys, _) = k.frame_obj_by_id(id).expect("the frame");
        k.spaces.frame_tab.io_mark(phys);
        assert!(k.spaces.frame_tab.io_marked(phys));
        k.kill_object(id);
        assert!(!k.spaces.frame_tab.io_marked(phys), "the dead frame carries no IO mark");
    }

    /// **R13 (SIDECAR-A-SPLIT-1) the IO mark can never wrongly refuse a sidecar, and a frame cannot become one while IO-mapped**: `carve_sidecar` is the ONE place a sidecar object is made (every table path calls it). The frame it takes starts with the mark clear: a fresh frame never had it, a frame that died had it cleared by `destroy_state_a2` (test `the_io_mark_is_cleared_when_the_frame_dies`). If the mark were set (a death that skipped the sweep), the carve is a counted fault and no sidecar is made. Plant `plant_carve_ignores_io_mark`: RED.
    #[test]
    fn a_frame_cannot_become_a_sidecar_while_it_is_io_marked() {
        let (mut k, root) = world();
        let table = frame_id(&mut k, &root);
        let probe = frame_id(&mut k, &root);
        let (_, phys, _) = k.frame_obj_by_id(probe).expect("the probe frame");
        k.kill_object(probe);
        assert!(!k.spaces.frame_tab.io_marked(phys), "a frame that died is clear");
        // control: the next carve takes that very frame (the watermark fell) and, clear, it becomes a sidecar
        let ok = k.carve_sidecar(table).expect("a clear frame becomes a sidecar");
        assert_eq!(ok, phys, "the carve took the frame that died last");
        // the marked case, on a second twin frame
        let probe2 = frame_id(&mut k, &root);
        let (_, phys2, _) = k.frame_obj_by_id(probe2).expect("the second probe frame");
        k.kill_object(probe2);
        k.spaces.frame_tab.io_mark(phys2);
        let before = k.spaces.obj_ram.faults();
        assert!(k.carve_sidecar(table).is_err(), "an IO-marked frame is no sidecar");
        assert_eq!(k.spaces.obj_ram.faults(), before + 1, "a fault is counted");
    }
}
