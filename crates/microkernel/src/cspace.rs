// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SEL4-EQUIV B2 + B3 (owner ruling CAPS-SEL4-MODEL-1): the             if self.born_is_sole(o, nid) == Some(true) && self.has_live_children(o) {eL4 capability model next to SYNTHYRION's sealed values -- CNODES (tables of capability
//! slots), a DERIVATION TREE over the capabilities in them, and the operations on both: install, copy, mint, move, mutate, delete and a
//! budgeted (preemptible) revoke. Built from the FACTS of what each must do (nothing here is seL4 code).
//!
//! * A CNode is a kernel object made by `retype` from an untyped region (`RetypeKind::CNode`): it holds `1 << bits` slots, each empty or
//!   holding one capability record `(kind, object, rights, badge)`. The records live in the kernel, not with the holder, so deleting a slot
//!   withdraws the authority at once. A CNode is reached through a sealed capability for it (kind `Memory`): READ to look, WRITE to change.
//! * The derivation tree: a capability made by copy or mint is a CHILD of the one it came from, with no more rights. Move and mutate keep
//!   a capability's place in the tree. Deleting a capability re-parents its children to its parent, so revoking the parent still reaches
//!   them. Revoking a capability deletes every capability derived from it and leaves the capability itself.
//! * Minting a badge is allowed once, from an unbadged endpoint capability; every descendant carries the badge.
//! * `slot_send` shows the model drives real authority: a message goes to the endpoint named by a slot capability that has WRITE, carrying
//!   that slot's badge.
//!
//! **Multi-level addressing (added 2026-10-20, CAPS-SEL4-MODEL-1 remainder).** A task has a CSpace ROOT (`set_task_cspace`), and a slot is named by a
//! capability pointer `(cptr, depth)` resolved the way seL4 resolves it: at each CNode the next `guard_bits` bits of the pointer must equal the CNode's guard,
//! the next `radix` bits index a slot, and if bits remain the slot must hold a CNode capability to descend into. `cs_*` calls act in the calling TASK's own
//! CSpace, so the authority is what the task's CSpace holds; the `cnode_*` calls keep taking a CNode capability and now share one body with them.
//!
//! **Invocations by pointer and one revoke over the slot tree (B-INVOKE, 2026-10-20).** `cs_retype`, `cs_call`, `cs_signal` and `cs_map_frame` (with `cs_send`)
//! name the capability they use by a pointer in the caller's own CSpace, as seL4's invocations do. `cs_retype` installs the new capabilities in a destination
//! CNode as CHILDREN of the untyped's capability, and a capability made that way (or a copy of one) keeps its object alive: the last one to go destroys the
//! object (its mappings, words, CNode contents, task or notification), which stays accounted to its region as a tombstone until every later sibling is gone. So
//! `cs_revoke_step` on the untyped's capability is the preemptible revoke of the whole subtree; the sealed `revoke_untyped_step` withdraws the slot capabilities
//! of every object it destroys. Deleting the last capability to a region that still has live objects is refused (`Invalid`: revoke first), so no single
//! call does unbounded work. The cascade itself is BUDGETED too (B-INVOKE-OPEN-1): when an object loses its last capability, or a CNode is destroyed, the work (a CNode's capabilities one per unit, an
//! object's live children before it, the object, its place in the region) is queued as units; `cs_delete` / `cnode_delete` do at most [`CASCADE_PER_CALL`] units, `cs_revoke_step`, `revoke_untyped_step`
//! and [`Kernel::destroy_step`] pay queued units out of their own budget, and `Done` means nothing is queued. Per-unit cost is O(1) apart from re-parenting a deleted capability's children (its fan-out)
//! and removing earlier-dead tombstones (amortised): those two are not bounded by the budget.
//!
//! What this is NOT (stated at the granularity of the mechanism): the sealed-capability syscalls are unchanged (CAPS-SEL4-MODEL-1 "sealed values stay as an
//! extra"), and an object made through the SEALED `retype` has no slot capability, so the slot revoke does not reach it (its sealed revoke does, and withdraws
//! the slot capabilities it finds). A sealed value exported from a slot is not withdrawn when the slot is deleted. Other invocations (reply, wait, the
//! scheduling and IRQ calls, `unmap`) still take sealed capabilities. The slot tables are heap vectors charged to the untyped region as one frame each, not
//! carved from the frame itself.
use super::objects::RevokeStep;
mod capguard;
#[allow(dead_code)] // HEAP-1 arena 2b+2d: wired by the NodeStore reimplementation (the next steps of this unit)
pub(crate) mod caprec;
#[allow(dead_code)] // HEAP-1 arena 2b+2d: wired when the frame store replaces the children Vec
pub(crate) mod linktree;
pub(crate) mod bornring;
#[allow(dead_code)] // HEAP-1 arena 2b+2d: wired by the next step (the store switch)
mod framenodes;
mod bornglue;
mod nodeid;
pub(crate) mod capheal;
mod taskroot;
pub(crate) mod capcontain;
pub(crate) mod cnfree;
pub(crate) mod destroyq;
#[cfg(test)]
mod revoke_edge_tests;
#[cfg(test)]
use capguard::{PendingStack, Popped};

/// R1 (retype WCET rows): the OBJECT ids of the made objects of `kind`, in order, into `out`; how many. The two `.filter(|m| m.kind == ..)` chains this replaces were closure adaptors keyed by their SOURCE
/// POSITION in the WCET tables (a row went stale at any edit above it); this is one counted loop with no closure. Behaviour-identical to
/// `made.iter().filter(|m| m.kind == kind).map(|m| m.object)` (test `made_ids_of_kind_selects_exactly_what_the_filter_did`). PLANT (feature `plant_made_ids_drops_one`, tests only, never shipped): the first
/// match is left out.
pub(crate) fn made_ids_of_kind(made: &[crate::objects::Made], kind: ObjKind, out: &mut [u64; crate::objects::MADE_CAP]) -> usize {
    let mut n = 0usize;
    let mut skip = cfg!(feature = "plant_made_ids_drops_one");
    for m in made.iter() {
        if m.kind == kind {
            if skip {
                skip = false;
                continue;
            }
            if let Some(slot) = out.get_mut(n) {
                *slot = m.object;
                n = n.saturating_add(1);
            }
        }
    }
    n
}


/// What one install of carried capabilities put in a CNode: the CNode, the first slot and one bit per capability (bit `i` = slot `first + i` holds a copy). Fixed, `Copy`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// CAPACITY-FROM-BOUNDS-1 (F29 class B U-B1): a list of (capability node id, object id) pairs of at most [`crate::objects::MADE_CAP`] entries, i.e. [`crate::objects::MAX_RETYPE`]: `cs_retype_core` installs
/// one capability per made object, and a retype makes at most MAX_RETYPE objects, so the installed list and the stuck list (at most the installed ones plus the one refused) never exceed it. It replaces two
/// `Vec<(u64, u64)>` (a heap allocation on the retype gate path). A push past the capacity answers `false`; the caller has already refused any `made` longer than the capacity, so it cannot happen.
pub(crate) struct PairList {
    items: [(u64, u64); crate::objects::MADE_CAP],
    n: usize,
}

impl PairList {
    pub(crate) const fn new() -> Self {
        PairList { items: [(0, 0); crate::objects::MADE_CAP], n: 0 }
    }
    pub(crate) fn push(&mut self, p: (u64, u64)) -> bool {
        match self.items.get_mut(self.n) {
            Some(slot) => {
                *slot = p;
                self.n = self.n.saturating_add(1); // saturating: a plain `+= 1` is an overflow assertion, which the census reports BLOCKED
                true
            }
            None => false,
        }
    }
    /// Does any pair name the capability node `nid`? (a plain counted loop, not a closure consumer)
    pub(crate) fn has_nid(&self, nid: u64) -> bool {
        for p in self.iter() {
            if p.0 == nid {
                return true;
            }
        }
        false
    }
    /// Does any pair name the object `cid`?
    pub(crate) fn has_cid(&self, cid: u64) -> bool {
        for p in self.iter() {
            if p.1 == cid {
                return true;
            }
        }
        false
    }
}

impl core::ops::Deref for PairList {
    type Target = [(u64, u64)];
    fn deref(&self) -> &[(u64, u64)] {
        match self.items.get(..self.n) {
            Some(s) => s,
            None => &[],
        }
    }
}

pub(crate) struct InstallJournal {
    pub(crate) cn: u64,
    pub(crate) first: usize,
    pub(crate) mask: u8,
}
use framenodes::{CapRec, FrameNodes};
use linktree::{LinkAccess, Links};
/// The most steps one counted walk of a revoke or a descendant count takes: a pre-order walk takes at most `2 * descendants + 1` steps and a root has fewer than `WALK_MAX` descendants (`descendants_walk`).
/// A literal so the loop-row binder reads it; the assertion pins it to the ring bound.
pub(crate) const WALK_STEPS_MAX: usize = 2097154;
/// The most loop iterations one revoke step takes: every iteration pays one unit of work or deletes one capability, so an iteration count past this is more than every record and queued destruction of the kernel.
pub(crate) const REVOKE_ITERS_MAX: usize = 2097154;
const _: () = assert!(WALK_STEPS_MAX == linktree::WALK_MAX * 2 + 2);
const _: () = assert!(REVOKE_ITERS_MAX == WALK_STEPS_MAX);
use nodeid::{NodeIds, CN_IDX_BITS, CN_IDX_MASK};
use super::*;
use alloc::format;
use alloc::string::String;
use synthyrion_capauth::SealedCap;

/// Most slots a CNode may have is `1 << CNODE_MAX_BITS`.
pub const CNODE_MAX_BITS: u8 = 8;
/// The most slots a CNode has: `1 << CNODE_MAX_BITS`.
const MAX_SLOTS_PER_CNODE: usize = 256; // a LITERAL (the named capacity of `next_occupied_slot`'s counted loop, a WCET row); the assertion keeps it the derived value
const _: () = assert!(MAX_SLOTS_PER_CNODE == 1usize << CNODE_MAX_BITS, "MAX_SLOTS_PER_CNODE is 1 << CNODE_MAX_BITS");
/// **Kernel heap bytes an EMPTY CNode slot costs, bounded from above: NONE** (HEAP-1 unit 2c, 2026-11-05). It was 40 (36 measured, F6/F7-f): the slot word, its guarded copy and check word on
/// the heap. There is no slot array any more: a slot is its record's block in the CNode's own frames, and an empty slot is a zero block (`framenodes.rs`). `tests/heap_born_census.rs`
/// (`an_empty_cnode_keeps_what_a_frame_keeps_whatever_its_size`) measures an empty CNode of 2, 16 and 256 slots at exactly what a Frame keeps, and `tests/heap_growth.rs` measures 0 B kept by
/// the retype of a CNode of any size.
pub const CNODE_EMPTY_SLOT_BYTES: usize = 0;
/// **Kernel heap bytes a capability OCCUPYING a slot adds, bounded from above** (F6/F7 gap 6, 2026-11-03; lowered by HEAP-1 arena 2b+2d, 2026-11-04). The capability's RECORD is no longer
/// kernel heap: it lives in the CNode's own frame (`CNODE_RECORD_BYTES`, with its own check words), and the derivation tree is intrusive links in the records. What is left on the heap is
/// the region bookkeeping entry (`born`: the object and the list of capabilities that keep it alive). `tests/heap_growth.rs` fills a CNode by copying one capability into every slot, by a
/// derivation chain and by badged mints at 4 to 256 slots and MEASURED 25 to 42 B per capability (it was 653 to 950 B with the records on the heap); the charge uses 48. The test fails if
/// the real cost exceeds the charge or falls below half of it (the charge would be slack: lower this constant in the same unit that makes capabilities cheaper, with a measured run).
/// **HEAP-C unit 2b: NONE.** The region bookkeeping entry (`born`: a heap map entry and a list per object, 25 to 42 B a capability measured) is gone: a capability's place in the ring of the capabilities
/// that keep its object alive is its slot's 16-byte SIDECAR CELL in the CNode's own frames (`CNODE_SIDECAR_BYTES`, `bornring.rs`). Every capability slot is charged in frames, none on the heap.
pub const CAP_NODE_BYTES: usize = 0;
/// **Frame bytes a slot's SIDECAR CELL takes, in the CNode's own frames** (HEAP-C unit 2b): the slot's links in the ring of the capabilities that keep the same object alive (seL4 keeps its derivation
/// links in the capability slot likewise). One cell per slot whether or not it is filled; it carries its own check words (`bornring.rs`).
pub const CNODE_SIDECAR_BYTES: usize = bornring::CELL_BYTES;
/// **Frame bytes a capability's RECORD takes, in the CNode's own frames**: one `caprec::REC_BYTES` slot per CNode slot, whether or not it is filled (the record carries its own check
/// words and parity, `caprec.rs`). Frame memory the CNode was charged, not kernel heap.
pub const CNODE_RECORD_BYTES: usize = caprec::REC_BYTES;
/// **What a CNode SLOT costs when filled**: the capability's residual heap (an empty slot keeps none), plus its record in the CNode's frame. A CNode is charged for EVERY slot full, so what a
/// user can make the kernel hold with the CNode never exceeds what the user's region paid for.
pub const CNODE_SLOT_BYTES: usize = CNODE_EMPTY_SLOT_BYTES + CAP_NODE_BYTES + CNODE_RECORD_BYTES + CNODE_SIDECAR_BYTES;
/// **The frame layout is tied to the charge by const asserts** (HEAP-C unit 2b): a CNode's frames hold, in order, the header block, `slots` record blocks, the journal block and `slots` sidecar cells, and
/// `cnode_frames` charges `slots * CNODE_SLOT_BYTES + CNODE_OBJECT_BYTES`, so the four areas always fit the frames charged (with no byte to spare at any size).
const _: () = assert!(CNODE_SLOT_BYTES == CNODE_RECORD_BYTES + CNODE_SIDECAR_BYTES, "a slot is charged its record and its cell, and nothing on the heap");
const _: () = assert!(CNODE_OBJECT_BYTES == 2 * CNODE_RECORD_BYTES, "the fixed part is exactly the header block and the journal block");
const _: () = assert!(CNODE_SIDECAR_BYTES * (1usize << CNODE_MAX_BITS) <= 4096 && 4096 % CNODE_SIDECAR_BYTES == 0, "the cells of a full CNode fill whole frames of 16-byte cells");
const _: () = assert!(matches!(cnode_frames(CNODE_MAX_BITS), Some(10)) && matches!(cnode_frames(0), Some(1)), "a full CNode is charged 10 frames (it was 12 with the 48-byte heap charge per slot), a one-slot CNode 1");
/// **What a CNode costs besides its slots, bounded from above** (HEAP-1 unit 2c): its HEADER block in its own frames (`framenodes.rs`, 128 B: radix, guard, guard bits, its id, with its check
/// words) and 128 B of margin. It was kernel heap (a map entry, the metadata, the guarded table's header: 104 to 136 B measured). `cnode_frames` needs `(slots + 1) * 128 <= slots * CNODE_SLOT_BYTES
/// + CNODE_OBJECT_BYTES` (a const assertion below), so the header and every record always fit the frames charged.
pub const CNODE_OBJECT_BYTES: usize = 256;
const _: () = assert!(CNODE_OBJECT_BYTES >= CNODE_RECORD_BYTES * 2 && CNODE_SLOT_BYTES >= CNODE_RECORD_BYTES + CNODE_SIDECAR_BYTES, "a CNode's header, journal, records and cells must fit the frames it is charged");
/// **Frames a CNode of `2^bits` slots is charged** (F6/F7-f, F6/F7 gap 6). It was ONE frame at every size, then the cost of an EMPTY slot array (3 frames at 256 slots), while a FILLED
/// 256-slot CNode keeps about 170 to 190 KB of kernel heap (14 to 15 times the charge): the region paid for less than the kernel held. Now every slot is charged FULL
/// ([`CNODE_SLOT_BYTES`], 176 B since HEAP-1 unit 2c: the residual heap of a capability 48, its 128-byte record in the CNode's frame; an empty slot keeps no heap): 1 frame up to 16 slots, 2 at 32, 3 at 64, 6 at 128, 12 at 256 (it was 59 with the records on the heap). Checked arithmetic: `None` (the
/// retype REFUSES) for a size whose charge would overflow, which no `bits <= CNODE_MAX_BITS` reaches.
pub const fn cnode_frames(bits: u8) -> Option<usize> {
    let Some(slots) = 1usize.checked_shl(bits as u32) else { return None };
    let Some(bytes) = slots.checked_mul(CNODE_SLOT_BYTES) else { return None };
    let Some(bytes) = bytes.checked_add(CNODE_OBJECT_BYTES) else { return None };
    Some(bytes.div_ceil(space::FRAME_SIZE as usize))
}
/// CNode object ids (kind `Memory`): top three bits `0b011`.
/// The highest CNode sequence number that fits under `CNODE_BASE` above the table index (47 bits).
const CNODE_SEQ_MAX: u64 = (1 << 47) - 1;
const CNODE_BASE: u64 = (1 << 62) | (1 << 61);

/// The CNode-table index an object id names when it IS a CNode's id (both range bits set), else `None`: the place of the CNode's header locator in the object table (`objects/objtab.rs`,
/// HEAP-C unit 2a). The real field, with no plant (`Kernel::cn_idx_of` carries the F29 one).
pub(crate) const fn cnode_place(id: u64) -> Option<usize> {
    if id & CNODE_BASE != CNODE_BASE {
        return None;
    }
    Some((id & CN_IDX_MASK) as usize)
}

/// Why a CNode call was refused. A refused call changes nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CsError {
    /// The capability for the CNode does not verify, lacks the right, or names a CNode that no longer exists; or no schedule authority.
    Denied,
    /// A slot index past the end of its CNode.
    Range,
    /// The source slot holds no capability.
    Empty,
    /// The destination slot already holds a capability.
    Occupied,
    /// A rule of the model: re-badging, badging a non-endpoint, narrowing a capability that has children, a zero budget.
    Invalid,
    /// A capability pointer that does not resolve in the task's CSpace.
    Lookup(LookupFault),
    /// The parent capability is held by a running containment job (F29-CONTAIN-PREEMPT-1): no capability can be derived under it until the job moves on. Retry. Reported to a user task as `BUSY`.
    Busy,
}

/// Why a capability pointer did not resolve (seL4's lookup faults).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LookupFault {
    /// The task has no CSpace root.
    NoRoot,
    /// The depth is 0 or above 64.
    BadDepth,
    /// A CNode's guard (or its guard plus radix) needs more bits than remain, or a slot on the way holds no CNode capability while bits remain.
    DepthMismatch,
    /// The bits at a CNode's guard do not equal the guard.
    GuardMismatch,
}

/// A capability record as the kernel uses it: what the record in the CNode's frame holds (`framenodes::CapRec`) plus its place (the CNode and the slot, which come from WHERE the record is).
/// `Copy`: no destructor, no heap. The derivation tree is intrusive (`parent`, `first` child, the circular sibling ring `next`/`prev`: `linktree.rs`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct CapNode {
    kind: ObjKind,
    object: u64,
    rights: Rights,
    badge: u64,
    parent: Option<u64>,
    first: Option<u64>,
    next: Option<u64>,
    prev: Option<u64>,
    cnode: u64,
    index: usize,
    /// The object in the untyped tree this capability keeps alive, when it was made by `cs_retype` (or is a copy of one that was): the last capability to go
    /// destroys the object. `None` for a capability installed at boot or one whose object is not charged to a region.
    obj: Option<u64>,
    /// The packed object-header locator (0 = none): see `framenodes::LOC_BITS`.
    loc: u64,
}

/// The derivation-tree links of the records, for writing (`linktree.rs` runs over this).
pub(crate) struct Tree<'a> {
    s: &'a mut FrameNodes,
    ram: &'a mut crate::objmem::ObjRam,
}

impl LinkAccess for Tree<'_> {
    fn links(&self, id: u64) -> Option<Links> {
        let r = self.s.get(self.ram, id)?;
        Some(Links { parent: r.parent, first: r.first, next: r.next, prev: r.prev })
    }
    fn set_links(&mut self, id: u64, l: Links) -> bool {
        let Some(mut r) = self.s.get(self.ram, id) else { return false };
        r.parent = l.parent;
        r.first = l.first;
        r.next = l.next;
        r.prev = l.prev;
        self.s.put(self.ram, id, &r)
    }
}

/// The derivation-tree links of the records, read only (`set_links` writes nothing and says so).
pub(crate) struct TreeRo<'a> {
    s: &'a FrameNodes,
    ram: &'a crate::objmem::ObjRam,
}

impl LinkAccess for TreeRo<'_> {
    fn links(&self, id: u64) -> Option<Links> {
        let r = self.s.get(self.ram, id)?;
        Some(Links { parent: r.parent, first: r.first, next: r.next, prev: r.prev })
    }
    fn set_links(&mut self, _id: u64, _l: Links) -> bool {
        false
    }
}

/// The slot of an id as a byte: a CNode has at most 256 slots (`CNODE_MAX_BITS`), so every real slot fits; a value that does not is clamped (it cannot arise).
fn slot_byte(idx: usize) -> u8 {
    u8::try_from(idx).unwrap_or(u8::MAX)
}

/// One unit of destruction work (B-INVOKE-OPEN-1). Each unit is O(1) apart from the re-parenting of a deleted capability's children and the removal of earlier-dead
/// tombstones (amortised), and a CNode's slots are walked one capability per unit.
#[derive(Clone, Copy, Debug)]
#[cfg(test)]
pub(crate) enum Work {
    /// An object lost its last capability: destroy what was made from it first (its last child, then itself).
    Expand(u64),
    /// Destroy this object now: its remaining capabilities, its state, then its place in the region (a tombstone).
    Object(u64),
    /// A destroyed CNode: delete the capability in its next non-empty slot at or after `next`, then forget the CNode when none is left.
    CnodeSlots { cn: u64, next: usize },
}

/// The most destruction units a single `cs_delete` / `cnode_delete` performs. A larger cascade stays queued (`pending_destruction`) and is finished by
/// `destroy_step` or by the next revoke or delete, so no call's work depends on what a CNode or a region happens to hold.
pub const CASCADE_PER_CALL: usize = 16;
/// R13 (SEL4-CASCADE-KEEP-1): the most destroys one `drain` call runs, the rounds of its outer loop: one per unit of the largest cascade budget a call has (`CASCADE_PER_CALL`), so no call runs more destroys than units it was given.
const DESTROYS_PER_CALL: usize = 16;
/// R14 (ROUND-UNITS-1): the most cheap units one round of `drain` / `revoke_ids_in` runs before the call goes on to its next round (a destroy ends a round earlier). A call is `DESTROYS_PER_CALL` rounds at most, so at most `DESTROYS_PER_CALL * ROUND_UNITS` = 1024 units whatever budget a caller
/// names (a larger budget is honoured up to that and the answer is `More`, never a wrong `Done`): one round used to be MAX_SCRUB_UNITS (4096) units, sixteen times over.
pub(crate) const ROUND_UNITS: usize = 64;
/// R14 (BORN-STEP-1): the most capabilities one `drop_born_nodes` call deletes (a ring member each, or a record found by the fault scan): the unit of a destroy's capability drop. A ring longer than that takes several units; the object is destroyed by the unit that finds none left.
pub(crate) const DROP_BORN_PER_UNIT: usize = 256;
/// R14 (BORN-STEP-1): the most scans of the fault path of `drop_born_nodes` a call makes (the second only when the first record found could not be deleted).
pub(crate) const FAULT_SCAN_ATTEMPTS: usize = 2;
const _: () = assert!(DESTROYS_PER_CALL == CASCADE_PER_CALL, "DESTROYS_PER_CALL is the cascade budget of one call");
/// POLISH-1: the rounds of `drain_few`, the drain of the allocation path and the tick: one per unit of their budget (`TICK_DESTROY_UNITS`), see [`Kernel::drain_few`].
const DRAIN_FEW_ROUNDS: usize = 4;
const _: () = assert!(DRAIN_FEW_ROUNDS == crate::selfheal_tick::TICK_DESTROY_UNITS && DRAIN_FEW_ROUNDS <= DESTROYS_PER_CALL, "drain_few has one round per unit of the tick's destroy budget");

/// Kernel-wide state of this file.
#[derive(Clone, Debug)]
pub(crate) struct KernelC {
    /// (F6F7: the task -> root CNode binding is no longer a field here: it is `TaskCore::root`, in the task's own sealed core; see `cspace/taskroot.rs`.)
    /// SELF-HEAL: the capability records AND the CNodes' headers (radix, guard) and slot occupancy, all in the CNodes' own frames with their own check words and parity (`framenodes.rs`).
    nodes: FrameNodes,
    /// HEAP-C unit 2b: the object whose capabilities `drop_born_nodes` is deleting now (0 = none). The ring of capabilities that keep an object alive is in the CNodes' own frames and the object's header
    /// (`bornring.rs`); an object that is already going must not queue its own destruction again when its last member leaves.
    born_dying: u64,
    /// Destruction work not yet done, a stack: every call that can start a cascade does at most [`CASCADE_PER_CALL`] units, and `destroy_step` / the revoke steps do the rest in budgeted pieces.
    /// SELF-HEAL: each item in a working copy and a guarded copy that must agree.
    #[cfg(test)]
    pending: PendingStack,
    /// F29 U-B2b (PENDSTACK-INTRUSIVE-1): the destruction queue that replaces `pending`: roots chained through their own headers, the cursors in one guarded scalar table (`destroyq.rs`).
    dq: destroyq::DestroyQueue,
    /// Units of destruction work done so far (a counter the tests read to check that no call exceeds its budget).
    work_done: u64,
    /// The capability record identities (`nodeid.rs`): the global stamp, its purge epoch and the purge count.
    ids: NodeIds,
    next_cnode: u64,
    /// CNode table indices (0..MAX_CNODES) given back by destroyed CNodes (an intrusive list over a table allocated once: `cnfree.rs`, CNFREE-1: no allocation after construction), and the high-water mark of indices handed out. A CNode's index is the low `CN_IDX_BITS` bits of its object id,
    /// so the place of a capability record is decoded from the CNode id with no table to look in (`cn_idx_of`). An index is reused only after its CNode has left `cnodes`.
    cn_free: cnfree::CnFree,
    cn_high: u32,
    /// HEAP-1 stage 2a: the CNode table, `cn_by_idx[i]` = the object id of the live CNode whose table index is `i` (0 = none). Allocated once at its full size. An id's location
    /// `(cn_idx, slot)` is resolved through it (`Kernel::resolve`), so a capability record is found by WHERE it is and accepted only if the slot there holds exactly this id (the stamp
    /// is in the slot word). Stage 2b puts the records themselves at these locations.
    cn_by_idx: Vec<u64>,
    /// F29-HEAL (SELFHEAL-LISTFREE): the containment job that is running (`capcontain.rs`): a `Copy` struct of a few words, resumed by every scrub step; `None` when no containment runs.
    contain: Option<capcontain::Job>,
    /// The destructions a containment deferred (a fixed guarded ring; normal context moves them onto the work stack in `step_work`).
    defer: capcontain::Deferred,
    /// TEST ONLY (fault_injection, never in a shipped image): the immediate `Work::Expand` of `queue_expand` is suppressed, so the object scrub's orphan arm is the ONLY way an emptied object is destroyed.
    #[cfg(feature = "fault_injection")]
    suppress_expand: bool,
    /// TEST ONLY (cfg(test)): the ORACLE switch of the destruction queue: every destruction root goes to the old `PendingStack` and the old worker runs it (`step_work_legacy`), so a test can run the same scenario through
    /// both and compare WHAT was destroyed and in WHAT ORDER (the logs below).
    #[cfg(test)]
    pub(crate) oracle: bool,
    /// TEST ONLY (cfg(test)): the objects `kill_object` destroyed, and the capability ids `delete_node_dying` deleted, in order.
    #[cfg(test)]
    pub(crate) log_killed: Vec<u64>,
    #[cfg(test)]
    pub(crate) log_deleted: Vec<u64>,
    /// TEST ONLY (cfg(test)): for each entry of `log_killed`, how many capabilities `delete_node_dying` had deleted by then (pins the order of dying CNodes against object roots).
    #[cfg(test)]
    pub(crate) log_kill_at: Vec<usize>,
    /// TEST ONLY (cfg(test)): the most descent steps one expand unit took, and how many expand units started.
    #[cfg(test)]
    pub(crate) dq_steps_max: usize,
    #[cfg(test)]
    pub(crate) dq_units_started: usize,
    #[cfg(test)]
    pub(crate) dq_rebuild_steps: usize,
    /// TEST ONLY (fault_injection): the running capability job takes no step (it stands for a long job that holds the one job slot), so the head-of-line behaviour of the scrub can be observed.
    #[cfg(feature = "fault_injection")]
    pub(crate) contain_hold: bool,
    /// TEST ONLY (fault_injection): the object scrub's orphan arm is off, so a kernel is a pure immediate-path ORACLE for the equivalence test.
    #[cfg(feature = "fault_injection")]
    no_orphan_arm: bool,
    /// TEST ONLY (fault_injection): how many orphans the scrub's orphan arm has queued (the scope proof: ordinary deletes leave none).
    #[cfg(feature = "fault_injection")]
    orphans_found: u64,
}

impl Default for KernelC {
    fn default() -> Self {
        KernelC {
            nodes: FrameNodes::new(),
            born_dying: 0,
            #[cfg(test)]
            pending: PendingStack::default(),
            dq: destroyq::DestroyQueue::default(),
            #[cfg(test)]
            oracle: false,
            #[cfg(test)]
            log_killed: Vec::new(),
            #[cfg(test)]
            log_deleted: Vec::new(),
            #[cfg(test)]
            log_kill_at: Vec::new(),
            #[cfg(test)]
            dq_steps_max: 0,
            #[cfg(test)]
            dq_units_started: 0,
            #[cfg(test)]
            dq_rebuild_steps: 0,
            work_done: 0,
            ids: NodeIds::default(),
            next_cnode: 0,
            cn_free: cnfree::CnFree::new(),
            cn_high: 0,
            cn_by_idx: alloc::vec![0u64; MAX_CNODES],
            contain: None,
            defer: capcontain::Deferred::default(),
            #[cfg(feature = "fault_injection")]
            suppress_expand: false,
            #[cfg(feature = "fault_injection")]
            contain_hold: false,
            #[cfg(feature = "fault_injection")]
            no_orphan_arm: false,
            #[cfg(feature = "fault_injection")]
            orphans_found: 0,
        }
    }
}

impl KernelC {
    /// The state, built by a call that is NOT inlined (STACK-BUILD-IN-PLACE-2): inlined into `Kernel::build`, `KernelC::default()` is a `KernelC`-sized local in the builder's frame (which sits at its
    /// disclosed ceiling) followed by a copy into the kernel; behind a call the value is written straight into the kernel's field through the return slot and the temporary is in no frame at all.
    // PLANT (feature `plant_f29_kernelc_inlined`): the constructor is inlined again, so the temporary is back in `Kernel::build`'s frame and tests/stack_frames.rs goes RED
    #[cfg_attr(not(feature = "plant_f29_kernelc_inlined"), inline(never))]
    #[cfg_attr(feature = "plant_f29_kernelc_inlined", inline(always))]
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn clear_suspect(&self) {
        self.nodes.clear_suspect();
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct CnMeta {
    radix: u8,
    guard: u64,
    guard_bits: u8,
}

/// Why `cs_retype` was refused: a rule of the CSpace (`Cs`) or of the region (`Obj`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SlotRetypeError {
    Cs(CsError),
    Obj(super::objects::ObjError),
}

/// What a lookup of a slot shows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotView {
    pub kind: ObjKind,
    pub object: u64,
    pub rights: Rights,
    pub badge: u64,
    /// The slot of the capability this one was derived from, if any.
    pub parent: Option<(u64, usize)>,
    /// The slots of the capabilities derived from this one, oldest first.
    pub children: Vec<(u64, usize)>,
}

/// What a lookup of a slot shows WITHOUT allocating (CNODE-LOOKUP-NOALLOC-1): the head of a [`SlotView`] and the NUMBER of children written into the caller's buffer. `children` is how many places
/// were written (at most the buffer's length); `truncated` says there were more.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotHead {
    pub kind: ObjKind,
    pub object: u64,
    pub rights: Rights,
    pub badge: u64,
    /// The slot of the capability this one was derived from, if any.
    pub parent: Option<(u64, usize)>,
    /// How many children's places were written to the buffer, oldest first.
    pub children: usize,
    /// More children exist than the buffer holds.
    pub truncated: bool,
}

impl Kernel {
    /// F29-LIMITS-1: the capability-node table (every occupied capability slot of every CNode) holds at most [`MAX_CAP_NODES`] records. A new record past it is REFUSED (`Invalid`,
    /// nothing changed) and COUNTED (`Limit::CapNodes`). Every derivation child list is bounded by it, because each child is a record.
    pub(crate) fn node_room(&mut self, extra: usize) -> Result<(), CsError> {
        match self.c.nodes.len().checked_add(extra) {
            Some(n) if n <= MAX_CAP_NODES && self.c.ids.room(extra) => Ok(()),
            _ => {
                // too many records, OR (until U2b gives a CNode a real table index and the purge is switched on, `nodeid.rs`) the stamp has no room for `extra` more ids: the same refusal, nothing created
                self.lim.refused(Limit::CapNodes);
                Err(CsError::Invalid)
            }
        }
    }

    /// F29-LIMITS-1: the kernel holds at most [`MAX_CNODES`] CNodes. `count` more than that is REFUSED (`Exhausted`, nothing created) and COUNTED (`Limit::CNodes`); an overflowing count is refused, never wrapped.
    pub(crate) fn cnode_room(&mut self, count: usize) -> Result<(), ObjError> {
        if cfg!(feature = "plant_f29_cnodes_nocap") {
            return Ok(());
        }
        match self.c.nodes.cn_count().checked_add(count) {
            Some(n) if n <= MAX_CNODES => Ok(()),
            _ => {
                self.lim.refused(Limit::CNodes);
                Err(ObjError::Exhausted)
            }
        }
    }

    /// The table index of CNode `cn`: the low `CN_IDX_BITS` bits of its id. PLANT (`plant_f29_cn_idx_zero`): every CNode reads as index 0 (the U2a state), so a restarted stamp can equal a live id elsewhere.
    pub(crate) fn cn_idx_of(cn: u64) -> u16 {
        if cfg!(feature = "plant_f29_cn_idx_zero") {
            return 0;
        }
        (cn & CN_IDX_MASK) as u16
    }

    /// **CNODE-HDR-1 (b): take back a CNode that a refused retype made.** The CNode is unregistered (its header in its frames zeroed, its table entry cleared) and its index returned, so a refused
    /// retype leaves nothing behind (HEADER-PLACEMENT-1: EXHAUSTED when there is no room, nothing left behind). `filed`: its object header had been filed (then its removal has already left the
    /// notice that gives the index back); otherwise the index goes back here, when no header is filed under it.
    /// PLANT (`plant_cnode_hdr_rollback_leaks`): nothing is taken back, as before (the registration stays over frames the region no longer charges).
    pub(crate) fn rollback_cnode(&mut self, id: u64, filed: bool) {
        if cfg!(feature = "plant_cnode_hdr_rollback_leaks") || !self.cn_live(id) {
            return;
        }
        let idx = Self::cn_idx_of(id);
        if let Some(e) = self.c.cn_by_idx.get_mut(usize::from(idx)) {
            *e = 0;
        }
        self.c.nodes.unregister_cnode(&mut self.spaces.obj_ram, idx);
        if !filed && !self.cn_header_filed(idx) {
            let _ = self.c.cn_free.push(idx);
        }
    }

    /// **CNODE-HDR-1 (a): one lifetime for one table index.** An index goes back to the free list only when BOTH halves of the CNode are gone: the slot-tree side (its slots torn down and its header
    /// unregistered, `Work::CnodeSlots`) and the object table's side (its header, or its tombstone, no longer filed under the index: `ObjMap::cn_forget` leaves a notice). The notices are taken
    /// here, at CNode creation (a counted loop: at most one per forgotten CNode); a notice whose slot-tree half is not finished yet is dropped, and the teardown's end takes the index itself.
    /// PLANT (`plant_cnode_hdr_idx_early`): the teardown's end gives the index back at once, as before; a CNode created over a tombstone that is not at the end of its region is then refused (`Dup`).
    fn drain_cn_gone(&mut self) {
        for _ in 0..MAX_CNODES {
            let Some(i) = self.take_cn_gone_notice() else { break };
            let torn_down = self.c.cn_by_idx.get(usize::from(i)).is_some_and(|e| *e == 0) && !self.c.nodes.cn_registered(i);
            if torn_down && !cfg!(feature = "plant_cnode_hdr_idx_early") {
                let _ = self.c.cn_free.push(i);
            }
        }
    }

    /// The next free table index: a given-back one, else the next never-used one. `cnode_room` has already refused past `MAX_CNODES`, so the saturated fallback is unreachable.
    fn take_cn_idx(&mut self) -> u64 {
        self.drain_cn_gone();
        if let Some(i) = self.c.cn_free.pop() {
            return u64::from(i);
        }
        let i = self.c.cn_high.min((MAX_CNODES as u32).saturating_sub(1));
        self.c.cn_high = self.c.cn_high.saturating_add(1);
        u64::from(i)
    }

    // ── the capability record store, through ONE set of methods (HEAP-1 arena 2b+2d; F29's `NodeStore` is the type behind them) ──
    /// The capability record `id`: a COPY (a record is not borrowed across a mutation of the kernel), or `None` when its slot is empty, holds another id (a stale reference) or its check
    /// words fail (fail closed, counted). Its CNode and slot are decoded from the id.
    pub(crate) fn nd(&self, id: &u64) -> Option<CapNode> {
        let r = self.c.nodes.get(&self.spaces.obj_ram, *id)?;
        let nid = nodeid::NodeId::from_raw(*id)?;
        let cnode = *self.c.cn_by_idx.get(usize::from(nid.cn_idx()))?;
        if cnode == 0 {
            return None;
        }
        let opt = |w: u64| if w == 0 { None } else { Some(w) };
        Some(CapNode { kind: r.kind, object: r.object, rights: r.rights, badge: r.badge, parent: opt(r.parent), first: opt(r.first), next: opt(r.next), prev: opt(r.prev), cnode, index: usize::from(nid.slot_no()), obj: r.obj, loc: r.loc })
    }

    /// The packed object-header locator of capability `id` (HEAP-C unit 4): `None` when the record does not read (its check words fail, or the slot is empty or another id's); `Some(0)` = no locator.
    #[allow(dead_code)] // consumed by HEAP-C's object-header store (unit 4)
    pub(crate) fn cap_locator(&self, id: u64) -> Option<u64> {
        self.c.nodes.get(&self.spaces.obj_ram, id).map(|r| r.loc)
    }

    /// Set the locator of capability `id`: a one-record read-modify-write that keeps every other word. `false`, nothing changed, when the record does not read, `packed` is wider than
    /// `LOC_BITS`, or the write is refused.
    #[allow(dead_code)] // consumed by HEAP-C's object-header store (unit 4)
    pub(crate) fn cap_set_locator(&mut self, id: u64, packed: u64) -> bool {
        let Some(mut r) = self.c.nodes.get(&self.spaces.obj_ram, id) else { return false };
        r.loc = packed;
        self.c.nodes.put(&mut self.spaces.obj_ram, id, &r)
    }

    /// Write the record `id` (a new one, or a replacement of what the slot holds), sealed with its check words.
    pub(crate) fn nd_put(&mut self, id: u64, n: &CapNode) -> bool {
        let w = |o: Option<u64>| o.unwrap_or(0);
        let r = CapRec { kind: n.kind, object: n.object, rights: n.rights, badge: n.badge, parent: w(n.parent), first: w(n.first), next: w(n.next), prev: w(n.prev), obj: n.obj, loc: n.loc };
        self.c.nodes.put(&mut self.spaces.obj_ram, id, &r)
    }

    /// The tree operations (`linktree.rs`) over the record store, for a mutation.
    pub(crate) fn tree(&mut self) -> Tree<'_> {
        Tree { s: &mut self.c.nodes, ram: &mut self.spaces.obj_ram }
    }

    /// The same, read only.
    pub(crate) fn tree_ro(&self) -> TreeRo<'_> {
        TreeRo { s: &self.c.nodes, ram: &self.spaces.obj_ram }
    }

    /// Make a CNode: `None` (nothing created, the table index given back) when the object memory REFUSES its header (no window attached, a window over other memory): a CNode that cannot keep
    /// its header and slots is no CNode (review of sched_2b2d, finding 2a; HEAP-1 unit 2c).
    pub(crate) fn new_cnode(&mut self, bits: u8, records_pa: u64) -> Option<u64> {
        self.c.next_cnode = self.c.next_cnode.saturating_add(1);
        let idx = self.take_cn_idx();
        // the sequence number (never reused, so an object id never repeats) sits above the table index; 47 bits of it fit under CNODE_BASE
        let id = CNODE_BASE | self.c.next_cnode.min(CNODE_SEQ_MAX).wrapping_shl(CN_IDX_BITS) | idx;
        if let Some(e) = self.c.cn_by_idx.get_mut(idx as usize) {
            *e = id;
        }
        // the CNode's header and its slots (the capability records) live in the frames it was charged (`framenodes.rs`): no slot array on the heap
        if !self.c.nodes.register_cnode(&mut self.spaces.obj_ram, idx as u16, records_pa, id, &CnMeta { radix: bits, guard: 0, guard_bits: 0 }) {
            if let Some(e) = self.c.cn_by_idx.get_mut(idx as usize) {
                *e = 0;
            }
            let _ = self.c.cn_free.push(idx as u16);
            return None;
        }
        Some(id)
    }

    /// The children of capability `id`, oldest first, by the sibling ring. (An allocating walk, for the AUDIT, the tests and the revoke's count, which already kept a list; NO system-call path may call it.)
    pub(crate) fn kids_of(&self, id: u64) -> Vec<u64> {
        let t = self.tree_ro();
        let mut v = Vec::new();
        let mut cur = linktree::first_child(&t, id);
        for _ in 0..linktree::WALK_MAX {
            let Some(c) = cur else { break };
            v.push(c);
            cur = linktree::next_child(&t, id, c);
        }
        v
    }

    /// **THE ONE WAY A HOLDER'S REFERENCE TO A CAPABILITY RECORD IS RESOLVED** (HEAP-1 stage 2a, F29-NODEID-1). `id` says where the record is: `(cn_idx, slot)` decode to a CNode (through the
    /// CNode table) and a slot in it; the slot there must hold EXACTLY `id` (its stamp is in the word). A slot that was emptied and refilled holds a newer stamp, so the old reference finds
    /// nothing, with no per-slot generation to retire. Used for every id that comes from outside the slots (an in-flight transfer's source).
    /// PLANT (feature `plant_heap1_resolve_by_location`): the stamp is not compared, so the old reference names whatever occupies the location now.
    pub(crate) fn resolve(&self, id: u64) -> Option<CapNode> {
        let nid = nodeid::NodeId::from_raw(id)?;
        let cn = *self.c.cn_by_idx.get(usize::from(nid.cn_idx()))?;
        if cn == 0 {
            return None;
        }
        let held = self.slot(cn, usize::from(nid.slot_no())).ok()??;
        #[cfg(not(feature = "plant_heap1_resolve_by_location"))]
        let named = if held == id { id } else { return None };
        #[cfg(feature = "plant_heap1_resolve_by_location")]
        let named = held;
        let n = self.nd(&named)?;
        if n.cnode == cn && n.index == usize::from(nid.slot_no()) {
            Some(n)
        } else {
            None
        }
    }

    /// A CNode is being destroyed (its object lost its last capability or its region was revoked): it leaves every task's CSpace root at once and the capabilities in it
    /// are deleted by queued work, one per unit, so the cost of destroying a CNode is not paid in one call.
    pub(crate) fn begin_destroy_cnode(&mut self, id: u64) {
        self.drop_roots_of_cnode(id);
        #[cfg(test)]
        if self.c.oracle {
            self.c.pending.push(Work::CnodeSlots { cn: id, next: 0 });
            return;
        }
        // a dying CNode is chained in the DYING list (DQ-CNODE-LIST-1): through `cnfree`'s link table by its table index, not through its header (revoke removes the header at once)
        self.dq_cnode_enter(id);
    }

    /// The authority test of every call here: authentic, a `Memory` capability with `need`, naming a CNode that still exists.
    fn cn(&self, cap: &SealedCap, need: Rights) -> Result<u64, CsError> {
        if !self.cap_verify(cap) || cap.kind() != ObjKind::Memory || !cap.allows(need) {
            return Err(CsError::Denied);
        }
        if self.contain_holds_cnode(cap.object()) {
            return Err(CsError::Busy); // DYING: a containment job is withdrawing every capability in it (F29-CONTAIN-PREEMPT-1)
        }
        if self.cn_live(cap.object()) && self.object_alive(cap.object()) {
            Ok(cap.object())
        } else {
            Err(CsError::Denied)
        }
    }

    /// The table index of CNode `cn` when it is live (registered under exactly this id).
    fn cn_index(&self, cn: u64) -> Option<u16> {
        if cn == 0 {
            return None;
        }
        let i = Self::cn_idx_of(cn);
        if self.c.cn_by_idx.get(usize::from(i)).copied() == Some(cn) && self.c.nodes.cn_registered(i) {
            Some(i)
        } else {
            None
        }
    }

    /// Whether any capability record exists (HEAP-1 2b+2d store).
    pub(crate) fn c_nodes_in_use(&self) -> bool {
        self.c.nodes.len() != 0
    }

    /// Whether any CNode exists.
    pub(crate) fn c_cnodes_in_use(&self) -> bool {
        self.c.nodes.cn_count() != 0
    }

    /// Whether CNode `cn` exists (HEAP-1 unit 2c: no map of CNodes, the table index and the frames say so).
    pub(crate) fn cn_live(&self, cn: u64) -> bool {
        self.cn_index(cn).is_some()
    }

    /// The addressing facts of CNode `cn`, read and verified from its header in its frames (`None`: no such CNode, or its header does not verify).
    pub(crate) fn cn_meta(&self, cn: u64) -> Option<CnMeta> {
        let i = self.cn_index(cn)?;
        let (m, id) = self.c.nodes.cn_meta(&self.spaces.obj_ram, i)?;
        if id == cn {
            Some(m)
        } else {
            None
        }
    }

    /// The next live CNode after `after` (0 = from the start) in table-index order: its object id (0 never exists). A counted scan of the CNode table.
    pub(crate) fn next_cnode_id(&self, after: u64) -> Option<u64> {
        let prev = if after == 0 { None } else { Some(Self::cn_idx_of(after)) };
        let i = self.c.nodes.next_cn(prev)?;
        self.c.cn_by_idx.get(usize::from(i)).copied().filter(|c| *c != 0)
    }

    /// What slot `idx` of CNode `cn` holds: the id of the capability there (an OCCUPIED slot whose record may still fail its check: it reads as present, the record as absent), `None` for an
    /// empty slot; `Range` for no such CNode, an unreadable header or a slot past its size. A slot is its record's block in the CNode's frames; there is no slot array.
    fn slot(&self, cn: u64, idx: usize) -> Result<Option<u64>, CsError> {
        let i = self.cn_index(cn).ok_or(CsError::Range)?;
        self.c.nodes.slot_word(&self.spaces.obj_ram, i, idx).ok_or(CsError::Range)
    }

    /// The first OCCUPIED slot of CNode `cn` at or after `from`: its index and the id its block names (a counted scan of at most `1 << CNODE_MAX_BITS` slots).
    pub(crate) fn next_occupied_slot(&self, cn: u64, from: usize) -> Option<(usize, u64)> {
        let i = self.cn_index(cn)?;
        let n = self.cn_slot_bound(cn);
        // R7: a COUNTED scan over the CNode's own capacity (`MAX_SLOTS_PER_CNODE`, a literal), left at the CNode's slot bound; `cn_slot_bound` is `1 << radix` of a verified header (radix <= CNODE_MAX_BITS) or the frames-derived
        // figure clamped to `MAX_SLOTS_PER_CNODE`, so no slot a real CNode has is skipped
        for k in 0..MAX_SLOTS_PER_CNODE {
            let at = from.saturating_add(k);
            if at >= n {
                break;
            }
            if let Some(Some(nid)) = self.c.nodes.slot_word_in(&self.spaces.obj_ram, i, at) {
                return Some((at, nid));
            }
        }
        None
    }

    /// How many slots to look at in CNode `cn`: its verified `1 << radix`; when its header does not verify, the most slots the frames it was charged can hold (a heal or a destruction must
    /// still reach every record that can be there).
    pub(crate) fn cn_slot_bound(&self, cn: u64) -> usize {
        if let Some(m) = self.cn_meta(cn) {
            return 1usize.checked_shl(u32::from(m.radix)).unwrap_or(0);
        }
        let frames = self.object_frames(cn);
        let bytes = frames.saturating_mul(space::FRAME_SIZE as usize);
        bytes.saturating_sub(CNODE_OBJECT_BYTES).checked_div(CNODE_SLOT_BYTES).unwrap_or(0).min(MAX_SLOTS_PER_CNODE)
    }

    /// Remove one capability from its slot and from the tree: its children are re-parented to its parent, in its place.
    /// `false`, NOTHING changed, when the capability's record or a record its tree edit needs reads as absent (a flipped record the scrubber has not reached): the caller refuses its operation,
    /// or (`delete_node_dying`) heals and retries. Before, the edit's result was dropped and the record removed anyway (review of sched_2b2d, finding 4).
    fn delete_node(&mut self, nid: u64) -> bool {
        let Some(node) = self.nd(&nid) else { return false };
        // THE RING EDIT IS PRE-FLIGHTED WITH THE TREE EDIT (HEAP-C unit 2b): the sidecar cells of the slot and of its two neighbours, and the object's header, are read BEFORE anything is written; a cell that does
        // not read (a seal failure) refuses the delete whole, as a record the tree edit cannot read does. PLANT (feature `plant_born_ring_unchecked`): the pre-flight is skipped.
        #[cfg(not(feature = "plant_born_ring_unchecked"))]
        if let Some(o) = node.obj {
            if self.born_remove_ready(o, nid).is_none() {
                return false;
            }
        }
        // its children take its place under its parent (the fan-out walk), then its record goes and its slot is empty
        // PLANT (feature `plant_cap_delete_drops_children`): the children are not put in its place under its parent (only the node leaves the ring)
        if let Some(p) = node.parent {
            self.contain_note_reparent(p);
        }
        #[cfg(not(feature = "plant_cap_delete_drops_children"))]
        let edited = linktree::replace_with_children(&mut self.tree(), nid);
        #[cfg(feature = "plant_cap_delete_drops_children")]
        let edited = linktree::unlink(&mut self.tree(), nid);
        // PLANT (feature `plant_delete_ignores_edit`): a refused edit is ignored and the record is removed anyway, as before the review
        if !edited && !cfg!(feature = "plant_delete_ignores_edit") {
            return false;
        }
        self.c.nodes.remove_unchecked(&mut self.spaces.obj_ram, nid); // the record's slot is empty (zero) with it
        // The last capability to an object that was charged to a region destroys the object (seL4: deleting the final capability): queued, not done here.
        if let Some(o) = node.obj {
            let emptied = self.born_remove(o, nid).unwrap_or(false);
            if emptied && self.c.born_dying != o {
                self.queue_expand(o);
            }
        }
        true
    }

    /// TEST ONLY: record that `kill_object` destroyed `o`.
    #[cfg(test)]
    pub(crate) fn log_kill(&mut self, o: u64) {
        self.c.log_killed.push(o);
        self.c.log_kill_at.push(self.c.log_deleted.len());
    }

    /// Queue the destruction of `o` NOW (the immediate path: its last capability just went) and say so in its header (DESTROY-QUEUED-1), so the object scrub never queues it a second time.
    pub(crate) fn queue_expand(&mut self, o: u64) {
        #[cfg(feature = "fault_injection")]
        if self.c.suppress_expand {
            return;
        }
        if let Some(mut m) = self.o.objs.get_mut(&mut self.spaces, &o) {
            m.mark_destroy_queued();
        }
        #[cfg(test)]
        if self.c.oracle {
            self.c.pending.push(Work::Expand(o));
            return;
        }
        let _ = self.dq_push_root(o);
    }

    /// Delete the capabilities in slots that keep `o` alive, without the last-capability rule (the object is going), AT MOST `DROP_BORN_PER_UNIT` of them in this call. `true`: no capability that can be deleted is left (the object may be destroyed now);
    /// `false`: the call spent its unit and deleted at least one, more may remain, call again (R14, BORN-STEP-1: one destroy no longer carries a delete per capability record of the whole table; a ring longer than the unit takes several units, as a larger cascade takes several calls).
    /// A call that deletes nothing never answers `false` (a member that cannot be deleted ends the ring pass, a record that survives its delete is not counted), so a caller that repeats it always ends.
    pub(crate) fn drop_born_nodes(&mut self, o: u64) -> bool {
        let outer = self.c.born_dying;
        self.c.born_dying = o;
        let mut deleted = 0usize;
        // every member of the ring, first to last: each delete takes its own slot out of the ring, so the first member is a different one each time (a counted loop, no list)
        for _ in 0..DROP_BORN_PER_UNIT {
            let Some(nid) = self.born_first(o) else { break };
            self.delete_node_dying(nid);
            if self.born_first(o) == Some(nid) {
                break; // the member could not be deleted or contained: never loop on it
            }
            deleted = deleted.saturating_add(1);
        }
        // PLANT `plant_born_unit_unbounded_answer`: the answer ignores the ring that is left (a ring longer than the unit is called complete: its capabilities outlive the object)
        let ring_left = !cfg!(feature = "plant_born_unit_unbounded_answer") && deleted >= DROP_BORN_PER_UNIT && self.born_first(o).is_some();
        let mut more = ring_left;
        // an object whose header does not read (it is being condemned) has no first member to start from: its keepers are found from the records that name it (a scan, on a fault only)
        if !more && !self.born_header_reads(o) {
            // DESTROY-HEAP-1 kind B (U-B3): no list of ids: a counted scan whose cursor is two integers; the keeper it finds is deleted OUTSIDE the scan loop. R14 (BORN-STEP-1): a call finds and deletes at most one keeper (a second look only when the first
            // could not be deleted, so a stuck record does not hide the ones behind it): one scan of every record costs MAX_CAP_NODES reads, and a delete per record inside it cost a delete per record of the whole table. A call that deleted one says
            // `more` and the next unit scans again; a scan that reached the end, or found only records that survive their delete, is finished.
            let (mut cn, mut slot) = (0u64, 0usize);
            let mut gone = false;
            for _ in 0..FAULT_SCAN_ATTEMPTS {
                let Some(id) = self.next_record_naming_object(o, &mut cn, &mut slot) else { break };
                self.delete_node_dying(id);
                if !self.node_names_object(id, o) {
                    gone = true;
                    break;
                }
            }
            more = gone;
        }
        if !more {
            self.born_clear_head(o);
        }
        self.c.born_dying = outer;
        !more
    }

    /// **Do one unit of queued destruction work.** `false` when there is none. F29 U-B2b: the work is the intrusive queue of roots (`destroyq.rs`); the old stack is drained last, and only a test hook ever fills it
    /// (`selfheal_fill_pending`), or the cfg(test) oracle switch.
    pub(crate) fn step_work(&mut self) -> bool {
        let (did, destroy) = self.step_work_split();
        if let Some(d) = destroy {
            self.dq_run_destroy(d);
        }
        did
    }

    /// R13 (ONE-DESTROY-PER-CALL-1): [`Kernel::step_work`] WITHOUT running the destroy it may decide on (`dq_unit_split`): `(did a unit, the destroy to run)`. The counted loops (`drain`, `revoke_ids_in`) call this, stop at the first destroy and run it ONCE after the loop.
    pub(crate) fn step_work_split(&mut self) -> (bool, Option<destroyq::DqDestroy>) {
        // destructions a containment deferred join the queue here, in normal context
        self.drain_deferred();
        #[cfg(test)]
        if self.c.oracle {
            return (self.step_work_legacy(), None);
        }
        // dying CNodes first (their slots are torn down one capability per unit), then the object roots
        if self.dq_dying_unit() {
            return (true, None);
        }
        if self.dq_dying_pending() > 0 {
            // CNodes were cut from the dying chain by an unreadable link: find a bounded number of them again
            self.c.work_done = self.c.work_done.saturating_add(1);
            self.dq_dying_rebuild_step();
            return (true, None);
        }
        // roots were CUT from the queue (an unreadable link): re-link a bounded number of headers per unit BEFORE any root is destroyed: the header chain must hold still for the pass to be complete (destroying objects
        // frees header frames under the cursor, which would end the pass early and lose the roots not yet found). This is a unit of work, so the drain makes progress without waiting for the scrub.
        if self.dq_unlinked() > 0 {
            self.c.work_done = self.c.work_done.saturating_add(1);
            self.dq_rebuild_step();
            return (true, None);
        }
        if self.dq_len() > 0 {
            return self.dq_unit_split();
        }
        #[cfg(test)]
        {
            return (self.step_work_legacy(), None);
        }
        #[cfg(not(test))]
        {
            (false, None)
        }
    }

    /// The OLD worker over the old `PendingStack`, kept verbatim as the ORACLE (cfg(test) only: neither the stack nor this worker is compiled into a kernel).
    #[cfg(test)]
    pub(crate) fn step_work_legacy(&mut self) -> bool {
        let w = match self.c.pending.pop() {
            Popped::Empty => return false,
            // an item neither copy of which could be trusted was dropped: one unit of work was spent on it
            Popped::Lost => {
                self.c.work_done = self.c.work_done.saturating_add(1);
                return true;
            }
            Popped::Item(w) => w,
        };
        self.c.work_done = self.c.work_done.saturating_add(1);
        match w {
            Work::Expand(o) => {
                if !self.object_alive(o) {
                    return true;
                }
                match self.last_child(o) {
                    // a tombstone at the end of the region: reclaim it and look again
                    Some((c, true)) => {
                        if self.cnode_teardown_pending(c) && !cfg!(feature = "plant_cnode_frames_reclaimed_early") {
                            // a destroyed CNode whose slots are still queued: its frames are not reclaimed yet; its teardown goes first, then this looks again
                            self.c.pending.push(Work::Expand(o));
                            self.c.pending.push(Work::CnodeSlots { cn: c, next: 0 });
                        } else {
                            // at most SUBTREE_STEP_NODES objects per work unit; a tail left half way stays linked and this Expand is queued again, so the next unit goes on
                            let _ = self.pop_dead_tail_one(o, crate::objects::objtab::SUBTREE_STEP_NODES);
                            self.c.pending.push(Work::Expand(o));
                        }
                    }
                    // a live object at the end: it goes first
                    Some((c, false)) => {
                        self.c.pending.push(Work::Expand(o));
                        self.c.pending.push(Work::Expand(c));
                    }
                    None => self.c.pending.push(Work::Object(o)),
                }
            }
            Work::Object(o) => {
                if self.object_alive(o) {
                    // the ORACLE drops every capability before the kill (the unit of `drop_born_nodes` is repeated: a call that answers false deleted one)
                    while !self.drop_born_nodes(o) {}
                    self.kill_object(o);
                }
            }
            Work::CnodeSlots { cn, next } => {
                let found = self.next_occupied_slot(cn, next);
                match found {
                    Some((i, nid)) => {
                        self.c.pending.push(Work::CnodeSlots { cn, next: i + 1 });
                        self.delete_node_dying(nid);
                    }
                    None => {
                        if self.cn_live(cn) {
                            if let Some(e) = self.c.cn_by_idx.get_mut(usize::from(Self::cn_idx_of(cn))) {
                                *e = 0;
                            }
                            self.c.nodes.unregister_cnode(&mut self.spaces.obj_ram, Self::cn_idx_of(cn));
                            // CNODE-HDR-1 (a): the index is free only when the object table files no header under it (a tombstone still does until it is reclaimed: its removal leaves a notice, `drain_cn_gone`)
                            if cfg!(feature = "plant_cnode_hdr_idx_early") || !self.cn_header_filed(Self::cn_idx_of(cn)) {
                                let _ = self.c.cn_free.push(Self::cn_idx_of(cn)); // O(1), no allocation: the list is a table of MAX_CNODES links, an index on it at most once (CNFREE-1)
                            }
                        }
                        // its tombstone (kept while its slots were torn down) can now give its frames back
                        if let Some(p) = self.object_parent(cn) {
                            self.reclaim_dead_tail(p);
                        }
                    }
                }
            }
        }
        true
    }

    /// Do at most `budget` units of queued destruction work; the number done.
    pub(crate) fn drain(&mut self, budget: usize) -> usize {
        let mut done = 0usize;
        // R13 (SEL4-CASCADE-KEEP-1): the old budgeted behaviour (up to `budget` units, a destroy among them) with the DESTROY outside the cheap loop: at most `DESTROYS_PER_CALL` rounds. Each round is `drain_round` (ONE counted loop of cheap units that ends at the first destroy a unit decides on)
        // followed by that destroy run ONCE (`dq_run_destroy`). `cs_delete` / `cnode_delete` pass `CASCADE_PER_CALL` (16 units): every cascade that fits finishes in the call, as before (a deleted CNode that held the last capability to another object has destroyed it when the call returns).
        // A larger cascade stays queued (`destroy_step` reports `More` with what remains). The round is its own function so that its loop is not NESTED in this one (a loop row counts every execution of its SCC's blocks). PLANT `plant_drain_one_destroy`: the call stops after its first destroy.
        for _ in 0..DESTROYS_PER_CALL {
            // R14: a round that spent its `ROUND_UNITS` without meeting a destroy does NOT end the call (it used to, which a 64-unit round made a 64-unit call): the next round goes on while work remains and the budget allows
            let (destroy, stop) = self.drain_round(budget, &mut done);
            if let Some(d) = destroy {
                self.dq_run_destroy(d);
            }
            if stop || cfg!(feature = "plant_drain_one_destroy") {
                break;
            }
        }
        done
    }

    /// **POLISH-1 (POLISH-AFTER-PHASE1-1, the loose retype / tick ceilings): [`Kernel::drain`] for the budget `TICK_DESTROY_UNITS` (4), with the rounds that budget can use and no more.** The allocation-path driver
    /// (DQ-DRIVER-1: `retype_in_for_marked`) and the tick (`scrub_on_tick`) always drained 4 units, but `drain`'s static bound is `DESTROYS_PER_CALL` (16) destroy rounds whatever its `budget` says, so the WCET
    /// bound charged retype and the tick 16 destroys (5.5e18) for a call that does at most 4. A round that does any work spends at least one unit of the budget (`drain_round` counts the unit before it returns a destroy,
    /// and a round that does no work answers `stop`), so a budget of `TICK_DESTROY_UNITS` fills at most `TICK_DESTROY_UNITS` rounds: this is `drain(TICK_DESTROY_UNITS)` exactly, with a loop of `DRAIN_FEW_ROUNDS` (a
    /// const assert ties the two to one number). `tests/` (`cspace::polish_tests`) runs both on the same queues and compares what they leave. PLANT `plant_drain_few_one_round`: the call stops after its first round.
    pub(crate) fn drain_few(&mut self) -> usize {
        let mut done = 0usize;
        for _ in 0..DRAIN_FEW_ROUNDS {
            let (destroy, stop) = self.drain_round(crate::selfheal_tick::TICK_DESTROY_UNITS, &mut done);
            if let Some(d) = destroy {
                self.dq_run_destroy(d);
            }
            if stop || cfg!(feature = "plant_drain_few_one_round") {
                break;
            }
        }
        done
    }

    /// R13: one round of [`Kernel::drain`]: ONE counted loop of units (`ROUND_UNITS`, PREEMPTIBLE-LONG-OPS-1) that stops at `budget` or at the first DESTROY a unit decides on, which is handed back (`step_work_split`) for the caller to run outside the loop.
    fn drain_round(&mut self, budget: usize, done: &mut usize) -> (Option<destroyq::DqDestroy>, bool) {
        #[cfg(not(feature = "plant_drain_round_unbounded"))]
        for _ in 0..ROUND_UNITS {
            if *done >= budget {
                return (None, true);
            }
            let (did, destroy) = self.step_work_split();
            if !did {
                return (None, true);
            }
            *done = done.saturating_add(1);
            if destroy.is_some() {
                return (destroy, false);
            }
        }
        // PLANT `plant_drain_round_unbounded`: the round has no unit cap (it goes on until the budget or the work ends)
        #[cfg(feature = "plant_drain_round_unbounded")]
        loop {
            if *done >= budget {
                return (None, true);
            }
            let (did, destroy) = self.step_work_split();
            if !did {
                return (None, true);
            }
            *done = done.saturating_add(1);
            if destroy.is_some() {
                return (destroy, false);
            }
        }
        #[cfg(not(feature = "plant_drain_round_unbounded"))]
        return (None, false);
    }

    /// How many units of destruction work are queued (0 means nothing is half-destroyed).
    pub fn pending_destruction(&self) -> usize {
        self.pending_total()
    }

    /// Units of destruction work done since boot (a measurement: no call does more than its budget).
    pub fn destruction_work_done(&self) -> u64 {
        self.c.work_done
    }

    /// **Finish queued destruction in budgeted pieces** (preemptible: `budget` units per call, at least 1). `Done` when nothing is queued. Draining already-decided work
    /// carries no authority, so any caller may drive it; it cannot destroy anything that did not lose its last capability or its region first.
    pub fn destroy_step(&mut self, budget: usize) -> Result<RevokeStep, CsError> {
        if budget == 0 {
            return Err(CsError::Invalid);
        }
        let deleted = self.drain(budget);
        let remaining = self.pending_total();
        if remaining == 0 {
            Ok(RevokeStep::Done { deleted, work: deleted })
        } else {
            Ok(RevokeStep::More { deleted, work: deleted, remaining })
        }
    }

    /// The allocation-free head of capability `nid`: no `Vec`, no `collect`. The places of its children, oldest first, are written into `buf` (as many as fit; `truncated` says there were more).
    /// A child whose record does not read is skipped (it shows nowhere). Every walk is counted by `linktree::WALK_MAX`.
    fn head_into(&self, nid: u64, buf: &mut [(u64, usize)]) -> Option<SlotHead> {
        let n = self.nd(&nid)?;
        let parent = match n.parent {
            Some(p) => self.nd(&p).map(|x| (x.cnode, x.index)),
            None => None,
        };
        let t = self.tree_ro();
        let mut written = 0usize;
        let mut truncated = false;
        let mut cur = linktree::first_child(&t, nid);
        for _ in 0..linktree::WALK_MAX {
            let Some(c) = cur else { break };
            if let Some(x) = self.nd(&c) {
                match buf.get_mut(written) {
                    Some(slot) => {
                        *slot = (x.cnode, x.index);
                        written = written.saturating_add(1);
                    }
                    None => {
                        truncated = true;
                        break;
                    }
                }
            }
            cur = linktree::next_child(&t, nid, c);
        }
        Some(SlotHead { kind: n.kind, object: n.object, rights: n.rights, badge: n.badge, parent, children: written, truncated })
    }

    /// **Look at a slot without allocating** (needs READ): the head, and the places of its children written into `buf`. `Ok(None)` for an empty slot.
    pub fn cnode_lookup_into(&self, cnode: &SealedCap, idx: usize, buf: &mut [(u64, usize)]) -> Result<Option<SlotHead>, CsError> {
        let cn = self.cn(cnode, Rights::READ)?;
        match self.slot(cn, idx)? {
            Some(n) => Ok(self.head_into(n, buf)),
            None => Ok(None),
        }
    }

    /// The same by pointer in a task's CSpace: what the syscall path uses.
    pub fn cs_lookup_into(&self, task: u64, cptr: u64, depth: u8, buf: &mut [(u64, usize)]) -> Result<Option<SlotHead>, CsError> {
        let (cn, idx) = self.cs_resolve(task, cptr, depth)?;
        match self.slot(cn, idx)? {
            Some(n) => Ok(self.head_into(n, buf)),
            None => Ok(None),
        }
    }

    /// The head only (no children buffer): `children` is 0 and `truncated` says whether the capability has any.
    pub fn cs_lookup_head(&self, task: u64, cptr: u64, depth: u8) -> Result<Option<SlotHead>, CsError> {
        self.cs_lookup_into(task, cptr, depth, &mut [])
    }

    /// The allocating view, for the AUDIT and the tests (`cnode_lookup`, `cnode_dump`, `cs_lookup`): it builds a `Vec` of the children. NO SYSTEM-CALL PATH may reach it
    /// (CNODE-LOOKUP-NOALLOC-1; `tests/lookup_noalloc.rs` counts the heap of selector 67).
    fn view(&self, nid: u64) -> Option<SlotView> {
        let n = self.nd(&nid)?;
        let at = |i: &u64| self.nd(i).map(|x| (x.cnode, x.index));
        let children: Vec<(u64, usize)> = self.kids_of(nid).iter().filter_map(&at).collect();
        Some(SlotView { kind: n.kind, object: n.object, rights: n.rights, badge: n.badge, parent: n.parent.as_ref().and_then(&at), children })
    }

    /// **Install an initial capability** (the boot-time act of the root task, B16): needs the schedule authority and WRITE on the CNode.
    /// The capability has no parent in the tree: it is a root of derivation.
    #[allow(clippy::too_many_arguments)] // arguments mirror the seL4 operation's own parameter list; a parameter struct would only rename them
    pub fn cnode_install_initial(
        &mut self,
        auth: &SealedCap,
        cnode: &SealedCap,
        idx: usize,
        kind: ObjKind,
        object: u64,
        rights: Rights,
        badge: u64,
    ) -> Result<(), CsError> {
        if !self.schedule_authority(auth) {
            return Err(CsError::Denied);
        }
        let cn = self.cn(cnode, Rights::WRITE)?;
        if self.slot(cn, idx)?.is_some() {
            return Err(CsError::Occupied);
        }
        self.node_room(1)?;
        let nid = self.c.ids.alloc(Self::cn_idx_of(cn), slot_byte(idx)).raw();
        // a record the object memory REFUSED (counted there) is not installed: the slot stays empty and the call is refused, never a slot that names an absent record (2026-11-05)
        if !self.nd_put(nid, &CapNode { loc: 0, kind, object, rights, badge, parent: None, first: None, next: None, prev: None, cnode: cn, index: idx, obj: None }) {
            return Err(CsError::Invalid);
        }
        Ok(())
    }

    /// The shared body of copy and mint: a new capability in `dest`, a child of the one in `src`, with `src.rights & mask` and `badge`.
    fn derive(&mut self, dest: (&SealedCap, usize), src: (&SealedCap, usize), mask: Rights, badge: Option<u64>) -> Result<(), CsError> {
        let dcn = self.cn(dest.0, Rights::WRITE)?;
        let scn = self.cn(src.0, Rights::READ)?;
        self.derive_ids((dcn, dest.1), (scn, src.1), mask, badge, None)
    }

    /// `named` is `None` for every ordinary derivation (the child names the source's object with `source rights & mask`); `Some((object, rights))` makes the child a capability of
    /// ANOTHER object of the same kind with exactly those rights (the one use is `IRQControl_Get`, whose handler is not the control).
    fn derive_ids(&mut self, dest: (u64, usize), src: (u64, usize), mask: Rights, badge: Option<u64>, named: Option<(u64, Rights)>) -> Result<(), CsError> {
        let (dcn, scn) = (dest.0, src.0);
        let snid = self.slot(scn, src.1)?.ok_or(CsError::Empty)?;
        if self.contain_holds(snid) || self.obj_contain_holds_node(snid) {
            return Err(CsError::Busy);
        }
        // PLANT (feature `plant_contain_restart_on_insert`): the derivation goes through and restarts the containment scan
        if cfg!(feature = "plant_contain_restart_on_insert") {
            self.contain_note_reparent(snid);
        }
        if self.slot(dcn, dest.1)?.is_some() {
            return Err(CsError::Occupied);
        }
        let s = self.nd(&snid).ok_or(CsError::Empty)?;
        // An untyped region that already has live children is not copied, minted or transferred (seL4 `ensureNoChildren`): a second capability to the whole region would let the copy's
        // holder retype memory the children occupy. A region with no children stays copyable.
        // PLANT (feature `plant_cs_untyped_copy_with_children`): the refusal is removed -> copy and transfer deliver the second capability again.
        #[cfg(not(feature = "plant_cs_untyped_copy_with_children"))]
        if s.kind == ObjKind::Memory && self.is_untyped_object(s.object) && self.has_live_children(s.object) {
            return Err(CsError::Invalid);
        }
        self.node_room(1)?;
        let new_badge = match badge {
            None => s.badge,
            Some(b) => {
                if b == 0 || s.badge != 0 || !matches!(s.kind, ObjKind::Endpoint | ObjKind::Notification) {
                    return Err(CsError::Invalid);
                }
                b
            }
        };
        let nid = self.c.ids.alloc(Self::cn_idx_of(dest.0), slot_byte(dest.1)).raw();
        // the ring edit is pre-flighted too (HEAP-C unit 2b): the destination slot's cell must be free and the ring's cells must read, or the derive is refused whole before a record is written
        if let Some(o) = s.obj {
            if !self.born_insert_ready(o, nid) {
                return Err(CsError::Invalid);
            }
        }
        // a record the object memory REFUSED (counted there) is not installed: nothing else has changed yet, so the derive is refused whole (2026-11-05)
        if !self.nd_put(
            nid,
            &CapNode { loc: 0, kind: s.kind, object: named.map_or(s.object, |n| n.0), rights: named.map_or(s.rights.intersection(mask), |n| n.1), badge: new_badge, parent: None, first: None, next: None, prev: None, cnode: dcn, index: dest.1, obj: s.obj },
        ) {
            return Err(CsError::Invalid);
        }
        // the new capability is the youngest child of its source; if the ring edit is refused (a record it needs reads as absent) the new record is taken out again and the call is refused whole:
        // a live capability that its parent's ring does not contain is invisible to a revoke (review of sched_2b2d, finding 5)
        // PLANT (feature `plant_install_ignores_append`): the edit's result is ignored, as before the review
        if !linktree::append_child(&mut self.tree(), snid, nid) && !cfg!(feature = "plant_install_ignores_append") {
            self.c.nodes.remove_unchecked(&mut self.spaces.obj_ram, nid);
            return Err(CsError::Invalid);
        }
        if let Some(o) = s.obj {
            // the new capability keeps the object alive: it joins the ring (pre-flighted above). If a cell refuses all the same, the capability is taken out again and the derive refused whole.
            if !self.born_insert(o, nid) {
                let _ = linktree::unlink(&mut self.tree(), nid);
                self.c.nodes.remove_unchecked(&mut self.spaces.obj_ram, nid);
                return Err(CsError::Invalid);
            }
        }
        Ok(())
    }

    /// **Copy** (seL4 `CNode_Copy`): `dest` gets a child of `src` with `src.rights & mask` and the same badge. READ on `src`'s CNode, WRITE on `dest`'s.
    pub fn cnode_copy(&mut self, dest: (&SealedCap, usize), src: (&SealedCap, usize), mask: Rights) -> Result<(), CsError> {
        self.derive(dest, src, mask, None)
    }

    /// **Mint** (seL4 `CNode_Mint`): a copy that also sets a badge. Allowed only for a non-zero badge on an UNBADGED ENDPOINT capability, so a
    /// badge cannot be changed or removed once set.
    pub fn cnode_mint(&mut self, dest: (&SealedCap, usize), src: (&SealedCap, usize), mask: Rights, badge: u64) -> Result<(), CsError> {
        self.derive(dest, src, mask, Some(badge))
    }

    /// **Move** (seL4 `CNode_Move`): the capability changes slot and keeps its place in the tree (parent and children are unchanged).
    pub fn cnode_move(&mut self, dest: (&SealedCap, usize), src: (&SealedCap, usize)) -> Result<(), CsError> {
        self.mutate_inner(dest, src, Rights::ALL, None)
    }

    /// **Mutate** (seL4 `CNode_Mutate`): a move that also narrows the rights by `mask` and/or sets a badge. Because the capability stays in the
    /// tree, narrowing it or badging it is refused (`Invalid`) while it has children (they could then hold more than their parent).
    pub fn cnode_mutate(&mut self, dest: (&SealedCap, usize), src: (&SealedCap, usize), mask: Rights, badge: Option<u64>) -> Result<(), CsError> {
        self.mutate_inner(dest, src, mask, badge)
    }

    fn mutate_inner(&mut self, dest: (&SealedCap, usize), src: (&SealedCap, usize), mask: Rights, badge: Option<u64>) -> Result<(), CsError> {
        let dcn = self.cn(dest.0, Rights::WRITE)?;
        let scn = self.cn(src.0, Rights::WRITE)?;
        self.mutate_ids((dcn, dest.1), (scn, src.1), mask, badge)
    }

    fn mutate_ids(&mut self, dest: (u64, usize), src: (u64, usize), mask: Rights, badge: Option<u64>) -> Result<(), CsError> {
        let (dcn, scn) = (dest.0, src.0);
        let snid = self.slot(scn, src.1)?.ok_or(CsError::Empty)?;
        if self.contain_holds(snid) || self.obj_contain_holds_node(snid) {
            return Err(CsError::Busy);
        }
        if self.slot(dcn, dest.1)?.is_some() {
            return Err(CsError::Occupied);
        }
        let s = self.nd(&snid).ok_or(CsError::Empty)?;
        let narrows = s.rights.intersection(mask) != s.rights;
        if (narrows || badge.is_some()) && s.first.is_some() {
            return Err(CsError::Invalid);
        }
        if let Some(b) = badge {
            if b == 0 || s.badge != 0 || !matches!(s.kind, ObjKind::Endpoint | ObjKind::Notification) {
                return Err(CsError::Invalid);
            }
        }
        let rights = s.rights.intersection(mask);
        // the id carries the slot, so a capability that moves takes a NEW id at its new place (a reference made before the move is stale, as for a deleted capability)
        let nid = self.c.ids.alloc(Self::cn_idx_of(dcn), slot_byte(dest.1)).raw();
        // the ring edit of a Move is pre-flighted: the new slot's cell is free and the old slot's neighbours read, so the Move changes the ring and the slot together or not at all
        if let Some(o) = s.obj {
            if !self.born_replace_ready(o, snid, nid) {
                return Err(CsError::Invalid);
            }
        }
        let mut moved = s;
        moved.rights = rights;
        if let Some(b) = badge {
            moved.badge = b;
        }
        moved.cnode = dcn;
        moved.index = dest.1;
        if !self.nd_put(nid, &moved) {
            return Err(CsError::Invalid);
        }
        // a refused tree edit (the rekey reads every record it will write before the first write, so it changed nothing) takes the NEW record out again: no orphan copy of the capability
        // (review of sched_2b2d, finding 7). PLANT (feature `plant_move_keeps_orphan`): the new record stays.
        if !linktree::rekey(&mut self.tree(), snid, nid) {
            if !cfg!(feature = "plant_move_keeps_orphan") {
                self.c.nodes.remove_unchecked(&mut self.spaces.obj_ram, nid);
            }
            return Err(CsError::Invalid);
        }
        self.c.nodes.remove_unchecked(&mut self.spaces.obj_ram, snid);
        if let Some(o) = s.obj {
            // the slot and the ring change in the same operation: the new slot takes the old one's place in the ring (one edit); the pre-flight above read every cell it writes
            #[cfg(not(feature = "plant_born_move_keeps_old"))]
            if !self.born_replace(o, snid, nid) {
                self.c.nodes.suspect.set(true); // a cell refused a write after the pre-flight: the scrubber rebuilds this object's ring from the records
            }
        }
        Ok(())
    }

    /// **Delete** (seL4 `CNode_Delete`): remove the capability from its slot. Its children stay, derived from its parent.
    pub fn cnode_delete(&mut self, cnode: &SealedCap, idx: usize) -> Result<(), CsError> {
        let cn = self.cn(cnode, Rights::WRITE)?;
        self.delete_ids(cn, idx)
    }

    pub(crate) fn delete_ids(&mut self, cn: u64, idx: usize) -> Result<(), CsError> {
        self.delete_ids_queued(cn, idx)?;
        // Any cascade this started is done in a bounded piece; the rest stays queued.
        self.drain(CASCADE_PER_CALL);
        Ok(())
    }

    /// **POLISH-1 (POLISH-AFTER-PHASE1-1): the delete of [`Kernel::delete_ids`] WITHOUT its drain.** The capability leaves its slot with the same checks and the same tree edit; a cascade it starts (the object's last capability
    /// went) is QUEUED on the destroy queue and not run here, so one call does at most the cheap delete and never a destroy unit. Nothing is lost by this: the queue is drained by the next call that drains
    /// (`cs_delete` / `cnode_delete` / the revoke steps / the tick, `TICK_DESTROY_UNITS`), exactly as the rest of a cascade larger than one call's budget always was. For the caller that undoes a copy it just made (`uninstall_xfer`:
    /// a LEAF child of a capability the same call still holds, so the object has another holder and nothing is queued) the drain was dead work that the WCET bound had to charge 16 destroy units for.
    pub(crate) fn delete_ids_queued(&mut self, cn: u64, idx: usize) -> Result<(), CsError> {
        let nid = self.slot(cn, idx)?.ok_or(CsError::Empty)?;
        // Deleting the LAST capability to a region that still has live objects would destroy them all in one call: refused, so no single call does unbounded
        // work. Revoke it first (budgeted, deepest first), then delete.
        if let Some(o) = self.nd(&nid).and_then(|n| n.obj) {
            if self.born_is_sole(o, nid) == Some(true) && self.has_live_children(o) {
                return Err(CsError::Invalid);
            }
        }
        // the capability stays, and the call says so, when its record or its tree edit cannot be read (a flipped record not yet scrubbed): never a success that did nothing
        if !self.delete_node(nid) {
            return Err(CsError::Invalid);
        }
        Ok(())
    }

    /// **Revoke, preemptible** (seL4 `CNode_Revoke`): delete up to `budget` capabilities derived from the one in the slot (deepest first) and
    /// return. The capability itself stays. `More` says how many descendants are left; call again. Nothing blocks new derivations between
    /// calls: the call that finds no descendant is `Done`. `Invalid` for a zero budget.
    pub fn cnode_revoke_step(&mut self, cnode: &SealedCap, idx: usize, budget: usize) -> Result<RevokeStep, CsError> {
        let cn = self.cn(cnode, Rights::WRITE)?;
        self.revoke_ids(cn, idx, budget)
    }

    /// How many capabilities are derived from `root` (all depths), and WHETHER THE COUNT IS COMPLETE. Every syscall path is allocation-free (CNODE-LOOKUP-NOALLOC-1): a counted pre-order walk of
    /// the sibling rings with `first_child` / `next_child` / the parent link, no stack and no `Vec`.
    /// **Why the bound cannot be short on a well-formed tree:** the kernel holds at most `MAX_CAP_NODES` records (`node_room` refuses more), so a root has fewer than `WALK_MAX` descendants; the walk
    /// takes one step into each descendant and at most one step up out of each, so at most `2 * descendants + 1 < 2 * WALK_MAX + 2` steps. **If the walk is cut anyway** (a corrupted ring that loops,
    /// a record that reads as absent mid-walk, `max_steps` exhausted), the answer is `(count so far, false)`: an INCOMPLETE count, which the revoke reports as more work and never as done.
    /// PLANT (feature `plant_descendants_count_allocates`): the count builds the `Vec` stack again. PLANT (feature `plant_descendants_incomplete_dropped`): the incomplete flag is dropped.
    // DESTROY-HEAP-1 kind B (cnode unit): the walk is a counted `for step in 0..WALK_STEPS_MAX` that stops at the caller's `max_steps`; a `max_steps` past the constant is cut to it and the walk reports INCOMPLETE (more
    // work, never done). The shipped bound `2 * WALK_MAX + 2` IS the constant, so the shipped call is unchanged.
    pub(crate) fn descendants_walk(&self, root: u64, max_steps: usize) -> (usize, bool) {
        if cfg!(feature = "plant_descendants_count_allocates") {
            let mut left = 0usize;
            let mut stack: Vec<u64> = self.kids_of(root);
            while let Some(x) = stack.pop() {
                left = left.saturating_add(1);
                stack.extend(self.kids_of(x));
            }
            return (left, true);
        }
        let t = self.tree_ro();
        let mut left = 0usize;
        let mut x = root;
        let mut descending = true;
        let mut complete = false;
        for step in 0..WALK_STEPS_MAX {
            if step >= max_steps {
                break;
            }
            if descending {
                match linktree::first_child(&t, x) {
                    Some(c) => {
                        left = left.saturating_add(1);
                        x = c;
                    }
                    None => descending = false,
                }
            } else {
                if x == root {
                    complete = true;
                    break;
                }
                let Some(l) = t.links(x) else { break };
                match linktree::next_child(&t, l.parent, x) {
                    Some(n) => {
                        left = left.saturating_add(1);
                        x = n;
                        descending = true;
                    }
                    None => x = l.parent,
                }
            }
        }
        // a walk that reached the root again on its very last step is complete; one that ran out of steps before is not
        if !complete && !descending && x == root {
            complete = true;
        }
        (left, complete || cfg!(feature = "plant_descendants_incomplete_dropped"))
    }

    /// The count with the shipped bound.
    pub(crate) fn descendants_count(&self, root: u64) -> (usize, bool) {
        self.descendants_walk(root, linktree::WALK_MAX.saturating_mul(2).saturating_add(2))
    }

    /// TEST HOOK: the number of capabilities derived from the one `(cptr, depth)` names in `task`'s CSpace (what a revoke step reports as `remaining`, less the queued work). Allocation-free.
    #[cfg(feature = "fault_injection")]
    pub fn revoke_remaining_for_test(&self, task: u64, cptr: u64, depth: u8) -> Option<usize> {
        let (cn, idx) = self.cs_resolve(task, cptr, depth).ok()?;
        let root = self.slot(cn, idx).ok()??;
        Some(self.descendants_count(root).0)
    }

    /// TEST HOOK: the bounded walk with an explicit step limit: `(count, complete)`.
    #[cfg(feature = "fault_injection")]
    pub fn revoke_walk_for_test(&self, task: u64, cptr: u64, depth: u8, max_steps: usize) -> Option<(usize, bool)> {
        let (cn, idx) = self.cs_resolve(task, cptr, depth).ok()?;
        let root = self.slot(cn, idx).ok()??;
        Some(self.descendants_walk(root, max_steps))
    }

    /// The deepest (youngest-first) descendant of `root`, or `root` itself when it has none; `None` when the descent does not end within WALK_MAX steps (a corrupted ring that loops).
    /// ONE counted loop (DESTROY-HEAP-1 kind B, cnode unit). PLANT (feature `plant_revoke_descent_unbounded`): an unbounded `while let` again, so a ring that loops spins (the edge test is run under a timeout and goes RED).
    fn deepest_descendant(&self, root: u64) -> Option<u64> {
        let mut cur = root;
        if cfg!(feature = "plant_revoke_descent_unbounded") {
            while let Some(c) = linktree::last_child(&self.tree_ro(), cur) {
                cur = c;
            }
            return Some(cur);
        }
        for _ in 0..linktree::WALK_MAX {
            match linktree::last_child(&self.tree_ro(), cur) {
                Some(c) => cur = c,
                None => return Some(cur),
            }
        }
        None
    }

    fn revoke_ids(&mut self, cn: u64, idx: usize, budget: usize) -> Result<RevokeStep, CsError> {
        self.revoke_ids_in(cn, idx, budget, REVOKE_ITERS_MAX)
    }

    /// `revoke_ids` with the iteration cap as a parameter: the shipped call passes REVOKE_ITERS_MAX; the tests of the cap pass a small one (a cap below the work answers `More`, and later calls complete it).
    fn revoke_ids_in(&mut self, cn: u64, idx: usize, budget: usize, iters: usize) -> Result<RevokeStep, CsError> {
        let root = self.slot(cn, idx)?.ok_or(CsError::Empty)?;
        if budget == 0 {
            return Err(CsError::Invalid);
        }
        // a root whose record cannot be read (a flipped record not yet scrubbed) has no children to walk: it must not answer `Done` with every descendant still in place (review of sched_2b2d, finding 6)
        // PLANT (feature `plant_revoke_absent_done`): an unreadable root answers Done, as before the review
        if self.nd(&root).is_none() && !cfg!(feature = "plant_revoke_absent_done") {
            return Err(CsError::Invalid);
        }
        let mut deleted = 0usize;
        // DESTROY-HEAP-1 kind B (cnode unit): at most `iters` (REVOKE_ITERS_MAX) units that stop at `budget` (a larger budget is honoured up to what the rounds below hold and the answer is `More`, never a wrong `Done`),
        // and the descent to the deepest descendant is ONE counted loop of at most WALK_MAX steps (a ring that loops is cut and ends the step with `More`, where it spun before).
        // R14 (ROUND-UNITS-1): the units are `DESTROYS_PER_CALL` ROUNDS, each one counted loop of at most `ROUND_UNITS` units that ends at the first DESTROY a unit decides on; that destroy is run ONCE after its round (`dq_run_destroy`), as in `drain`. The destroy used to sit inside the one
        // loop of REVOKE_ITERS_MAX units, so the static cost charged every unit a whole destroy.
        let mut units = 0usize;
        #[cfg(not(feature = "plant_revoke_round_unbounded"))]
        for _ in 0..DESTROYS_PER_CALL {
            let (destroy, stop) = self.revoke_round(root, budget, iters, &mut deleted, &mut units);
            if let Some(d) = destroy {
                self.dq_run_destroy(d);
            }
            if stop {
                break;
            }
        }
        // PLANT `plant_revoke_round_unbounded`: the rounds go on until the work or the budget ends (a call does as many units as its budget names)
        #[cfg(feature = "plant_revoke_round_unbounded")]
        loop {
            let (destroy, stop) = self.revoke_round(root, budget, iters, &mut deleted, &mut units);
            if let Some(d) = destroy {
                self.dq_run_destroy(d);
            }
            if stop {
                break;
            }
        }
        let (below, complete) = self.descendants_count(root);
        let left = below.saturating_add(self.pending_total());
        // an INCOMPLETE count is more work, never done: at least one more is reported even when the walk found none
        if left == 0 && complete {
            Ok(RevokeStep::Done { deleted, work: deleted })
        } else {
            Ok(RevokeStep::More { deleted, work: deleted, remaining: left.max(1) })
        }
    }

    /// R14: one round of [`Kernel::revoke_ids_in`]: at most `ROUND_UNITS` units, each queued destruction work (one unit: `step_work_split`) or else the deepest descendant's delete; it returns at the first DESTROY a unit decided on (handed back to run once), when `budget` or `iters` is
    /// spent, or when nothing more can be done this call (`stop`): a descent that did not end, the root itself, a descendant that cannot be deleted now.
    fn revoke_round(&mut self, root: u64, budget: usize, iters: usize, deleted: &mut usize, units: &mut usize) -> (Option<destroyq::DqDestroy>, bool) {
        for _ in 0..ROUND_UNITS {
            if *deleted >= budget || *units >= iters {
                return (None, true);
            }
            *units = units.saturating_add(1);
            // Destruction already queued is paid for first (one unit), then the next deepest capability goes (one unit): `budget` bounds both together.
            let (did, destroy) = self.step_work_split();
            if did {
                *deleted = deleted.saturating_add(1);
                if destroy.is_some() {
                    return (destroy, false);
                }
                continue;
            }
            // the deepest descendant, or `None` when the descent did not end (a ring that loops): that ends this step with `More`
            let Some(cur) = self.deepest_descendant(root) else { return (None, true) };
            if cur == root {
                return (None, true);
            }
            // a descendant that cannot be deleted now (its record or its neighbours read as absent until the scrubber reaches them) ends this step: the answer is `More`, never `Done`
            if !self.delete_node(cur) {
                return (None, true);
            }
            *deleted = deleted.saturating_add(1);
        }
        (None, false)
    }

    /// Look at a slot (needs READ on the CNode): `None` for an empty slot.
    pub fn cnode_lookup(&self, cnode: &SealedCap, idx: usize) -> Result<Option<SlotView>, CsError> {
        let cn = self.cn(cnode, Rights::READ)?;
        Ok(self.slot(cn, idx)?.and_then(|n| self.view(n)))
    }

    /// Every slot of a CNode (needs READ): the observation the refinement check reads.
    pub fn cnode_dump(&self, cnode: &SealedCap) -> Result<Vec<Option<SlotView>>, CsError> {
        let cn = self.cn(cnode, Rights::READ)?;
        let n = self.cn_meta(cn).map_or(0, |m| 1usize.checked_shl(u32::from(m.radix)).unwrap_or(0));
        let mut out = Vec::new();
        for i in 0..n {
            out.push(self.slot(cn, i).ok().flatten().and_then(|nid| self.view(nid)));
        }
        Ok(out)
    }

    /// **Send through a slot**: the capability in the slot must be an ENDPOINT capability with WRITE; the message goes to the task it names and
    /// carries the slot capability's badge. `Denied` for anything else (the authority is what the slot holds, not what the caller claims).
    pub fn slot_send(&mut self, sender: u64, cnode: &SealedCap, idx: usize, msg: u64) -> SysResult {
        let Ok(cn) = self.cn(cnode, Rights::READ) else { return SysResult::Denied };
        self.send_ids(sender, cn, idx, msg)
    }

    fn send_ids(&mut self, sender: u64, cn: u64, idx: usize, msg: u64) -> SysResult {
        let Ok(Some(nid)) = self.slot(cn, idx) else { return SysResult::Denied };
        let Some(n) = self.nd(&nid) else { return SysResult::Denied };
        if n.kind != ObjKind::Endpoint || !n.rights.contains(Rights::WRITE) {
            return SysResult::Denied;
        }
        let (target, badge) = (n.object, n.badge);
        if !self.tasks.contains_key(&sender) || !self.tasks.contains_key(&target) {
            return SysResult::Invalid;
        }
        let d = if badge == 0 {
            Delivery::Msg { from: sender, msg }
        } else {
            Delivery::Rich(super::ipcx::Rich::Msg { from: sender, msg, caps: super::ipcx::CapList::EMPTY, xfer: super::ipcx::XferList::EMPTY, badge })
        };
        self.queue_word(sender, target, d)
    }

    /// How many times the capability-record stamp has reached its top and been purged since boot (`nodeid.rs`). A field system reads this to see that it ever happened.
    pub fn node_id_purges(&self) -> u32 {
        self.c.ids.purges()
    }

    /// TEST HOOK (never called by the kernel): lower the top of the stamp so the purge comes after `installs` more records are minted (the next `installs` are in this epoch, the one after purges).
    #[doc(hidden)]
    pub fn node_stamp_limit_for_test(&mut self, installs: u64) -> bool {
        self.c.ids.set_top_in(installs)
    }

    /// TEST HOOK (never called by the kernel): switch the purge on (what U2b does once a CNode has a real table index) and force one NOW, so a test sees what a transfer in flight does across it.
    #[doc(hidden)]
    pub fn node_purge_restart_at_for_test(&mut self, next: u64) {
        self.c.ids.purge_restart_at(next);
    }

    /// TEST HOOK (never called by the kernel): see `node_purge_restart_at_for_test`, restarting at 1.
    #[doc(hidden)]
    pub fn node_purge_for_test(&mut self) {
        self.c.ids.enable_purge();
        self.c.ids.purge();
    }

    // ═══════════════════════════════════════════ DISPATCH-1 capability transfer over IPC (seL4 extraCaps)

    /// Resolve the capabilities a message is to carry: each `cptr` (at `depth`) names a NON-EMPTY slot in `task`'s own CSpace. The snapshot is taken NOW (seL4 `lookupExtraCaps`). At most
    /// [`MAX_XFER_CAPS`] (`Invalid` past it); a pointer that does not resolve, or names an empty slot, is that lookup's error and nothing is queued.
    pub(crate) fn resolve_xfer(&self, task: u64, cptrs: &[u64], depth: u8) -> Result<super::ipcx::XferList, CsError> {
        if cptrs.len() > super::ipcx::MAX_XFER_CAPS {
            return Err(CsError::Invalid);
        }
        let mut v = super::ipcx::XferList::EMPTY;
        v.set_epoch(self.c.ids.epoch()); // the list is good only in the purge epoch it was made in (`nodeid.rs`)
        // R15-H3: a counted `for` of MAX_XFER_CAPS (the length was refused above it), left at the end of `cptrs` (it was `for &p in cptrs`)
        for i in 0..super::ipcx::MAX_XFER_CAPS {
            let Some(&p) = cptrs.get(i) else { break };
            let (cn, idx) = self.cs_resolve(task, p, depth)?;
            let nid = self.slot(cn, idx)?.ok_or(CsError::Empty)?;
            let n = self.nd(&nid).ok_or(CsError::Empty)?;
            if !v.push(super::ipcx::XferCap::new(nid, n.rights)) {
                return Err(CsError::Invalid);
            }
        }
        Ok(v)
    }

    /// Install the capabilities a received message carried into `task`'s CSpace: the receive CNode is the Memory capability with WRITE that `(recv_cptr, depth)` names (as the destination of a
    /// retype), and capability `i` goes into slot `first + i` of it. Each copy is a CHILD of the sender's capability (revoking that capability revokes the copy), with the rights the sender held
    /// when it sent. A capability is NOT delivered when its slot is out of range or occupied (nothing is overwritten), when the sender's capability has since been deleted or revoked, or when
    /// the receive CNode is not usable at all: the message itself is unaffected (seL4 drops the capabilities, not the message). Returns how many were installed.
    pub(crate) fn install_xfer(&mut self, task: u64, recv_cptr: u64, depth: u8, first: usize, list: &super::ipcx::XferList) -> usize {
        self.install_xfer_journaled(task, recv_cptr, depth, first, list).0
    }

    /// [`Kernel::install_xfer`] that also returns what it installed ([`InstallJournal`]: the CNode, the first slot and one bit per capability), a FIXED value, so the gate can take the copies
    /// back out ([`Kernel::uninstall_xfer`]) when its next step fails.
    pub(crate) fn install_xfer_journaled(&mut self, task: u64, recv_cptr: u64, depth: u8, first: usize, list: &super::ipcx::XferList) -> (usize, InstallJournal) {
        let none = InstallJournal { cn: 0, first, mask: 0 };
        // A list made in an earlier purge epoch names ids that may now mean something else: it delivers nothing, exactly as for a source that was deleted or revoked.
        // PLANT (feature `plant_f29_install_ignores_epoch`): the epoch is not looked at -> a stale list installs.
        #[cfg(not(feature = "plant_f29_install_ignores_epoch"))]
        if list.epoch() != self.c.ids.epoch() {
            return (0, none);
        }
        let xfer = list.as_slice();
        let Ok((rcn, ridx)) = self.cs_resolve(task, recv_cptr, depth) else { return (0, none) };
        let Ok(Some(rnid)) = self.slot(rcn, ridx) else { return (0, none) };
        let tcn = match self.nd(&rnid) {
            Some(d) if d.kind == ObjKind::Memory && d.rights.contains(Rights::WRITE) && self.cn_live(d.object) => d.object,
            _ => return (0, none),
        };
        let mut installed = 0usize;
        let mut mask = 0u8;
        // R15-H3: a counted `for` of MAX_XFER_CAPS, left at the end of the list (a list holds at most MAX_XFER_CAPS): it was `xfer.iter().enumerate()`
        for i in 0..super::ipcx::MAX_XFER_CAPS {
            let Some(x) = xfer.get(i) else { break };
            let Some(idx) = first.checked_add(i) else { break };
            // the sender's capability must still be there (a deleted or revoked source delivers nothing; node ids are never reused)
            let Some(src) = self.resolve(x.src()).map(|n| (n.cnode, n.index)) else { continue };
            // PLANT `plant_xfer_overwrite`: an occupied destination slot is overwritten instead of refused
            #[cfg(feature = "plant_xfer_overwrite")]
            if matches!(self.slot(tcn, idx), Ok(Some(_))) {
                let _ = self.delete_ids(tcn, idx);
            }
            if self.derive_ids((tcn, idx), src, x.rights(), None, None).is_ok() {
                // PLANT `plant_xfer_not_child`: the copy is detached from the derivation tree, so revoking the sender's capability no longer reaches it
                #[cfg(feature = "plant_xfer_not_child")]
                if let Ok(Some(cnid)) = self.slot(tcn, idx) {
                    let _ = linktree::unlink(&mut self.tree(), cnid);
                }
                installed = installed.saturating_add(1);
                mask |= 1u8 << (i & 7); // at most MAX_XFER_CAPS (3) places: i < 3
            }
        }
        (installed, InstallJournal { cn: tcn, first, mask })
    }

    /// Take back the copies [`Kernel::install_xfer_journaled`] made, last first: each is a LEAF (a fresh child of the sender's capability), deleted from its slot. `true` when every one is gone.
    /// A delete that is refused (only when a capability record cannot be read, a flipped record not yet scrubbed) leaves that copy in place, the loop goes on with the rest, and the result says `false`:
    /// the caller reports it, it is never silent.
    pub(crate) fn uninstall_xfer(&mut self, j: &InstallJournal) -> bool {
        /// The index of the last copy a message can carry (R15-H3): `MAX_XFER_CAPS - 1`, so the undo order is `LAST_XFER - k` for k in 0..MAX_XFER_CAPS.
        const LAST_XFER: usize = super::ipcx::MAX_XFER_CAPS - 1;
        let mut all = true;
        // R15-H3: a counted `for k in 0..MAX_XFER_CAPS`, copy `i = LAST_XFER - k` (2, 1, 0: last first, as the `while i > 0` it replaces); LAST_XFER is a constant, so no subtraction of a runtime value
        for k in 0..super::ipcx::MAX_XFER_CAPS {
            let i = LAST_XFER.saturating_sub(k);
            if j.mask >> (i & 7) & 1 == 0 {
                continue;
            }
            let Some(idx) = j.first.checked_add(i) else { all = false; continue };
            // PLANT `plant_unreceive_skips_uninstall`: the copies stay installed
            if cfg!(feature = "plant_unreceive_skips_uninstall") {
                continue;
            }
            // PLANT `plant_uninstall_refused`: the delete of the last copy is refused (the undo cannot complete)
            if cfg!(feature = "plant_uninstall_refused") && i == 0 {
                all = false;
                continue;
            }
            // POLISH-1: the delete WITHOUT the drain (`delete_ids_queued`): a copy is a leaf child of a capability still held, so no cascade starts; if one did, it stays queued for the next drain (the tick), never run here.
            // PLANT `plant_uninstall_drains`: the undo runs the full `delete_ids` again (its drain of CASCADE_PER_CALL destroy units per copy).
            #[cfg(feature = "plant_uninstall_drains")]
            let undone = self.delete_ids(j.cn, idx);
            #[cfg(not(feature = "plant_uninstall_drains"))]
            let undone = self.delete_ids_queued(j.cn, idx);
            if undone.is_err() {
                all = false;
            }
        }
        all
    }

    // ═══════════════════════════════════════════ multi-level addressing and the per-task CSpace root ═══════════════════════════════════════════

    /// **Set a CNode's guard** (needs WRITE on the CNode capability): the next `guard_bits` bits of a pointer, at this CNode, must equal `guard`.
    /// `Invalid` when the guard does not fit in its bits or `guard_bits + radix` exceeds 64.
    pub fn cnode_set_guard(&mut self, cnode: &SealedCap, guard: u64, guard_bits: u8) -> Result<(), CsError> {
        let cn = self.cn(cnode, Rights::WRITE)?;
        let radix = self.cn_meta(cn).map(|m| m.radix).unwrap_or(0);
        let fits = guard_bits >= 64 || guard >> guard_bits == 0;
        if !fits || u16::from(guard_bits) + u16::from(radix) > 64 {
            return Err(CsError::Invalid);
        }
        if let Some(i) = self.cn_index(cn) {
            self.c.nodes.cn_set_guard(&mut self.spaces.obj_ram, i, guard, guard_bits);
        }
        Ok(())
    }

    /// **Bind a task's CSpace root** (needs the schedule authority, the root task's act at boot) to the CNode the capability names (needs READ).
    pub fn set_task_cspace(&mut self, auth: &SealedCap, task: u64, root: &SealedCap) -> Result<(), CsError> {
        if !self.schedule_authority(auth) {
            return Err(CsError::Denied);
        }
        let cn = self.cn(root, Rights::READ)?;
        if !self.tasks.contains_key(&task) {
            return Err(CsError::Invalid);
        }
        if !self.set_task_root(task, Some(cn)) {
            return Err(CsError::Invalid);
        }
        Ok(())
    }

    /// F24 b (`gate_taskcfg`): the root of `task`'s CSpace becomes the CNode object `cn`, for a caller that has ALREADY shown the schedule authority and a READ CNode capability by pointer. `Invalid` for a CNode
    /// that is gone or not a CNode, or a task that does not exist; nothing changes then.
    pub(crate) fn set_task_cspace_object(&mut self, task: u64, cn: u64) -> Result<(), CsError> {
        if !self.cn_live(cn) || !self.object_alive(cn) || !self.tasks.contains_key(&task) {
            return Err(CsError::Invalid);
        }
        if !self.set_task_root(task, Some(cn)) {
            return Err(CsError::Invalid);
        }
        Ok(())
    }

    /// **RESOLVE a capability pointer** (seL4 `resolveAddressBits`) from `root`: `depth` bits of `cptr` (its low `depth` bits) are consumed level by level.
    /// At each CNode: the guard bits must match, the next `radix` bits index a slot; with no bits left that slot is the answer, otherwise it must hold a
    /// CNode capability, which is descended into. Returns the CNode and slot index. Total: no input panics.
    pub fn resolve_cptr(&self, root: u64, cptr: u64, depth: u8) -> Result<(u64, usize), LookupFault> {
        match self.resolve_cptr_r(root, cptr, depth) {
            Ok((cn, index, _)) => Ok((cn, index)),
            Err(e) => Err(e),
        }
    }

    /// [`Kernel::resolve_cptr`] that also returns the RIGHTS of the CNode capability the final CNode was reached through (the last CNode capability descended into; the root, which is
    /// bound to a task and not held through a capability, answers `Rights::ALL`). The sealed CNode calls check these rights on the capability they are given; the by-pointer calls
    /// check them here, so both paths enforce the same rule (ISABELLE-AUDIT-RULINGS-1).
    pub fn resolve_cptr_r(&self, root: u64, cptr: u64, depth: u8) -> Result<(u64, usize, Rights), LookupFault> {
        if depth == 0 || depth > 64 {
            return Err(LookupFault::BadDepth);
        }
        let mut cn = root;
        let mut via = Rights::ALL;
        let mut left = u32::from(depth);
        // at most 64 levels: each consumes at least one bit (radix >= 1)
        for _ in 0..64 {
            let m = self.cn_meta(cn).ok_or(LookupFault::NoRoot)?;
            let (guard_bits, radix) = (u32::from(m.guard_bits), u32::from(m.radix));
            // every step is checked: an arithmetic that would wrap is a lookup failure, never a wrapped index
            let level = guard_bits.checked_add(radix).ok_or(LookupFault::DepthMismatch)?;
            if level > left {
                return Err(LookupFault::DepthMismatch);
            }
            if Self::take_cptr_bits(cptr, left, guard_bits).ok_or(LookupFault::DepthMismatch)? != m.guard {
                return Err(LookupFault::GuardMismatch);
            }
            let after_guard = left.checked_sub(guard_bits).ok_or(LookupFault::DepthMismatch)?;
            let index = Self::take_cptr_bits(cptr, after_guard, radix).ok_or(LookupFault::DepthMismatch)? as usize;
            left = left.checked_sub(level).ok_or(LookupFault::DepthMismatch)?;
            if left == 0 {
                return Ok((cn, index, via));
            }
            let Ok(Some(nid)) = self.slot(cn, index) else {
                return Err(LookupFault::DepthMismatch);
            };
            match self.nd(&nid) {
                Some(n) if n.kind == ObjKind::Memory && self.cn_live(n.object) => {
                    cn = n.object;
                    via = n.rights;
                }
                _ => return Err(LookupFault::DepthMismatch),
            }
        }
        Err(LookupFault::DepthMismatch)
    }

    /// The `n` bits of `cptr` that sit just below the `bits_left` still-unconsumed top: bits `[bits_left - n, bits_left)`. `None` when `n > bits_left` (the caller turns that into a lookup
    /// failure). No arithmetic here can wrap: the shift and the mask use the checked forms, a shift of 64 or more yields 0 and a mask of 64 or more bits is the whole word.
    fn take_cptr_bits(cptr: u64, bits_left: u32, n: u32) -> Option<u64> {
        let shift = bits_left.checked_sub(n)?;
        let shifted = cptr.checked_shr(shift).unwrap_or(0);
        Some(shifted & !u64::MAX.checked_shl(n).unwrap_or(0))
    }

    fn cs_resolve(&self, task: u64, cptr: u64, depth: u8) -> Result<(u64, usize), CsError> {
        let root = self.task_root(task).ok_or(CsError::Lookup(LookupFault::NoRoot))?;
        // a `match`, not `Result::map_err` (F29-CNODE): `map_err` takes a closure, whose call the WCET analyser cannot cost, so the system call path of selector 67 stays refused
        match self.resolve_cptr(root, cptr, depth) {
            Ok(slot) => Ok(slot),
            Err(fault) => Err(CsError::Lookup(fault)),
        }
    }

    /// The slot a task's pointer names, for a pointer whose path goes through CNode capabilities that hold `need` (else `Denied`, as the sealed CNode calls answer for a capability
    /// without the right). The rights come first, as in the sealed calls.
    fn cs_resolve_need(&self, task: u64, cptr: u64, depth: u8, need: Rights) -> Result<(u64, usize), CsError> {
        let root = self.task_root(task).ok_or(CsError::Lookup(LookupFault::NoRoot))?;
        let (cn, idx, via) = self.resolve_cptr_r(root, cptr, depth).map_err(CsError::Lookup)?;
        // PLANT (feature `plant_cs_path_rights_unchecked`): the rights of the CNode capability on the path are not looked at -> the by-pointer calls ignore them again.
        #[cfg(not(feature = "plant_cs_path_rights_unchecked"))]
        if !via.contains(need) {
            return Err(CsError::Denied);
        }
        #[cfg(feature = "plant_cs_path_rights_unchecked")]
        let _ = (via, need);
        Ok((cn, idx))
    }

    /// The slot a task's pointer names, if any (`Ok(None)`: it resolves to an empty slot).
    pub fn cs_lookup(&self, task: u64, cptr: u64, depth: u8) -> Result<Option<SlotView>, CsError> {
        let (cn, idx) = self.cs_resolve(task, cptr, depth)?;
        Ok(self.slot(cn, idx)?.and_then(|n| self.view(n)))
    }

    /// **Copy within a task's CSpace**: `dest` and `src` are `(cptr, depth)` pairs resolved in the task's own CSpace.
    pub fn cs_copy(&mut self, task: u64, dest: (u64, u8), src: (u64, u8), mask: Rights) -> Result<(), CsError> {
        let (d, s) = (self.cs_resolve_need(task, dest.0, dest.1, Rights::WRITE)?, self.cs_resolve_need(task, src.0, src.1, Rights::READ)?);
        self.derive_ids(d, s, mask, None, None)
    }

    /// **Mint within a task's CSpace** (a copy that sets a badge, once, on an unbadged endpoint capability).
    pub fn cs_mint(&mut self, task: u64, dest: (u64, u8), src: (u64, u8), mask: Rights, badge: u64) -> Result<(), CsError> {
        let (d, s) = (self.cs_resolve_need(task, dest.0, dest.1, Rights::WRITE)?, self.cs_resolve_need(task, src.0, src.1, Rights::READ)?);
        self.derive_ids(d, s, mask, Some(badge), None)
    }

    /// **Move within a task's CSpace.**
    pub fn cs_move(&mut self, task: u64, dest: (u64, u8), src: (u64, u8)) -> Result<(), CsError> {
        let (d, s) = (self.cs_resolve_need(task, dest.0, dest.1, Rights::WRITE)?, self.cs_resolve_need(task, src.0, src.1, Rights::WRITE)?);
        self.mutate_ids(d, s, Rights::ALL, None)
    }

    /// **Mutate within a task's CSpace** (a move that attenuates by `mask` and, with `Some(badge)`, re-badges; DISPATCH-1 2/n).
    pub fn cs_mutate(&mut self, task: u64, dest: (u64, u8), src: (u64, u8), mask: Rights, badge: Option<u64>) -> Result<(), CsError> {
        let (d, s) = (self.cs_resolve_need(task, dest.0, dest.1, Rights::WRITE)?, self.cs_resolve_need(task, src.0, src.1, Rights::WRITE)?);
        self.mutate_ids(d, s, mask, badge)
    }

    /// **IRQ_HANDLER_GET by pointer** (F18, seL4 `IRQControl_Get`): the IRQControl capability (Device, WRITE) is named by `control` in `caller`'s own CSpace; the handler for `line`
    /// is installed in the EMPTY slot `dest` as a CHILD of the control's slot (rights READ | WRITE). Atomic: a refusal (`Denied` for a control that is not one, `Occupied` slot,
    /// `Invalid` line: out of range or already issued) issues nothing.
    pub fn cs_irq_handler_get(&mut self, caller: u64, control: (u64, u8), line: u64, dest: (u64, u8)) -> Result<(), CsError> {
        let (kind, object, rights, _) = self.cs_cap(caller, control.0, control.1)?;
        if kind != ObjKind::Device || object != crate::IRQ_CONTROL_OBJECT || !rights.contains(Rights::WRITE) {
            return Err(CsError::Denied);
        }
        let src = self.cs_resolve(caller, control.0, control.1)?;
        let dst = self.cs_resolve(caller, dest.0, dest.1)?;
        if self.slot(dst.0, dst.1)?.is_some() {
            return Err(CsError::Occupied);
        }
        // the handler is issued only once the destination is known to take it (a refusal issues nothing); the derivation below cannot fail after these checks
        let handler = self.irq_issue(line).map_err(|_| CsError::Invalid)?;
        self.derive_ids(dst, src, Rights::ALL, None, Some((handler, Rights::READ.union(Rights::WRITE))))
    }

    /// **Delete from a task's CSpace.**
    pub fn cs_delete(&mut self, task: u64, at: (u64, u8)) -> Result<(), CsError> {
        let (cn, idx) = self.cs_resolve_need(task, at.0, at.1, Rights::WRITE)?;
        self.delete_ids(cn, idx)
    }

    /// **Budgeted revoke in a task's CSpace.**
    pub fn cs_revoke_step(&mut self, task: u64, at: (u64, u8), budget: usize) -> Result<RevokeStep, CsError> {
        let (cn, idx) = self.cs_resolve_need(task, at.0, at.1, Rights::WRITE)?;
        self.revoke_ids(cn, idx, budget)
    }

    /// **Send through a pointer in the SENDER'S OWN CSpace**: the capability found must be an endpoint capability with WRITE; the message carries its badge.
    /// A pointer that does not resolve is `Denied` (the task named nothing it holds).
    pub fn cs_send(&mut self, sender: u64, cptr: u64, depth: u8, msg: u64) -> SysResult {
        match self.cs_resolve(sender, cptr, depth) {
            Ok((cn, idx)) => self.send_ids(sender, cn, idx, msg),
            Err(_) => SysResult::Denied,
        }
    }

    /// **Install a capability for a NEW kernel object as a CHILD of the capability `parent` names** (both pointers in `task`'s own CSpace): `dest` must resolve to an EMPTY
    /// slot. Used by the objects that are issued from a control capability (IOPort: `ioport.rs`), so that revoking the control's slot in the derivation tree deletes
    /// every capability issued from it. The new capability is not charged to an untyped region (`obj: None`). Atomic: a refusal changes nothing.
    pub(crate) fn cs_install_child(&mut self, task: u64, parent: (u64, u8), dest: (u64, u8), kind: ObjKind, object: u64, rights: Rights) -> Result<(), CsError> {
        let (pcn, pidx) = self.cs_resolve(task, parent.0, parent.1)?;
        let (dcn, didx) = self.cs_resolve(task, dest.0, dest.1)?;
        let pnid = self.slot(pcn, pidx)?.ok_or(CsError::Empty)?;
        if self.contain_holds(pnid) || self.obj_contain_holds_node(pnid) {
            return Err(CsError::Busy);
        }
        if self.slot(dcn, didx)?.is_some() {
            return Err(CsError::Occupied);
        }
        // The parent record is taken out, extended and put back: the `get_mut` guard of the guarded map re-seals the entry in its destructor, and a destructor that may panic keeps
        // this function out of the kernel-math census's PROVEN set. Nothing is changed before the parent has been taken, so a refusal changes nothing.
        self.node_room(1)?;
        if self.nd(&pnid).is_none() {
            return Err(CsError::Empty);
        }
        let nid = self.c.ids.alloc(Self::cn_idx_of(dcn), slot_byte(didx)).raw();
        // a record the object memory REFUSED (counted there) is not installed: nothing else has changed yet, so the call is refused whole (2026-11-05)
        if !self.nd_put(nid, &CapNode { loc: 0, kind, object, rights, badge: 0, parent: None, first: None, next: None, prev: None, cnode: dcn, index: didx, obj: None }) {
            return Err(CsError::Invalid);
        }
        // a refused ring edit takes the new record out again and refuses the call whole (review of sched_2b2d, finding 5)
        if !linktree::append_child(&mut self.tree(), pnid, nid) && !cfg!(feature = "plant_install_ignores_append") {
            self.c.nodes.remove_unchecked(&mut self.spaces.obj_ram, nid);
            return Err(CsError::Invalid);
        }
        Ok(())
    }

    /// The capability a task's pointer names: `(kind, object, rights, badge)`. `Err` for a pointer that does not resolve or names an empty slot.
    pub(crate) fn cs_cap(&self, task: u64, cptr: u64, depth: u8) -> Result<(ObjKind, u64, Rights, u64), CsError> {
        let (cn, idx) = self.cs_resolve(task, cptr, depth)?;
        let nid = self.slot(cn, idx)?.ok_or(CsError::Empty)?;
        let n = self.nd(&nid).ok_or(CsError::Empty)?;
        Ok((n.kind, n.object, n.rights, n.badge))
    }

    /// PLANT (`plant_noroot_map`): the capability a pointer names in the caller's CSpace, or -- when the caller's own CSpace does not hold one -- in ANY other task's CSpace. The shipped
    /// lookup is [`Kernel::cs_cap`]: a task can only name what its OWN CSpace holds.
    #[cfg(feature = "plant_noroot_map")]
    pub(crate) fn cs_cap_any_task(&self, task: u64, cptr: u64, depth: u8) -> Result<(ObjKind, u64, Rights, u64), CsError> {
        match self.cs_cap(task, cptr, depth) {
            Ok(c) => Ok(c),
            Err(first) => {
                let mut at = 0u64;
                let mut one = [0u64; 1];
                while self.tasks.ids_from(at, &mut one) == 1 {
                    let t = one[0];
                    at = t.saturating_add(1);
                    if t != task && self.task_root(t).is_some() {
                        if let Ok(c) = self.cs_cap(t, cptr, depth) {
                            return Ok(c);
                        }
                    }
                }
                Err(first)
            }
        }
    }

    /// **RETYPE by pointer** (seL4 `Untyped_Retype`): the untyped capability is named by `ut` and the destination CNode by `dest`, both pointers in `task`'s own
    /// CSpace. `count` objects of `kind` are made out of the region and a capability for each is installed in the destination CNode's slots
    /// `dest_index .. dest_index + count`, as CHILDREN of the untyped's capability in the derivation tree, so revoking that capability deletes them. A task or
    /// notification gets a capability of its own kind (`Task`, `Notification`), everything else a `Memory` capability. The untyped capability needs WRITE; the
    /// destination capability must be a `Memory` capability for a CNode with WRITE. Atomic: any refusal (a range past the CNode, an occupied slot, a full region)
    /// creates nothing.
    pub fn cs_retype(&mut self, task: u64, ut: (u64, u8), kind: RetypeKind, count: usize, dest: (u64, u8), dest_index: usize) -> Result<(), SlotRetypeError> {
        self.cs_retype_core(task, ut, kind, count, dest, dest_index, None)
    }

    /// **F22a / F22b: make an EPT / NPT guest-physical space from a ring-3 caller's own CSpace** (gate selector 136). The untyped `ut` is charged ONE frame, the space is empty, and its capability
    /// (kind Memory, READ | WRITE | MAP | GRANT) lands in `dest_index` of the destination CNode as a child of the untyped. The creation authority is the HYPERVISOR authority (a Device capability for
    /// `HV_OBJECT` with WRITE) named by `hv` in the same CSpace, judged by the kernel's own `hv_authority` as for `ept_create`; `backend` is the hardware family the space is for, and a VCPU of the
    /// other family cannot bind to it. A refusal (no authority, a bad slot, an occupied destination, a full region or table) creates nothing.
    pub fn cs_retype_ept(&mut self, task: u64, ut: (u64, u8), hv: (u64, u8), backend: crate::Backend, dest: (u64, u8), dest_index: usize) -> Result<(), SlotRetypeError> {
        let (kind, object, rights, _) = self.cs_cap(task, hv.0, hv.1).map_err(SlotRetypeError::Cs)?;
        if kind != ObjKind::Device {
            return Err(SlotRetypeError::Obj(ObjError::Denied));
        }
        let auth = self.cap_authority.mint(kind, object, rights);
        // PLANT (`plant_gate_virt_ept_noauth`): the hypervisor authority is not required -- any Device capability makes a space.
        #[cfg(not(feature = "plant_gate_virt_ept_noauth"))]
        if !self.hv_slot_authority(&auth) {
            return Err(SlotRetypeError::Obj(ObjError::Denied));
        }
        self.cs_retype_core(task, ut, RetypeKind::Ept, 1, dest, dest_index, Some(backend))
    }

    /// The body of [`Self::cs_retype`] and [`Self::cs_retype_ept`]. A space (`RetypeKind::Ept`) is made ONLY by the second (it carries the hypervisor authority and names the family): here `ept` is
    /// `Some(family)` exactly for that kind, and any other combination is `Invalid`.
    fn cs_retype_core(&mut self, task: u64, ut: (u64, u8), kind: RetypeKind, count: usize, dest: (u64, u8), dest_index: usize, ept: Option<crate::Backend>) -> Result<(), SlotRetypeError> {
        if matches!(kind, RetypeKind::Ept) != ept.is_some() {
            return Err(SlotRetypeError::Obj(ObjError::Invalid));
        }
        let (cn, idx) = self.cs_resolve(task, ut.0, ut.1).map_err(SlotRetypeError::Cs)?;
        let snid = self.slot(cn, idx).map_err(SlotRetypeError::Cs)?.ok_or(SlotRetypeError::Cs(CsError::Empty))?;
        if self.contain_holds(snid) || self.obj_contain_holds_node(snid) {
            return Err(SlotRetypeError::Cs(CsError::Busy));
        }
        let s = self.nd(&snid).ok_or(SlotRetypeError::Cs(CsError::Empty))?.clone();
        if s.kind != ObjKind::Memory || !s.rights.contains(Rights::WRITE) {
            return Err(SlotRetypeError::Cs(CsError::Denied));
        }
        let (dcn_slot_cn, dcn_slot_idx) = self.cs_resolve(task, dest.0, dest.1).map_err(SlotRetypeError::Cs)?;
        let dnid = self.slot(dcn_slot_cn, dcn_slot_idx).map_err(SlotRetypeError::Cs)?.ok_or(SlotRetypeError::Cs(CsError::Empty))?;
        let d = self.nd(&dnid).ok_or(SlotRetypeError::Cs(CsError::Empty))?;
        if d.kind != ObjKind::Memory || !d.rights.contains(Rights::WRITE) || !self.cn_live(d.object) {
            return Err(SlotRetypeError::Cs(CsError::Denied));
        }
        let tcn = d.object;
        if count == 0 || matches!(kind, RetypeKind::BadgedEndpoint { .. } | RetypeKind::SignalSlot { .. } | RetypeKind::IoSpace) {
            return Err(SlotRetypeError::Obj(ObjError::Invalid));
        }
        let end = dest_index.checked_add(count).ok_or(SlotRetypeError::Cs(CsError::Range))?;
        for i in dest_index..end {
            if self.slot(tcn, i).map_err(SlotRetypeError::Cs)?.is_some() {
                return Err(SlotRetypeError::Cs(CsError::Occupied));
            }
        }
        self.node_room(count).map_err(SlotRetypeError::Cs)?;
        // every destination slot's sidecar cell must be FREE before anything is made (HEAP-C unit 2b): a cell that is not (a seal failure, or a stale ring link) refuses the retype whole
        if !self.born_cells_free(tcn, dest_index, count) {
            return Err(SlotRetypeError::Cs(CsError::Invalid));
        }
        // the untyped capability's ring must be editable BEFORE any object is made: a refusal after the objects exist would leave objects with no capability (review of sched_2b2d, finding 5)
        if !linktree::append_ready(&self.tree_ro(), snid) && !cfg!(feature = "plant_install_ignores_append") {
            return Err(SlotRetypeError::Cs(CsError::Invalid));
        }
        let made = self.retype_in_marked(s.object, kind, count).map_err(SlotRetypeError::Obj)?;
        // A task retyped BY a task is born in the retyper's scheduling partition (seL4: a new thread takes the current domain); it stays parked until placed or admitted.
        // The plain `retype` has no caller and keeps the parked / explicit-authority path.
        if kind == RetypeKind::Task {
            let part = self.sched_partition_of(task);
            let mut ids = [0u64; crate::objects::MADE_CAP];
            let n = made_ids_of_kind(&made, ObjKind::Task, &mut ids);
            // a counted loop over the capacity, leaving at the count (a range end that is a constant: the WCET binder reads it; no closure adaptor on the path)
            for i in 0..crate::objects::MADE_CAP {
                if i >= n {
                    break;
                }
                // a checked read of the id (`get`): an indexed read would be a bounds assertion, which the census reports BLOCKED
                if let Some(id) = ids.get(i) {
                    self.birth_partition(*id, part);
                }
            }
        }
        if let Some(backend) = ept {
            let mut ids = [0u64; crate::objects::MADE_CAP];
            let n = made_ids_of_kind(&made, ObjKind::Memory, &mut ids);
            for i in 0..crate::objects::MADE_CAP {
                if i >= n {
                    break;
                }
                if let Some(id) = ids.get(i) {
                    self.hv_set_ept_backend(*id, backend);
                }
            }
        }
        // install one capability per made object. EVERY refused record write or ring edit fails the operation (review of sched_2b2d, findings 2a and 5): the capabilities installed so far are taken
        // out again and every made object is destroyed (no capability would name it), so nothing is left half done. The `born` entries are made only once all of them are in.
        // CAPACITY-FROM-BOUNDS-1: `made` is a MadeList (at most MAX_RETYPE objects), so the installed list below, of the same capacity, always has room; a longer `made` could not exist and is refused by name
        // all the same (every made object destroyed, nothing installed) rather than ever dropping a rollback record.
        if made.len() > crate::objects::MADE_CAP {
            for m in made.iter() {
                self.kill_object(m.cid);
            }
            return Err(SlotRetypeError::Obj(ObjError::Invalid));
        }
        let mut installed = PairList::new();
        let mut failed: Option<(u64, u64, usize)> = None; // the capability whose record write or ring edit was refused: (its id, its object, its slot)
        for (i, m) in made.iter().enumerate() {
            // PLANT (feature `plant_cap_retype_wrong_slot`): the capability of each made object is installed one slot past the one asked for
            let at = if cfg!(feature = "plant_cap_retype_wrong_slot") { dest_index.saturating_add(i).saturating_add(1) } else { dest_index.saturating_add(i) };
            let nid = self.c.ids.alloc(Self::cn_idx_of(tcn), slot_byte(at)).raw();
            let kept = self.nd_put(
                nid,
                &CapNode { loc: 0, kind: m.kind, object: m.object, rights: if cfg!(feature = "plant_retype_no_ceiling") { m.rights } else { m.rights.intersection(s.rights) }, badge: 0, parent: None, first: None, next: None, prev: None, cnode: tcn, index: at, obj: Some(m.cid) },
            );
            // PLANT (feature `plant_install_ignores_append`): a refused record write or ring edit is ignored, as before the review
            if !kept && !cfg!(feature = "plant_install_ignores_append") {
                failed = Some((nid, m.cid, at));
                break;
            }
            if !linktree::append_child(&mut self.tree(), snid, nid) && !cfg!(feature = "plant_install_ignores_append") {
                failed = Some((nid, m.cid, at));
                break;
            }
            // the capability keeps its object alive: it joins the object's ring in the same step as its slot and its tree link (the ring was empty: the object is new)
            if !self.born_insert(m.cid, nid) {
                failed = Some((nid, m.cid, at));
                break;
            }
            // cannot be full (the pre-check above): the push is the record the rollback below walks
            let _ = installed.push((nid, m.cid));
        }
        if let Some(fail) = failed {
            // take the installed capabilities out again. On a memory that is REFUSING writes the removal itself can be refused: such a capability stays WITH its object (alive, in `born`), so the audit
            // holds (no capability names a destroyed object) and the call still reports the failure; every other made object is destroyed (no capability names it).
            let mut stuck = PairList::new();
            // the refused capability's own record may have landed all the same, wholly or in part (a window that fails on the last word of 16, or in the middle): the slot is read back, and a block that is
            // there and cannot be wiped stays WITH its object (the scrubber repairs it into a capability of a live object, or contains it and the object goes with its last capability)
            if matches!(self.slot(tcn, fail.2), Ok(Some(_))) && !self.c.nodes.remove_unchecked(&mut self.spaces.obj_ram, fail.0) {
                let _ = stuck.push((fail.0, fail.1)); // at most the installed ones plus this one: within the capacity (installed < made.len() <= MADE_CAP)
            }
            for &(nid, cid) in installed.iter().rev() {
                let removed = linktree::unlink(&mut self.tree(), nid) && self.c.nodes.remove_unchecked(&mut self.spaces.obj_ram, nid);
                if removed {
                    // its slot is empty: it leaves its object's ring too (a stuck capability stays IN the ring with its record: the ring and the slots agree)
                    let _ = self.born_remove(cid, nid);
                } else {
                    let _ = stuck.push((nid, cid));
                }
            }
            // a stuck capability whose record stayed but whose ring edit never happened (the refused one) joins its object's ring now; a refused capability that is gone has a free cell
            for &(nid, cid) in stuck.iter() {
                if self.born_remove_ready(cid, nid).is_none() {
                    let _ = self.born_insert(cid, nid);
                }
            }
            if !stuck.has_nid(fail.0) {
                self.born_wipe_cell(fail.0);
            }
            self.c.nodes.suspect.set(true); // a ring edit that stopped half way is rebuilt by the scrubber from the records
            for m in made.iter() {
                if !stuck.has_cid(m.cid) {
                    self.kill_object(m.cid);
                }
            }
            return Err(SlotRetypeError::Cs(CsError::Invalid));
        }
        // SELFHEAL-RETYPE-OVERLAP-1: the objects are made AND their capabilities are in: the untyped's mark (set before the first header write) ends here
        self.strand_release(s.object);
        Ok(())
    }

    /// **Anonymous memory by pointer**: the region is the untyped capability `(cptr, depth)` names in `task`'s own CSpace (kind Memory, WRITE, an untyped); see [`Kernel::map_anonymous_from`].
    pub fn cs_map_anonymous(&mut self, task: u64, ut: (u64, u8), virt: u64, len: u64) -> Result<(), MapError> {
        let (kind, object, rights, _) = self.cs_cap(task, ut.0, ut.1).map_err(|_| MapError::Denied)?;
        if kind != ObjKind::Memory || !rights.contains(Rights::WRITE) || !self.is_untyped_object(object) {
            return Err(MapError::Denied);
        }
        self.map_anon_ids(task, object, virt, len)
    }

    /// The scheduling context a slot capability names (kind `Task`, WRITE, an object in the scheduling-context range that still exists).
    fn cs_sched_context(&self, task: u64, at: (u64, u8)) -> Result<u64, SlotRetypeError> {
        let (kind, object, rights, _) = self.cs_cap(task, at.0, at.1).map_err(SlotRetypeError::Cs)?;
        if kind != ObjKind::Task || !rights.contains(Rights::WRITE) || !self.sched_context_exists(object) {
            return Err(SlotRetypeError::Cs(CsError::Denied));
        }
        Ok(object)
    }

    /// **Bind a scheduling context to a task by pointer**: `sc` names a scheduling-context capability (WRITE) and `target` a `Task` capability (WRITE), both in `task`'s own CSpace.
    pub fn cs_bind_sched_context(&mut self, task: u64, sc: (u64, u8), target: (u64, u8)) -> Result<(), SlotRetypeError> {
        let sid = self.cs_sched_context(task, sc)?;
        let (kind, tid, rights, _) = self.cs_cap(task, target.0, target.1).map_err(SlotRetypeError::Cs)?;
        if kind != ObjKind::Task || !rights.contains(Rights::WRITE) || self.sched_context_exists(tid) {
            return Err(SlotRetypeError::Cs(CsError::Denied));
        }
        self.bind_sc_ids(sid, tid).map_err(SlotRetypeError::Obj)
    }

    /// **CONFIGURE a scheduling context by pointer** (F10 SchedControl, gate selector 101): `sc` names a scheduling-context capability (WRITE) in `task`'s own CSpace. The caller
    /// has already shown the schedule authority (the SchedControl): this is the body after that check. `Invalid` for a bad budget or period.
    pub fn cs_configure_sched_context(&mut self, task: u64, ctl: &SealedCap, sc: (u64, u8), core: u64, budget: u64, period: u64) -> Result<(), SlotRetypeError> {
        if !self.schedule_authority(ctl) {
            return Err(SlotRetypeError::Obj(ObjError::Denied));
        }
        let sid = self.cs_sched_context(task, sc)?;
        self.sc_configure(sid, core, budget, period).map_err(SlotRetypeError::Obj)
    }

    /// **The consumed time of a scheduling context by pointer** (F10, gate selector 104): `sc` names a scheduling-context capability (WRITE) in `task`'s own CSpace; the count resets.
    pub fn cs_sched_context_consumed(&mut self, task: u64, sc: (u64, u8)) -> Result<u64, SlotRetypeError> {
        let sid = self.cs_sched_context(task, sc)?;
        self.sc_take_consumed(sid).map_err(SlotRetypeError::Obj)
    }

    /// **Yield to the task running on a scheduling context, by pointer** (F10, gate selector 105): `sc` names the context capability (WRITE) in `task`'s own CSpace.
    pub fn cs_sched_context_yield_to(&mut self, task: u64, sc: (u64, u8)) -> Result<SysResult, SlotRetypeError> {
        let sid = self.cs_sched_context(task, sc)?;
        Ok(self.sc_yield_to(task, sid))
    }

    /// **Unbind a scheduling context by pointer**; the task is unthrottled again.
    pub fn cs_unbind_sched_context(&mut self, task: u64, sc: (u64, u8)) -> Result<(), SlotRetypeError> {
        let sid = self.cs_sched_context(task, sc)?;
        self.unbind_sc_ids(sid).map_err(SlotRetypeError::Obj)
    }

    /// **AUDIT OBSERVATION**: check every structural invariant of the CNodes and the derivation tree, naming the first one broken.
    ///   1. every slot names a live capability, which names that slot back;
    ///   2. every capability sits in a slot, its parent exists and lists it, every child names it as its parent;
    ///   3. the tree has no cycle;
    ///   4. a child has the object and kind of its parent, no more rights, and (if the parent is badged) the same badge.
    pub fn cspace_invariants(&self) -> Result<(), String> {
        let mut all: Vec<(u64, CapNode)> = Vec::new();
        let mut at = 0u64;
        while let Some(cn) = self.next_cnode_id(at) {
            at = cn;
            let Some(m) = self.cn_meta(cn) else { return Err(format!("CNode {cn:#x} has a header that does not verify")) };
            for i in 0..(1usize << m.radix) {
                if let Ok(Some(nid)) = self.slot(cn, i) {
                    let Some(n) = self.nd(&nid) else { return Err(format!("slot ({cn:#x},{i}) names missing capability {nid}")) };
                    if (n.cnode, n.index) != (cn, i) {
                        return Err(format!("capability {nid} sits in ({cn:#x},{i}) but names ({:#x},{})", n.cnode, n.index));
                    }
                    all.push((nid, n));
                }
            }
        }
        for (nid, n) in &all {
            let nid = *nid;
            if self.slot(n.cnode, n.index) != Ok(Some(nid)) {
                return Err(format!("capability {nid} is not in the slot it names"));
            }
            if let Some(p) = n.parent {
                let Some(pn) = self.nd(&p) else { return Err(format!("capability {nid} has missing parent {p}")) };
                if !self.kids_of(p).contains(&nid) {
                    return Err(format!("parent {p} does not list child {nid}"));
                }
                if n.obj == pn.obj && (pn.kind, pn.object) != (n.kind, n.object) {
                    return Err(format!("child {nid} names a different object than its parent {p}"));
                }
                if n.obj != pn.obj && n.obj.is_none() {
                    return Err(format!("child {nid} of {p} lost the region object its parent keeps alive"));
                }
                if !pn.rights.contains(n.rights) {
                    return Err(format!("child {nid} has rights its parent {p} lacks"));
                }
                if pn.badge != 0 && n.badge != pn.badge {
                    return Err(format!("child {nid} lost the badge of its parent {p}"));
                }
            }
            for c in &self.kids_of(nid) {
                if self.nd(c).map(|x| x.parent) != Some(Some(nid)) {
                    return Err(format!("child {c} of {nid} does not name it as parent"));
                }
            }
            if let Some(o) = n.obj {
                if !self.object_alive(o) {
                    return Err(format!("capability {nid} keeps a destroyed object {o:#x} alive"));
                }
            }
            let (mut at, mut depth) = (n.parent, 0usize);
            while let Some(p) = at {
                depth += 1;
                if depth > self.c.nodes.len() {
                    return Err(format!("cycle above capability {nid}"));
                }
                at = self.nd(&p).and_then(|x| x.parent);
            }
        }
        let mut counted: BTreeMap<u64, alloc::collections::BTreeSet<u64>> = BTreeMap::new();
        for (nid, n) in &all {
            if let Some(o) = n.obj {
                counted.entry(o).or_default().insert(*nid);
            }
        }
        self.born_audit(&counted)?;
        Ok(())
    }
}

// ═══════════════════════════════════════════ F29 retire_task_cleanup: the CSpace root of a task

impl Kernel {
    /// A retiring task drops its CSpace root binding: a task id that is reused must not start with the previous holder's CNode (and so its capabilities).
    pub(crate) fn forget_task_state_c(&mut self, id: u64) {
        let _ = self.set_task_root(id, None);
    }


}

#[cfg(test)]
mod taskstate_hooks;
#[cfg(test)]
mod loctests;
#[cfg(test)]
mod destroyq_tests;
#[cfg(test)]
mod defer_heal_tests;
#[cfg(test)]
mod one_destroy_tests;
#[cfg(test)]
mod born_unit_tests;
#[cfg(test)]
mod scrubclamp;
#[cfg(test)]
mod polish_tests;
