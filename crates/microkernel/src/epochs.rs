// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE KERNEL'S REVOCATION EPOCHS: bounded, reserved before they are needed, released at death** (F29 / WCET; `docs/kernel/KERNEL_WCET_TABLE.md`).
//!
//! `CapAuthority` kept one epoch per revoked object in a `BTreeMap` that grew on the privileged `revoke_object` act. That is an allocation with no worst case on the path of EVERY capability
//! check (`verify` reads it), so `verify` and `mint` could not be bounded, and a failure of that allocation on a revoke would be a revoke that did not happen (fail OPEN).
//!
//! [`KernelAuthority`] wraps the one `CapAuthority` the kernel mints with, under the same method names (`mint`, `verify`, `revoke_object`, `object_epoch`, `revoke_all`), and keeps the epochs in
//! an [`EpochTable`] of its own:
//!
//! * **Bounded.** A sorted array of at most [`EPOCH_CAP`] slots, allocated ONCE when the kernel is created (it is hundreds of KB: inline it would be part of every `Kernel` value and of the
//!   stack temporary `Kernel::init_in` costs; see `tests/boot_stack_depth.rs`). Nothing allocates afterwards. Every loop is counted: the search is at most [`EPOCH_PROBES`] probes, an insert or
//!   a release shifts at most [`EPOCH_CAP`] slots.
//! * **Reserved before it is needed.** An id gets its slot the first time the kernel MINTS a capability over it: every capability that exists was minted, so every object that can be revoked
//!   has a slot, and no creation path has to remember anything (a forgotten one would have been a revoke that does nothing). A full table, or an exhausted floor, makes the mint return a
//!   capability that can NEVER verify (the sentinel epoch `u32::MAX`), counted: the system refuses, it never fails open.
//! * **`revoke_object` is infallible.** A reserved id has its epoch bumped in place; it never inserts. An id that is NOT reserved (never minted over, already dead, or an id a holder merely
//!   NAMES) is a no-op that never touches the table, so no holder can exhaust it by naming ids, and there is NO `revoke_all` fallback (that would be a denial of service for everyone).
//! * **Released at death.** The slot is freed and a monotone `floor` is raised past the dead object's epoch, so an id that is ever REUSED starts above every capability that named its previous life.
//!   The epoch is a `u32` (it is MAC-committed in a 4-byte field); the floor never wraps: at `u32::MAX - 1` reservations are REFUSED (plant: wrap the floor and an old cap revives). Horizon: 4.29e9
//!   object deaths. At a thousand deaths a second that is 49 days; widening the committed epoch to `u64` is a change to the MAC encoding and to `synthyrion_flowtrace`'s trace format and is the follow-up.
#![allow(clippy::len_without_is_empty)]

#[cfg(test)]
use alloc::boxed::Box;
#[cfg(test)]
use alloc::vec;
use synthyrion_caps::{ObjKind, Rights};
use synthyrion_capauth::{CapAuthority, CapVerifier, SealedCap};
use core::cell::RefCell;

use crate::epochtab::EpochFrames;
use crate::limits::EPOCH_CAP;
use crate::objmem::ObjRam;

/// The most probes a search makes: `floor(log2 EPOCH_CAP) + 1`. The search is a COUNTED loop of this many iterations at most.
pub const EPOCH_PROBES: usize = 15;

// floor(log2 EPOCH_CAP) + 1, as a literal for `synthyrion_wcetan check` (it matches the source text); the assertion keeps it equal to the formula.
const _: () = assert!(EPOCH_PROBES == (usize::BITS - EPOCH_CAP.leading_zeros()) as usize, "EPOCH_PROBES must be floor(log2 EPOCH_CAP) + 1");

/// The epoch no live object can have: a capability stamped with it never verifies. Reservation stops before the floor can reach it.
pub const EPOCH_DEAD: u32 = u32::MAX;

/// The highest epoch a live object may hold (one below [`EPOCH_DEAD`]).
pub const EPOCH_MAX_LIVE: u32 = u32::MAX - 1;

/// The key of a slot: the capability's KIND and its object id. A kind is part of the key because the kernel's id spaces overlap across kinds (a task id, a kernel-object id and a
/// scheduling-context id are all small counters): keyed by id alone, the death of a kernel object would free the slot of the task that happens to share its number and kill that task's
/// capabilities (found by the `sel4_equiv` suite on the first run of this table).
const KINDS: [ObjKind; 6] = [ObjKind::Memory, ObjKind::Endpoint, ObjKind::Device, ObjKind::Vault, ObjKind::Task, ObjKind::Notification];

fn kind_ix(k: ObjKind) -> u8 {
    match k {
        ObjKind::Memory => 1,
        ObjKind::Endpoint => 2,
        ObjKind::Device => 3,
        ObjKind::Vault => 4,
        ObjKind::Task => 5,
        ObjKind::Notification => 6,
    }
}

/// **The HEAP epoch table, now the TEST ORACLE** (EPOCHS-WIRE-1): the table the kernel shipped with (three boxed arrays) is kept, unchanged, as the specification the frame-backed [`EpochTable`] is proved
/// against (`epochtab.rs` differential test). It is compiled only for tests.
///
/// The table. See the module docs. Three parallel arrays, sorted by `(kind, id)` in slots `0..len`: `kinds[i]`, `ids[i]` and `eps[i]` are one slot. Plain integer arrays (not an array of structs)
/// because `vec![0; n]` of an integer is a `calloc`: the kernel pays nothing at creation for pages it never touches (a struct array would be written in full at every `Kernel::with_secret`,
/// and the proofs build millions of kernels).
#[cfg(test)]
pub struct EpochTableHeap {
    kinds: Box<[u8]>,
    ids: Box<[u64]>,
    eps: Box<[u32]>,
    len: usize,
    /// The epoch of every key that has no slot, and the lowest a key reserved from now on may start at. Never decreases, never wraps.
    floor: u32,
    /// Mints refused because the table was full or the floor exhausted.
    refused: u64,
}

#[cfg(test)]
impl EpochTableHeap {
    /// Three allocations of `EPOCH_CAP` entries, the only ones this table ever makes (zeroed, so lazily committed).
    pub fn new() -> Self {
        EpochTableHeap {
            kinds: vec![0u8; EPOCH_CAP].into_boxed_slice(),
            ids: vec![0u64; EPOCH_CAP].into_boxed_slice(),
            eps: vec![0u32; EPOCH_CAP].into_boxed_slice(),
            len: 0,
            floor: 0,
            refused: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn floor(&self) -> u32 {
        self.floor
    }

    /// Mints refused so far (full table or exhausted floor).
    pub fn refused(&self) -> u64 {
        self.refused
    }

    /// Binary search for `(kind, id)`. `Ok(i)`: it is in slot `i`. `Err(i)`: it would go in slot `i`. BOUND: at most [`EPOCH_PROBES`] iterations of a counted loop.
    fn find(&self, kind: u8, id: u64) -> Result<usize, usize> {
        let (mut lo, mut hi) = (0usize, self.len);
        for _ in 0..EPOCH_PROBES {
            if lo >= hi {
                break;
            }
            let mid = lo + (hi - lo) / 2;
            match (self.kinds.get(mid), self.ids.get(mid)) {
                (Some(&k), Some(&i)) if (k, i) < (kind, id) => lo = mid + 1,
                (Some(&k), Some(&i)) if (k, i) > (kind, id) => hi = mid,
                (Some(_), Some(_)) => return Ok(mid),
                _ => return Err(lo),
            }
        }
        Err(lo)
    }

    /// The epoch of `(kind, id)`'s slot, if it has one. BOUND: the search.
    pub fn slot_of(&self, kind: u8, id: u64) -> Option<u32> {
        let i = self.find(kind, id).ok()?;
        self.eps.get(i).copied()
    }

    /// The epoch of `(kind, id)`: its slot's, or the floor when it has none.
    pub fn epoch_of(&self, kind: u8, id: u64) -> u32 {
        match self.find(kind, id) {
            Ok(i) => self.eps.get(i).copied().unwrap_or(self.floor),
            Err(_) => self.floor,
        }
    }

    /// Give `(kind, id)` a slot at the floor if it has none. `true` when it has a slot afterwards. `false` (counted) when the table is full or the floor is exhausted:
    /// the caller must then NOT hand out a capability that could verify. BOUND: the search plus a shift of at most [`EPOCH_CAP`] slots.
    pub fn reserve(&mut self, kind: u8, id: u64) -> bool {
        let pos = match self.find(kind, id) {
            Ok(_) => return true,
            Err(p) => p,
        };
        if self.len >= EPOCH_CAP || self.floor >= EPOCH_MAX_LIVE {
            self.refused = self.refused.saturating_add(1);
            return false;
        }
        // open slot `pos`: shift pos..len up by one (counted: at most EPOCH_CAP iterations)
        let mut i = self.len;
        for _ in 0..EPOCH_CAP {
            if i <= pos {
                break;
            }
            let prev = (self.kinds.get(i - 1).copied(), self.ids.get(i - 1).copied(), self.eps.get(i - 1).copied());
            match (prev, self.kinds.get_mut(i), self.ids.get_mut(i), self.eps.get_mut(i)) {
                ((Some(pk), Some(pi), Some(pe)), Some(dk), Some(di), Some(de)) => {
                    *dk = pk;
                    *di = pi;
                    *de = pe;
                }
                _ => return false,
            }
            i -= 1;
        }
        match (self.kinds.get_mut(pos), self.ids.get_mut(pos), self.eps.get_mut(pos)) {
            (Some(dk), Some(di), Some(de)) => {
                *dk = kind;
                *di = id;
                *de = self.floor;
                self.len += 1;
                true
            }
            _ => false,
        }
    }

    /// Bump `(kind, id)`'s epoch IN PLACE. A reserved key: the new epoch (saturating at [`EPOCH_MAX_LIVE`]). An unreserved one: `None` and the table is untouched, so naming an id never costs a slot.
    /// INFALLIBLE for a reserved key: it never inserts. BOUND: the search.
    pub fn revoke(&mut self, kind: u8, id: u64) -> Option<u32> {
        let i = self.find(kind, id).ok()?;
        let e = self.eps.get_mut(i)?;
        *e = e.saturating_add(1).min(EPOCH_MAX_LIVE);
        Some(*e)
    }

    /// The object is gone: free its slot and raise the floor past its epoch, so a REUSED key starts above every capability that named this life. A no-op for a key with no slot.
    /// The floor saturates at [`EPOCH_DEAD`], which makes every later reservation refuse (never a wrap). BOUND: the search plus a shift of at most [`EPOCH_CAP`] slots.
    pub fn release(&mut self, kind: u8, id: u64) {
        let Ok(pos) = self.find(kind, id) else { return };
        let dead = self.eps.get(pos).copied().unwrap_or(self.floor);
        let mut i = pos;
        for _ in 0..EPOCH_CAP {
            if i + 1 >= self.len {
                break;
            }
            let next = (self.kinds.get(i + 1).copied(), self.ids.get(i + 1).copied(), self.eps.get(i + 1).copied());
            match (next, self.kinds.get_mut(i), self.ids.get_mut(i), self.eps.get_mut(i)) {
                ((Some(nk), Some(ni), Some(ne)), Some(dk), Some(di), Some(de)) => {
                    *dk = nk;
                    *di = ni;
                    *de = ne;
                }
                _ => break,
            }
            i += 1;
        }
        self.len = self.len.saturating_sub(1);
        self.floor = self.floor.max(dead).saturating_add(1);
    }
}

#[cfg(test)]
impl Default for EpochTableHeap {
    fn default() -> Self {
        Self::new()
    }
}

/// **THE REVOCATION-EPOCH TABLE, IN THE KERNEL'S OWN RESERVED FRAMES** (EPOCHS-WIRE-1, F6/F7 / F29; replaces the three heap arrays). The authority OWNS the table's memory: an [`ObjRam`] of its
/// own and the [`EpochFrames`] state over it, so `mint`, `verify`, `release_object` and `revoke_object` reach the table internally, with no object memory threaded through their callers and
/// no change to `CapVerifier`. The words are the [`crate::EPOCH_TABLE_FRAMES`] frames the kernel reserves at construction beside the share table:
///
/// * a kernel over REAL memory gets the window the arch layer attached, as a second view of the same physical memory ([`crate::PhysMem::sub_window`]), at the reserved frames' address;
/// * a MODEL-ARENA machine image (the firmware test kernel) gets a MIRROR: a separate zeroed buffer over just those frames (a 328 KB heap buffer that exists only in model-arena images; the release
///   images run over real memory and ship none);
/// * a host/test kernel keeps the words in a DENSE buffer over its own [`crate::EPOCH_TABLE_FRAMES`] frames (EPOCH-HOST-DUP-1): the SAME layout, and the same 328 KB, as the mirror above; it used to
///   be a sparse (address, word) emulation at 16 bytes a word (666 KB), a layout the machine does not ship.
///
/// Before any of these exists (a machine build, a mint before the window is attached) the table has no memory and every mint is REFUSED: it carries the dead epoch and never verifies.
pub struct EpochTable {
    ram: ObjRam,
    tab: EpochFrames,
    /// An external window (the arch layer's view, or a model-arena mirror) has been attached: a second one is refused.
    windowed: bool,
    /// The memory the table had before a window took it over (a host/test kernel's own dense buffer; nothing on a machine): kept ALIVE with the table and freed with the kernel, never dropped by
    /// `attach_window` (a destructor there is a census BLOCKED row). A boot scene that builds a kernel per script would otherwise leak one buffer per kernel.
    spare: Option<ObjRam>,
}

/// Where a host-emulated table's words are addressed (no physical meaning: the host emulation keys on it; the arena base is a model address no frame record shares with it).
const EPOCH_HOST_BASE: u64 = crate::space::FRAME_ARENA_BASE;

impl EpochTable {
    pub fn new() -> Self {
        #[cfg(any(test, feature = "host-emu"))]
        let mut ram = ObjRam::without_emulation();
        #[cfg(not(any(test, feature = "host-emu")))]
        let ram = ObjRam::without_emulation(); // the machine build attaches nothing here (no `mut`: the host-only attach below is absent)
        // EPOCH-HOST-DUP-1: host and test builds give the table the same dense buffer a model-arena machine image builds as its mirror (a refused attach hands the window back: forgotten, never dropped,
        // a destructor here is a census BLOCKED row; a buffer the heap cannot give leaves the table with no memory, so every mint is refused: fail closed, as on the machine)
        #[cfg(any(test, feature = "host-emu"))]
        if let Some(m) = crate::ModelRam::try_new_at(EPOCH_HOST_BASE, crate::epochtab::EPOCH_TABLE_FRAMES) {
            if let Err(back) = ram.attach(alloc::boxed::Box::new(m)) {
                core::mem::forget(back);
            }
        }
        // PLANT (`plant_epoch_host_dup`): the host table carries a SECOND table-sized buffer beside the first (the duplication this unit removed): a node's kernel is over its partition again
        #[cfg(all(any(test, feature = "host-emu"), feature = "plant_epoch_host_dup"))]
        if let Some(m) = crate::ModelRam::try_new_at(EPOCH_HOST_BASE, crate::epochtab::EPOCH_TABLE_FRAMES) {
            core::mem::forget(core::hint::black_box(m));
        }
        EpochTable { ram, tab: EpochFrames::new(EPOCH_HOST_BASE), windowed: false, spare: None }
    }

    /// Move the table onto `window`, at physical address `base`: the window becomes this table's memory and every live slot is COPIED across from the memory it had (a mint before the attach
    /// keeps its slot), the floor and the refusal count carry over. `false` when the window was refused (one is attached already: the window is leaked, never dropped here, a destructor would
    /// make this a census BLOCKED row) or refused a word of the move (the table is then poisoned: its floor is the end of the epoch range, so every later mint is refused). The memory the table
    /// had (a host/test kernel's own dense buffer; nothing on a machine) is leaked the same way. BOUND: one pass over at most [`EPOCH_CAP`] slots.
    pub(crate) fn attach_window(&mut self, window: alloc::boxed::Box<dyn crate::PhysMem>, base: u64) -> bool {
        if self.windowed {
            core::mem::forget(window);
            return false;
        }
        // The memory the table had is held in a ManuallyDrop from here on: this function never DROPS it (a destructor in this function is a census BLOCKED row, on the early exit and on the unwind
        // path alike); `self.ram` is a fresh object memory the window is attached to, the words are copied from the old one into it, and the old one is then PARKED in `self.spare` (freed with the
        // table, not leaked: a boot scene builds a kernel per script).
        let old = core::mem::ManuallyDrop::new(core::mem::replace(&mut self.ram, ObjRam::without_emulation()));
        if let Err(w) = self.ram.attach(window) {
            core::mem::forget(w);
            core::mem::forget(core::mem::replace(&mut self.ram, core::mem::ManuallyDrop::into_inner(old)));
            return false;
        }
        let mut next = EpochFrames::new(base);
        // PLANT (`plant_epoch_attach_no_copy`): the table starts empty on the window, so a capability minted before the attach is forgotten (its next revoke answers the floor)
        let ok = cfg!(feature = "plant_epoch_attach_no_copy") || next.rebase_from(&self.tab, &old, &mut self.ram);
        if !ok {
            next.poison();
        }
        self.windowed = true;
        core::mem::forget(core::mem::replace(&mut self.spare, Some(core::mem::ManuallyDrop::into_inner(old))));
        self.tab = next;
        ok
    }

    pub fn len(&self) -> usize {
        self.tab.len()
    }

    pub fn floor(&self) -> u32 {
        self.tab.floor()
    }

    /// Mints refused so far (full table, exhausted floor, or a memory that refused a word).
    pub fn refused(&self) -> u64 {
        self.tab.refused()
    }

    /// The epoch of `(kind, id)`'s slot, if it has one. BOUND: the search.
    pub fn slot_of(&self, kind: u8, id: u64) -> Option<u32> {
        self.tab.slot_of(&self.ram, kind, id)
    }

    /// The epoch of `(kind, id)`: its slot's, or the floor when it has none.
    pub fn epoch_of(&self, kind: u8, id: u64) -> u32 {
        self.tab.epoch_of(&self.ram, kind, id)
    }

    /// Give `(kind, id)` a slot at the floor if it has none (see `EpochFrames::reserve`).
    pub fn reserve(&mut self, kind: u8, id: u64) -> bool {
        self.tab.reserve(&mut self.ram, kind, id)
    }

    /// Bump `(kind, id)`'s epoch in place; never an insert (see `EpochFrames::revoke`).
    pub fn revoke(&mut self, kind: u8, id: u64) -> Option<u32> {
        self.tab.revoke(&mut self.ram, kind, id)
    }

    /// The object is gone: free its slot and raise the floor (see `EpochFrames::release`).
    pub fn release(&mut self, kind: u8, id: u64) {
        self.tab.release(&mut self.ram, kind, id)
    }

    /// TEST HOOK: the floor, set directly (the never-wraps tests drive it to the end of the epoch range).
    #[cfg(test)]
    pub(crate) fn set_floor_for_test(&mut self, f: u32) {
        self.tab.set_floor(f);
    }
}

impl Default for EpochTable {
    fn default() -> Self {
        Self::new()
    }
}

/// What a capability is, to this kernel (see [`KernelAuthority::status`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CapStatus {
    /// Authentic, within its rights, current generation, and its object is LIVE at the epoch the capability names.
    Valid,
    /// Authentic, but its object is LIVE and has been revoked since (its slot's epoch moved): a permission denial.
    Revoked,
    /// Authentic, but the object it named is GONE (its slot was released at death): the capability is invalid, as a deleted object's capabilities are in seL4, not a permission denial.
    Dead,
    /// Forged, edited, foreign, over its rights, from before a `revoke_all`, or a mint the table refused.
    Refused,
}

/// The kernel's capability authority: one `CapAuthority` (the MAC secret, the global generation, the monitors) plus the bounded [`EpochTable`]. Same method names as `CapAuthority`, so the
/// kernel's mint and verify call sites are unchanged.
pub struct KernelAuthority {
    inner: CapAuthority,
    epochs: RefCell<EpochTable>,
}

impl KernelAuthority {
    pub fn new(secret: [u8; 64]) -> Self {
        KernelAuthority { inner: CapAuthority::new512(secret), epochs: RefCell::new(EpochTable::new()) }
    }

    /// Mint a capability over `object`, reserving its epoch slot on the way. If no slot can be had the capability carries [`EPOCH_DEAD`] and never verifies (counted in [`KernelAuthority::refused_mints`]).
    pub fn mint(&self, kind: ObjKind, object: u64, rights: Rights) -> SealedCap {
        let k = kind_ix(kind);
        let epoch = match self.epochs.try_borrow_mut() {
            Ok(mut t) => {
                if t.reserve(k, object) {
                    t.epoch_of(k, object)
                } else {
                    EPOCH_DEAD
                }
            }
            Err(_) => EPOCH_DEAD,
        };
        self.inner.mint_at(kind, object, rights, epoch)
    }

    /// **CAP-REUSE-1: reserve the epoch slot of a NEW object at its birth**, so the key starts at the floor (above every capability of an earlier life of the same key) from the first instant, not at the first mint.
    /// `false` when the table is full or the floor is exhausted (counted in [`KernelAuthority::refused_mints`]): the caller must then REFUSE the creation.
    pub fn reserve_object(&self, kind: ObjKind, object: u64) -> bool {
        match self.epochs.try_borrow_mut() {
            Ok(mut t) => t.reserve(kind_ix(kind), object),
            Err(_) => false,
        }
    }

    /// Verify: the MAC, the rights, the generation, and the object's epoch from THIS table (a capability stamped [`EPOCH_DEAD`] never passes).
    pub fn verify(&self, cap: &SealedCap) -> bool {
        // A capability over a DEAD object verifies, as it always did: the dispatch then finds nothing at that id and answers `Invalid` (what a caller of a deleted object sees, as in seL4), instead of the
        // permission denial a REVOKED live object gives. This is safe because the kernel never reuses an object id (every id counter is monotone and saturating), so a dead id names nothing; and the
        // table is safe for a reused id anyway: a new reservation starts at the floor, above every capability of the old life, so those read `Revoked` (`tests` below pin both).
        matches!(self.status(cap), CapStatus::Valid | CapStatus::Dead)
    }

    /// The three-way answer behind [`KernelAuthority::verify`]. A capability whose MAC, rights or generation fail is [`CapStatus::Refused`] (never `Dead`: a forgery must not learn that an id is gone).
    /// Otherwise: the object has a slot: `Valid` if the capability's epoch is the slot's, else `Revoked`. The object has NO slot: its capability was minted over a slot that has since been released, so its
    /// epoch is BELOW the floor (a release always raises the floor past it): `Dead`. An epoch AT the floor with no slot is what an unreserved id reads: `Valid`; one ABOVE the floor cannot have been minted by this table: `Refused`. Same cost as `verify`: one
    /// search and a handful of compares.
    pub fn status(&self, cap: &SealedCap) -> CapStatus {
        if cap.object_epoch() == EPOCH_DEAD || !self.inner.verify_at(cap, cap.object_epoch()) {
            return CapStatus::Refused;
        }
        let Ok(t) = self.epochs.try_borrow() else { return CapStatus::Refused };
        match t.slot_of(kind_ix(cap.kind()), cap.object()) {
            Some(e) if e == cap.object_epoch() => CapStatus::Valid,
            Some(_) => CapStatus::Revoked,
            None if cap.object_epoch() < t.floor() => CapStatus::Dead,
            // no slot and the epoch IS the floor: what an unreserved id has always read (epoch 0 at floor 0). This table cannot have minted it for a live slot (a release raises the floor past
            // every epoch it frees), so it comes from an authority with the same secret and no state for the id (a twin kernel the differential proofs run): valid, exactly as before.
            None if cap.object_epoch() == t.floor() => CapStatus::Valid,
            None => CapStatus::Refused,
        }
    }

    /// Withdraw every capability over `object`, of every kind (the kernel's id spaces overlap, and `revoke_object_caps(id)` has always meant "everything named `id`"). Each kind's reserved slot is
    /// bumped in place (infallible, never an insert); an id with no slot of any kind changes nothing (no slot created, no `revoke_all` fallback). Returns the highest epoch reached, or the floor.
    pub fn revoke_object(&mut self, object: u64) -> u32 {
        let mut top: Option<u32> = None;
        // A counted loop over the six kinds (F29: the analyser bounds an indexed `while`, not an array `for` over a closure chain).
        let mut k = 0;
        while k < KINDS.len() {
            if let Some(e) = self.epochs.get_mut().revoke(kind_ix(KINDS[k]), object) {
                top = Some(match top {
                    Some(t) => t.max(e),
                    None => e,
                });
            }
            k += 1;
        }
        if top.is_some() {
            self.inner.note_revoked(object);
        }
        match top {
            Some(t) => t,
            None => self.epochs.get_mut().floor(),
        }
    }

    /// The object's current epoch: the highest over the kinds that have a slot for it, else the floor.
    pub fn object_epoch(&self, object: u64) -> u32 {
        match self.epochs.try_borrow() {
            Ok(t) => {
                let mut top: Option<u32> = None;
                // A counted loop over the six kinds, as in `revoke_object` (F29-CAP: the analyser bounds an indexed `while`, not an iterator `map` + `max` over a closure).
                let mut k = 0;
                while k < KINDS.len() {
                    let e = t.epoch_of(kind_ix(KINDS[k]), object);
                    // PLANT (feature `plant_f29_epoch_first_kind`): the last kind's epoch is taken instead of the highest, so a revoke of an id that has slots of two kinds reads the wrong epoch.
                    #[cfg(feature = "plant_f29_epoch_first_kind")]
                    {
                        top = Some(e);
                    }
                    #[cfg(not(feature = "plant_f29_epoch_first_kind"))]
                    {
                        top = Some(match top {
                            Some(m) => m.max(e),
                            None => e,
                        });
                    }
                    k += 1;
                }
                match top {
                    Some(m) => m,
                    None => t.floor(),
                }
            }
            Err(_) => EPOCH_DEAD,
        }
    }

    /// Withdraw every capability this kernel has ever minted. Returns the new generation.
    pub fn revoke_all(&mut self) -> u32 {
        self.inner.revoke_all()
    }

    /// Mint the capability of an IRQ HANDLER (`irqctl.rs`): `Device` kind, the handler's object id, NO epoch slot. The validity of a handler is its GENERATION (a revoke removes the
    /// line's entry, so every capability of the old generation fails `live_handler_line`), never an epoch bump, so reserving a slot for every generation would only grow the
    /// table; and the kernel holds the table inline: 256 extra slots were ~9.6 KB of the boot stack. The epoch stamped is the floor, which is what an unreserved key reads.
    /// The parameter is an [`IrqHandlerId`](crate::irqctl::IrqHandlerId), a type only `irqctl.rs` can construct (private field, private constructor, built from a line and a generation):
    /// this path can mint nothing but a handler capability, so it cannot become a way to mint an unrevocable capability for any other object (`tests/irqctl.rs` scans this file).
    pub(crate) fn mint_irq_handler(&self, h: crate::irqctl::IrqHandlerId, rights: Rights) -> SealedCap {
        let epoch = self.epoch_floor();
        self.inner.mint_at(ObjKind::Device, h.object(), rights, epoch)
    }

    /// The object of `kind` is gone (a task retired, a notification destroyed, a kernel object killed, a reply consumed): free its epoch slot and raise the floor.
    pub fn release_object(&mut self, kind: ObjKind, object: u64) {
        self.epochs.get_mut().release(kind_ix(kind), object);
    }

    /// EPOCHS-WIRE-1: give the epoch table its frames: the view `mem.sub_window(base, len)` offers (the arch layer's window over the reserved epoch frames), at their physical address. The live slots
    /// are copied across. `None` when the window offers no view (the table stays in its own emulation), `Some(false)` when the move was refused.
    #[allow(dead_code)] // the machine build's `attach_boot_reserve_model` (cfg boot_reserve, no host-emu) is its only caller
    pub(crate) fn attach_epoch_window(&mut self, window: alloc::boxed::Box<dyn crate::PhysMem>, base: u64) -> bool {
        self.epochs.get_mut().attach_window(window, base)
    }

    /// As [`KernelAuthority::attach_epoch_window`], taking the view from a window that offers one.
    pub(crate) fn attach_epoch_window_from(&mut self, mem: &dyn crate::PhysMem, base: u64, len: u64) -> Option<bool> {
        match mem.sub_window(base, len) {
            Some(w) => Some(self.epochs.get_mut().attach_window(w, base)),
            None => None,
        }
    }

    /// Slots in use.
    pub fn epoch_slots(&self) -> usize {
        self.epochs.try_borrow().map_or(0, |t| t.len())
    }

    /// The floor: the epoch of every key without a slot.
    pub fn epoch_floor(&self) -> u32 {
        self.epochs.try_borrow().map_or(EPOCH_DEAD, |t| t.floor())
    }

    /// Mints refused because the table was full or the floor exhausted.
    pub fn refused_mints(&self) -> u64 {
        self.epochs.try_borrow().map_or(0, |t| t.refused())
    }
}

impl CapVerifier for KernelAuthority {
    fn verify_cap(&self, cap: &SealedCap) -> bool {
        self.verify(cap)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::limits::{EPOCH_KIND_BOUNDS, MAX_TASKS};

    #[test]
    fn epoch_cap_is_the_sum_of_its_declared_kinds() {
        let sum: usize = EPOCH_KIND_BOUNDS.iter().map(|k| k.1).sum();
        assert_eq!(EPOCH_CAP, sum, "EPOCH_CAP must be the sum of the declared kinds: adding an object kind without a row (and so without capacity) fails here");
        assert_eq!(EPOCH_KIND_BOUNDS[0].1, MAX_TASKS, "the first kind is the task table, bounded by the real MAX_TASKS");
        assert!(EPOCH_KIND_BOUNDS.iter().all(|k| k.1 > 0));
        assert_eq!(EPOCH_PROBES, (usize::BITS - EPOCH_CAP.leading_zeros()) as usize);
    }

    #[test]
    fn a_reserved_id_is_bumped_in_place_and_an_unreserved_one_is_never_inserted() {
        let mut t = EpochTable::new();
        assert!(t.reserve(5, 7));
        assert_eq!(t.len(), 1);
        assert_eq!(t.epoch_of(5, 7), 0);
        assert_eq!(t.revoke(5, 7), Some(1));
        assert_eq!(t.revoke(5, 7), Some(2));
        assert_eq!(t.len(), 1, "revoke bumps in place");
        // an id nobody reserved: a holder merely NAMING ids never costs a slot, and the table is untouched
        for id in 1000..3000u64 {
            assert_eq!(t.revoke(5, id), None);
        }
        assert_eq!(t.len(), 1, "naming 2000 unreserved ids must not grow the table (PLANT (a): revoke that inserts exhausts it)");
        assert_eq!(t.epoch_of(5, 1500), t.floor());
    }

    #[test]
    fn revoke_is_infallible_on_a_full_table() {
        let mut t = EpochTable::new();
        for id in 0..EPOCH_CAP as u64 {
            assert!(t.reserve(5, id), "slot {id} of {EPOCH_CAP}");
        }
        assert_eq!(t.len(), EPOCH_CAP);
        assert!(!t.reserve(5, EPOCH_CAP as u64 + 5), "the next id is refused, counted");
        assert_eq!(t.refused(), 1);
        // the table is full and a revoke still lands (PLANT (c): a revoke that needs room fails open here)
        assert_eq!(t.revoke(5, 10), Some(1));
        assert_eq!(t.epoch_of(5, 10), 1);
        assert_eq!(t.len(), EPOCH_CAP);
    }

    #[test]
    fn a_released_id_that_is_reused_starts_above_every_capability_of_its_old_life() {
        let mut t = EpochTable::new();
        assert!(t.reserve(5, 5));
        for _ in 0..3 {
            t.revoke(5, 5);
        }
        let old_life = t.epoch_of(5, 5);
        assert_eq!(old_life, 3);
        t.release(5, 5);
        assert_eq!(t.len(), 0);
        assert!(t.floor() > old_life, "the floor is raised PAST the dead object's epoch (PLANT (b): not raising it lets a reused id revive an old cap)");
        assert!(t.reserve(5, 5));
        assert!(t.epoch_of(5, 5) > old_life, "the reused id starts above the old life: epoch {} vs old {}", t.epoch_of(5, 5), old_life);
        // and the id with no slot reads the floor, which is also above the old life
        t.release(5, 5);
        assert!(t.epoch_of(5, 5) > old_life);
    }

    #[test]
    fn the_floor_never_wraps_it_refuses() {
        let mut t = EpochTable::new();
        t.set_floor_for_test(EPOCH_MAX_LIVE - 1);
        assert!(t.reserve(5, 1));
        t.release(5, 1);
        assert_eq!(t.floor(), EPOCH_MAX_LIVE, "floor reached the last live epoch");
        assert!(!t.reserve(5, 2), "at the end of the epoch range a reservation is REFUSED");
        t.release(5, 2); // no slot: a no-op
        assert_eq!(t.floor(), EPOCH_MAX_LIVE);
        // saturate: a release at the top stays at the top, it does not wrap to 0 (PLANT (e): a wrapping floor revives old caps)
        t.set_floor_for_test(u32::MAX);
        assert!(t.reserve(5, 3) == false);
        t.set_floor_for_test(EPOCH_MAX_LIVE - 1);
        assert!(t.reserve(5, 3));
        t.release(5, 3);
        t.release(5, 3);
        assert!(t.floor() >= EPOCH_MAX_LIVE - 1, "never goes backwards: {}", t.floor());
    }

    #[test]
    fn the_authority_mints_reserves_verifies_and_revokes() {
        let mut a = KernelAuthority::new(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let c = a.mint(ObjKind::Task, 9, Rights::READ);
        assert!(a.verify(&c));
        assert_eq!(a.epoch_slots(), 1, "the mint reserved the slot");
        assert_eq!(a.revoke_object(9), 1);
        assert!(!a.verify(&c), "the revoked capability stops verifying");
        let d = a.mint(ObjKind::Task, 9, Rights::READ);
        assert!(a.verify(&d), "a capability minted after the revoke is valid");
        // naming an id nobody minted over: no slot, no change
        let before = a.epoch_slots();
        a.revoke_object(123_456);
        assert_eq!(a.epoch_slots(), before);
        // death: both capabilities of the dead life are gone, whatever their epoch
        a.release_object(ObjKind::Task, 9);
        assert!(a.verify(&d) && a.status(&d) == CapStatus::Dead, "a capability of a released object is DEAD: it still verifies (the dispatch then finds nothing and answers Invalid, as it always did)");
        let e = a.mint(ObjKind::Task, 9, Rights::READ);
        assert!(a.verify(&e) && !a.verify(&c) && !a.verify(&d), "the reused id verifies only its new capability");
    }

    #[test]
    fn a_mint_the_table_cannot_hold_never_verifies() {
        let mut a = KernelAuthority::new(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let mut held = alloc::vec::Vec::new();
        for id in 0..EPOCH_CAP as u64 {
            held.push(a.mint(ObjKind::Task, id, Rights::READ));
        }
        assert!(held.iter().all(|c| a.verify(c)));
        let over = a.mint(ObjKind::Task, EPOCH_CAP as u64 + 1, Rights::READ);
        assert!(!a.verify(&over), "a mint past the table's capacity is a capability that can never verify (PLANT (d): a mint that does not reserve is valid but unrevocable)");
        assert_eq!(a.refused_mints(), 1);
        // a revoke on the full table still works for every held capability
        assert_eq!(a.revoke_object(0), 1);
        assert!(!a.verify(&held[0]) && a.verify(&held[1]));
        // freeing one slot lets the next mint through
        a.release_object(ObjKind::Task, 1);
        let again = a.mint(ObjKind::Task, EPOCH_CAP as u64 + 1, Rights::READ);
        assert!(a.verify(&again));
    }
}

#[cfg(test)]
mod kind_tests {
    use super::*;

    #[test]
    fn the_same_id_of_two_kinds_is_two_independent_slots() {
        // the kernel's id spaces overlap: the death of a Memory object 3 must not free (or raise the floor under) the Task 3
        let mut a = KernelAuthority::new(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let task = a.mint(ObjKind::Task, 3, Rights::READ);
        let mem = a.mint(ObjKind::Memory, 3, Rights::READ);
        assert_eq!(a.epoch_slots(), 2, "one slot per (kind, id)");
        a.release_object(ObjKind::Memory, 3);
        assert!(a.verify(&task), "the task's capability survives the memory object's death (PLANT: keyed by id alone, this fails)");
        assert_eq!(a.status(&mem), CapStatus::Dead, "the dead memory object's capability is dead");
        // revoking an id means everything named by it, of every kind
        assert_eq!(a.revoke_object(3), 1);
        assert!(!a.verify(&task));
    }
}

#[cfg(test)]
mod status_tests {
    use super::*;

    const S: [u8; 64] = *b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001";

    #[test]
    fn dead_live_revoked_and_forged_are_four_different_answers() {
        let mut a = KernelAuthority::new(S);
        let cap = a.mint(ObjKind::Task, 4, Rights::READ);
        assert_eq!(a.status(&cap), CapStatus::Valid);
        // a LIVE object whose epoch moved: revoked
        a.revoke_object(4);
        assert_eq!(a.status(&cap), CapStatus::Revoked);
        let fresh = a.mint(ObjKind::Task, 4, Rights::READ);
        assert_eq!(a.status(&fresh), CapStatus::Valid);
        // the object dies: its capabilities are DEAD (invalid), not denied
        a.release_object(ObjKind::Task, 4);
        assert_eq!(a.status(&fresh), CapStatus::Dead, "a deleted object's capability is invalid");
        assert_eq!(a.status(&cap), CapStatus::Dead);
        // a forgery from another authority is refused, and never learns the id is gone
        let other = KernelAuthority::new(*b"synt.microkernel.test.secret.002synt.microkernel.test.secret.002");
        let alien = other.mint(ObjKind::Task, 4, Rights::READ);
        assert_eq!(a.status(&alien), CapStatus::Refused);
        // a mint the table refused never verifies
        assert_eq!(a.status(&a.inner.mint_at(ObjKind::Task, 4, Rights::READ, EPOCH_DEAD)), CapStatus::Refused);
        // the id reused: the old capabilities are REVOKED against the new life (the slot exists and is above them), never revived
        let reborn = a.mint(ObjKind::Task, 4, Rights::READ);
        assert_eq!(a.status(&reborn), CapStatus::Valid);
        assert_eq!(a.status(&cap), CapStatus::Revoked);
        assert_eq!(a.status(&fresh), CapStatus::Revoked, "PLANT: answering Valid for a below-the-slot epoch revives an old capability on a reused id");
    }
}

#[cfg(test)]
mod twin_tests {
    use super::*;

    #[test]
    fn a_capability_from_a_twin_authority_with_no_state_for_the_id_verifies_at_the_floor() {
        // the differential proofs run two kernels with the SAME secret and present one's capability to the other
        let s = *b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001";
        let a = KernelAuthority::new(s);
        let twin = KernelAuthority::new(s);
        let cap = a.mint(ObjKind::Endpoint, 5, Rights::READ);
        assert_eq!(twin.epoch_slots(), 0);
        assert_eq!(twin.status(&cap), CapStatus::Valid, "no slot in the twin, epoch == its floor (0): valid, as it was before the table");
        assert!(twin.verify(&cap));
        // once the twin's floor has risen past it (an object died there) the same capability is DEAD, and never Valid
        let mut twin = twin;
        let t = twin.mint(ObjKind::Task, 9, Rights::READ);
        twin.release_object(ObjKind::Task, 9);
        assert!(twin.epoch_floor() > 0 && twin.status(&t) == CapStatus::Dead);
        assert_eq!(twin.status(&cap), CapStatus::Dead);
    }
}

#[cfg(test)]
mod object_epoch_tests {
    use super::*;

    /// The iterator form `object_epoch` had before F29-CAP: the oracle the counted pass is held to.
    fn object_epoch_oracle(a: &KernelAuthority, object: u64) -> u32 {
        match a.epochs.try_borrow() {
            Ok(t) => KINDS.iter().map(|&k| t.epoch_of(kind_ix(k), object)).max().unwrap_or(t.floor()),
            Err(_) => EPOCH_DEAD,
        }
    }

    /// **The counted pass answers exactly as the iterator chain did**, over ids that hold a slot of one kind, of several kinds, of none, and after revokes and releases. PLANT
    /// (`plant_f29_epoch_first_kind`): the last kind's epoch is taken instead of the highest: this turns RED.
    #[test]
    fn the_counted_pass_over_the_kinds_equals_the_iterator_form() {
        let mut a = KernelAuthority::new(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        // ids 0..24: id i holds a slot of the kinds whose bit is set in `i % 64` (so every subset of the six kinds appears), minted in a mixed order
        for i in 0..24u64 {
            for (b, k) in KINDS.iter().enumerate() {
                if (i * 5 + 3) % 64 & (1 << b) != 0 {
                    let _ = a.mint(*k, i, Rights::READ);
                }
            }
        }
        let check = |a: &KernelAuthority, what: &str| {
            for id in 0..40u64 {
                assert_eq!(a.object_epoch(id), object_epoch_oracle(a, id), "{what}: id {id}");
            }
        };
        check(&a, "after minting");
        // revoke ids with several kinds (each kind's slot is bumped; the highest is the answer), twice for some
        for id in [1u64, 3, 5, 7, 11, 13, 17] {
            let _ = a.revoke_object(id);
            check(&a, "after a revoke");
        }
        let _ = a.revoke_object(3);
        check(&a, "after a second revoke");
        // a kind's slot released raises the floor: unreserved ids read the floor
        a.release_object(ObjKind::Task, 5);
        a.release_object(ObjKind::Memory, 7);
        check(&a, "after releases");
        // an id that holds slots of two kinds with DIFFERENT epochs: the answer is the higher one
        let hi = KernelAuthority::new(*b"synt.microkernel.test.secret.001synt.microkernel.test.secret.001");
        let _ = hi.mint(ObjKind::Memory, 9, Rights::READ);
        let _ = hi.mint(ObjKind::Endpoint, 9, Rights::READ);
        let mut hi = hi;
        hi.epochs.get_mut().revoke(kind_ix(ObjKind::Memory), 9);
        hi.epochs.get_mut().revoke(kind_ix(ObjKind::Memory), 9);
        let (m, e) = {
            let t = hi.epochs.borrow();
            (t.epoch_of(kind_ix(ObjKind::Memory), 9), t.epoch_of(kind_ix(ObjKind::Endpoint), 9))
        };
        assert!(m > e, "the two kinds hold different epochs ({m} vs {e})");
        assert_eq!(hi.object_epoch(9), m, "the highest epoch of the kinds that hold a slot");
        // a borrowed table reads as dead
        let _g = hi.epochs.borrow_mut();
        assert_eq!(hi.object_epoch(9), EPOCH_DEAD);
    }

    /// **EPOCH-HOST-DUP-1: a second window is refused, and the first one keeps the table.** The host table's own dense buffer is not a window: the FIRST external window takes the table (the live
    /// slot is copied across), a SECOND is refused (`false`, the table unchanged: its slot still answers).
    #[test]
    fn a_second_window_is_refused_and_the_first_keeps_the_table() {
        let base = EPOCH_HOST_BASE;
        let w = || alloc::boxed::Box::new(crate::ModelRam::try_new_at(base, crate::epochtab::EPOCH_TABLE_FRAMES).expect("the buffer"));
        let mut t = EpochTable::new();
        assert!(t.reserve(5, 7), "a mint before the attach");
        assert!(t.attach_window(w(), base), "the first window takes the table");
        assert_eq!(t.slot_of(5, 7), Some(t.floor()), "the live slot was copied across the move");
        assert!(!t.attach_window(w(), base), "a second window is refused");
        assert_eq!(t.slot_of(5, 7), Some(t.floor()), "and the first one still holds the table");
    }
}
