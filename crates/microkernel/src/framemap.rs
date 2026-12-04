// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **SUPERSEDED (U1/U14, lane SCHED-U5, 2026-11-10) by `chainstore.rs`:** every fixed-capacity object table (scheduling contexts, badged endpoints, signal slots) is now a `ChainStore`, whose records, check words and index are ALL in the frames. What stays here outside tests is the record codec trait [`FrameRec`], the fixed id list [`IdList`] and the bounds; the heap-guard `FMap` below is compiled only for tests, as the reference model the differential tests compare against.
//!
//! **THE SELF-HEAL RECORD TABLE WITH ITS WORKING COPY IN FRAMES** (F6/F7-h, lane SCHED-STATE, 2026-10-31 / 11-02; decision GMAP-STORE-A-1, option A). A `GMap` keeps every record's
//! working copy in a `BTreeMap` in the kernel heap. An `FMap` keeps the WORKING COPY as words in frames: the frame a record's region was charged for it (`insert_at`, seL4's property) or, for a
//! record made before the seal, a frame taken from the frame allocator for it (`insert_at` with `owned`), read and written through the same [`ObjRam`] seam notifications and the share table use (`objmem.rs`). It keeps only
//! the GUARDS (the check words that must agree with it) and the index. A record is a [`FrameRec`]: `Copy`, so a read hands the caller a copy and a mutation writes the record back when
//! its guard is dropped.
//!
//! * **The index and the guards are allocated ONCE, at creation, and never grown** (F6/F7 item 2; the epoch table's pattern, `epochs.rs`): a sorted array of `(id, pool slot)` pairs
//!   (two boxed arrays of `CAP` entries) searched by a COUNTED binary search of at most [`FMap::PROBES`] probes, and a pool of `CAP` guard records each holding a [`GuardedVec`] whose
//!   buffers were reserved for `T::CHILD_WORDS` words, so re-sealing a child list never allocates. An insert shifts the index up and a remove shifts it down, both COUNTED loops of at most
//!   `CAP` iterations. No `BTreeMap`, no per-record allocation after creation: every operation, [`FMap::members_where`] included (it answers in a fixed [`IdList`]), is a bounded loop over fixed storage.
//! * **Option A, explicit threading:** every access takes the `ObjRam` as an argument (`&ObjRam` to read, `&mut ObjRam` to write). A caller that holds the table in one `Kernel` field and
//!   the memory in another passes both by disjoint-field borrow (`self.o.scs.get_mut(&mut self.spaces.obj_ram, &id)`). No `Rc`, no `RefCell` (a heap allocation and a runtime borrow
//!   failure, both rejected by GMAP-STORE-A-1).
//! * **Same checks as `GMap`, by construction:** the consistency test, the re-seal and the repair are the `guardmap.rs` functions (`parts_consistent`, `parts_reseal`,
//!   `heal_parts`), run on a record assembled from the frame; the table is a different STORE, not a different rule. A differential test (`tests` below) runs one operation
//!   sequence against a `GMap` and an `FMap`.
//! * **Fail closed on the frame too:** a slot whose words do not describe a legal record (`FrameRec::from_words` says so), or that disagrees with the guards, reads as ABSENT and marks the
//!   table suspect; the scrubber repairs it from the guards (`heal_entry` always writes the repaired record back, so a junk word in an unused field is normalised away).
//! * **Fixed capacity:** `CAP` records; an insert of a NEW id into a full table is REFUSED ([`Full`]) and nothing changes. A removed record's slot is ZEROED.
//! * A window that refuses an access reads as zero (counted by `ObjRam`): the record then fails its check and reads as absent, never a panic.
use crate::guardmap::Rec;
#[cfg(test)]
use crate::guardmap::{gwords, heal_parts, mix, RecHeal, GUARD_WORDS, W_COUNT, W_FOLD};
#[cfg(test)]
use crate::objmem::ObjRam;
#[cfg(test)]
use synthyrion_kheal::{Guarded, GuardedArr, ReloadRefused};
#[cfg(test)]
use alloc::boxed::Box;
#[cfg(test)]
use alloc::vec::Vec;
#[cfg(test)]
use core::cell::Cell;
#[cfg(test)]
use core::marker::PhantomData;

/// Words of one slot (256 B: 16 slots to a 4 KiB frame).
pub(crate) const SLOT_WORDS: usize = 32;
/// Bytes of one slot.
#[cfg(test)]
pub(crate) const SLOT_BYTES: usize = SLOT_WORDS * 8;

/// The largest capacity any frame table (`FMap<T, CAP>`) is instantiated with (the badged-endpoint table). The analyser sees ONE body per `FMap` function, so its loop rows are stated
/// at this bound; the assertions below stop the build if a table is made larger, or if the probe count is not the formula.
pub(crate) const FMAP_MAX_CAP: usize = 256;
/// `floor(log2 FMAP_MAX_CAP) + 1`: the binary-search probes of the largest index.
pub(crate) const FMAP_MAX_PROBES: usize = 9;
const _: () = assert!(FMAP_MAX_PROBES == (usize::BITS - FMAP_MAX_CAP.leading_zeros()) as usize, "FMAP_MAX_PROBES is floor(log2 FMAP_MAX_CAP) + 1");
const _: () = assert!(crate::objects::MAX_SCHED_CONTEXTS <= FMAP_MAX_CAP && crate::MAX_BADGED_ENDPOINTS <= FMAP_MAX_CAP && crate::MAX_SIGNAL_SLOTS <= FMAP_MAX_CAP, "every frame table fits the bound its loop rows are stated at");

/// A record that can live in a slot.
pub(crate) trait FrameRec: Rec + Copy {
    /// The most child words a record holds (a scheduling context's refill array): the capacity each guard's child table is created with, so re-sealing never allocates.
    #[cfg(test)]
    const CHILD_WORDS: usize;
    /// The record as slot words (unused words are 0).
    fn to_words(&self) -> [u64; SLOT_WORDS];
    /// The record the slot words describe, and whether they describe a LEGAL one (`false`: a count past its array, a nonzero word that no field uses). The value is always usable
    /// (clamped) so the scrubber can repair from it; a reader treats an illegal slot as bad.
    fn from_words(w: &[u64; SLOT_WORDS]) -> (Self, bool);
}

/// The most child words a frame-table record holds (a scheduling context's refill array; a pair record has none). The assertion keeps it the one the context codec states.
#[cfg(test)]
pub(crate) const FMAP_MAX_CHILD_WORDS: usize = 16;
#[cfg(test)]
const _: () = assert!(FMAP_MAX_CHILD_WORDS == crate::objects::SC_REFILL_WORDS, "FMAP_MAX_CHILD_WORDS is the largest child list of a frame-table record");

/// **The frame-table child guard**: a FIXED array of [`FMAP_MAX_CHILD_WORDS`] guarded words and a length (F29-GUARD, GUARDEDVEC-CAP-1). It has no heap, so re-sealing a record's child list
/// ([`fm_reseal`], run by `FMut::drop`) cannot allocate, and a list longer than the bound is REFUSED ([`PlaceErr::Children`] at insert; an inconsistent record in `fm_consistent`).
#[cfg(test)]
pub(crate) type ChildGuard = GuardedArr<FMAP_MAX_CHILD_WORDS>;

/// The XOR-of-mix fold of a child list over at most [`FMAP_MAX_CHILD_WORDS`] words (a COUNTED loop): `guardmap::fold` for a list within that bound. A longer list is folded over its first
/// `FMAP_MAX_CHILD_WORDS` words only; such a record is refused by `fm_children_agree` and never reads as consistent.
#[cfg(test)]
fn fm_fold(children: &[u64]) -> u64 {
    let mut f = 0u64;
    for i in 0..FMAP_MAX_CHILD_WORDS {
        if let Some(c) = children.get(i) {
            f ^= mix(*c);
        }
    }
    f
}

/// **Re-seal the guarded copies of a frame-table record after a mutation, allocating nothing**: `guardmap::parts_reseal` over the fixed [`ChildGuard`]. COUNTED loops only (the eight scalar
/// words; the `FMAP_MAX_CHILD_WORDS` child words, in [`fm_children_agree`], [`fm_fold`] and the reload). A child list longer than the bound is REFUSED (`Err`, the child guard unchanged) and the
/// scalar guard still records the true count, so the record fails `fm_consistent` and reads as absent (fail closed); a record cannot reach it (`Sc` caps its list at the bound).
#[cfg(test)]
fn fm_reseal<T: Rec>(node: &T, g: &mut Guarded<GUARD_WORDS>, cg: &mut ChildGuard) -> Result<(), ReloadRefused> {
    let s = node.scalars();
    for i in 0..8 {
        if let Some(v) = s.get(i) {
            if g.raw(i) != Some(*v) {
                let _ = g.set(i, *v);
            }
        }
    }
    if fm_children_agree(node, cg) {
        return Ok(());
    }
    let c = node.children();
    let r = cg.reload(c);
    #[cfg(feature = "plant_fm_reseal_allocs")]
    {
        // PLANT: a heap copy of the list
        core::hint::black_box(alloc::vec::Vec::from(c));
    }
    let _ = g.set(W_COUNT, c.len() as u64);
    let _ = g.set(W_FOLD, fm_fold(c));
    r
}

/// The child list of `node` agrees with its content guard `cg` (length and every id): `guardmap::parts_children_agree` for a record whose child list is at most `FMAP_MAX_CHILD_WORDS`.
/// Its own function, with its own bounded loop, because the analyser keys a body by name and the generic one is also run over object headers, whose child lists have no fan-out limit; a
/// frame-table record claiming a longer list is not consistent (never a longer walk).
#[cfg(test)]
fn fm_children_agree<T: Rec>(node: &T, cg: &ChildGuard) -> bool {
    let c = node.children();
    if c.len() != cg.len() || c.len() > FMAP_MAX_CHILD_WORDS {
        return false;
    }
    for i in 0..FMAP_MAX_CHILD_WORDS {
        if i >= c.len() {
            break;
        }
        if cg.raw(i) != c.get(i).copied() {
            return false;
        }
    }
    true
}

/// The working copy `node` agrees with both guarded copies (scalar words, child count, child content): `guardmap::parts_consistent` for a frame-table record, with the child walk bounded
/// by `FMAP_MAX_CHILD_WORDS` (a unit test pins the two to the same answer).
#[cfg(test)]
fn fm_consistent<T: Rec>(node: &T, g: &Guarded<GUARD_WORDS>, cg: &ChildGuard) -> bool {
    let s = node.scalars();
    for i in 0..8 {
        if g.raw(i) != s.get(i).copied() {
            return false;
        }
    }
    g.raw(W_COUNT) == Some(node.children().len() as u64) && fm_children_agree(node, cg)
}

/// The address of word `w` of the record at `addr`; `None` for a word past the slot or an address that wraps.
#[cfg(test)]
fn word_at(addr: u64, w: usize) -> Option<u64> {
    if w >= SLOT_WORDS {
        return None;
    }
    addr.checked_add((w as u64).checked_mul(8)?)
}

/// Whether two record slots at `a` and `b` share a byte.
#[cfg(test)]
fn overlap(a: u64, b: u64) -> bool {
    a.abs_diff(b) < SLOT_BYTES as u64
}

/// Why a record could not be placed in a given frame.
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PlaceErr {
    /// The table holds `CAP` records already.
    Full,
    /// The id is in the table, or the slot would share a byte with another record's slot.
    Overlap,
    /// The record's child list is longer than the child guard holds (`FMAP_MAX_CHILD_WORDS`): refused, nothing written (F29-GUARD).
    Children,
}

/// A list of ids that does not fit: refused, nothing written (see [`IdList::push`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ListFull;

/// **A fixed-capacity list of ids** (F6/F7 gap 3): the answer of [`FMap::members_where`], an inline array of `CAP` ids and a length, so a scan of the table allocates nothing. A push
/// past `CAP` is REFUSED ([`ListFull`]) and the list is unchanged; it never grows and never truncates silently.
#[derive(Clone, Copy, Debug)]
pub(crate) struct IdList<const CAP: usize> {
    ids: [u64; CAP],
    len: usize,
}

impl<const CAP: usize> IdList<CAP> {
    pub(crate) const fn new() -> Self {
        IdList { ids: [0; CAP], len: 0 }
    }

    /// Append `id`; `Err(ListFull)` (nothing changed) when the list already holds `CAP` ids.
    pub(crate) fn push(&mut self, id: u64) -> Result<(), ListFull> {
        if self.len >= CAP {
            return Err(ListFull);
        }
        match self.ids.get_mut(self.len) {
            Some(slot) => {
                *slot = id;
                self.len = self.len.saturating_add(1);
                Ok(())
            }
            None => Err(ListFull),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Whether `id` is in the list: a COUNTED scan of the stored ids.
    pub(crate) fn contains(&self, id: u64) -> bool {
        for i in 0..CAP {
            if i >= self.len {
                break;
            }
            if self.ids.get(i) == Some(&id) {
                return true;
            }
        }
        false
    }

    /// The id at position `i`, or `None` past the end.
    pub(crate) fn get(&self, i: usize) -> Option<u64> {
        if i >= self.len {
            return None;
        }
        self.ids.get(i).copied()
    }

    #[cfg(test)]
    pub(crate) fn to_vec(&self) -> Vec<u64> {
        (0..self.len).filter_map(|i| self.get(i)).collect()
    }
}

/// A NEW id into a full table: refused, nothing written.
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Full;

/// One guard record of the pool. `used` says whether the pool slot belongs to a record; an unused one keeps its (empty) buffers for the next record.
#[cfg(test)]
#[derive(Clone, Debug)]
struct Meta {
    used: bool,
    /// Where the record's 32 words are: the first byte of the frame the record was placed in.
    addr: u64,
    /// `Some(model frame address)` when that frame was taken from the frame allocator for this record (a context made before the seal by the heap creator, which has no region to be
    /// charged to): the caller gives it back when the record goes. `None` when the frame was charged to a region (a retype).
    owned: Option<u64>,
    g: Guarded<GUARD_WORDS>,
    cg: ChildGuard,
}

#[cfg(test)]
impl Meta {
    fn empty() -> Self {
        Meta { used: false, addr: 0, owned: None, g: Guarded::new(0, 0), cg: ChildGuard::new(0, 0) }
    }
}

/// The table: the index and the guards live here; the records' working copies are in the frames.
#[cfg(test)]
pub(crate) struct FMap<T: FrameRec, const CAP: usize> {
    /// The ids in `0..len`, ascending; `slot_of[i]` is the pool slot of `ids[i]`. Both are `CAP` long from creation and never resized.
    ids: Box<[u64]>,
    slot_of: Box<[usize]>,
    pool: Box<[Meta]>,
    len: usize,
    pub(crate) faults: Cell<u64>,
    pub(crate) suspect: Cell<bool>,
    last_bad: Cell<u64>,
    _t: PhantomData<T>,
}

#[cfg(test)]
impl<T: FrameRec, const CAP: usize> Default for FMap<T, CAP> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
impl<T: FrameRec, const CAP: usize> FMap<T, CAP> {
    /// The most probes a search makes: `floor(log2 CAP) + 1` (a COUNTED loop; a search that fails to halve runs out of iterations).
    pub(crate) const PROBES: usize = (usize::BITS - CAP.leading_zeros()) as usize;

    /// The record type's child list fits the fixed child guard (a build error otherwise).
    const CHILD_FITS: () = assert!(T::CHILD_WORDS <= FMAP_MAX_CHILD_WORDS, "a frame-table record's child list fits the fixed child guard");

    /// The only allocations this table ever makes: two index arrays of `CAP` entries and `CAP` guard records (each with its FIXED child guard inline).
    pub(crate) fn new() -> Self {
        let () = Self::CHILD_FITS;
        let pool: Vec<Meta> = (0..CAP).map(|_| Meta::empty()).collect();
        FMap {
            ids: alloc::vec![0u64; CAP].into_boxed_slice(),
            slot_of: alloc::vec![0usize; CAP].into_boxed_slice(),
            pool: pool.into_boxed_slice(),
            len: 0,
            faults: Cell::new(0),
            suspect: Cell::new(false),
            last_bad: Cell::new(0),
            _t: PhantomData,
        }
    }

    /// **Binary search** of the sorted index: `Ok(i)` the id is at index `i`; `Err(i)` it would go at `i`. A COUNTED loop of at most [`FMap::PROBES`] iterations.
    fn find(&self, id: u64) -> Result<usize, usize> {
        let (mut lo, mut hi) = (0usize, self.len);
        for _ in 0..Self::PROBES {
            if lo >= hi {
                break;
            }
            let mid = lo.wrapping_add(hi.wrapping_sub(lo) >> 1);
            match self.ids.get(mid) {
                Some(&k) if k < id => lo = mid.wrapping_add(1),
                Some(&k) if k > id => hi = mid,
                Some(_) => return Ok(mid),
                None => return Err(lo),
            }
        }
        Err(lo)
    }

    /// The pool slot of record `id`.
    fn pool_slot(&self, id: u64) -> Option<usize> {
        match self.find(id) {
            Ok(i) => self.slot_of.get(i).copied(),
            Err(_) => None,
        }
    }

    fn meta(&self, id: u64) -> Option<&Meta> {
        let p = self.pool_slot(id)?;
        let m = self.pool.get(p)?;
        if m.used {
            Some(m)
        } else {
            None
        }
    }

    fn meta_mut(&mut self, id: u64) -> Option<&mut Meta> {
        let p = self.pool_slot(id)?;
        let m = self.pool.get_mut(p)?;
        if m.used {
            Some(m)
        } else {
            None
        }
    }

    /// Whether some used pool record\'s slot shares a byte with a slot at `addr`. A COUNTED loop over the `CAP` pool slots.
    fn overlaps_any(&self, addr: u64) -> bool {
        for p in 0..CAP {
            if let Some(m) = self.pool.get(p) {
                if m.used && overlap(m.addr, addr) {
                    return true;
                }
            }
        }
        false
    }

    /// Copy index entry `from` onto `to` (`false` when either is outside the arrays).
    fn copy_index(&mut self, from: usize, to: usize) -> bool {
        let (Some(&a), Some(&b)) = (self.ids.get(from), self.slot_of.get(from)) else { return false };
        match (self.ids.get_mut(to), self.slot_of.get_mut(to)) {
            (Some(da), Some(db)) => {
                *da = a;
                *db = b;
                true
            }
            _ => false,
        }
    }

    fn load(&self, ram: &ObjRam, addr: u64) -> (T, bool) {
        let mut w = [0u64; SLOT_WORDS];
        let mut ok = true;
        for (i, x) in w.iter_mut().enumerate() {
            match word_at(addr, i) {
                Some(pa) => *x = ram.peek(pa),
                None => ok = false,
            }
        }
        let (t, legal) = T::from_words(&w);
        (t, ok && legal)
    }

    fn store(&self, ram: &mut ObjRam, addr: u64, t: &T) {
        let w = t.to_words();
        for i in 0..SLOT_WORDS {
            if let (Some(pa), Some(x)) = (word_at(addr, i), w.get(i)) {
                ram.write(pa, *x);
            }
        }
    }

    fn scrub_slot(&self, ram: &mut ObjRam, addr: u64) {
        for i in 0..SLOT_WORDS {
            if let Some(pa) = word_at(addr, i) {
                ram.write(pa, 0);
            }
        }
    }

    fn note(&self, id: u64) {
        self.faults.set(self.faults.get().saturating_add(1)); // a fault COUNTER read by the scrubber, not a permission or range path
        self.suspect.set(true);
        self.last_bad.set(id);
    }

    /// The id of the most recent record a read found bad, once (0 when none).
    pub(crate) fn take_last_bad(&self) -> u64 {
        self.last_bad.replace(0)
    }

    /// The record `m` describes, if its frame words are legal and agree with its guards.
    fn checked(&self, ram: &ObjRam, m: &Meta) -> Option<T> {
        let (t, legal) = self.load(ram, m.addr);
        if legal && fm_consistent(&t, &m.g, &m.cg) {
            Some(t)
        } else {
            None
        }
    }

    /// Add a NEW id: take the first free pool slot, open index position `pos` by shifting the tail up (COUNTED, at most `CAP` iterations), and seal the guards for `node` IN PLACE (no
    /// allocation). `Full` when the table holds `CAP` records already or the id is present.
    fn add(&mut self, ram: &mut ObjRam, id: u64, node: &T, addr: u64, owned: Option<u64>) -> Result<(), Full> {
        let Err(pos) = self.find(id) else { return Err(Full) };
        if self.len >= CAP || node.children().len() > FMAP_MAX_CHILD_WORDS {
            return Err(Full);
        }
        let mut free = None;
        for p in 0..CAP {
            if let Some(m) = self.pool.get(p) {
                if !m.used {
                    free = Some(p);
                    break;
                }
            }
        }
        let Some(p) = free else { return Err(Full) };
        // seal the guards of the (still unused) pool slot FIRST: a refusal leaves the index untouched
        match self.pool.get_mut(p) {
            Some(m) => {
                m.g = Guarded::from_words(T::DOMAIN, id, gwords(node));
                if m.cg.reload_as(T::DOMAIN ^ 0x4348, id, node.children()).is_err() {
                    return Err(Full);
                }
            }
            None => return Err(Full),
        }
        let mut i = self.len;
        for _ in 0..CAP {
            if i <= pos {
                break;
            }
            let prev = i.saturating_sub(1);
            if !self.copy_index(prev, i) {
                return Err(Full);
            }
            i = prev;
        }
        match (self.ids.get_mut(pos), self.slot_of.get_mut(pos), self.pool.get_mut(p)) {
            (Some(di), Some(ds), Some(m)) => {
                *di = id;
                *ds = p;
                m.used = true;
                m.addr = addr;
                m.owned = owned;
            }
            _ => return Err(Full),
        }
        self.len = self.len.saturating_add(1);
        self.store(ram, addr, node);
        Ok(())
    }

    /// Drop record `id`'s index entry (shifting the tail down, COUNTED, at most `CAP` iterations) and free its pool slot. Returns the slot's address.
    fn take(&mut self, id: u64) -> Option<u64> {
        let pos = self.find(id).ok()?;
        let p = self.slot_of.get(pos).copied()?;
        let addr = self.pool.get_mut(p).filter(|m| m.used).map(|m| {
            m.used = false;
            m.addr
        })?;
        let mut i = pos;
        for _ in 0..CAP {
            let next = i.saturating_add(1);
            if next >= self.len {
                break;
            }
            if !self.copy_index(next, i) {
                break;
            }
            i = next;
        }
        self.len = self.len.saturating_sub(1);
        Some(addr)
    }

    /// **Insert a NEW record IN A FRAME** (F6/F7-h, seL4's property): its 32 words start at `addr`, the first byte of that frame. `owned` is `Some(model frame address)` when the frame was
    /// taken from the frame allocator for this record (the caller frees it when the record goes: [`FMap::owned_frame`]), `None` when a region was charged for it. Refused, with nothing
    /// written: [`PlaceErr::Full`] for a table at `CAP`; [`PlaceErr::Overlap`] for an id already present and for a slot that shares a byte with another record's slot (two records in one frame).
    pub(crate) fn insert_at(&mut self, ram: &mut ObjRam, id: u64, node: T, addr: u64, owned: Option<u64>) -> Result<(), PlaceErr> {
        if self.meta(id).is_some() || self.overlaps_any(addr) {
            return Err(PlaceErr::Overlap);
        }
        if self.len >= CAP {
            return Err(PlaceErr::Full);
        }
        if node.children().len() > FMAP_MAX_CHILD_WORDS {
            return Err(PlaceErr::Children);
        }
        self.add(ram, id, &node, addr, owned).map_err(|Full| PlaceErr::Full)
    }

    /// Whether record `id` is in a frame a region was charged for (not one taken from the allocator).
    pub(crate) fn in_charged_frame(&self, id: u64) -> bool {
        match self.meta(id) {
            Some(m) => m.owned.is_none(),
            None => false,
        }
    }

    /// The model address of the allocator frame record `id` owns, if it owns one (read BEFORE the record is removed, to give the frame back).
    pub(crate) fn owned_frame(&self, id: u64) -> Option<u64> {
        let m = self.meta(id)?;
        m.owned
    }

    /// Where record `id`'s words are.
    pub(crate) fn addr_of(&self, id: u64) -> Option<u64> {
        let m = self.meta(id)?;
        Some(m.addr)
    }

    /// CHECK ON READ: a copy of the record, or `None` when it is absent OR its frame disagrees with its guarded copy (fail closed, and the table is marked suspect).
    pub(crate) fn get(&self, ram: &ObjRam, id: &u64) -> Option<T> {
        let m = self.meta(*id)?;
        let r = self.checked(ram, m);
        if r.is_none() {
            self.note(*id);
        }
        r
    }

    /// CHECK ON READ for a mutation: the record, written back to its frame and re-sealed when the guard is dropped.
    pub(crate) fn get_mut<'a>(&'a mut self, ram: &'a mut ObjRam, id: &u64) -> Option<FMut<'a, T, CAP>> {
        let node = {
            let m = self.meta(*id)?;
            self.checked(ram, m)
        };
        let Some(node) = node else {
            self.note(*id);
            return None;
        };
        let key = *id;
        let m = self.meta_mut(key)?;
        let addr = m.addr;
        Some(FMut { m, ram, node, addr })
    }

    /// Remove and return a record that checks (its slot is zeroed). A record that does not stays, for `heal_entry` / containment.
    pub(crate) fn remove(&mut self, ram: &mut ObjRam, id: &u64) -> Option<T> {
        let node = {
            let m = self.meta(*id)?;
            self.checked(ram, m)
        };
        let Some(node) = node else {
            self.note(*id);
            return None;
        };
        let addr = self.take(*id)?;
        self.scrub_slot(ram, addr);
        Some(node)
    }

    pub(crate) fn contains_key(&self, id: &u64) -> bool {
        self.meta(*id).is_some()
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// The smallest id above `after` (the scrubber's cursor). BOUND: the search.
    pub(crate) fn next_id(&self, after: u64) -> Option<u64> {
        let pos = match self.find(after) {
            Ok(i) => i.saturating_add(1),
            Err(i) => i,
        };
        if pos >= self.len {
            return None;
        }
        self.ids.get(pos).copied()
    }

    /// Scalar word `k` of a record: from the working copy if it checks, else from the guarded copy if that word verifies.
    fn word_of(&self, ram: &ObjRam, m: &Meta, k: usize) -> Option<u64> {
        match self.checked(ram, m) {
            Some(t) => t.scalars().get(k).copied(),
            None if m.g.word_ok(k) => m.g.raw(k),
            None => None,
        }
    }

    /// Every record whose scalar word `k` is `value` (a checking record by its frame, a bad one by its guarded word if that verifies), ascending. A COUNTED loop over the index into a
    /// FIXED list: no allocation. At most `len <= CAP` ids match, so the list cannot overflow; were it ever to, the answer is the typed refusal [`ListFull`], never a truncated list.
    pub(crate) fn members_where(&self, ram: &ObjRam, k: usize, value: u64) -> Result<IdList<CAP>, ListFull> {
        let mut out = IdList::new();
        self.members_where_into(ram, k, value, &mut out)?;
        Ok(out)
    }

    /// [`FMap::members_where`] into a list the caller owns: nothing of the list's size is returned by value, so a caller with a large table holds ONE list in its frame, not two.
    pub(crate) fn members_where_into(&self, ram: &ObjRam, k: usize, value: u64, out: &mut IdList<CAP>) -> Result<(), ListFull> {
        for i in 0..self.len {
            let (Some(&id), Some(&p)) = (self.ids.get(i), self.slot_of.get(i)) else { break };
            // a `match`, no closure: the bound analysis costs a closure argument as unknown
            if let Some(m) = self.pool.get(p) {
                if m.used && self.word_of(ram, m, k) == Some(value) {
                    out.push(id)?;
                }
            }
        }
        Ok(())
    }

    /// Verify and repair one record (`guardmap.rs`, `heal_parts`). The repaired record is written back (unless the repair is a `Conflict`), so a junk word in the frame is normalised away.
    pub(crate) fn heal_entry(&mut self, ram: &mut ObjRam, id: u64) -> RecHeal {
        let Some(addr) = self.meta(id).map(|m| m.addr) else { return RecHeal::Missing };
        let (mut node, legal) = self.load(ram, addr);
        let Some(m) = self.meta_mut(id) else { return RecHeal::Missing };
        let mut how = heal_parts(&mut node, &mut m.g, &mut m.cg, id);
        if !legal && how == RecHeal::Clean {
            how = RecHeal::RestoredWorking;
        }
        if how != RecHeal::Conflict {
            self.store(ram, addr, &node);
        }
        how
    }

    /// TEST HOOK: flip a bit of the RAW frame word `w` of record `id` (any word, including one no field uses).
    #[cfg(test)]
    pub(crate) fn inject_frame_word(&self, ram: &mut ObjRam, id: u64, w: usize, bit: u32) -> bool {
        let Some(m) = self.meta(id) else { return false };
        let Some(pa) = word_at(m.addr, w) else { return false };
        let v = ram.peek(pa);
        ram.write(pa, v ^ (1u64 << (bit % 64)));
        true
    }

    /// TEST HOOK: the shape of the table's storage, `(index length, pool length, total capacity of the guards' child tables)`. It must never change after creation.
    #[cfg(test)]
    pub(crate) fn storage_signature(&self) -> (usize, usize, usize, usize) {
        (self.ids.len(), self.slot_of.len(), self.pool.len(), self.pool.iter().map(|m| m.cg.capacity()).sum())
    }

    /// TEST HOOK: the index is strictly ascending in `0..len`, every entry names a used pool slot, and no pool slot is named twice.
    #[cfg(test)]
    pub(crate) fn index_is_sound(&self) -> bool {
        let mut seen = alloc::vec![false; CAP];
        for i in 0..self.len {
            let (Some(&id), Some(&p)) = (self.ids.get(i), self.slot_of.get(i)) else { return false };
            if i > 0 && self.ids.get(i - 1).is_none_or(|prev| *prev >= id) {
                return false;
            }
            if !self.pool.get(p).is_some_and(|m| m.used) || seen.get(p).copied().unwrap_or(true) {
                return false;
            }
            seen[p] = true;
        }
        self.pool.iter().filter(|m| m.used).count() == self.len
    }
}

/// A mutable copy of a record that has checked; dropping it re-seals the guards and writes the record back to its frame.
#[cfg(test)]
pub(crate) struct FMut<'a, T: FrameRec, const CAP: usize> {
    m: &'a mut Meta,
    ram: &'a mut ObjRam,
    node: T,
    addr: u64,
}

#[cfg(test)]
impl<T: FrameRec, const CAP: usize> core::ops::Deref for FMut<'_, T, CAP> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.node
    }
}

#[cfg(test)]
impl<T: FrameRec, const CAP: usize> core::ops::DerefMut for FMut<'_, T, CAP> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.node
    }
}

#[cfg(test)]
impl<T: FrameRec, const CAP: usize> Drop for FMut<'_, T, CAP> {
    fn drop(&mut self) {
        // a refusal (a list past the bound) leaves the record inconsistent: it reads as absent (see `fm_reseal`)
        let _refused = fm_reseal(&self.node, &mut self.m.g, &mut self.m.cg);
        let w = self.node.to_words();
        for i in 0..SLOT_WORDS {
            if let (Some(x), Some(pa)) = (w.get(i), word_at(self.addr, i)) {
                self.ram.write(pa, *x);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::guardmap::GMap;

    const T_CAP: usize = 8;
    const T_KIDS: usize = 6;
    /// Where the tests put record `id`: its own 4 KiB frame.
    const FR: u64 = 0x5000_0000;

    /// Put `r` at record `id`'s frame, replacing a record already there (the heap map's insert replaces). A NEW id into a full table is the typed `Full`.
    fn put(f: &mut FMap<TRec, T_CAP>, ram: &mut ObjRam, id: u64, r: TRec) -> Result<(), Full> {
        if f.contains_key(&id) {
            let _ = f.remove(ram, &id);
        }
        f.insert_at(ram, id, r, FR + id * 4096, None).map_err(|_| Full)
    }

    /// The fixed child guard sealed for record `key` holding `r`'s child list (what the frame table keeps for it).
    fn child_guard(key: u64, r: &TRec) -> ChildGuard {
        let mut cg = ChildGuard::new(TRec::DOMAIN ^ 0x4348, key);
        assert!(cg.reload(r.children()).is_ok());
        cg
    }

    /// **The frame table's consistency test answers exactly as the generic one does.** `fm_consistent` is `guardmap::parts_consistent` with the child walk bounded by `FMAP_MAX_CHILD_WORDS`
    /// (its own function so the analyser can cost it); over every child count, and every single change to a sealed record (each scalar, each child, the count up and down), the two agree, and a
    /// record that claims more children than the bound is refused by the frame table's test alone.
    /// Planted fault: the child walk starts at word 1 (`0..` -> `1..`) -> a changed first child is accepted -> this goes RED.
    #[test]
    fn the_frame_tables_consistency_test_answers_exactly_as_the_generic_one_does() {
        use crate::guardmap::{parts_consistent, Entry};
        let mut checked = 0u32;
        for n in 0..=T_KIDS {
            let mut r = TRec { a: 3, b: 4, parent: 5, kids: [0; T_KIDS], n: n as u8 };
            for (i, k) in r.kids.iter_mut().enumerate() {
                *k = 100 + i as u64;
            }
            let e = Entry::new(7, r);
            let cg = child_guard(7, &r);
            assert!(fm_consistent(&e.node, &e.g, &cg), "a freshly sealed record is consistent (n = {n})");
            assert!(parts_consistent(&e.node, &e.g, &e.cg));
            let mut variants: Vec<TRec> = Vec::new();
            for field in 0..3 {
                let mut m = r;
                match field {
                    0 => m.a ^= 1,
                    1 => m.b ^= 1 << 40,
                    _ => m.parent = m.parent.wrapping_add(1),
                }
                variants.push(m);
            }
            for i in 0..n {
                let mut m = r;
                m.kids[i] ^= 1 << (i + 1);
                variants.push(m);
            }
            if n > 0 {
                let mut m = r;
                m.n = (n - 1) as u8;
                variants.push(m);
            }
            if n < T_KIDS {
                let mut m = r;
                m.n = (n + 1) as u8;
                variants.push(m);
            }
            for m in variants {
                assert_eq!(fm_consistent(&m, &e.g, &cg), parts_consistent(&m, &e.g, &e.cg), "the two tests agree on a changed record (n = {n}, {m:?})");
                assert!(!fm_consistent(&m, &e.g, &cg), "and a changed record is not consistent (n = {n}, {m:?})");
                checked += 1;
            }
        }
        assert!(checked >= 40, "the enumeration ran ({checked} changed records)");
        // a record that claims a longer child list than the frame tables hold is refused by the frame table's test (the generic walk would follow it)
        #[derive(Clone, Copy)]
        struct Wide {
            kids: [u64; FMAP_MAX_CHILD_WORDS + 4],
            n: usize,
        }
        impl Rec for Wide {
            const DOMAIN: u64 = 0x5749_4445;
            const PARENT_WORD: usize = usize::MAX;
            fn scalars(&self) -> [u64; 8] {
                [0; 8]
            }
            fn set_scalars(&mut self, _w: &[u64; 8]) -> bool {
                true
            }
            fn children(&self) -> &[u64] {
                self.kids.get(..self.n).unwrap_or(&[])
            }
            fn set_children(&mut self, _c: &[u64]) -> bool {
                false
            }
        }
        for n in [FMAP_MAX_CHILD_WORDS, FMAP_MAX_CHILD_WORDS + 1, FMAP_MAX_CHILD_WORDS + 4] {
            let w = Wide { kids: [9; FMAP_MAX_CHILD_WORDS + 4], n };
            let e = Entry::new(1, w);
            let mut cg = ChildGuard::new(Wide::DOMAIN ^ 0x4348, 1);
            assert_eq!(cg.reload(w.children()).is_ok(), n <= FMAP_MAX_CHILD_WORDS, "the fixed child guard refuses a list past the bound (n = {n})");
            assert!(parts_consistent(&e.node, &e.g, &e.cg), "the generic test follows any list (n = {n})");
            assert_eq!(fm_consistent(&e.node, &e.g, &cg), n <= FMAP_MAX_CHILD_WORDS, "the frame table's test refuses a list past the bound (n = {n})");
        }
    }

    /// A test record: two scalars, a parent word, up to six children.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct TRec {
        a: u64,
        b: u64,
        parent: u64,
        kids: [u64; T_KIDS],
        n: u8,
    }

    impl Rec for TRec {
        const DOMAIN: u64 = 0x5452_4543;
        const PARENT_WORD: usize = 2;
        fn scalars(&self) -> [u64; 8] {
            [self.a, self.b, self.parent, 0, 0, 0, 0, 0]
        }
        fn set_scalars(&mut self, w: &[u64; 8]) -> bool {
            self.a = w[0];
            self.b = w[1];
            self.parent = w[2];
            true
        }
        fn children(&self) -> &[u64] {
            self.kids.get(..usize::from(self.n)).unwrap_or(&[])
        }
        fn set_children(&mut self, c: &[u64]) -> bool {
            if c.len() > T_KIDS {
                return false;
            }
            self.kids = [0; T_KIDS];
            self.kids[..c.len()].copy_from_slice(c);
            self.n = c.len() as u8;
            true
        }
    }

    impl FrameRec for TRec {
        const CHILD_WORDS: usize = T_KIDS;
        fn to_words(&self) -> [u64; SLOT_WORDS] {
            let mut w = [0u64; SLOT_WORDS];
            w[0] = self.a;
            w[1] = self.b;
            w[2] = self.parent;
            w[3..3 + T_KIDS].copy_from_slice(&self.kids);
            w[3 + T_KIDS] = u64::from(self.n);
            w
        }
        fn from_words(w: &[u64; SLOT_WORDS]) -> (Self, bool) {
            let n = w[3 + T_KIDS];
            let legal = n <= T_KIDS as u64 && w[3 + T_KIDS + 1..].iter().all(|x| *x == 0);
            let used = usize::try_from(n).unwrap_or(usize::MAX).min(T_KIDS);
            let mut kids = [0u64; T_KIDS];
            kids[..used].copy_from_slice(&w[3..3 + used]);
            let tail_zero = w[3 + used..3 + T_KIDS].iter().all(|x| *x == 0);
            (TRec { a: w[0], b: w[1], parent: w[2], kids, n: used as u8 }, legal && tail_zero)
        }
    }

    fn rec(a: u64, kids: &[u64]) -> TRec {
        let mut r = TRec { a, b: a ^ 0x55, parent: a % 3, kids: [0; T_KIDS], n: 0 };
        assert!(r.set_children(kids));
        r
    }

    fn next(x: &mut u64) -> u64 {
        *x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *x >> 33
    }

    /// **The frame-held table behaves as the heap-held one.** One random sequence of inserts, reads, mutations, removals, member scans and repairs is run against a `GMap` and an
    /// `FMap`; every answer, the length and the id order must agree at every step, and a NEW id into a full `FMap` is the one place they differ (refused, nothing changes).
    /// Planted fault: `FMap::get` returns a stale copy -> the comparison goes RED within a few steps.
    #[test]
    fn the_frame_table_answers_exactly_as_the_heap_table_does() {
        let mut ram = ObjRam::new();
        let mut f: FMap<TRec, T_CAP> = FMap::new();
        let mut g: GMap<TRec> = GMap::default();
        let mut seed = 0x1234_5678_9ABC_DEF1u64;
        let mut refused = 0u32;
        for step in 0..40_000u32 {
            let id = 1 + next(&mut seed) % (T_CAP as u64 + 4);
            match next(&mut seed) % 7 {
                0 | 1 => {
                    let nk = (next(&mut seed) % (T_KIDS as u64 + 1)) as usize;
                    let kids: Vec<u64> = (0..nk).map(|_| next(&mut seed) % 50).collect();
                    let r = rec(next(&mut seed) % 1000, &kids);
                    if f.contains_key(&id) || f.len() < T_CAP {
                        assert!(put(&mut f, &mut ram, id, r).is_ok(), "step {step}");
                        g.insert(id, r);
                    } else {
                        assert_eq!(put(&mut f, &mut ram, id, r), Err(Full), "a new id into a full table is refused (step {step})");
                        refused += 1;
                    }
                }
                2 => assert_eq!(f.get(&ram, &id), g.get(&id).copied(), "get, step {step}"),
                3 => {
                    let v = next(&mut seed) % 1000;
                    let nk = (next(&mut seed) % 4) as usize;
                    let kids: Vec<u64> = (0..nk).map(|_| next(&mut seed) % 50).collect();
                    let fm = f.get_mut(&mut ram, &id).map(|mut m| {
                        m.a = v;
                        assert!(m.set_children(&kids));
                    });
                    let gm = g.get_mut(&id).map(|mut m| {
                        m.a = v;
                        assert!(m.set_children(&kids));
                    });
                    assert_eq!(fm.is_some(), gm.is_some(), "get_mut, step {step}");
                }
                4 => assert_eq!(f.remove(&mut ram, &id), g.remove(&id), "remove, step {step}"),
                5 => {
                    let k = (next(&mut seed) % 3) as usize;
                    let v = next(&mut seed) % 3;
                    assert_eq!(f.members_where(&ram, k, v).map(|l| l.to_vec()), Ok(g.members_where(k, v)), "members_where, step {step}");
                }
                _ => assert_eq!(f.heal_entry(&mut ram, id), g.heal_entry(id), "heal_entry on a clean table, step {step}"),
            }
            assert_eq!(f.len(), g.len(), "len, step {step}");
            assert_eq!(f.next_id(0), g.next_id(0), "first id, step {step}");
            assert_eq!(f.faults.get(), 0, "a clean run reads nothing bad (step {step})");
        }
        assert!(refused > 100, "the full-table refusal was exercised ({refused} times)");
        // every record survived in the frame exactly as the heap table holds it
        let mut at = 0;
        while let Some(id) = f.next_id(at) {
            assert_eq!(f.get(&ram, &id), g.get(&id).copied());
            at = id;
        }
    }

    /// A removed record leaves nothing behind in the frame (the slot is zeroed).
    /// Planted fault: `remove` forgets to scrub the slot -> this goes RED.
    #[test]
    fn a_removed_record_leaves_a_zero_slot() {
        let mut ram = ObjRam::new();
        let mut f: FMap<TRec, T_CAP> = FMap::new();
        put(&mut f, &mut ram, 5, rec(77, &[1, 2, 3])).unwrap();
        assert_ne!(ram.peek(FR + 5 * 4096), 0, "the record is words in the frame");
        assert!(f.remove(&mut ram, &5).is_some());
        for w in 0..SLOT_WORDS {
            assert_eq!(ram.peek(FR + 5 * 4096 + 8 * w as u64), 0, "word {w} of the vacated slot");
        }
    }

    /// **A bit flipped in the FRAME is caught and repaired from the guards.** Every word of the slot that a field or the count uses, and the words past them: the record reads as ABSENT
    /// (fail closed, table suspect), the scrubber's `heal_entry` restores it from the guards, and the next read returns the original.
    /// Planted fault: `get` skips the consistency check -> the flip reads back as a record and this goes RED.
    #[test]
    fn a_flipped_frame_word_fails_closed_and_is_repaired() {
        let orig = rec(1234, &[7, 8, 9]);
        for w in 0..(3 + T_KIDS + 1 + 2) {
            for bit in [0u32, 1, 17, 63] {
                let mut ram = ObjRam::new();
                let mut f: FMap<TRec, T_CAP> = FMap::new();
                put(&mut f, &mut ram, 9, orig).unwrap();
                assert!(f.inject_frame_word(&mut ram, 9, w, bit));
                assert_eq!(f.get(&ram, &9), None, "word {w} bit {bit}: a flipped frame reads as absent");
                assert!(f.suspect.get(), "and the table is suspect");
                assert_eq!(f.take_last_bad(), 9);
                let how = f.heal_entry(&mut ram, 9);
                assert!(matches!(how, RecHeal::RestoredWorking | RecHeal::ResealedGuard | RecHeal::RepairedGuard), "word {w} bit {bit}: {how:?}");
                assert_eq!(f.get(&ram, &9), Some(orig), "word {w} bit {bit}: repaired from the guards");
            }
        }
    }

    /// A record placed where its words wrap the address space: nothing legal is read back and the table is suspect, never a panic.
    #[test]
    fn a_slot_at_the_end_of_the_address_space_reads_as_absent_not_as_a_panic() {
        let mut ram = ObjRam::new();
        let mut f: FMap<TRec, T_CAP> = FMap::new();
        assert_eq!(f.insert_at(&mut ram, 3, rec(1, &[2]), u64::MAX - 8, None), Ok(()));
        assert_eq!(f.get(&ram, &3), None);
        assert!(f.suspect.get());
        assert!(f.index_is_sound());
    }

    /// **A record is placed in a frame only if nothing else is there**: a slot that shares a byte with another record's (two records in one frame), an id already present, and a table at
    /// capacity are each REFUSED with nothing written; a removed record frees its frame for another; an allocator-owned frame is reported for the caller to give back.
    /// Planted fault: the overlap test is dropped -> the second placement is accepted and this goes RED.
    #[test]
    fn a_placement_over_another_record_is_refused_and_writes_nothing() {
        let mut ram = ObjRam::new();
        let mut f: FMap<TRec, T_CAP> = FMap::new();
        let frame = 0x5000_0000u64;
        assert_eq!(f.insert_at(&mut ram, 1, rec(10, &[]), frame, None), Ok(()));
        assert_eq!(f.addr_of(1), Some(frame));
        assert!(f.in_charged_frame(1));
        assert_eq!(f.owned_frame(1), None);
        assert_eq!(f.insert_at(&mut ram, 2, rec(20, &[]), frame, None), Err(PlaceErr::Overlap), "the same frame twice");
        assert_eq!(f.insert_at(&mut ram, 2, rec(20, &[]), frame + SLOT_BYTES as u64 - 8, None), Err(PlaceErr::Overlap), "a slot sharing the last word");
        assert_eq!(f.insert_at(&mut ram, 2, rec(20, &[]), frame + 8, None), Err(PlaceErr::Overlap), "a slot inside another");
        assert_eq!(ram.peek(frame + 8), 10 ^ 0x55, "the first record is intact");
        assert_eq!(f.insert_at(&mut ram, 1, rec(30, &[]), frame + 4096, None), Err(PlaceErr::Overlap), "an id already present");
        assert_eq!(f.insert_at(&mut ram, 3, rec(30, &[]), frame + SLOT_BYTES as u64, Some(frame + SLOT_BYTES as u64)), Ok(()), "the next slot is free");
        assert!(!f.in_charged_frame(3), "an allocator-owned frame is not a charged one");
        assert_eq!(f.owned_frame(3), Some(frame + SLOT_BYTES as u64), "and is reported so the caller can give it back");
        for i in 0..(T_CAP as u64 - 2) {
            assert_eq!(f.insert_at(&mut ram, 10 + i, rec(i, &[]), frame + 4096 * (i + 1), None), Ok(()));
        }
        assert_eq!(f.insert_at(&mut ram, 99, rec(1, &[]), frame + 4096 * 50, None), Err(PlaceErr::Full), "a full table");
        // a removed record frees its frame for another placement, and leaves it zero
        assert!(f.remove(&mut ram, &1).is_some());
        assert_eq!(ram.peek(frame), 0);
        assert_eq!(f.insert_at(&mut ram, 99, rec(1, &[]), frame, None), Ok(()));
    }

    /// **The index is allocated once and never grows; it stays sorted, sound and the same shape as a heap map's.** 40,000 random inserts, removals and re-seals of child lists: the storage
    /// signature (index length, pool length, total child-table capacity of the guards) is exactly what creation made, and the index is strictly ascending with every entry on a distinct used pool slot.
    /// Planted faults: the binary search misses the last element / a remove leaves the tail unshifted / an insert past capacity allocates a larger index -> this goes RED.
    #[test]
    fn the_index_is_allocated_once_stays_sorted_and_never_grows() {
        let mut ram = ObjRam::new();
        let mut f: FMap<TRec, T_CAP> = FMap::new();
        let sig = f.storage_signature();
        assert_eq!(sig.0, T_CAP);
        assert_eq!(sig.2, T_CAP);
        assert!(sig.3 >= T_CAP * T_KIDS, "every guard's child table was reserved for the most a record holds");
        let mut seed = 0xFEED_FACE_CAFE_BEEFu64;
        let mut live: Vec<u64> = Vec::new();
        for step in 0..40_000u32 {
            let id = 1 + next(&mut seed) % 40;
            match next(&mut seed) % 4 {
                0 | 1 => {
                    let nk = (next(&mut seed) % (T_KIDS as u64 + 1)) as usize;
                    let kids: Vec<u64> = (0..nk).map(|_| next(&mut seed) % 9).collect();
                    let r = put(&mut f, &mut ram, id, rec(next(&mut seed) % 100, &kids));
                    match r {
                        Ok(()) => {
                            if !live.contains(&id) {
                                live.push(id);
                            }
                        }
                        Err(Full) => assert!(f.len() == T_CAP && !live.contains(&id), "refused only when full and the id is new (step {step})"),
                    }
                }
                2 => {
                    if f.remove(&mut ram, &id).is_some() {
                        live.retain(|x| *x != id);
                    }
                }
                _ => {
                    // a re-seal that changes the child list's length
                    let nk = (next(&mut seed) % (T_KIDS as u64 + 1)) as usize;
                    let kids: Vec<u64> = (0..nk).map(|_| next(&mut seed) % 9).collect();
                    if let Some(mut m) = f.get_mut(&mut ram, &id) {
                        assert!(m.set_children(&kids));
                    }
                }
            }
            assert!(f.index_is_sound(), "step {step}");
            assert_eq!(f.storage_signature(), sig, "the storage never changes shape (step {step})");
            assert_eq!(f.len(), live.len());
            assert!(f.len() <= T_CAP);
        }
        live.sort_unstable();
        let mut at = 0;
        let mut seen = Vec::new();
        while let Some(id) = f.next_id(at) {
            seen.push(id);
            at = id;
        }
        assert_eq!(seen, live, "next_id walks exactly the live ids in ascending order");
    }

    /// **A scan answers in a fixed list and refuses past its bound.** A full table all of whose records match returns every id, ascending, in the inline list (no `Vec`); a push onto a full
    /// list is `Err(ListFull)` with the list unchanged; `get` past the end is `None`.
    /// Planted faults: `push` skips the bound check / `members_where` drops its last id -> this goes RED.
    #[test]
    fn a_scan_returns_a_fixed_list_that_refuses_past_its_bound() {
        let mut ram = ObjRam::new();
        let mut f: FMap<TRec, T_CAP> = FMap::new();
        for id in 1..=T_CAP as u64 {
            let mut r = rec(id, &[]);
            r.parent = 7;
            assert_eq!(put(&mut f, &mut ram, id, r), Ok(()));
        }
        let all = f.members_where(&ram, 2, 7).expect("a full table fits its own list");
        assert_eq!(all.len(), T_CAP);
        assert_eq!(all.to_vec(), (1..=T_CAP as u64).collect::<Vec<u64>>(), "every matching id, ascending");
        assert_eq!(all.get(0), Some(1));
        assert_eq!(all.get(T_CAP - 1), Some(T_CAP as u64));
        assert_eq!(all.get(T_CAP), None, "past the end is None");
        assert!(f.members_where(&ram, 2, 99).expect("none").is_empty());
        let mut l: IdList<T_CAP> = IdList::new();
        for i in 0..T_CAP as u64 {
            assert_eq!(l.push(i + 10), Ok(()));
        }
        assert_eq!(l.push(999), Err(ListFull), "a push past CAP is refused");
        assert_eq!(l.len(), T_CAP, "and the list is unchanged");
        assert_eq!(l.get(T_CAP - 1), Some(T_CAP as u64 + 9));
    }

    // ── F29-GUARD (GUARDEDVEC-CAP-1): the child guard has a FIXED capacity, so a write-back never allocates and a list that does not fit is refused ──

    // The counting allocator these tests measure with is the ONE `#[global_allocator]` of this test binary, declared in `framelink.rs`'s tests (a binary has exactly one). If it is ever removed,
    // `synthyrion_testalloc::measure` PANICS with NOT INSTALLED: a red test, never a silent zero.

    /// A frame record whose child list can be made LONGER than the child guard holds (a fixed array of `FMAP_MAX_CHILD_WORDS + 4` ids and a length).
    const W_KIDS: usize = FMAP_MAX_CHILD_WORDS + 4;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct WRec {
        a: u64,
        kids: [u64; W_KIDS],
        n: usize,
    }

    impl Rec for WRec {
        const DOMAIN: u64 = 0x5752_4543;
        const PARENT_WORD: usize = usize::MAX;
        fn scalars(&self) -> [u64; 8] {
            [self.a, 0, 0, 0, 0, 0, 0, 0]
        }
        fn set_scalars(&mut self, w: &[u64; 8]) -> bool {
            self.a = w[0];
            true
        }
        fn children(&self) -> &[u64] {
            self.kids.get(..self.n).unwrap_or(&[])
        }
        fn set_children(&mut self, c: &[u64]) -> bool {
            if c.len() > W_KIDS {
                return false;
            }
            self.kids = [0; W_KIDS];
            self.kids[..c.len()].copy_from_slice(c);
            self.n = c.len();
            true
        }
    }

    impl FrameRec for WRec {
        const CHILD_WORDS: usize = FMAP_MAX_CHILD_WORDS;
        fn to_words(&self) -> [u64; SLOT_WORDS] {
            let mut w = [0u64; SLOT_WORDS];
            w[0] = self.a;
            w[1] = self.n as u64;
            w[2..2 + W_KIDS].copy_from_slice(&self.kids);
            w
        }
        fn from_words(w: &[u64; SLOT_WORDS]) -> (Self, bool) {
            let n = usize::try_from(w[1]).unwrap_or(usize::MAX);
            let used = n.min(W_KIDS);
            let mut kids = [0u64; W_KIDS];
            kids[..used].copy_from_slice(&w[2..2 + used]);
            (WRec { a: w[0], kids, n: used }, n <= W_KIDS)
        }
    }

    fn wrec(a: u64, n: usize) -> WRec {
        let mut kids = [0u64; W_KIDS];
        for (i, k) in kids.iter_mut().enumerate().take(n) {
            *k = 1000 + i as u64;
        }
        WRec { a, kids, n }
    }

    /// **A record with more children than the child guard holds is REFUSED, and nothing changes** (RED on the unfixed tree: the heap guard GREW to hold it and the insert succeeded). The bound itself is
    /// accepted; the refusal leaves the table's length, its index and the storage of every guard exactly as they were, so a second, valid insert still works.
    /// Planted fault: the insert's bound check removed (`> FMAP_MAX_CHILD_WORDS` dropped) -> the over-long record is accepted or the reload's refusal is the only stop and the index moved -> this goes RED.
    #[test]
    fn a_record_with_more_children_than_the_guard_holds_is_refused_and_nothing_changes() {
        let mut ram = ObjRam::new();
        let mut f: FMap<WRec, 4> = FMap::new();
        let sig = f.storage_signature();
        for n in [FMAP_MAX_CHILD_WORDS + 1, FMAP_MAX_CHILD_WORDS + 4] {
            let r = f.insert_at(&mut ram, 1, wrec(7, n), FR, None);
            assert!(r.is_err(), "{n} children do not fit the child guard: refused");
            assert_eq!(r, Err(PlaceErr::Children), "and the reason is the child bound, not a full table"); // NEW-API
            assert_eq!(f.len(), 0, "nothing was inserted (n = {n})");
            assert!(f.get(&ram, &1).is_none(), "no record appears (n = {n})");
            assert_eq!(f.storage_signature(), sig, "no guard storage grew (n = {n})");
            assert!(f.index_is_sound());
        }
        assert!(f.insert_at(&mut ram, 1, wrec(7, FMAP_MAX_CHILD_WORDS), FR, None).is_ok(), "the bound itself fits");
        assert_eq!(f.get(&ram, &1), Some(wrec(7, FMAP_MAX_CHILD_WORDS)));
        assert_eq!(f.storage_signature(), sig);
    }

    /// **A write-back that leaves a list past the bound is refused and the record reads as ABSENT** (fail closed), never as a truncated or saturated list; the repair restores it from the child guard
    /// (which still holds the last sealed list), and the guard's storage never moves.
    #[test]
    fn an_overfilled_child_list_in_a_write_back_is_refused_and_the_record_is_repaired_from_the_guard() {
        let mut ram = ObjRam::new();
        let mut f: FMap<WRec, 4> = FMap::new();
        let sig = f.storage_signature();
        f.insert_at(&mut ram, 1, wrec(7, 3), FR, None).expect("a record");
        {
            let mut m = f.get_mut(&mut ram, &1).expect("a record that checks");
            m.n = FMAP_MAX_CHILD_WORDS + 1; // OVERFILL the guard
        }
        assert_eq!(f.storage_signature(), sig, "the child guard did not grow");
        assert!(f.get(&ram, &1).is_none(), "an over-long list is refused: the record reads as absent, not truncated");
        assert_eq!(f.heal_entry(&mut ram, 1), RecHeal::RestoredWorking, "the repair restores the last sealed list from the child guard");
        assert_eq!(f.get(&ram, &1), Some(wrec(7, 3)));
        assert_eq!(f.storage_signature(), sig);
    }

    /// **A write-back allocates NOTHING.** `FMut::drop` re-seals the guards over every child count 0..=T_KIDS, in a measured scope: zero allocations. A control allocation in the same scope is counted (so
    /// the measurement can fail). Planted fault: `fm_reseal` takes a heap copy of the list (feature `plant_fm_reseal_allocs`) -> this goes RED.
    #[test]
    fn a_frame_table_write_back_never_allocates() {
        let mut ram = ObjRam::new();
        let mut f: FMap<TRec, T_CAP> = FMap::new();
        f.insert_at(&mut ram, 1, rec(3, &[]), FR + 4096, None).expect("a record");
        let ((), control) = synthyrion_testalloc::measure(|| drop(std::hint::black_box(Vec::<u64>::with_capacity(4))));
        assert!(control.allocs >= 1, "the measurement sees an allocation ({control})");
        let ((), c) = synthyrion_testalloc::measure(|| {
            for round in 0..4u64 {
                for n in 0..=T_KIDS {
                    let mut m = f.get_mut(&mut ram, &1).expect("a record that checks");
                    m.a = round * 10 + n as u64;
                    let ids = [11u64, 12, 13, 14, 15, 16];
                    assert!(m.set_children(ids.get(..n).unwrap_or(&[])));
                }
            }
        });
        assert_eq!(c.allocs, 0, "FMut::drop re-sealed {} times and allocated: {c}", 4 * (T_KIDS + 1));
        assert!(f.get(&ram, &1).is_some_and(|r| r.n == T_KIDS as u8), "the records were really written back");
    }

    /// **`fm_reseal` leaves exactly what the generic `parts_reseal` leaves**, for every change of child count (old list length x new list length) and a scalar change: every scalar-guard word, the
    /// child count, the fold, the child words and the child guard's length are equal, and every word verifies.
    #[test]
    fn fm_reseal_leaves_exactly_what_parts_reseal_leaves() {
        use crate::guardmap::{parts_reseal, Entry};
        let mut compared = 0u32;
        for from in 0..=T_KIDS {
            for to in 0..=T_KIDS {
                let r0 = rec(5, &(0..from as u64).map(|i| 40 + i).collect::<Vec<_>>());
                let mut r1 = rec(6, &(0..to as u64).map(|i| 90 + i).collect::<Vec<_>>());
                r1.parent = 9;
                let mut e = Entry::new(7, r0);
                let mut g2 = Guarded::from_words(TRec::DOMAIN, 7, gwords(&r0));
                let mut cg2 = ChildGuard::new(TRec::DOMAIN ^ 0x4348, 7);
                assert!(cg2.reload(r0.children()).is_ok());
                parts_reseal(&r1, &mut e.g, &mut e.cg, 7);
                assert!(fm_reseal(&r1, &mut g2, &mut cg2).is_ok());
                for i in 0..GUARD_WORDS {
                    assert_eq!(e.g.raw(i), g2.raw(i), "scalar-guard word {i} ({from} -> {to})");
                    assert!(g2.word_ok(i));
                }
                assert_eq!(e.cg.raw_words(), cg2.raw_words(), "child words ({from} -> {to})");
                assert_eq!(e.cg.len(), cg2.len());
                assert!((0..cg2.len()).all(|i| cg2.word_ok(i)) && cg2.parity_ok() && g2.parity_ok());
                assert!(fm_consistent(&r1, &g2, &cg2), "the re-sealed record is consistent ({from} -> {to})");
                compared += 1;
            }
        }
        assert_eq!(compared as usize, (T_KIDS + 1) * (T_KIDS + 1));
    }
}
