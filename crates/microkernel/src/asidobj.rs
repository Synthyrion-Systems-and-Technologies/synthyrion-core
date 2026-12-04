// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F21 / B13 U1: the kernel's ASID bookkeeping.** One `ASIDControl` (held by the root task) mints ASID pools; each pool owns a DISJOINT range of the 4,095 hardware PCIDs; an
//! address space is assigned to one pool and gets a PCID from that pool's range at its first switch. The DECISIONS (generation scheme, flush kinds) are `synthyrion_vmm::asid`; this file is
//! the tables around them.
//!
//! **Why the control exists (a defect measured on main before this unit):** two pools made by the old `retype(AsidPool)` each counted PCIDs from 1, so a space of pool A and a space of
//! pool B could both hold PCID 1 and share TLB entries. Ranges are now carved out by the one table here, so no two live pools share a PCID.
//!
//! **Bounded, no heap:** `MAX_ASID_POOLS` pools, `MAX_ASID_SPACES` assignments and `MAX_TLB_PENDING` queued invalidations are WORDS in the [`ASID_CONTROL_FRAMES`] frames the control is charged
//! (F28d: they were three `Vec`s of 38,912 B reserved on the kernel heap when the control was minted); a full table is the named refusal `ObjError::Exhausted`. Lookups are linear scans, bounded by
//! those numbers. The control's death takes the tables with it (its frames go back to its untyped, zeroed first).
//!
//! **TLB statement.** The kernel models ONE TLB; the arch layer executes the flushes (and, on SMP, on every core). Destroying a pool (revoking its untyped, or deleting the pool) releases
//! its spaces and its PCID range and OWES a full TLB flush: the next `switch` of any space answers `FlushAll`, whatever the pool would have said, so no translation cached under a PCID of
//! the dead pool survives into anything that runs afterwards. A space that lost its pool has no PCID: `switch` is `Invalid` for it, and the arch rule is "run it as PCID 0 with a flush on
//! every switch-in" (its own unmaps name no PCID to invalidate). The PCIDs themselves are NOT reused until a fresh assignment, whose first switch flushes that PCID (the pool's own rule).

use crate::objmem::ObjRam;
use crate::ObjError;
use synthyrion_vmm::asid::{AsidPool, SpaceAsid, SwitchKind, PCID_COUNT};

// The arithmetic below assumes these, checked at COMPILE time: PCID 0 is the kernel's so at least one more must exist, and every PCID fits a `u16`.
const _: () = assert!(PCID_COUNT >= 2 && PCID_COUNT <= (u16::MAX as u32) + 1, "the PCID space must hold the kernel's PCID 0 plus at least one more, and fit a u16");

/// The most ASID pools that exist at once.
pub const MAX_ASID_POOLS: usize = 64;
/// The most address spaces that are assigned to a pool at once.
pub const MAX_ASID_SPACES: usize = 1024;
/// The most TLB invalidations the kernel queues for the arch layer between two drains; a further one turns the next drain into "flush everything".
pub const MAX_TLB_PENDING: usize = 256;

/// Words of one pool slot: `[object id, base | size << 16 | max << 32, last, generation]`.
const POOL_WORDS: usize = 4;
/// Words of one space slot: `[root, pool object id, local PCID, generation]`.
const SPACE_WORDS: usize = 4;
/// Words of one queued invalidation: `[pcid, vaddr]`.
const PEND_WORDS: usize = 2;
const POOLS_OFF: usize = 0;
const SPACES_OFF: usize = POOLS_OFF + MAX_ASID_POOLS * POOL_WORDS * 8;
const PEND_OFF: usize = SPACES_OFF + MAX_ASID_SPACES * SPACE_WORDS * 8;
/// Bytes of the three tables together (38,912: the heap the control kept before F28d unit ASID).
const TABLE_BYTES: usize = PEND_OFF + MAX_TLB_PENDING * PEND_WORDS * 8;
/// **The frames the ASID control is charged** (F28d: AsidControl state in its own frames): `ceil(TABLE_BYTES / 4096)`, derived from the three capacities, never typed.
pub const ASID_CONTROL_FRAMES: usize = TABLE_BYTES.div_ceil(crate::space::FRAME_SIZE as usize);

/// One TLB invalidation the arch layer owes: drop the translation of `vaddr` cached under `pcid` (`invpcid` single-address; PCID 0 is the kernel's, used by every space that has no PCID).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TlbInval {
    pub pcid: u16,
    pub vaddr: u64,
}

/// What `take_tlb_invalidations` handed over: `n` entries are in the caller's buffer; `flush_all` says the queue overflowed (or the buffer was too small): drop every translation, the entries are then redundant
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TlbDrain {
    pub n: usize,
    pub flush_all: bool,
}

/// One pool, read out of its slot.
#[derive(Clone, Debug)]
struct PoolSlot {
    /// The pool object's id.
    obj: u64,
    /// The first hardware PCID of the pool's range (1..=4095).
    base: u16,
    size: u16,
    pool: AsidPool,
}

impl PoolSlot {
    /// One past the pool's last hardware PCID. Saturating is the right behaviour: a `u16` base plus a `u16` size cannot reach `u32::MAX`, and if it ever did, "past everything" is the safe answer.
    fn end(&self) -> u32 {
        u32::from(self.base).saturating_add(u32::from(self.size))
    }

    /// The hardware PCID of the pool-local PCID `local` (`1..=size`): `base + local - 1`, refused (`None`) for local 0, for one past the pool's size, and on any overflow.
    fn hardware(&self, local: u16) -> Option<u16> {
        if local == 0 || local > self.size {
            return None;
        }
        self.base.checked_add(local)?.checked_sub(1)
    }
}

/// One assigned space, read out of its slot.
#[derive(Clone, Debug)]
struct SpaceSlot {
    root: u64,
    pool_obj: u64,
    /// The pool-LOCAL PCID (`1..=size`) and generation.
    state: SpaceAsid,
}

/// The kernel's ASID tables: the SCALARS (the control's id and where its frames are, the three counts, two flags) live here; the pool, space and invalidation tables are WORDS in the frames the control was charged
/// ([`ASID_CONTROL_FRAMES`]), read and written through the object-memory window exactly as the share table is (`sharetab.rs`). The first `np` / `ns` / `nq` slots of each table are occupied (compacted), the rest zero.
#[derive(Clone, Debug, Default)]
pub(crate) struct AsidTable {
    /// The object id of the live `ASIDControl` (there is at most one).
    control: Option<u64>,
    /// The (real) address of the control's first frame; 0 = no control.
    base: u64,
    np: usize,
    ns: usize,
    nq: usize,
    /// A pool died since the last switch: the next switch flushes everything.
    flush_owed: bool,
    /// U2: the queue overflowed (or has no capacity): the arch layer must flush EVERYTHING at the next drain. A coarser answer, never a dropped one.
    pending_all: bool,
    /// Set by `asid_pool_make` for the duration of its retype: the PCID base the new pool object takes.
    pub(crate) make_next: Option<u16>,
    /// F23 U5: per-core TLB state (empty: SMP off). `tlbcores.rs`.
    pub(crate) cores: crate::tlbcores::CoreTlbs,
}

impl AsidTable {
    pub(crate) fn control(&self) -> Option<u64> {
        self.control
    }

    /// The address of word `w` of slot `i` of the table at byte offset `off` with `per` words a slot, or `None` with no control or an address that wraps.
    fn wa(&self, off: usize, per: usize, i: usize, w: usize) -> Option<u64> {
        if self.base == 0 {
            return None;
        }
        let words = i.checked_mul(per)?.checked_add(w)?;
        self.base.checked_add((off as u64).checked_add((words as u64).checked_mul(8)?)?)
    }

    fn rd(&self, ram: &ObjRam, off: usize, per: usize, i: usize, w: usize) -> u64 {
        match self.wa(off, per, i, w) {
            Some(pa) => ram.peek(pa),
            None => 0,
        }
    }

    fn wr(&self, ram: &mut ObjRam, off: usize, per: usize, i: usize, w: usize, v: u64) {
        if let Some(pa) = self.wa(off, per, i, w) {
            ram.write(pa, v);
        }
    }

    fn read_pool(&self, ram: &ObjRam, i: usize) -> PoolSlot {
        let meta = self.rd(ram, POOLS_OFF, POOL_WORDS, i, 1);
        let (base, size, max) = ((meta & 0xFFFF) as u16, ((meta >> 16) & 0xFFFF) as u16, ((meta >> 32) & 0xFFFF) as u16);
        PoolSlot { obj: self.rd(ram, POOLS_OFF, POOL_WORDS, i, 0), base, size, pool: AsidPool::restore(self.rd(ram, POOLS_OFF, POOL_WORDS, i, 2) as u16, max, self.rd(ram, POOLS_OFF, POOL_WORDS, i, 3)) }
    }

    fn write_pool(&self, ram: &mut ObjRam, i: usize, p: &PoolSlot) {
        self.wr(ram, POOLS_OFF, POOL_WORDS, i, 0, p.obj);
        self.wr(ram, POOLS_OFF, POOL_WORDS, i, 1, u64::from(p.base) | (u64::from(p.size) << 16) | (u64::from(p.pool.max()) << 32));
        self.wr(ram, POOLS_OFF, POOL_WORDS, i, 2, u64::from(p.pool.last()));
        self.wr(ram, POOLS_OFF, POOL_WORDS, i, 3, p.pool.generation());
    }

    fn zero_pool(&self, ram: &mut ObjRam, i: usize) {
        for w in 0..POOL_WORDS {
            self.wr(ram, POOLS_OFF, POOL_WORDS, i, w, 0);
        }
    }

    fn read_space(&self, ram: &ObjRam, i: usize) -> SpaceSlot {
        SpaceSlot {
            root: self.rd(ram, SPACES_OFF, SPACE_WORDS, i, 0),
            pool_obj: self.rd(ram, SPACES_OFF, SPACE_WORDS, i, 1),
            state: SpaceAsid { asid: self.rd(ram, SPACES_OFF, SPACE_WORDS, i, 2) as u16, generation: self.rd(ram, SPACES_OFF, SPACE_WORDS, i, 3) },
        }
    }

    fn write_space(&self, ram: &mut ObjRam, i: usize, s: &SpaceSlot) {
        self.wr(ram, SPACES_OFF, SPACE_WORDS, i, 0, s.root);
        self.wr(ram, SPACES_OFF, SPACE_WORDS, i, 1, s.pool_obj);
        self.wr(ram, SPACES_OFF, SPACE_WORDS, i, 2, u64::from(s.state.asid));
        self.wr(ram, SPACES_OFF, SPACE_WORDS, i, 3, s.state.generation);
    }

    fn zero_space(&self, ram: &mut ObjRam, i: usize) {
        for w in 0..SPACE_WORDS {
            self.wr(ram, SPACES_OFF, SPACE_WORDS, i, w, 0);
        }
    }

    /// The index of the pool object `obj`, or `None`.
    fn find_pool(&self, ram: &ObjRam, obj: u64) -> Option<usize> {
        // DESTROY-HEAP-1 kind B (R6): a constant range of MAX_ASID_POOLS that stops at `np`, no closure passed to an iterator consumer
        for i in 0..MAX_ASID_POOLS {
            if i >= self.np {
                break;
            }
            if self.rd(ram, POOLS_OFF, POOL_WORDS, i, 0) == obj {
                return Some(i);
            }
        }
        None
    }

    /// The index of the space rooted at `root`, or `None`.
    fn find_space(&self, ram: &ObjRam, root: u64) -> Option<usize> {
        // DESTROY-HEAP-1 kind B (R6): a constant range of MAX_ASID_SPACES that stops at `ns`, no closure passed to an iterator consumer
        for i in 0..MAX_ASID_SPACES {
            if i >= self.ns {
                break;
            }
            if self.rd(ram, SPACES_OFF, SPACE_WORDS, i, 0) == root {
                return Some(i);
            }
        }
        None
    }

    /// Record the control object (once) and where its frames are (the real address of the first of its [`ASID_CONTROL_FRAMES`]); the tables start empty. `false`: a control already exists.
    pub(crate) fn set_control(&mut self, obj: u64, base: u64) -> bool {
        if self.control.is_some() {
            return false;
        }
        self.control = Some(obj);
        self.base = base;
        self.np = 0;
        self.ns = 0;
        self.nq = 0;
        true
    }

    /// Zero the words of pending-queue entry `i` (a counted loop over PEND_WORDS).
    fn zero_pending(&mut self, ram: &mut ObjRam, i: usize) {
        for w in 0..PEND_WORDS {
            self.wr(ram, PEND_OFF, PEND_WORDS, i, w, 0);
        }
    }

    /// The control object died: its frames go back to its untyped, so the tables go with them. Every used slot is ZEROED first, so a frame never holds a record of a pool or space that is gone.
    pub(crate) fn clear_control(&mut self, ram: &mut ObjRam, obj: u64) {
        if self.control == Some(obj) {
            // DESTROY-HEAP-1 kind B (R6): constant ranges that stop at the counts; the pending queue is zeroed one entry at a time by `zero_pending` (its own counted loop), so no loop nests inside another
            for i in 0..MAX_ASID_POOLS {
                if i >= self.np {
                    break;
                }
                self.zero_pool(ram, i);
            }
            for i in 0..MAX_ASID_SPACES {
                if i >= self.ns {
                    break;
                }
                self.zero_space(ram, i);
            }
            for i in 0..MAX_TLB_PENDING {
                if i >= self.nq {
                    break;
                }
                self.zero_pending(ram, i);
            }
            self.control = None;
            self.base = 0;
            self.np = 0;
            self.ns = 0;
            self.nq = 0;
        }
    }

    pub(crate) fn pool_slots_free(&self) -> bool {
        self.base != 0 && self.np < MAX_ASID_POOLS
    }

    /// The first hardware PCID of the lowest free range of `n` PCIDs (`1..=4095`), or `None`.
    pub(crate) fn alloc_range(&self, ram: &ObjRam, n: u16) -> Option<u16> {
        let n = u32::from(n);
        if n == 0 || n >= PCID_COUNT || !self.pool_slots_free() {
            return None;
        }
        if cfg!(feature = "plant_asid_ranges_overlap") {
            return Some(1); // the plant: every pool starts at PCID 1 (the defect this unit fixes)
        }
        // the candidate starts are PCID 1 and the end of every live pool: a free range of any size begins at one of them. No fixed-size scratch array, no unchecked arithmetic.
        let mut best = self.lower(ram, 1, n, None);
        // R15: a COUNTED loop over the pool slots (constant end, early break at `self.np`; np <= MAX_ASID_POOLS), as in `range_free`
        for i in 0..MAX_ASID_POOLS {
            if i >= self.np {
                break;
            }
            best = self.lower(ram, self.read_pool(ram, i).end(), n, best);
        }
        best.and_then(|b| u16::try_from(b).ok())
    }

    /// `best`, lowered to `start` when `[start, start + n)` is free and `start` is below it.
    fn lower(&self, ram: &ObjRam, start: u32, n: u32, best: Option<u32>) -> Option<u32> {
        match best {
            Some(b) if b <= start => best,
            _ if self.range_free(ram, start, n) => Some(start),
            _ => best,
        }
    }

    /// Whether `[start, start + n)` lies inside `1..PCID_COUNT` and meets no live pool. A range whose end does not fit a `u32` is not free (an explicit refusal, not a wrap).
    fn range_free(&self, ram: &ObjRam, start: u32, n: u32) -> bool {
        match start.checked_add(n) {
            Some(end) if end <= PCID_COUNT => {
                // R13: a COUNTED loop over the pool slots (at most MAX_ASID_POOLS), not `.any(closure)` (an adaptor the WCET table cannot cost)
                for i in 0..MAX_ASID_POOLS {
                    if i >= self.np {
                        break;
                    }
                    let p = self.read_pool(ram, i);
                    if start < p.end() && u32::from(p.base) < end {
                        return false;
                    }
                }
                true
            }
            _ => false,
        }
    }

    pub(crate) fn add_pool(&mut self, ram: &mut ObjRam, obj: u64, base: u16, size: u16) {
        if self.np >= MAX_ASID_POOLS {
            return; // `pool_slots_free` is asked before a pool is made; a full table never overwrites a live slot
        }
        let slot = PoolSlot { obj, base, size, pool: AsidPool::new(size) };
        self.write_pool(ram, self.np, &slot);
        self.np = self.np.saturating_add(1); // behind the `np >= MAX_ASID_POOLS` refusal above: cannot saturate
    }

    /// A pool is gone: its spaces lose it, its range is free, and a full flush is owed. Returns how many spaces were released.
    pub(crate) fn remove_pool(&mut self, ram: &mut ObjRam, obj: u64) -> usize {
        // THE LIMIT CHECK that makes the saturating counters below unreachable: add_pool and assign refuse past MAX_ASID_POOLS / MAX_ASID_SPACES, so a count beyond its table means the control is corrupt. Refuse to compact it (nothing removed, nothing moved) and OWE A FULL FLUSH, the conservative status, instead of walking past the table.
        #[cfg(not(feature = "plant_asid_remove_unguarded"))]
        if self.np > MAX_ASID_POOLS || self.ns > MAX_ASID_SPACES {
            self.flush_owed = true;
            return 0;
        }
        // compact the pools: the kept slots move down in order, the tail is zeroed
        let mut kept = 0usize;
        // DESTROY-HEAP-1 kind B (R6): constant ranges (MAX_ASID_POOLS, MAX_ASID_SPACES) that stop at the counts
        for i in 0..MAX_ASID_POOLS {
            if i >= self.np {
                break;
            }
            let p = self.read_pool(ram, i);
            if p.obj != obj {
                if kept != i {
                    self.write_pool(ram, kept, &p);
                }
                kept = kept.saturating_add(1); // at most np <= MAX_ASID_POOLS
            }
        }
        for k in 0..MAX_ASID_POOLS {
            let i = kept.saturating_add(k);
            if i >= self.np {
                break;
            }
            self.zero_pool(ram, i);
        }
        self.np = kept;
        let before = self.ns;
        #[cfg(not(feature = "plant_asid_pool_delete_keeps"))]
        {
            let mut kept_s = 0usize;
            for i in 0..MAX_ASID_SPACES {
                if i >= self.ns {
                    break;
                }
                let s = self.read_space(ram, i);
                if s.pool_obj != obj {
                    if kept_s != i {
                        self.write_space(ram, kept_s, &s);
                    }
                    kept_s = kept_s.saturating_add(1); // at most ns <= MAX_ASID_SPACES
                }
            }
            for k in 0..MAX_ASID_SPACES {
                let i = kept_s.saturating_add(k);
                if i >= self.ns {
                    break;
                }
                self.zero_space(ram, i);
            }
            self.ns = kept_s;
        }
        #[cfg(not(feature = "plant_asid_pool_delete_noflush"))]
        {
            self.flush_owed = true;
        }
        before.saturating_sub(self.ns) // a count of removed rows: it cannot be negative
    }

    pub(crate) fn flush_owed(&self) -> bool {
        self.flush_owed
    }

    /// Take the owed full flush (it is being paid by the switch that asked): `true` if one was owed.
    pub(crate) fn pay_owed(&mut self) -> bool {
        let owed = self.flush_owed;
        self.flush_owed = false;
        owed
    }

    pub(crate) fn assign(&mut self, ram: &mut ObjRam, root: u64, pool_obj: u64) -> Result<(), ObjError> {
        if self.find_space(ram, root).is_some() {
            return Err(ObjError::Invalid);
        }
        if self.find_pool(ram, pool_obj).is_none() {
            return Err(ObjError::Invalid);
        }
        if self.ns >= MAX_ASID_SPACES && !cfg!(feature = "plant_asid_spaces_unbounded") {
            return Err(ObjError::Exhausted);
        }
        self.write_space(ram, self.ns, &SpaceSlot { root, pool_obj, state: SpaceAsid::default() });
        self.ns = self.ns.saturating_add(1); // behind the `ns >= MAX_ASID_SPACES` refusal above (Exhausted): cannot saturate
        Ok(())
    }

    /// An address space was disposed: its assignment goes. Its PCID is not handed to anyone until the pool wraps (a full flush) or it is the fresh assignment of another space (flushed).
    pub(crate) fn drop_space(&mut self, ram: &mut ObjRam, root: u64) {
        if let Some(at) = self.find_space(ram, root) {
            // DESTROY-HEAP-1 kind B (R6): a constant range of MAX_ASID_SPACES; entry `at + k` moves down while it is below ns - 1
            for k in 0..MAX_ASID_SPACES {
                let i = at.saturating_add(k);
                if i >= self.ns.saturating_sub(1) {
                    break;
                }
                let s = self.read_space(ram, i.saturating_add(1));
                self.write_space(ram, i, &s);
            }
            self.zero_space(ram, self.ns.saturating_sub(1));
            self.ns = self.ns.saturating_sub(1);
        }
        // U2: a disposed space leaves translations in the TLB (under its PCID, or PCID 0): a full flush is owed before anything else runs. Planted fault `plant_asid_dispose_noflush`.
        #[cfg(not(feature = "plant_asid_dispose_noflush"))]
        {
            self.flush_owed = true;
        }
    }

    /// The switch decision for `root`'s next load into CR3.
    pub(crate) fn switch(&mut self, ram: &mut ObjRam, root: u64) -> Result<SwitchKind, ObjError> {
        // no indexing: a missing space or pool is the explicit refusal `Invalid`; both slots are read, the pool's decision is taken on the copies and written back only when it succeeded
        let si = self.find_space(ram, root).ok_or(ObjError::Invalid)?;
        let mut slot = self.read_space(ram, si);
        let pi = self.find_pool(ram, slot.pool_obj).ok_or(ObjError::Invalid)?;
        let mut pool = self.read_pool(ram, pi);
        // a pool at the end of its generations REFUSES (`Exhausted`): the space keeps its old state and the kernel clamps nothing
        let mut kind = pool.pool.switch_to(&mut slot.state).map_err(|_| ObjError::Exhausted)?;
        self.write_pool(ram, pi, &pool);
        self.write_space(ram, si, &slot);
        if self.flush_owed {
            self.flush_owed = false;
            kind = SwitchKind::FlushAll;
        }
        Ok(kind)
    }

    fn global(&self, ram: &ObjRam, s: &SpaceSlot) -> Option<SpaceAsid> {
        let p = self.read_pool(ram, self.find_pool(ram, s.pool_obj)?);
        Some(SpaceAsid { asid: p.hardware(s.state.asid)?, generation: s.state.generation })
    }

    /// The HARDWARE PCID and generation `root` holds (`None` until its first switch).
    pub(crate) fn of_space(&self, ram: &ObjRam, root: u64) -> Option<SpaceAsid> {
        let s = self.read_space(ram, self.find_space(ram, root)?);
        self.global(ram, &s)
    }

    /// The hardware PCID to invalidate when a mapping of `root` changed (`None`: nothing is cached for it).
    pub(crate) fn invalidation(&self, ram: &ObjRam, root: u64) -> Option<u16> {
        // a space with no pool runs as PCID 0 (flushed at every switch-in): while it is the running space its translations are cached under PCID 0, so an unmap names PCID 0
        let Some(si) = self.find_space(ram, root) else { return Some(0) };
        let s = self.read_space(ram, si);
        let p = self.read_pool(ram, self.find_pool(ram, s.pool_obj)?);
        let local = p.pool.unmap_invalidation(&s.state)?;
        p.hardware(local)
    }

    /// Whether PCID `p` is in `done` (a counted scan of the fixed array, MAX_TLB_CORES places).
    fn pcid_listed(done: &[Option<u16>; crate::tlbcores::MAX_TLB_CORES], p: u16) -> bool {
        for i in 0..crate::smpcore::MAX_CORES {
            if let Some(&Some(d)) = done.get(i) {
                if d == p {
                    return true;
                }
            }
        }
        false
    }

    /// A mapping at `vaddr` of the address space rooted at `root` was removed: queue the invalidation it needs (nothing for a space whose PCID has not run). A full queue (or one with no
    /// capacity, before the control exists) sets the flush-everything flag instead: coarser, never dropped. Planted fault `plant_tlb_queue_overflow_drops`: a full queue forgets the entry.
    pub(crate) fn note_unmap(&mut self, ram: &mut ObjRam, root: u64, vaddr: u64) {
        let global = self.invalidation(ram, root);
        if let Some(pcid) = global {
            self.queue(ram, pcid, vaddr);
        }
        // F23 U5 rule 4: a core that has the space LOADED under another PCID (it kept running it across a generation wrap, or its pool died) caches it there too
        if self.cores.on() {
            let mut extra = [None; crate::tlbcores::MAX_TLB_CORES];
            self.cores.loaded_pcids(root, global, &mut extra);
            let mut done: [Option<u16>; crate::tlbcores::MAX_TLB_CORES] = [None; crate::tlbcores::MAX_TLB_CORES];
            // DESTROY-HEAP-1 kind B (R6): a constant range of smpcore::MAX_CORES (= MAX_TLB_CORES), indexed, no iterator adaptor; the membership test is its own counted function (`pcid_listed`), so no loop nests inside another
            for i in 0..crate::smpcore::MAX_CORES {
                let Some(&slot) = extra.get(i) else { break };
                let Some(p) = slot else { continue };
                if !Self::pcid_listed(&done, p) {
                    self.queue(ram, p, vaddr);
                }
                if let Some(d) = done.get_mut(i) {
                    *d = Some(p);
                }
            }
        }
    }

    fn queue(&mut self, ram: &mut ObjRam, pcid: u16, vaddr: u64) {
        if self.base != 0 && self.nq < MAX_TLB_PENDING {
            self.wr(ram, PEND_OFF, PEND_WORDS, self.nq, 0, u64::from(pcid));
            self.wr(ram, PEND_OFF, PEND_WORDS, self.nq, 1, vaddr);
            self.nq = self.nq.saturating_add(1); // below MAX_TLB_PENDING here: it cannot saturate (and the census sees no overflow assert)
        } else {
            #[cfg(not(feature = "plant_tlb_queue_overflow_drops"))]
            {
                self.pending_all = true;
            }
        }
    }

    /// Hand the owed invalidations to the arch layer in `out` and clear the queue. `flush_all` is set when the queue overflowed or `out` was too small to hold it.
    pub(crate) fn take(&mut self, ram: &mut ObjRam, out: &mut [TlbInval]) -> TlbDrain {
        let mut flush_all = self.pending_all;
        if self.nq > out.len() {
            flush_all = true;
        }
        let mut n = 0usize;
        for i in 0..self.nq {
            if let Some(o) = out.get_mut(i) {
                *o = TlbInval { pcid: self.rd(ram, PEND_OFF, PEND_WORDS, i, 0) as u16, vaddr: self.rd(ram, PEND_OFF, PEND_WORDS, i, 1) };
                n = i.saturating_add(1);
            }
        }
        for i in 0..self.nq {
            for w in 0..PEND_WORDS {
                self.wr(ram, PEND_OFF, PEND_WORDS, i, w, 0);
            }
        }
        self.nq = 0;
        self.pending_all = false;
        TlbDrain { n, flush_all }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A table over a host object memory: the control's frames start at `BASE`.
    const BASE: u64 = crate::space::FRAME_ARENA_BASE;

    fn table() -> (AsidTable, ObjRam) {
        let ram = ObjRam::with_dense(BASE, ASID_CONTROL_FRAMES + 2);
        let mut t = AsidTable::default();
        assert!(t.set_control(7, BASE));
        (t, ram)
    }

    /// **A pool at the end of its generations makes the kernel REFUSE, and the refused space keeps its state.** Pool 9 (PCIDs 1..=2) is at generation `u64::MAX` with both PCIDs handed out; a
    /// fresh space assigned to it is `Exhausted` at its first switch and still has no PCID; the live holder of PCID 1 keeps `NoFlush`. Plant `plant_asid_generation_saturates` -> RED
    /// (the clamped generation lets the fresh space take PCID 1 beside its live holder).
    #[test]
    fn a_pool_at_u64_max_refuses_the_switch_and_leaves_the_space_unassigned_of_a_pcid() {
        let (mut t, mut ram) = table();
        let pool = PoolSlot { obj: 9, base: 1, size: 2, pool: AsidPool::with_state(2, 2, u64::MAX) };
        t.write_pool(&mut ram, 0, &pool);
        t.np = 1;
        t.write_space(&mut ram, 0, &SpaceSlot { root: 0xA000, pool_obj: 9, state: SpaceAsid { asid: 1, generation: u64::MAX } });
        t.write_space(&mut ram, 1, &SpaceSlot { root: 0xB000, pool_obj: 9, state: SpaceAsid::default() });
        t.ns = 2;
        assert_eq!(t.switch(&mut ram, 0xB000), Err(ObjError::Exhausted), "no further generation exists");
        assert_eq!(t.of_space(&ram, 0xB000), None, "the refused space holds no PCID");
        assert_eq!(t.switch(&mut ram, 0xA000), Ok(SwitchKind::NoFlush), "the live holder is untouched");
        assert_eq!(t.of_space(&ram, 0xA000).map(|s| s.asid), Some(1));
    }

    /// **A table count beyond its limit is REFUSED by the compaction, not walked.** `add_pool` and `assign` never let `np` / `ns` pass `MAX_ASID_POOLS` / `MAX_ASID_SPACES`, so a count beyond its table means the control is corrupt:
    /// `remove_pool` removes nothing, moves nothing, and owes a full flush (the conservative status), which is also what keeps its saturating counters unreachable. Plant `plant_asid_remove_unguarded` -> RED (the compaction walks past the table
    /// and rewrites the count).
    #[test]
    fn a_pool_removal_refuses_a_table_count_beyond_its_limit_and_owes_a_full_flush() {
        let (mut t, mut ram) = table();
        t.add_pool(&mut ram, 11, 1, 4);
        t.np = MAX_ASID_POOLS + 1;
        let before = t.read_pool(&ram, 0).obj;
        assert_eq!(t.remove_pool(&mut ram, 11), 0, "nothing is removed from a corrupt table");
        assert_eq!(t.np, MAX_ASID_POOLS + 1, "the count is untouched");
        assert!(t.flush_owed(), "a full flush is owed");
        assert_eq!(t.read_pool(&ram, 0).obj, before, "no slot moved");
        let (mut t, mut ram) = table();
        t.add_pool(&mut ram, 11, 1, 4);
        t.ns = MAX_ASID_SPACES + 1;
        assert_eq!(t.remove_pool(&mut ram, 11), 0);
        assert_eq!(t.ns, MAX_ASID_SPACES + 1, "the space count is untouched");
        assert_eq!(t.np, 1, "the pool table is untouched too");
        assert!(t.flush_owed());
    }

    /// **The tables are WORDS in the control's frames: a pool, a space and a queued invalidation written through the table read back exactly, a removal compacts, and the control's death zeroes every word it held.**
    #[test]
    fn the_tables_live_in_the_controls_frames_and_a_death_zeroes_them() {
        let (mut t, mut ram) = table();
        t.add_pool(&mut ram, 11, 1, 4);
        t.add_pool(&mut ram, 12, 5, 4);
        assert_eq!(t.assign(&mut ram, 0xA000, 11), Ok(()));
        assert_eq!(t.assign(&mut ram, 0xB000, 12), Ok(()));
        assert_eq!(t.assign(&mut ram, 0xB000, 12), Err(ObjError::Invalid), "a space is assigned once");
        assert_eq!(t.switch(&mut ram, 0xA000), Ok(SwitchKind::FlushAsid));
        assert_eq!(t.of_space(&ram, 0xA000).map(|s| s.asid), Some(1));
        t.note_unmap(&mut ram, 0xA000, 0x4000);
        let mut out = [TlbInval::default(); 4];
        let d = t.take(&mut ram, &mut out);
        assert_eq!((d.n, d.flush_all, out[0]), (1, false, TlbInval { pcid: 1, vaddr: 0x4000 }));
        // removing pool 11 releases its one space and keeps pool 12 and its space
        assert_eq!(t.remove_pool(&mut ram, 11), 1);
        assert_eq!(t.of_space(&ram, 0xA000), None, "the space lost its pool");
        assert_eq!((t.np, t.ns), (1, 1));
        assert_eq!(t.read_pool(&ram, 0).obj, 12, "the kept pool moved down");
        // the control's death zeroes the words
        t.clear_control(&mut ram, 7);
        for w in 0..(TABLE_BYTES / 8) {
            assert_eq!(ram.peek(BASE + (w as u64) * 8), 0, "word {w} of the control's frames is zero after its death");
        }
        assert_eq!((t.control(), t.base), (None, 0));
    }

    /// The frames follow the capacities, not a typed number.
    #[test]
    fn the_control_is_charged_exactly_the_frames_its_tables_need() {
        assert_eq!(TABLE_BYTES, 38_912, "the heap bytes the three Vecs held");
        assert_eq!(ASID_CONTROL_FRAMES, 10);
        assert!(TABLE_BYTES <= ASID_CONTROL_FRAMES * 4096 && TABLE_BYTES + 4096 > ASID_CONTROL_FRAMES * 4096);
    }
}
