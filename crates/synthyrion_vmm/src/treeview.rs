// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE TRANSIENT VIEW: an address space is a value built from the root table's sidecar record, used, and written back (BYROOT-1 unit 2, F28d; BYROOT-UNIT3-SHAPE-1).**
//!
//! A kernel that keeps `Spaces.by_root: BTreeMap<u64, AddressSpace>` holds, per tree, the space's scalars and its window handle on the kernel heap. Here the scalars live in the root table frame's sidecar
//! ([`crate::treerec`]): [`AddressSpace::attach`] reads the sixteen fields (each verified, a bad copy healed), the space works on plain fields exactly as before, and [`AddressSpace::commit`] writes back
//! ONLY the fields that changed. Nothing about the tree stays in the kernel between operations except the index from its root to its root table frame.
//!
//! **A reader cannot write.** A `&self` reader attaches through [`AddressSpace::attach_ro`] (no heal, no write) and reports what it observed as a [`ReadHealth`] delta beside its result (BYROOT-COUNTERS-1, BYROOT-OBSERVERS-1):
//! the caller that holds `&mut` applies it ([`AddressSpace::apply_health`]) and commits.
//!
//! **A record that cannot be trusted** (both copies of a field bad, or the sidecar too short) attaches a POISONED view that refuses every write and commits nothing: the same CONTAIN an unrepairable table word gets.
//!
//! WCET: attach reads and verifies `N_FIELDS` fields and commit writes at most `N_FIELDS`; both are fixed loops over constants.
use crate::treerec::{self, TreeFault};
use crate::{AddressSpace, TableBackend, TableMem, PAGE_SIZE, PHYS_MASK};
use core::cell::Cell;

/// What a reader observed while it ran: the health counters a `&self` reader cannot write into the record. `#[must_use]`: a caller that drops it loses the observation (warnings are errors).
#[must_use = "a reader's health delta must be applied by a &mut caller or passed up (BYROOT-OBSERVERS-1)"]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ReadHealth {
    /// A read found a bad or missing entry.
    pub suspect: bool,
    /// Reads that found a bad or missing entry.
    pub read_faults: u64,
    /// Link records found unrepairable.
    pub link_bad: u64,
}

impl ReadHealth {
    /// Nothing observed: what an observer that reads no table entry returns (documented, never an exemption).
    pub const NONE: ReadHealth = ReadHealth { suspect: false, read_faults: 0, link_bad: 0 };

    /// Whether nothing was observed.
    pub fn is_none(&self) -> bool {
        *self == ReadHealth::NONE
    }

    /// Both observations together (counts saturate).
    pub fn merge(self, other: ReadHealth) -> ReadHealth {
        ReadHealth { suspect: self.suspect || other.suspect, read_faults: self.read_faults.saturating_add(other.read_faults), link_bad: self.link_bad.saturating_add(other.link_bad) }
    }
}

/// Field `i` of a record (0 when `i` is not one of its fields).
fn at(f: &[u64; treerec::N_FIELDS], i: usize) -> u64 {
    match f.get(i) {
        Some(v) => *v,
        None => 0,
    }
}

/// Set field `i` of a record (nothing when `i` is not one of its fields).
fn put(f: &mut [u64; treerec::N_FIELDS], i: usize, v: u64) {
    if let Some(x) = f.get_mut(i) {
        *x = v;
    }
}

/// The record's flags word.
fn flags_of(supply_on: bool, poisoned: bool, suspect: bool) -> u64 {
    (if supply_on { treerec::FLAG_SUPPLY_ON } else { 0 }) | (if poisoned { treerec::FLAG_POISONED } else { 0 }) | (if suspect { treerec::FLAG_SUSPECT } else { 0 })
}

impl<M: TableMem + Default> AddressSpace<TableBackend<M>> {
    fn cs(&self) -> &crate::ChargedTables<M> {
        let TableBackend::Charged(c) = &self.tables;
        c
    }

    fn cs_mut(&mut self) -> &mut crate::ChargedTables<M> {
        let TableBackend::Charged(c) = &mut self.tables;
        c
    }

    /// The sixteen fields as the space and its store hold them now.
    fn record_now(&self) -> [u64; treerec::N_FIELDS] {
        let c = self.cs();
        let mut f = [0u64; treerec::N_FIELDS];
        put(&mut f, treerec::NEXT_FRAME, self.next_frame);
        put(&mut f, treerec::FLAGS, flags_of(self.supply_on, self.poisoned, self.suspect.get()));
        put(&mut f, treerec::REPAIRED, self.repaired);
        put(&mut f, treerec::CONTAINED, self.contained);
        put(&mut f, treerec::REC0, self.rec[0]);
        put(&mut f, treerec::REC1, self.rec[1]);
        put(&mut f, treerec::OWNER, c.owner);
        put(&mut f, treerec::TAB_HEAD, c.tab_head);
        put(&mut f, treerec::TAB_N, c.tab_n as u64);
        put(&mut f, treerec::SUP_HEAD, c.sup_head);
        put(&mut f, treerec::SUP_N, c.sup_n as u64);
        put(&mut f, treerec::SD_HEAD, c.sd_head);
        put(&mut f, treerec::SD_N, c.sd_n as u64);
        put(&mut f, treerec::READ_FAULTS, self.read_faults.get());
        put(&mut f, treerec::LINK_BAD, c.link_bad.get());
        put(&mut f, treerec::PROVIDED, c.prov_n as u64);
        f
    }

    /// The space whose record is `f` (`Ok`) or whose record could not be trusted (`Err`: a poisoned view that commits nothing).
    fn from_record(root: u64, mem: M, f: Result<[u64; treerec::N_FIELDS], TreeFault>) -> Self {
        let base = root & PHYS_MASK;
        let mut store = crate::ChargedTables::new(mem);
        store.owner = base & crate::tablelink::OWNER_MASK;
        let mut sp = AddressSpace {
            root: base,
            tables: TableBackend::Charged(store),
            next_frame: base.wrapping_add(PAGE_SIZE),
            supply_on: false,
            suspect: Cell::new(false),
            read_faults: Cell::new(0),
            reads: Cell::new(0),
            repaired: 0,
            contained: 0,
            poisoned: false,
            rec: [0, 0],
        };
        let f = match f {
            Ok(f) => f,
            // the memory holds no root table (or a sidecar too short for a record): the tree is INERT, every read of it is refused, nothing is written (the state an unstaged root always had)
            Err(TreeFault::Short) => return sp,
            // both copies of a field bad: the record cannot be trusted. That is an observation (a reader reports it as health) and the tree is CONTAINED (poisoned)
            Err(TreeFault::Unrepairable) => {
                sp.poisoned = true;
                sp.suspect.set(true);
                sp.read_faults.set(1);
                return sp;
            }
        };
        // the blank record (a tree never committed): the defaults above, with the owner the tree's root
        if at(&f, treerec::OWNER) != 0 {
            let flags = at(&f, treerec::FLAGS);
            sp.next_frame = at(&f, treerec::NEXT_FRAME);
            sp.supply_on = flags & treerec::FLAG_SUPPLY_ON != 0;
            sp.poisoned = flags & treerec::FLAG_POISONED != 0;
            sp.suspect.set(flags & treerec::FLAG_SUSPECT != 0);
            sp.repaired = at(&f, treerec::REPAIRED);
            sp.contained = at(&f, treerec::CONTAINED);
            sp.rec = [at(&f, treerec::REC0), at(&f, treerec::REC1)];
            sp.read_faults.set(at(&f, treerec::READ_FAULTS));
            let c = sp.cs_mut();
            c.owner = at(&f, treerec::OWNER);
            c.tab_head = at(&f, treerec::TAB_HEAD);
            c.tab_n = at(&f, treerec::TAB_N) as usize;
            c.sup_head = at(&f, treerec::SUP_HEAD);
            c.sup_n = at(&f, treerec::SUP_N) as usize;
            c.sd_head = at(&f, treerec::SD_HEAD);
            c.sd_n = at(&f, treerec::SD_N) as usize;
            c.link_bad.set(at(&f, treerec::LINK_BAD));
            c.prov_n = at(&f, treerec::PROVIDED) as usize;
        }
        let c = sp.cs_mut();
        c.snap = f;
        c.rec_trusted = true;
        sp
    }

    /// **Attach to the tree whose root table frame is `root`** over the memory `mem` (a window the kernel shares among all trees): read its record (a bad copy is healed in place), and build the space from it. A record
    /// that cannot be trusted gives a POISONED space that commits nothing. A root whose table frame the memory does not hold gives the same.
    pub fn attach(root: u64, mem: M) -> Self {
        Self::attach_tree(root, mem)
    }

    /// The body of [`AddressSpace::attach`], under a name only this type has: `attach_new` calls it, and a call spelled `attach` is ambiguous among the module's three (AddressSpace, RoView, RwView) to the WCET analysis (F29-MAP B2).
    fn attach_tree(root: u64, mut mem: M) -> Self {
        let base = root & PHYS_MASK;
        let f = match mem.tables_mut(base) {
            Some((_, sd)) => read_all_heal(sd, base),
            None => Err(TreeFault::Short),
        };
        Self::from_record(root, mem, f)
    }

    /// **Birth**: attach to a root whose record is blank and make the root table frame a table of the tree (the root table frame must already be provided in the memory). The caller commits.
    pub fn attach_new(root: u64, mem: M) -> Self {
        let mut sp = Self::attach_tree(root, mem);
        let base = sp.root;
        if sp.record_trusted() {
            // the root table frame was provided to the memory before the tree existed (a staged pair): it is this tree's first provided frame
            sp.cs_mut().prov_n = 1;
        }
        let _ = crate::TableStore::insert_new(&mut sp.tables, base);
        sp
    }

    /// [`AddressSpace::attach`] for a `&self` reader: the record is verified WITHOUT writing (no heal), so the memory is only read. Such a space is never committed.
    pub fn attach_ro(root: u64, mem: M) -> Self {
        let base = root & PHYS_MASK;
        let f = match mem.tables(base) {
            Some((_, sd)) => read_all_peek(sd, base),
            None => Err(TreeFault::Short),
        };
        Self::from_record(root, mem, f)
    }

    /// Whether this space's record was readable when it attached (a poisoned-by-record space answers `false`).
    pub fn record_trusted(&self) -> bool {
        self.cs().rec_trusted
    }

    /// **Write back what changed since the space attached**: only the fields that differ from the record as it was read, each in both copies. `false`: nothing was written because the record could not be trusted at
    /// attach, or the memory no longer holds the root table frame, or a write was refused.
    pub fn commit(&mut self) -> bool {
        if !self.cs().rec_trusted {
            return false;
        }
        let now = self.record_now();
        let base = self.root;
        let c = self.cs_mut();
        let Some((_, sd)) = c.mem.tables_mut(base) else { return false };
        let mut ok = true;
        for i in 0..treerec::N_FIELDS {
            let (was, is) = (at(&c.snap, i), at(&now, i));
            if was != is && treerec::set(sd, base, i, is).is_err() {
                ok = false;
            }
        }
        if ok {
            c.snap = now;
        }
        ok
    }

    /// **Teardown**: blank the tree record in the root table's sidecar (the all-zero blank record) and stop trusting this view. The root table frame goes back to its owner afterwards, and a stale record in it
    /// would otherwise be read as a tree by the next one to attach there. `false`: the memory holds no root table.
    pub fn erase_record(&mut self) -> bool {
        let base = self.root;
        let c = self.cs_mut();
        c.rec_trusted = false;
        match c.mem.tables_mut(base) {
            Some((_, sd)) => treerec::format(sd),
            None => false,
        }
    }

    /// What this space's readers observed since it attached, as a delta against the record read at attach.
    pub fn health(&self) -> ReadHealth {
        let c = self.cs();
        ReadHealth {
            suspect: self.suspect.get() && at(&c.snap, treerec::FLAGS) & treerec::FLAG_SUSPECT == 0,
            read_faults: self.read_faults.get().saturating_sub(at(&c.snap, treerec::READ_FAULTS)),
            link_bad: c.link_bad.get().saturating_sub(at(&c.snap, treerec::LINK_BAD)),
        }
    }

    /// Fold a reader's observation into this space (a `&mut` caller does this, then commits).
    pub fn apply_health(&mut self, h: ReadHealth) {
        // PLANT `plant_health_dropped`: the reader's observation is dropped, so the record never learns of a fault a reader found
        #[cfg(feature = "plant_health_dropped")]
        if true {
            return;
        }
        if h.suspect {
            self.suspect.set(true);
        }
        self.read_faults.set(self.read_faults.get().saturating_add(h.read_faults));
        let c = self.cs_mut();
        c.link_bad.set(c.link_bad.get().saturating_add(h.link_bad));
    }
}

fn read_all_heal(sd: &mut [u32], base: u64) -> Result<[u64; treerec::N_FIELDS], TreeFault> {
    let mut f = [0u64; treerec::N_FIELDS];
    for i in 0..treerec::N_FIELDS {
        let v = treerec::get(sd, base, i)?.value();
        put(&mut f, i, v);
    }
    Ok(f)
}

fn read_all_peek(sd: &[u32], base: u64) -> Result<[u64; treerec::N_FIELDS], TreeFault> {
    let mut f = [0u64; treerec::N_FIELDS];
    for i in 0..treerec::N_FIELDS {
        let v = treerec::peek(sd, base, i)?.value();
        put(&mut f, i, v);
    }
    Ok(f)
}

/// **A view for a reader: it can only READ** (BYROOT-VIEW-SIZE-1). `RoView` derefs to the address space but NEVER mutably, so every `&mut self` method (`map`, `unmap`, `heal`, `scrub`, `commit`, ...) is a COMPILE
/// error on it; what its reads observed is [`RoView::health`]. It wraps the very same `AddressSpace<TableBackend<M>>` a [`RwView`] wraps, so the heavy generic code is instantiated ONCE whichever kind of view the
/// kernel builds (two view TYPES over the address-space code cost about 4 KB of the disk slot).
///
/// A reader view reads; this compiles:
///
/// ```
/// use synthyrion_vmm::RoView;
/// use synthyrion_vmm_host::VecMem;
/// let mut mem = VecMem::default();
/// mem.provide_run(0x1_0000, 4);
/// let ro = RoView::attach(0x1_0000, mem);
/// assert_eq!(ro.translate(0x1000), None);
/// let _health = ro.health();
/// ```
///
/// A reader view cannot write: each of these is refused by the compiler (`E0596`, a mutable borrow through a shared view).
///
/// ```compile_fail,E0596
/// use synthyrion_vmm::{RoView, PRESENT};
/// use synthyrion_vmm_host::VecMem;
/// let mut mem = VecMem::default();
/// mem.provide_run(0x1_0000, 4);
/// let ro = RoView::attach(0x1_0000, mem);
/// let _ = ro.map(0x1000, 0x2000, PRESENT);
/// ```
///
/// ```compile_fail,E0596
/// use synthyrion_vmm::RoView;
/// use synthyrion_vmm_host::VecMem;
/// let mut mem = VecMem::default();
/// mem.provide_run(0x1_0000, 4);
/// let ro = RoView::attach(0x1_0000, mem);
/// let _ = ro.commit();
/// ```
///
/// ```compile_fail,E0596
/// use synthyrion_vmm::RoView;
/// use synthyrion_vmm_host::VecMem;
/// let mut mem = VecMem::default();
/// mem.provide_run(0x1_0000, 4);
/// let ro = RoView::attach(0x1_0000, mem);
/// let _ = ro.heal();
/// ```
///
/// The control, which MUST compile (a `compile_fail` test passes on any typo): the same call on a read-write view.
///
/// ```
/// use synthyrion_vmm::{RwView, PRESENT};
/// use synthyrion_vmm_host::VecMem;
/// let mut mem = VecMem::default();
/// mem.provide_run(0x1_0000, 4);
/// let mut rw = RwView::attach_new(0x1_0000, mem);
/// assert!(rw.map(0x1000, 0x2000, PRESENT).is_ok());
/// assert!(rw.commit());
/// ```
#[must_use]
pub struct RoView<M: TableMem + Default>(AddressSpace<TableBackend<M>>);

impl<M: TableMem + Default> RoView<M> {
    /// Attach for reading: the record is verified WITHOUT writing.
    pub fn attach(root: u64, mem: M) -> Self {
        RoView(AddressSpace::attach_ro(root, mem))
    }

    /// What this reader's reads observed.
    pub fn health(&self) -> ReadHealth {
        self.0.health()
    }
}

impl<M: TableMem + Default> core::ops::Deref for RoView<M> {
    type Target = AddressSpace<TableBackend<M>>;
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

/// **A tree for the length of one operation that may write** (BYROOT-1 unit 3): built from the root table's sidecar record, used through `Deref`/`DerefMut`, and COMMITTED by the caller (`commit`: only the fields
/// that changed are written). It has NO `Drop` impl on purpose: a destructor is a `drop (a destructor may panic)` the kernel census refuses in every function that holds one, so the kernel commits through a closure
/// (`Spaces::edit`) and a test calls `commit` itself. See [`RoView`] for the reader's.
#[must_use]
pub struct RwView<M: TableMem + Default>(AddressSpace<TableBackend<M>>);

impl<M: TableMem + Default> RwView<M> {
    /// Attach to the tree whose root table frame is `root` (a bad record copy is healed in place).
    pub fn attach(root: u64, mem: M) -> Self {
        RwView(AddressSpace::attach(root, mem))
    }

    /// Birth: attach to a blank root and make its root table a table of the tree.
    pub fn attach_new(root: u64, mem: M) -> Self {
        RwView(AddressSpace::attach_new(root, mem))
    }
}

impl<M: TableMem + Default> core::ops::Deref for RwView<M> {
    type Target = AddressSpace<TableBackend<M>>;
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<M: TableMem + Default> core::ops::DerefMut for RwView<M> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}


/// A memory that holds no frame at all (a ZST: a `Box` of it allocates nothing and its drop does nothing). What a lent handle answers when asked for a COPY of itself (a view is never cloned).
#[derive(Clone, Copy, Debug, Default)]
pub struct NoMem;

impl crate::LeafTableMem for NoMem {
    fn clone_leaf(&self) -> alloc::boxed::Box<dyn crate::LeafTableMem> {
        alloc::boxed::Box::new(NoMem)
    }
}

impl TableMem for NoMem {
    fn tables(&self, _base: u64) -> Option<(&[u64], &[u32])> {
        None
    }
    // F29-MAP: the three trait defaults written out, so the WCET dispatch row of `<dyn LeafTableMem as TableMem>` can name a derived body for this implementor of every method the window calls
    fn pair(&self, _table: u64, _side: u64) -> Option<(&[u64], &[u32])> {
        None
    }
    fn pair_mut(&mut self, _table: u64, _side: u64) -> Option<(&mut [u64], &mut [u32])> {
        None
    }
    fn unprovide(&mut self, _table: u64) {}
    // F29-MAP B2 (DISPATCH-DEFAULT-BODY-1): forwards to the ONE shared body of the trait default
    fn tables_mut_map(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32], &[(u64, u64, u64)])> {
        crate::default_tables_mut_map(self, base)
    }
    fn entry_map(&self) -> &[(u64, u64, u64)] {
        crate::default_entry_map()
    }
    fn tables_mut(&mut self, _base: u64) -> Option<(&mut [u64], &mut [u32])> {
        None
    }
    fn provide(&mut self, _table: u64, _sidecar: u64) -> bool {
        false
    }
    fn can_provide(&self, _table: u64, _sidecar: u64) -> bool {
        false
    }
    fn clone_box(&self) -> alloc::boxed::Box<dyn TableMem> {
        alloc::boxed::Box::new(NoMem)
    }
    fn frames(&self) -> usize {
        0
    }
}
