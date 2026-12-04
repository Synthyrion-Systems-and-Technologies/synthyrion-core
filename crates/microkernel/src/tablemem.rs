// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE TABLE WINDOW** (F7 step 3b-3a): the memory a CHARGED address space keeps its page tables in. A charged table is two frames of one untyped: the table frame the root donated (the hardware table, 512
//! words) and a SIDECAR frame the kernel carved from the SAME untyped (the check words, the parity word and its check word: `synthyrion_kheal::GuardedView`'s sidecar, 515 of the 1024 `u32`s of a frame). Both
//! are charged to the untyped and go with it when it is revoked. This file is the HOST EMULATION of that memory; the machine's window is the arch layer's (step 3b-3b), behind one confined `unsafe`
//! slice site per arch.
//!
//! The charged path is used ONLY when a table window is attached ([`Kernel::attach_table_window_emulation`]); with none attached every tree keeps its tables on the heap exactly as before, so a
//! real-memory boot is unchanged until the arch layer attaches its window. A kernel built over real memory can say it REQUIRES a window ([`Kernel::require_table_window`]): the creation of a charged
//! table then refuses (`NoTableWindow`) instead of quietly falling back to the heap (the way a window that was never attached went unseen once).
//!
//! The emulation is SEPARATE from the object-memory emulation (`objmem.rs`, `EMU_WORDS`): its own bound, derived from the arena: every charged table takes [`TABLE_COST_FRAMES`] arena frames, so the arena
//! cannot hold more than `FRAME_ARENA_FRAMES / TABLE_COST_FRAMES` of them. The bound is ENFORCED where a frame is provided (a provide past it is refused: `Exhausted`).
use synthyrion_vmm::{LeafTableMem, TableMem};
use alloc::boxed::Box;

/// Frames of one untyped a CHARGED table costs: the table frame and its sidecar frame. A heap-born table costs one (the donated frame alone).
pub const TABLE_COST_FRAMES: usize = 2;

/// The frames a table costs in a tree of the given kind (the per-table cost every region-size derivation reads).
pub const fn table_cost_frames(charged: bool) -> usize {
    if charged {
        TABLE_COST_FRAMES
    } else {
        1
    }
}

/// **THE MOST CHARGED TABLES THE HOST EMULATION HOLDS**, derived: each takes [`TABLE_COST_FRAMES`] frames of an arena of `FRAME_ARENA_FRAMES`. Written as a literal (the WCET table checks it against
/// `wcet_constants.tsv`); the assertion below keeps it the derived value.
pub const TABLE_EMU_FRAMES: usize = 32768;
#[cfg(any(test, feature = "host-emu"))]
const _: () = assert!(synthyrion_vmm_host::TABLE_EMU_FRAMES == TABLE_EMU_FRAMES);
const _: () = assert!(TABLE_EMU_FRAMES == crate::space::FRAME_ARENA_FRAMES / TABLE_COST_FRAMES);

/// F29-MAP (WCET-HOSTEMU-MOVE-1): the host emulation window `KTableMem` lives in the host-only crate `synthyrion_vmm_host` (the kernel never depends on it unless `host-emu` is on), so the dispatch scan never sees an
/// allocating implementor. It is the default window only in `test` and `host-emu` builds; the machine default is [`synthyrion_vmm::NoMem`].

/// **The arch layer's factory** (ruling TABLE-WINDOW-HANDLES-1): ONE table window per arch; for each tree the kernel asks the factory for a handle (a plain copy of the window's `(base, len)`, no `Rc`) over that
/// same memory. A plain `fn`, so the kernel stays `Clone` and the arch keeps its window in a static it set at boot.
pub type TableWindowFactory = fn(u64) -> Box<dyn LeafTableMem>;

/// One tree's table memory: a handle the factory made, or the host emulation. Cloneable through `clone_box`, so the stores that hold it keep their derives. The kernel works in MODEL addresses; the window
/// (the arch layer) works in REAL addresses: this wrapper translates every frame address through the arena's `(model base, real base, bytes)` map before it reaches the handle, so an arch handle only
/// ever sees physical addresses (an empty map is the identity, as on the host model).
pub struct KWindow {
    pub inner: Box<dyn LeafTableMem>,
    pub map: alloc::vec::Vec<(u64, u64, u64)>,
    /// BYROOT-1 unit 3: THE ONE entry map every tree's table words are stored through (model base, real base, bytes per region; empty = identity). A window SHARED by all trees holds it once: a tree keeps none. Bounded by
    /// `MAX_MEM_REGIONS` (the arena's region list it mirrors). F29-MAP: a [`RegionMap`], preallocated once at construction and loaded in place by a counted loop (no allocation when the arena's regions change).
    pub emap: RegionMap,
}

/// **The entry map, preallocated** (F29-MAP, map_of): room for [`crate::MAX_MEM_REGIONS`] `(model base, real base, bytes)` rows made ONCE when the window is built, and a count of the rows in use. `load` rewrites it
/// in place from the arena's region list with a counted loop (`for i in 0..MAX_MEM_REGIONS`), so refreshing the map after the regions are known allocates nothing and costs at most MAX_MEM_REGIONS steps. A region
/// list longer than the room is refused (`load` answers `false`, nothing changed): the constructors already refuse more than MAX_MEM_REGIONS regions, so this is a second line, not a path.
#[derive(Clone, Debug)]
pub struct RegionMap {
    len: usize,
    rows: Box<[(u64, u64, u64)]>,
}

impl RegionMap {
    /// An EMPTY map (identity) with room for MAX_MEM_REGIONS rows. The one allocation of this type.
    pub fn new() -> Self {
        RegionMap { len: 0, rows: alloc::vec![(0u64, 0u64, 0u64); crate::MAX_MEM_REGIONS].into_boxed_slice() }
    }
    /// The rows in use.
    pub fn as_slice(&self) -> &[(u64, u64, u64)] {
        match self.rows.get(..self.len) {
            Some(r) => r,
            None => &[],
        }
    }
    /// How many rows are in use.
    pub fn len(&self) -> usize {
        self.len
    }
    /// Whether no row is in use (the identity map).
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
    /// Rewrite the map from the arena's region list `mem_map` (`(first frame, real base, frames)` per region, as `Spaces.mem_map` keeps it): one row `(model base, real base, bytes)` per region, in order.
    /// `false`: the list is longer than the room, nothing was changed.
    pub fn load(&mut self, mem_map: &[(u64, u64, u64)]) -> bool {
        if mem_map.len() > crate::MAX_MEM_REGIONS {
            return false;
        }
        let mut n = 0usize;
        for i in 0..crate::MAX_MEM_REGIONS {
            let Some(&(first, real, frames)) = mem_map.get(i) else { break };
            let Some(slot) = self.rows.get_mut(i) else { break };
            *slot = (crate::space::FRAME_ARENA_BASE.saturating_add(first.saturating_mul(crate::space::FRAME_SIZE)), real, frames.saturating_mul(crate::space::FRAME_SIZE));
            n = i.saturating_add(1);
        }
        // PLANT (`plant_f29_regionmap_alloc`): the row storage is rebuilt, one allocation per refresh (what `collect` did).
        #[cfg(feature = "plant_f29_regionmap_alloc")]
        {
            self.rows = self.rows.to_vec().into_boxed_slice();
        }
        self.len = n;
        true
    }
}

impl Default for RegionMap {
    fn default() -> Self {
        Self::new()
    }
}

impl KWindow {
    /// A handle over `inner` whose frame addresses are translated through `map`.
    pub fn new(inner: Box<dyn LeafTableMem>, map: alloc::vec::Vec<(u64, u64, u64)>) -> Self {
        KWindow { inner, map, emap: RegionMap::new() }
    }

    /// The real address of a model frame address (itself when no region holds it or the map is empty).
    pub fn real(&self, model: u64) -> u64 {
        for &(m, r, len) in &self.map {
            #[cfg(feature = "plant_window_gets_model_addresses")]
            let _ = (m, r, len);
            #[cfg(not(feature = "plant_window_gets_model_addresses"))]
            if model >= m && model.wrapping_sub(m) < len {
                return r.wrapping_add(model.wrapping_sub(m));
            }
        }
        model
    }
}

impl Default for KWindow {
    fn default() -> Self {
        #[cfg(any(test, feature = "host-emu"))]
        let inner: Box<dyn LeafTableMem> = Box::new(synthyrion_vmm_host::KTableMem::default());
        #[cfg(not(any(test, feature = "host-emu")))]
        let inner: Box<dyn LeafTableMem> = Box::new(synthyrion_vmm::NoMem);
        KWindow { inner, map: alloc::vec::Vec::new(), emap: RegionMap::new() }
    }
}

impl Clone for KWindow {
    fn clone(&self) -> Self {
        KWindow { inner: self.inner.clone_leaf(), map: self.map.clone(), emap: self.emap.clone() }
    }
}

impl core::fmt::Debug for KWindow {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "KWindow({} frames)", self.inner.frames())
    }
}

impl TableMem for KWindow {
    fn tables(&self, base: u64) -> Option<(&[u64], &[u32])> {
        self.inner.tables(self.real(base))
    }
    fn tables_mut(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32])> {
        let r = self.real(base);
        self.inner.tables_mut(r)
    }
    fn provide(&mut self, table: u64, sidecar: u64) -> bool {
        let (t, s) = (self.real(table), self.real(sidecar));
        self.inner.provide(t, s)
    }
    fn can_provide(&self, table: u64, sidecar: u64) -> bool {
        self.inner.can_provide(self.real(table), self.real(sidecar))
    }
    fn frames(&self) -> usize {
        self.inner.frames()
    }
    fn clone_box(&self) -> Box<dyn TableMem> {
        Box::new(self.clone())
    }
    fn entry_map(&self) -> &[(u64, u64, u64)] {
        self.emap.as_slice()
    }
    fn tables_mut_map(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32], &[(u64, u64, u64)])> {
        let r = self.real(base);
        // F29-MAP B2: `match`, not `?` (no core Try / FromResidual instance to cost)
        match self.inner.tables_mut(r) {
            Some((w, sd)) => Some((w, sd, self.emap.as_slice())),
            None => None,
        }
    }
    fn unprovide(&mut self, table: u64) {
        let r = self.real(table);
        self.inner.unprovide(r);
    }
    fn pair(&self, table: u64, side: u64) -> Option<(&[u64], &[u32])> {
        self.inner.pair(self.real(table), self.real(side))
    }
    fn pair_mut(&mut self, table: u64, side: u64) -> Option<(&mut [u64], &mut [u32])> {
        let (t, s) = (self.real(table), self.real(side));
        self.inner.pair_mut(t, s)
    }
    fn pair_mut_map(&mut self, table: u64, side: u64) -> Option<(&mut [u64], &mut [u32], &[(u64, u64, u64)])> {
        let (t, s) = (self.real(table), self.real(side));
        match self.inner.pair_mut(t, s) {
            Some((w, sd)) => Some((w, sd, self.emap.as_slice())),
            None => None,
        }
    }
}

/// The three behaviours the ruling forbids, as constants: `true` = the BUG is compiled in. A plant feature turns one on in the finished code; the stub commit had all three on.
pub(crate) const BUG_SIDECAR_DROPPED: bool = cfg!(feature = "plant_sidecar_addr_dropped");
pub(crate) const BUG_NO_COVERS: bool = cfg!(feature = "plant_window_unchecked");
pub(crate) const BUG_NO_REQUIRE: bool = cfg!(feature = "plant_attach_does_not_require");

/// Why a charged table could not be made.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TableError {
    /// The kernel was built over real memory and REQUIRES a table window, and none is attached: refused, never quietly put on the heap.
    NoTableWindow,
    /// The untyped the donated frame came from has no frame left for the sidecar (or the emulation's bound is reached): refused, nothing was charged.
    Exhausted,
    /// The host emulation was asked for on a kernel built over real memory (the arch layer attaches its own window there).
    EmulationOnRealMemory,
}
