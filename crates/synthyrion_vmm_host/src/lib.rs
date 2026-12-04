// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The HOST-ONLY table memories (F29-MAP host split): `VecMem`, `HostMem`, `HostTables`, `LentMem`, `LentRo` and the standalone `AddressSpace` over them.
//!
//! They allocate (`Vec`, `BTreeMap`) and no shipped image links them, so they live in a crate the kernel NEVER depends on: the kernel's dependency tree structurally excludes them (`tests/kernel_tree.rs` proves it
//! with `cargo tree`). The host models (an IO map, a sandbox box root, a pager's space) and the tests import `synthyrion_vmm_host::{AddressSpace, HostSpace}` and keep writing `AddressSpace::new(root)`.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use synthyrion_vmm::{ChargedTables, NoMem, TableMem, ENTRIES, PAGE_SIZE};

/// A reference [`TableMem`] over `Vec`s, for tests and for a host build: one `(words, sidecar)` pair per provided frame. NOT the arch layer's memory (that is a physical window); the same shape.
#[derive(Clone, Debug, Default)]
pub struct VecMem(BTreeMap<u64, (Vec<u64>, Vec<u32>)>);

impl VecMem {
    /// Provide the table frame `base` (zeroed words, a zeroed sidecar of exactly one 4 KiB frame).
    pub fn provide(&mut self, base: u64) {
        self.0.insert(base, (alloc::vec![0u64; ENTRIES], alloc::vec![0u32; 1024]));
    }

    /// Provide `n` consecutive frames from `first`.
    pub fn provide_run(&mut self, first: u64, n: u64) {
        for k in 0..n {
            self.provide(first.wrapping_add(k.wrapping_mul(PAGE_SIZE)));
        }
    }

    /// The raw words of the table frame `base` (a test corrupts them behind the model's back).
    pub fn words_mut(&mut self, base: u64) -> Option<&mut [u64]> {
        self.0.get_mut(&base).map(|(w, _)| w.as_mut_slice())
    }

    /// The raw sidecar of the table frame `base`.
    pub fn sidecar_mut(&mut self, base: u64) -> Option<&mut [u32]> {
        self.0.get_mut(&base).map(|(_, sd)| sd.as_mut_slice())
    }
}

impl TableMem for VecMem {
    fn tables(&self, base: u64) -> Option<(&[u64], &[u32])> {
        self.0.get(&base).map(|(w, sd)| (w.as_slice(), sd.as_slice()))
    }
    fn tables_mut(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32])> {
        self.0.get_mut(&base).map(|(w, sd)| (w.as_mut_slice(), sd.as_mut_slice()))
    }
    fn provide(&mut self, table: u64, _sidecar: u64) -> bool {
        VecMem::provide(self, table);
        true
    }
    fn clone_box(&self) -> Box<dyn TableMem> {
        Box::new(self.clone())
    }
    fn frames(&self) -> usize {
        self.0.len()
    }
}

/// **The host table memory of a standalone address space** (F28d unit B: it replaces the heap store `HeapTables`, which is deleted). A [`VecMem`] that PROVIDES A FRAME ON DEMAND when the store makes a table
/// (`tables_mut` of a base nobody provided), so `AddressSpace::new(root)` stays infallible for the host models outside the kernel (an IO map, a sandbox box root, a pager's space, the tests). A kernel's trees
/// never use it: they are charged over the table window (`microkernel`), whose frames are provided from the arena first. The words are in `Vec`s of this memory, exactly the format of a charged table (check
/// words and parity in the sidecar), so the host models and the kernel run the SAME store code. It is a host emulation: its size is the host's, not a kernel bound.
#[derive(Clone, Debug, Default)]
pub struct HostMem(VecMem);

impl HostMem {
    /// The raw words of the table frame `base` (a test corrupts them behind the model's back).
    pub fn words_mut(&mut self, base: u64) -> Option<&mut [u64]> {
        self.0.words_mut(base)
    }

    /// The raw sidecar of the table frame `base`.
    pub fn sidecar_mut(&mut self, base: u64) -> Option<&mut [u32]> {
        self.0.sidecar_mut(base)
    }
}

impl TableMem for HostMem {
    fn tables(&self, base: u64) -> Option<(&[u64], &[u32])> {
        self.0.tables(base)
    }
    fn tables_mut(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32])> {
        if self.0.tables(base).is_none() {
            self.0.provide(base);
        }
        self.0.tables_mut(base)
    }
    fn provide(&mut self, table: u64, sidecar: u64) -> bool {
        TableMem::provide(&mut self.0, table, sidecar)
    }
    fn clone_box(&self) -> Box<dyn TableMem> {
        Box::new(self.clone())
    }
    fn frames(&self) -> usize {
        self.0.frames()
    }
}

/// The store of a standalone address space: charged tables over [`HostMem`].
pub type HostTables = ChargedTables<HostMem>;

/// **A window LENT to one view** (BYROOT-1 unit 3): the shared memory every tree's tables live in, borrowed for the life of one operation. `Default` is the DETACHED handle (it holds no frame), so the store
/// types that need `Default` can be built over it. Every call goes straight to the shared memory.
/// F29-MAP: NOT generic. It lends the host test memory [`VecMem`] and nothing else (the kernel lends its window through its own `KView`; no shipped image links this type), so a lent window cannot lend a lent window:
/// there is no inner `TableMem` dispatch for it to cost, and no cycle for the WCET row of `<M as TableMem>` to contain.
///
/// A lent window cannot lend a lent window (rejected at compile time):
///
/// ```compile_fail
/// use synthyrion_vmm_host::LentMem;
/// let mut inner = LentMem(None);
/// let _outer = LentMem(Some(&mut inner));
/// ```
///
/// and it lends a [`VecMem`] fine:
///
/// ```
/// use synthyrion_vmm_host::{LentMem, VecMem};
/// let mut mem = VecMem::default();
/// let _ok = LentMem(Some(&mut mem));
/// ```
pub struct LentMem<'a>(pub Option<&'a mut VecMem>);

impl Default for LentMem<'_> {
    fn default() -> Self {
        LentMem(None)
    }
}

impl TableMem for LentMem<'_> {
    fn tables(&self, base: u64) -> Option<(&[u64], &[u32])> {
        self.0.as_deref()?.tables(base)
    }
    fn tables_mut(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32])> {
        self.0.as_deref_mut()?.tables_mut(base)
    }
    fn provide(&mut self, table: u64, sidecar: u64) -> bool {
        self.0.as_deref_mut().is_some_and(|m| TableMem::provide(m, table, sidecar))
    }
    fn can_provide(&self, table: u64, sidecar: u64) -> bool {
        self.0.as_deref().is_some_and(|m| m.can_provide(table, sidecar))
    }
    fn clone_box(&self) -> alloc::boxed::Box<dyn TableMem> {
        Box::new(NoMem)
    }
    fn frames(&self) -> usize {
        self.0.as_deref().map_or(0, |m| m.frames())
    }
    fn unprovide(&mut self, table: u64) {
        if let Some(m) = self.0.as_deref_mut() {
            m.unprovide(table);
        }
    }
    fn entry_map(&self) -> &[(u64, u64, u64)] {
        match self.0.as_deref() {
            Some(m) => m.entry_map(),
            None => &[],
        }
    }
    fn tables_mut_map(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32], &[(u64, u64, u64)])> {
        self.0.as_deref_mut()?.tables_mut_map(base)
    }
    fn pair(&self, table: u64, side: u64) -> Option<(&[u64], &[u32])> {
        self.0.as_deref()?.pair(table, side)
    }
    fn pair_mut(&mut self, table: u64, side: u64) -> Option<(&mut [u64], &mut [u32])> {
        self.0.as_deref_mut()?.pair_mut(table, side)
    }
    fn pair_mut_map(&mut self, table: u64, side: u64) -> Option<(&mut [u64], &mut [u32], &[(u64, u64, u64)])> {
        self.0.as_deref_mut()?.pair_mut_map(table, side)
    }
}

/// [`LentMem`] for a reader: the shared memory borrowed for READING only (`tables_mut` and `provide` refuse), so a `&self` observer cannot write through its view.
pub struct LentRo<'a>(pub Option<&'a VecMem>);

impl Default for LentRo<'_> {
    fn default() -> Self {
        LentRo(None)
    }
}

impl TableMem for LentRo<'_> {
    fn tables(&self, base: u64) -> Option<(&[u64], &[u32])> {
        self.0?.tables(base)
    }
    fn tables_mut(&mut self, _base: u64) -> Option<(&mut [u64], &mut [u32])> {
        None
    }
    fn pair(&self, table: u64, side: u64) -> Option<(&[u64], &[u32])> {
        self.0?.pair(table, side)
    }
    fn provide(&mut self, _table: u64, _sidecar: u64) -> bool {
        false
    }
    fn can_provide(&self, table: u64, sidecar: u64) -> bool {
        self.0.is_some_and(|m| m.can_provide(table, sidecar))
    }
    fn clone_box(&self) -> alloc::boxed::Box<dyn TableMem> {
        Box::new(NoMem)
    }
    fn frames(&self) -> usize {
        self.0.map_or(0, |m| m.frames())
    }
    fn entry_map(&self) -> &[(u64, u64, u64)] {
        match self.0 {
            Some(m) => m.entry_map(),
            None => &[],
        }
    }
}

/// The standalone address space of the host models: charged tables over [`HostMem`].
pub type AddressSpace = synthyrion_vmm::AddressSpace<HostTables>;

/// `AddressSpace::new(root)` for the host space (an inherent `new` cannot be added to a foreign type, so it is this trait; import it next to [`AddressSpace`]).
pub trait HostSpace {
    /// A fresh, empty address space rooted at PML4 frame `root` (masked to a 4 KiB frame; give each process a distinct one). Infallible: [`HostMem`] provides the root frame on demand.
    fn new(root: u64) -> Self;
}

impl HostSpace for synthyrion_vmm::AddressSpace<HostTables> {
    fn new(root: u64) -> Self {
        // HostMem provides a frame for any base on demand, so the root table is always made (and `new_lenient` cannot fail anyway: no panic path).
        synthyrion_vmm::AddressSpace::new_lenient(root, HostTables::default())
    }
}

// ---- the kernel's host emulation window (moved from microkernel/src/tablemem.rs, F29-MAP WCET-HOSTEMU-MOVE-1) ----

/// The most table frames the emulation holds (the kernel pins it equal to its own `TABLE_EMU_FRAMES` with a compile-time assertion).
pub const TABLE_EMU_FRAMES: usize = 32768;

/// Words of one table frame and `u32`s of one sidecar frame (the host emulation's).
const TABLE_WORDS: usize = 512;
const SIDECAR_U32S: usize = 1024;

/// The host's stand-in for the table frames of the ONE shared window: a table frame (512 words) and a sidecar frame (1024 `u32`s) per provided table, zeroed, kept SORTED by the frame's address (a binary search finds
/// a frame, an append is the common insert because the arena hands frames out in ascending order). Bounded by [`TABLE_EMU_FRAMES`] across the kernel (the kernel counts what it provides; see
/// `Spaces::table_emu_frames`). A sorted `Vec` and not a `BTreeMap`: the map's rebalancing code for this value type (merge, steal, remove) was about 4 KB of the firmware disk slot for an emulation that needs none of it.
/// F29-MAP (HOST-EMU-SPLIT-1): the host emulation exists only in the builds that have one, `test` and the `host-emu` feature, like the object-memory emulation. The machine build (the firmware slot, `release_lean`) links NO `KTableMem`: its default
/// window is [`synthyrion_vmm::NoMem`] (holds no frame, a ZST), so a tree born with no factory-made window is refused BY NAME (`NoTableWindow` / a counted window refusal), never given an allocating emulation. The machine images that run
/// trees attach their arch window (the factory) and never touch this type; `boot_legacy` `domain_ipc` makes no tree at all.
#[derive(Clone, Debug, Default)]
pub struct KTableMem {
    frames: alloc::vec::Vec<(u64, Box<[u64]>, Box<[u32]>)>,
}

impl KTableMem {
    /// Where the frame `base` is (`Ok`) or would be inserted (`Err`).
    fn find(&self, base: u64) -> Result<usize, usize> {
        self.frames.binary_search_by_key(&base, |f| f.0)
    }
}

impl synthyrion_vmm::LeafTableMem for KTableMem {
    fn clone_leaf(&self) -> Box<dyn synthyrion_vmm::LeafTableMem> {
        Box::new(self.clone())
    }
}

impl TableMem for KTableMem {
    fn tables(&self, base: u64) -> Option<(&[u64], &[u32])> {
        match self.find(base) {
            Ok(i) => match self.frames.get(i) {
                Some((_, w, s)) => Some((&**w, &**s)),
                None => None,
            },
            Err(_) => None,
        }
    }
    fn tables_mut(&mut self, base: u64) -> Option<(&mut [u64], &mut [u32])> {
        match self.find(base) {
            Ok(i) => match self.frames.get_mut(i) {
                Some((_, w, s)) => Some((&mut **w, &mut **s)),
                None => None,
            },
            Err(_) => None,
        }
    }
    fn provide(&mut self, table: u64, _sidecar: u64) -> bool {
        if self.frames.len() >= TABLE_EMU_FRAMES {
            return false;
        }
        match self.find(table) {
            // a frame provided again is ZEROED IN PLACE (what replacing it always came to), never replaced: a replacement would drop the old boxes (a destructor may panic: the census refuses it)
            Ok(i) => {
                if let Some((_, w, sd)) = self.frames.get_mut(i) {
                    w.fill(0);
                    sd.fill(0);
                }
            }
            Err(i) => {
                let entry = (table, alloc::vec![0u64; TABLE_WORDS].into_boxed_slice(), alloc::vec![0u32; SIDECAR_U32S].into_boxed_slice());
                self.frames.insert(i, entry)
            }
        }
        true
    }
    fn can_provide(&self, _table: u64, _sidecar: u64) -> bool {
        self.frames.len() < TABLE_EMU_FRAMES
    }
    fn clone_box(&self) -> Box<dyn TableMem> {
        Box::new(self.clone())
    }
    fn frames(&self) -> usize {
        self.frames.len()
    }
    fn unprovide(&mut self, table: u64) {
        if let Ok(i) = self.find(table) {
            let _ = self.frames.remove(i);
        }
    }
}

