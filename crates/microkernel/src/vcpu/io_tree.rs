// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **AN IO SPACE'S MAPPINGS ARE REAL LEAF ENTRIES IN RETYPED TABLES** (F6/F7 HEAP-1 for IO spaces, owner priority BIG-THREE-1, 2026-11-04; the same walker as the EPT, `ept_tables.rs`).
//! seL4 keeps the I/O page tables of a device in the memory the user retyped for them. This kernel kept an IO space's mappings as 4,096 records in one kernel-heap box. Now:
//!
//! * the IO space's own charged frames are its ROOT table (frame 0, the full 512 entries: the IOVA limit stays 48 bits, exactly as an EPT's guest-physical limit) and its device-binding
//!   words (frame 1, `iospace/record.rs`);
//! * a lower table (PDPT, PD, PT) is a separately retyped, separately charged one-frame object ([`RetypeKind::EptTable`](crate::RetypeKind)), linked in by `Kernel::iospace_install_table`;
//! * `iospace_map` writes the real 4 KiB leaf (Intel second-level format, which VT-d's second-level tables share: read bit 0, write bit 1; the backend, not the kernel, builds the hardware tables);
//!   a level that is not installed is the typed refusal [`crate::IoError::MissingLevel`], never an allocation; there is no cap on mappings other than the memory the holder retyped into tables
//!   and the kernel-wide count (`MAX_IO_MAPS`);
//! * lookup, unmap, the leaf listing and the frame-death sweep WALK the words in the frames.
//!
//! A LEGACY (pre-seal, allocator-backed) space provisions its own missing tables from the allocator, uncharged, as every legacy object does, and returns them with the space; a retyped space is strict.
//!
//! A leaf carries one bit the hardware ignores: [`STUCK`] (bit 56) marks a mapping of a frame that died while the backend still refused to remove it, so the record is kept and counted, never forgotten.
use super::ept_tables::{slot, span_base, Found, Fmt, Owner, TableAt, TableRec, Tree, ENTRIES};
use super::*;
use hypervisor::{ept_leaf_entry, EPT_MT_WB, EPT_PHYS_MASK};

/// **WCET (review F2): the entries one sweep reads per installed table.** A walk over an IO space's tables is resumable (each call starts at the slot holding `from`), so a sweep that visits every leaf in
/// IOVA order reads each table's entries about once: reads <= IO_SWEEP_ENTRIES_PER_TABLE x (installed tables of the space, at most one root + the tables its holder retyped and installed) + a constant
/// number of reads per leaf (<= MAX_IO_MAPS in all). The frame-death sweep adds this for every space with a mapping (<= MAX_IOSPACES). A test measures it (4,096 leaves, 11 tables: ~38 k reads).
pub(crate) const IO_SWEEP_ENTRIES_PER_TABLE: u64 = 512;
const _: () = assert!(IO_SWEEP_ENTRIES_PER_TABLE == ENTRIES, "the sweep bound is the table width of the walker");

/// The software-defined bit of a leaf: the frame died and the backend refused to unmap it.
const STUCK: u64 = 1 << 56;
/// Read, write, execute: the bits that make an entry present at a non-leaf level.
const RWX: u64 = 7;

/// Why a leaf could not be written.
pub(crate) enum LeafErr {
    /// The table at this level (3, 2 or 1) is not installed.
    Missing,
    /// A leaf is already there.
    Present,
    /// The entry could not be encoded (a physical address that does not fit), or the tree is gone.
    Invalid,
}

/// Why a table could not be installed.
pub(crate) enum InstallErr {
    Denied,
    Invalid,
    Missing,
    Present,
}

/// One leaf found by a walk.
#[derive(Clone, Copy)]
pub(crate) struct IoLeaf {
    pub(crate) iova: u64,
    pub(crate) pa: u64,
    pub(crate) write: bool,
    pub(crate) stuck: bool,
}

impl Kernel {
    /// The leaf at exactly `iova` in the tree at `root`.
    pub(crate) fn iot_find(&self, root: u64, iova: u64) -> Option<IoLeaf> {
        let (table, off, l) = self.tree_leaf_slot(Self::iot_tree(root), iova)?;
        if l.start != iova {
            return None;
        }
        let e = self.obj_peek_word(table, off);
        // the walker reports a leaf's host address as the MODEL address of the frame (DEVICE-FRAME-1); an IO space records and reports REAL addresses (what the backend was given), so convert back
        Some(IoLeaf { iova, pa: self.spaces.real_phys_dev(l.host), write: l.perms.write, stuck: e & STUCK != 0 })
    }

    /// The first leaf at or after `from` in the tree at `root` (4 KiB leaves only: an IO space never holds a large one).
    pub(crate) fn iot_next(&self, root: u64, from: u64) -> Option<IoLeaf> {
        let (iova, pa, len, perms) = self.tree_leaf_from(Self::iot_tree(root), from)?;
        if len != 4096 {
            return None;
        }
        let stuck = self.iot_find(root, iova).is_some_and(|l| l.stuck);
        Some(IoLeaf { iova, pa: self.spaces.real_phys_dev(pa), write: perms.write, stuck })
    }

    /// Write the leaf mapping `iova` to `pa` (device-writable iff `write`) in the tree at `root` owned by space `owner`. `legacy` spaces provision a missing table from the allocator; others refuse.
    /// Every refusal leaves the tables as they were (a table provisioned on the way stays: it is an installed, empty table).
    pub(crate) fn iot_put(&mut self, owner: u64, root: u64, iova: u64, pa: u64, write: bool, legacy: bool) -> Result<(), LeafErr> {
        let mut made = 0u8;
        let table = loop {
            match self.tree_table_at(Self::iot_tree(root), iova, 1) {
                Some(Found::Table(t)) => break t,
                Some(Found::Missing(l)) if legacy && made < 3 => {
                    self.iot_provision_one(owner, root, iova, l)?;
                    made = made.saturating_add(1);
                }
                Some(Found::Missing(_)) => return Err(LeafErr::Missing),
                Some(Found::Blocked) | None => return Err(LeafErr::Invalid),
            }
        };
        let off = slot(iova, 1);
        if self.obj_peek_word(table, off) != 0 {
            return Err(LeafErr::Present);
        }
        let e = ept_leaf_entry(pa, Perms { read: true, write, execute: false }, EPT_MT_WB).map_err(|_| LeafErr::Invalid)?;
        if !self.obj_set_word_ok(table, off, e) {
            return Err(LeafErr::Invalid); // the memory refused the word: no leaf exists, the caller undoes what it did before (review F5)
        }
        Ok(())
    }

    /// Clear the leaf at exactly `iova`; whether there was one.
    pub(crate) fn iot_clear(&mut self, root: u64, iova: u64) -> bool {
        let Some((table, off, l)) = self.tree_leaf_slot(Self::iot_tree(root), iova) else { return false };
        if l.start != iova {
            return false;
        }
        self.obj_set_word(table, off, 0);
        true
    }

    /// Mark the leaf at `iova` stuck (its frame died and the backend refused to unmap it).
    pub(crate) fn iot_mark_stuck(&mut self, root: u64, iova: u64) {
        let Some((table, off, l)) = self.tree_leaf_slot(Self::iot_tree(root), iova) else { return };
        if l.start != iova {
            return;
        }
        let e = self.obj_peek_word(table, off);
        self.obj_set_word(table, off, e | STUCK);
    }

    /// Legacy path: make the table of `level` for `iova` out of an allocator frame and link it under its (installed) parent.
    pub(crate) fn iot_provision_one(&mut self, owner: u64, root: u64, iova: u64, level: u8) -> Result<(), LeafErr> {
        let Some(Found::Table(parent)) = self.tree_table_at(Self::iot_tree(root), iova, level.saturating_add(1)) else { return Err(LeafErr::Invalid) };
        let off = slot(iova, level.saturating_add(1));
        if self.obj_peek_word(parent, off) != 0 {
            return Err(LeafErr::Invalid);
        }
        // F29-MAP: the table index is bounded (bidx::table_capacity): refuse before taking a frame; an insert that still fails undoes the link and returns the frame
        if self.h.tables.is_full() {
            return Err(LeafErr::Invalid);
        }
        let Some(frame) = self.spaces.alloc_frame() else { return Err(LeafErr::Invalid) };
        self.iot_scrub_table(frame);
        let phys = self.spaces.real_phys(frame);
        self.obj_set_word(parent, off, phys | RWX);
        self.h.next_table = self.h.next_table.saturating_add(1);
        let id = self.h.next_table;
        if !self.h.tables.insert(id, TableRec { frame, at: Some(TableAt { owner: Owner::Io(owner), level, base: span_base(iova, level) }), legacy: true }) {
            self.obj_set_word(parent, off, 0);
            let _ = self.spaces.free_frame(frame);
            return Err(LeafErr::Invalid);
        }
        Ok(())
    }

    fn iot_scrub_table(&mut self, frame: u64) {
        for i in 0..512u64 {
            self.obj_set_word(frame, i << 3, 0);
        }
    }

    /// **Install a retyped table into the tree at `root` of IO space `owner`**: the parent entry is written and the table is recorded as belonging to the space. `level` 3, 2 or 1; `iova` aligned
    /// to the table's span. The table one level up must already be installed, the slot must be empty, and a table is installed once.
    pub(crate) fn iot_install(&mut self, owner: u64, root: u64, tid: u64, level: u8, iova: u64) -> Result<(), InstallErr> {
        if !(1..=3).contains(&level) || iova != span_base(iova, level) {
            return Err(InstallErr::Invalid);
        }
        let Some(rec) = self.h.tables.get(&tid).copied() else { return Err(InstallErr::Denied) };
        if rec.at.is_some() {
            return Err(InstallErr::Invalid);
        }
        let parent = match self.tree_table_at(Self::iot_tree(root), iova, level.saturating_add(1)) {
            Some(Found::Table(t)) => t,
            Some(Found::Missing(_)) => return Err(InstallErr::Missing),
            Some(Found::Blocked) | None => return Err(InstallErr::Invalid),
        };
        let off = slot(iova, level.saturating_add(1));
        if self.obj_peek_word(parent, off) != 0 {
            return Err(InstallErr::Present);
        }
        let phys = self.spaces.real_phys(rec.frame);
        if phys & !EPT_PHYS_MASK != 0 {
            return Err(InstallErr::Invalid);
        }
        self.obj_set_word(parent, off, phys | RWX);
        if let Some(r) = self.h.tables.get_mut(&tid) {
            r.at = Some(TableAt { owner: Owner::Io(owner), level, base: iova });
        }
        Ok(())
    }

    /// The level (3, 2 or 1) whose table must be installed before `iova` can be mapped in the tree at `root`, or `None` when the leaf table is there.
    pub(crate) fn iot_missing(&self, root: u64, iova: u64) -> Option<u8> {
        match self.tree_table_at(Self::iot_tree(root), iova, 1) {
            Some(Found::Missing(l)) => Some(l),
            _ => None,
        }
    }

    /// IO space `owner` is being released: every table installed in it is orphaned and scrubbed (a legacy one goes back to the allocator), and the root is scrubbed by the caller.
    pub(crate) fn iot_release_tables(&mut self, owner: u64) {
        // DESTROY-HEAP-1 kind B (U-B3): ONE counted pass over the table index with a cursor (no list is built: destroying a space allocates nothing; no closure is passed to an iterator consumer). A legacy table leaves
        // the index, a retyped one is orphaned (`at` cleared). The cursor only moves forward, so the pass is at most `cap` steps (the index's own capacity)
        let mut cursor = 0u64;
        for _ in 0..crate::bidx::IDX_MAX_RECORDS {
            let Some((k, r)) = self.h.tables.first_from(cursor) else { break };
            cursor = k.saturating_add(1);
            let Some(a) = r.at else { continue };
            let mine = a.owner == Owner::Io(owner);
            if !mine {
                continue;
            }
            self.iot_scrub_table(r.frame);
            if r.legacy {
                self.h.tables.remove(&k);
                let _ = self.spaces.free_frame(r.frame);
            } else if let Some(r) = self.h.tables.get_mut(&k) {
                r.at = None;
            }
        }
    }
}

impl Kernel {
    /// The tree of an IO space: its charged root frame, in the neutral Intel second-level format (VT-d shares it; the backend builds the hardware tables).
    fn iot_tree(root: u64) -> Tree {
        Tree { root, fmt: Fmt::Intel }
    }
}
