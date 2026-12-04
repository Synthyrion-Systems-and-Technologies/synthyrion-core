// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **AN EPT IS PAGING STRUCTURES IN RETYPED FRAMES** (F6/F7 HEAP-1 unit E1, owner ruling HYPERVISOR-PLACE-1 answer 2, 2026-11-04). seL4's guest address space is a tree of page-table OBJECTS the
//! user retyped from untyped memory and linked together, and a mapping is a real entry in one of them. This kernel kept an EPT as a `Vec<Mapping>` model on its heap (and the arch layer built its
//! own hardware tables from that model on every change). Now:
//!
//! * the EPT object's own charged frame is its ROOT table (PML4, 512 entries of 8 bytes);
//! * a lower table (PDPT, PD, PT) is a separately retyped, separately charged one-frame object ([`RetypeKind::EptTable`](crate::RetypeKind)), born empty and unbound, and linked in by
//!   [`Kernel::ept_install_table`] at a named level and guest-physical address;
//! * [`Kernel::ept_map`] writes the real leaf entry (4 KiB at level 1, 2 MiB at level 2). A level that is not installed is a TYPED refusal ([`HvError::MissingLevel`]), never an allocation: there is
//!   no cap on the number of mappings other than the memory the holder retyped into tables;
//! * translation, access checks, unmap and the leaf listing WALK the words in the frames. The kernel keeps one index entry per EPT root and per table; the entries are the state.
//!
//! **The entries are in the backend's OWN hardware format** (E2): a space made for Intel EPT (or for either, `backend == None`) holds EPT entries (read/write/execute in bits 2:0, bit 7 for a 2 MiB
//! leaf, write-back); a space made for AMD NPT holds nested-page-table entries (present = readable: P and U/S, R/W, NX; PS for a 2 MiB leaf); a space made for ARM holds stage-2 descriptors
//! (valid, table / page, S2AP, XN, access flag; a 2 MiB BLOCK at level 2) with a THREE-level tree whose root is the level-1 table (39-bit IPA, `VTCR_EL2` `T0SZ = 25`). The encoders are the
//! `hypervisor` crate's own (`ept_leaf_entry`, `npt_leaf_entry`, `s2_leaf_entry`), so the words the kernel writes are the words the CPU walks and the arch layer can take the root frame as the table
//! pointer (E4). A backend that cannot express a permission (NPT or stage-2 write+execute, execute-only) is refused at the call, as before.
//!
//! LIMITS, stated at the mechanism: a 1 GiB leaf is not supported (a `Frame1G` is refused, as before); a frame's death still finds its leaves through the `frames` index (E3 replaces it by a counted
//! scan of the trees); the table index entries (id -> frame) are kernel heap like a notification's.
use super::*;
use hypervisor::stage2::{s2_entry_perms, s2_leaf_entry, Stage2EncodeError, Stage2Mem, S2_ADDR_MASK, S2_VALID};
use hypervisor::svm::{npt_entry_perms, npt_leaf_entry, NptEncodeError, NPT_ADDR_MASK, NPT_P, NPT_RW, NPT_US};
use hypervisor::{ept_leaf_entry, ept_leaf_entry_wx, EptEncodeError, EPT_EXECUTE, EPT_LARGE_PAGE, EPT_MT_UC, EPT_MT_WB, EPT_PHYS_MASK, EPT_READ, EPT_WRITE};

/// DEVICE-FRAME-1: the NPT leaf bits that make a page uncached (PWT, PCD).
const NPT_PWT_PCD: u64 = 0x18;

/// Entries in one table.
pub(super) const ENTRIES: u64 = 512;
/// The most positions one [`Kernel::ept_scan_step`] call examines (PREEMPTIBLE-LONG-OPS-1: the per-call bound of a frame-death scan is this constant times the cost of one position, four entry reads and at most one write).
pub(super) const EPT_SCAN_UNITS: u64 = 64;
/// F29B (coordinator ruling, 2026-11-12): the slice is 64 positions. One frame-death call then has a worst case of the same order as the heaviest IPC entries; the price is more calls to tear down a large tree (8 for an empty four-level root), which is fine: teardown is preemptible and not latency-critical.
const _: () = assert!(EPT_SCAN_UNITS == 64);
/// Positions of a four-level tree (512^4 = 2^36) and of a three-level one (512^3 = 2^27), written as literals so the cursor bound has no multiplication for the census to price.
const SCAN_POSITIONS_4: u64 = 1 << 36;
const SCAN_POSITIONS_3: u64 = 1 << 27;
const _: () = assert!(SCAN_POSITIONS_4 == 512 * 512 * 512 * 512 && SCAN_POSITIONS_3 == 512 * 512 * 512);
/// The most leaf entries one EPT can hold, R10: its root plus every table the index can install (`IDX_MAX_RECORDS`), `ENTRIES` entries each = 2,097,664 (TABLES-PER-SPACE-1), NOT 512^3: the bound of every walk that lists them.
// written as a literal so the WCET capacity row can be checked against it (the assertion below pins the arithmetic)
const LEAF_LIMIT: u64 = 2097664;
const _: () = assert!(LEAF_LIMIT == (ENTRIES as u64) * (1 + crate::bidx::IDX_MAX_RECORDS as u64), "LEAF_LIMIT is the leaf entries of a root plus every installed table");
/// Read, write and execute: the bits of a non-leaf entry that let the walk pass.
const E_RWX: u64 = EPT_READ | EPT_WRITE | EPT_EXECUTE;
/// 2 MiB.
const LARGE: u64 = 2 << 20;
/// The low bits of a 2 MiB address (a literal: no subtraction for the census to price).
const LARGE_LOW: u64 = 0x1F_FFFF;

/// Whose paging-structure tree a table is linked into: a guest-physical space (an EPT object id) or a device IO space (its id; the IO space's tree is its charged root frame, VMHOST-DEV's unit).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Owner {
    Ept(u64),
    /// An IO space (its object id): its tree is its charged root frame (`iospace/record.rs`).
    Io(u64),
}

/// Where a retyped table is linked in (None until `ept_install_table`).
#[derive(Clone, Copy)]
pub(super) struct TableAt {
    pub(super) owner: Owner,
    /// Which table it is: 3 = PDPT, 2 = PD, 1 = PT.
    pub(super) level: u8,
    /// The first guest-physical address its entries cover.
    pub(super) base: u64,
}

/// One retyped table's index entry: the MODEL address of its frame and where it is linked.
#[derive(Clone, Copy)]
pub(super) struct TableRec {
    pub(super) frame: u64,
    pub(super) at: Option<TableAt>,
    /// Made by the legacy (pre-seal) path for a legacy EPT: the frame came from the allocator and goes back with the EPT. A retyped table is charged to its region and is never freed here.
    pub(super) legacy: bool,
}

impl TableRec {
    /// The filler of the unused slots of the table index.
    pub(super) const EMPTY: TableRec = TableRec { frame: 0, at: None, legacy: false };
}

/// A leaf found by a walk.
#[derive(Clone, Copy)]
pub(super) struct Leaf {
    pub(super) start: u64,
    pub(super) host: u64,
    pub(super) perms: Perms,
}

/// What a walk to a table found.
pub(super) enum Found {
    Table(u64),
    /// The level (3, 2 or 1) whose table is not installed.
    Missing(u8),
    /// A 2 MiB leaf is in the way.
    Blocked,
}

/// The entry format of a tree: which hardware walks it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Fmt {
    /// Intel EPT (also the format of a space made for either backend, and of VT-d second-level leaves: read bit 0, write bit 1).
    Intel,
    /// AMD nested page tables.
    Npt,
    /// ARM stage-2 (three levels, root = level 1).
    Arm,
}

impl Fmt {
    /// The level of the root table: 4 for the x86 formats, 3 for ARM (whose walk starts at level 1).
    fn root_level(self) -> u8 {
        match self {
            Fmt::Arm => 3,
            _ => 4,
        }
    }

    /// The first guest-physical address this format cannot translate: ARM stage-2 is 39-bit IPA, the x86 formats (Intel EPT, AMD NPT) four levels of 9 bits over a 4 KiB page = 48 bits. An address at
    /// or above it would index the root with its low 9 bits again and ALIAS onto a low guest address (review F5), so it is refused wherever a gpa enters.
    fn gpa_limit(self) -> u64 {
        match self {
            Fmt::Arm => ARM_IPA_LIMIT,
            _ => X86_GPA_LIMIT,
        }
    }
}

/// A tree to walk: the MODEL address of its root frame and its entry format.
#[derive(Clone, Copy)]
pub(super) struct Tree {
    pub(super) root: u64,
    pub(super) fmt: Fmt,
}

/// The first guest-physical address ARM stage-2 cannot translate (39-bit IPA).
const ARM_IPA_LIMIT: u64 = 1 << 39;
/// The first guest-physical address the x86 formats (Intel EPT, AMD NPT) cannot translate (48-bit).
const X86_GPA_LIMIT: u64 = 1 << 48;

/// Whether an entry lets the walk pass (a present table, or a present leaf).
fn present(f: Fmt, e: u64) -> bool {
    match f {
        Fmt::Intel => e & E_RWX != 0,
        Fmt::Npt => e & NPT_P != 0 && e & NPT_US != 0,
        Fmt::Arm => e & S2_VALID != 0,
    }
}

/// Whether a present entry at level 2 or 3 is a LEAF (a 2 MiB or 1 GiB mapping) and not a pointer to a table.
fn is_large(f: Fmt, e: u64) -> bool {
    match f {
        Fmt::Intel | Fmt::Npt => e & EPT_LARGE_PAGE != 0,
        Fmt::Arm => e & 3 == 1,
    }
}

/// The physical address a present table entry points at.
fn table_addr(f: Fmt, e: u64) -> u64 {
    match f {
        Fmt::Intel => e & EPT_PHYS_MASK,
        Fmt::Npt => e & NPT_ADDR_MASK,
        Fmt::Arm => e & S2_ADDR_MASK,
    }
}

/// A non-leaf entry for the table at physical `phys`: the walk passes with every right, the permissions live in the leaves.
fn table_entry(f: Fmt, phys: u64) -> u64 {
    match f {
        Fmt::Intel => phys | E_RWX,
        Fmt::Npt => phys | NPT_P | NPT_RW | NPT_US,
        Fmt::Arm => phys | 0b11,
    }
}

/// Whether `phys` fits the address field of a table entry of this format.
fn table_addr_ok(f: Fmt, phys: u64) -> bool {
    phys == table_addr(f, phys)
}

/// The rights a present leaf carries.
fn leaf_perms(f: Fmt, e: u64) -> Perms {
    match f {
        Fmt::Intel => perms_of(e),
        Fmt::Npt => npt_entry_perms(e),
        Fmt::Arm => s2_entry_perms(e),
    }
}

/// The host address a present leaf maps (a 2 MiB leaf's low 21 bits are zero).
fn leaf_host(f: Fmt, e: u64, large: bool) -> u64 {
    let m = match f {
        Fmt::Intel => EPT_PHYS_MASK,
        Fmt::Npt => NPT_ADDR_MASK,
        Fmt::Arm => S2_ADDR_MASK,
    };
    if large {
        e & m & !LARGE_LOW
    } else {
        e & m
    }
}

/// Encode a leaf for `host` with `perms` in format `f`: a 4 KiB page, or (`large`) a 2 MiB leaf whose host address must be 2 MiB aligned. `wx_ok` is the named right to write+execute (Intel
/// only: neither NPT nor stage-2 here expresses it).
fn encode_leaf(f: Fmt, host: u64, large: bool, perms: Perms, wx_ok: bool, device: bool) -> Result<u64, HvError> {
    if large && host & LARGE_LOW != 0 {
        return Err(HvError::Invalid);
    }
    // DEVICE-FRAME-1: a device frame is never executable and never a large leaf; its memory type is the uncached one in every format
    if device && (perms.execute || large) {
        return Err(HvError::Invalid);
    }
    match f {
        Fmt::Intel => {
            let mt = if device { EPT_MT_UC } else { EPT_MT_WB };
            let e = if wx_ok { ept_leaf_entry_wx(host, perms, mt) } else { ept_leaf_entry(host, perms, mt) };
            let e = e.map_err(|x| if x == EptEncodeError::WriteExecute { HvError::WriteExecute } else { HvError::Invalid })?;
            Ok(if large { e | EPT_LARGE_PAGE } else { e })
        }
        Fmt::Npt => {
            let e = npt_leaf_entry(host, perms).map_err(|x| if x == NptEncodeError::WriteExecute { HvError::WriteExecute } else { HvError::Invalid })?;
            // PWT | PCD: uncached for a device frame
            let e = if device { e | NPT_PWT_PCD } else { e };
            Ok(if large { e | EPT_LARGE_PAGE } else { e })
        }
        Fmt::Arm => {
            let e = s2_leaf_entry(host, perms, if device { Stage2Mem::Device } else { Stage2Mem::Normal }, wx_ok).map_err(|x| if x == Stage2EncodeError::WriteExecute { HvError::WriteExecute } else { HvError::Invalid })?;
            // a 2 MiB leaf is a BLOCK descriptor (bits 1:0 = 01), a 4 KiB leaf a PAGE descriptor (11)
            Ok(if large { (e & !3) | 1 } else { e })
        }
    }
}

/// The byte offset of the entry for `gpa` in a table of `level` (shifts are literals: a shift by a variable is a panic site).
pub(super) fn slot(gpa: u64, level: u8) -> u64 {
    let v = match level {
        4 => gpa >> 39,
        3 => gpa >> 30,
        2 => gpa >> 21,
        _ => gpa >> 12,
    };
    (v & 511) << 3
}

fn perms_of(e: u64) -> Perms {
    Perms { read: e & EPT_READ != 0, write: e & EPT_WRITE != 0, execute: e & EPT_EXECUTE != 0 }
}

/// The span of guest-physical addresses one table of `level` covers.
fn span(level: u8) -> u64 {
    match level {
        4 => 1u64 << 48,
        3 => 1u64 << 39,
        2 => 1u64 << 30,
        _ => 1u64 << 21,
    }
}

/// `gpa` rounded down to the span of a table of `level`.
pub(super) fn span_base(gpa: u64, level: u8) -> u64 {
    gpa & !span(level).saturating_sub(1)
}

impl Kernel {
    /// The entry at byte offset `off` of the table whose MODEL frame is `frame`.
    fn ent(&self, frame: u64, off: u64) -> u64 {
        self.obj_peek_word(frame, off)
    }

    /// The MODEL address of the table an entry of format `f` points at.
    fn ent_table(&self, f: Fmt, e: u64) -> u64 {
        self.spaces.model_of_real_dev(table_addr(f, e))
    }

    /// The tree an owner names (None for an owner that is gone).
    fn owner_tree(&self, o: Owner) -> Option<Tree> {
        match o {
            Owner::Ept(id) => self.ept_tree(id),
            // the IO space's tree is its charged root frame in `Fmt::Intel` (HEAP-1 for IO spaces, `iospace/record.rs`)
            Owner::Io(id) => self.io_root_of(id).map(|root| Tree { root, fmt: Fmt::Intel }),
        }
    }

    /// The tree of EPT `eid`: its root frame and the entry format its backend walks.
    pub(super) fn ept_tree(&self, eid: u64) -> Option<Tree> {
        let e = self.ept_rec(eid)?;
        let fmt = match e.backend {
            Some(Backend::Svm) => Fmt::Npt,
            Some(Backend::Arm) => Fmt::Arm,
            _ => Fmt::Intel,
        };
        Some(Tree { root: e.root, fmt })
    }

    /// Walk from the root of EPT `eid` down to the table at `level` covering `gpa`.
    fn ept_table_at(&self, eid: u64, gpa: u64, level: u8) -> Option<Found> {
        let tree = self.ept_tree(eid)?;
        self.tree_table_at(tree, gpa, level)
    }

    /// **Walk a tree by its ROOT FRAME**: the table at `level` (the root's level is 4, or 3 for ARM) covering `gpa`. An EPT and an IO space are both trees; this is the one walk.
    pub(super) fn tree_table_at(&self, tree: Tree, gpa: u64, level: u8) -> Option<Found> {
        let mut f = tree.root;
        let mut l = tree.fmt.root_level();
        if gpa >= tree.fmt.gpa_limit() {
            return None;
        }
        while l > level {
            let e = self.ent(f, slot(gpa, l));
            if !present(tree.fmt, e) {
                return Some(Found::Missing(l.saturating_sub(1)));
            }
            if (l == 2 || l == 3) && is_large(tree.fmt, e) {
                return Some(Found::Blocked);
            }
            f = self.ent_table(tree.fmt, e);
            l = l.saturating_sub(1);
        }
        Some(Found::Table(f))
    }

    /// The leaf covering `gpa` in EPT `eid`, with the table frame and byte offset of its entry.
    fn ept_leaf_slot(&self, eid: u64, gpa: u64) -> Option<(u64, u64, Leaf)> {
        let tree = self.ept_tree(eid)?;
        self.tree_leaf_slot(tree, gpa)
    }

    /// The leaf covering `gpa` in `tree`, with the table frame and byte offset of its entry.
    pub(super) fn tree_leaf_slot(&self, tree: Tree, gpa: u64) -> Option<(u64, u64, Leaf)> {
        let f = tree.fmt;
        let Found::Table(t2) = self.tree_table_at(tree, gpa, 2)? else { return None };
        let off2 = slot(gpa, 2);
        let e2 = self.ent(t2, off2);
        if !present(f, e2) {
            return None;
        }
        if is_large(f, e2) {
            return Some((t2, off2, Leaf { start: gpa & !LARGE_LOW, host: self.spaces.model_of_real_dev(leaf_host(f, e2, true)), perms: leaf_perms(f, e2) }));
        }
        let t1 = self.ent_table(f, e2);
        let off1 = slot(gpa, 1);
        let e1 = self.ent(t1, off1);
        if !present(f, e1) {
            return None;
        }
        Some((t1, off1, Leaf { start: gpa & !0xFFF, host: self.spaces.model_of_real_dev(leaf_host(f, e1, false)), perms: leaf_perms(f, e1) }))
    }

    /// The host address `gpa` translates to in EPT `eid`, permissions not consulted.
    pub(super) fn ept_translate_id(&self, eid: u64, gpa: u64) -> Option<u64> {
        let (_, _, l) = self.ept_leaf_slot(eid, gpa)?;
        Some(l.host.saturating_add(gpa.saturating_sub(l.start)))
    }

    /// Translate AND authorize a guest access, as the hardware walk does.
    pub(super) fn ept_walk_access(&self, eid: u64, gpa: u64, access: Access) -> Result<u64, AccessFault> {
        let Some((_, _, l)) = self.ept_leaf_slot(eid, gpa) else { return Err(AccessFault::Unmapped) };
        if l.perms.allows(access) {
            Ok(l.host.saturating_add(gpa.saturating_sub(l.start)))
        } else {
            Err(AccessFault::Protection)
        }
    }

    /// Remove the leaf that STARTS at `gpa`; `false` when there is none (or `gpa` is inside a larger leaf).
    pub(super) fn ept_unmap_id(&mut self, eid: u64, gpa: u64) -> bool {
        let Some((frame, off, l)) = self.ept_leaf_slot(eid, gpa) else { return false };
        if l.start != gpa {
            return false;
        }
        self.obj_set_word(frame, off, 0);
        true
    }

    /// The host address `gpa` translates to in EPT `id` (arch layer, by the id a [`VcpuEntry`] carries): one walk of the tables, no model rebuilt.
    pub fn ept_translate_by_id(&self, id: u64, gpa: u64) -> Option<u64> {
        self.ept_translate_id(id, gpa)
    }

    /// **The first leaf of EPT `eid` that starts at or after `from`**, as `(guest start, host start, length, permissions)`; `None` when there is none (or no such EPT). Walking from 0 and passing
    /// `start + length` back lists every mapping in guest-address order, one call per mapping: the arch layers build their hardware tables, and tests their oracle, this way. All loops are counted
    /// (512 entries a level); the call is a walk of the paging structures, not a hot path.
    pub fn ept_leaf_from(&self, eid: u64, from: u64) -> Option<(u64, u64, u64, Perms)> {
        let tree = self.ept_tree(eid)?;
        self.tree_leaf_from(tree, from)
    }

    /// [`Kernel::ept_leaf_from`] for `tree`.
    pub(super) fn tree_leaf_from(&self, tree: Tree, from: u64) -> Option<(u64, u64, u64, Perms)> {
        let f = tree.fmt;
        // x86: four levels, 512 entries in the root. ARM: the root IS the level-3 table (level 1 of the architecture), so the top loop runs once
        let four = f.root_level() == 4;
        let (lo, hi) = if four { ((from >> 39) & 511, ENTRIES) } else { (0, 1) };
        for i4 in lo..hi {
            let t3 = if four {
                let e4 = self.ent(tree.root, i4 << 3);
                if !present(f, e4) {
                    continue;
                }
                self.ent_table(f, e4)
            } else {
                tree.root
            };
            // RESUMABLE: at every level the scan starts at the slot that holds `from` (the entries below it cover only addresses before `from`), so a caller that walks leaf by leaf with `from` just
            // past the last leaf reads each table entry about once over the whole sweep, not once per leaf (review F2). Reads of one call: at most ENTRIES per table whose range still ends after `from`.
            let b4 = i4 << 39;
            let lo3 = if from > b4 { ((from - b4) >> 30).min(ENTRIES) } else { 0 };
            for i3 in lo3..ENTRIES {
                let e3 = self.ent(t3, i3 << 3);
                if !present(f, e3) || is_large(f, e3) {
                    continue;
                }
                let t2 = self.ent_table(f, e3);
                let b3 = b4 | (i3 << 30);
                let lo2 = if from > b3 { ((from - b3) >> 21).min(ENTRIES) } else { 0 };
                for i2 in lo2..ENTRIES {
                    let e2 = self.ent(t2, i2 << 3);
                    if !present(f, e2) {
                        continue;
                    }
                    let base2 = b3 | (i2 << 21);
                    if is_large(f, e2) {
                        if base2 >= from {
                            return Some((base2, self.spaces.model_of_real_dev(leaf_host(f, e2, true)), LARGE, leaf_perms(f, e2)));
                        }
                        continue;
                    }
                    let t1 = self.ent_table(f, e2);
                    let lo1 = if from > base2 { ((from - base2) >> 12).min(ENTRIES) } else { 0 };
                    for i1 in lo1..ENTRIES {
                        let e1 = self.ent(t1, i1 << 3);
                        let start = base2 | (i1 << 12);
                        if present(f, e1) && start >= from {
                            return Some((start, self.spaces.model_of_real_dev(leaf_host(f, e1, false)), 4096, leaf_perms(f, e1)));
                        }
                    }
                }
            }
        }
        None
    }

    /// Whether a leaf of EPT `eid` STARTS at `gpa`.
    pub(super) fn ept_leaf_starts_at(&self, eid: u64, gpa: u64) -> bool {
        self.ept_leaf_slot(eid, gpa).is_some_and(|(_, _, l)| l.start == gpa)
    }

    /// **A RESUMABLE frame-death scan of ONE tree** (PREEMPTIBLE-LONG-OPS-1): every leaf whose HOST range overlaps `[base, base + len)` is cleared,
    /// done in steps of at most [`EPT_SCAN_UNITS`] positions a call, with the resume point in `cur` (a LINEAR index `i4 << 27 | i3 << 18 | i2 << 9 | i1`; `0` starts). A position whose upper entry is absent
    /// (or a 1 GiB leaf, which this scan has never edited) advances the cursor by that whole subtree's span, so one position costs at most four entry reads whatever the tree holds. Returns `true` when
    /// the tree is finished (a tree that is gone counts as finished) and how many positions the call examined. Repeated calls finish the job; each position is processed exactly once across the resumes.
    pub(super) fn ept_scan_step(&mut self, eid: u64, base: u64, len: u64, cur: &mut u64, units: u64) -> (bool, u64) {
        let Some(tree) = self.ept_tree(eid) else { return (true, 0) };
        let f = tree.fmt;
        let four = f.root_level() == 4;
        let total = if four { SCAN_POSITIONS_4 } else { SCAN_POSITIONS_3 };
        let end = base.saturating_add(len);
        let budget = if units < EPT_SCAN_UNITS { units } else { EPT_SCAN_UNITS };
        // positions examined this call (at most `budget`, so at most EPT_SCAN_UNITS: the charge `hv_frame_scan_step` adds to `scan_cost`)
        let mut used = 0u64;
        for _ in 0..budget {
            used = used.saturating_add(1);
            let idx = *cur;
            if idx >= total {
                return (true, used);
            }
            let t3 = if four {
                let i4 = idx >> 27;
                let e4 = self.ent(tree.root, i4 << 3);
                if !present(f, e4) {
                    *cur = (i4 + 1) << 27;
                    continue;
                }
                self.ent_table(f, e4)
            } else {
                tree.root
            };
            let e3 = self.ent(t3, ((idx >> 18) & 511) << 3);
            if !present(f, e3) || is_large(f, e3) {
                *cur = ((idx >> 18) + 1) << 18;
                continue;
            }
            let t2 = self.ent_table(f, e3);
            let e2 = self.ent(t2, ((idx >> 9) & 511) << 3);
            if !present(f, e2) {
                *cur = ((idx >> 9) + 1) << 9;
                continue;
            }
            // ONE write site for both leaf sizes (F29B): the entry to clear, if any, is found first and written once at the end of the position
            let mut clear: Option<(u64, u64)> = None;
            if is_large(f, e2) {
                let host = self.spaces.model_of_real_dev(leaf_host(f, e2, true));
                if host < end && base < host.saturating_add(LARGE) {
                    clear = Some((t2, ((idx >> 9) & 511) << 3));
                }
                *cur = ((idx >> 9) + 1) << 9;
            } else {
                let t1 = self.ent_table(f, e2);
                let e1 = self.ent(t1, (idx & 511) << 3);
                if present(f, e1) {
                    let host = self.spaces.model_of_real_dev(leaf_host(f, e1, false));
                    if host < end && base < host.saturating_add(4096) && !cfg!(feature = "plant_f29b_scan_keeps_leaf") {
                        clear = Some((t1, (idx & 511) << 3));
                    }
                }
                *cur = idx + 1;
            }
            if let Some((table, off)) = clear {
                self.obj_set_word(table, off, 0);
            }
        }
        (*cur >= total, used)
    }

    /// The REAL physical address of the entry word that maps `gpa` in EPT `eid` (the table frame's real address plus the entry's offset): where a hardware-level fault injection or a diagnostic reads
    /// and writes the very word the CPU walks.
    pub fn ept_leaf_entry_phys(&self, eid: u64, gpa: u64) -> Option<u64> {
        let (frame, off, _) = self.ept_leaf_slot(eid, gpa)?;
        Some(self.spaces.real_phys(frame).saturating_add(off))
    }

    /// Whether an EPT with this id exists (arch layer).
    pub fn ept_exists(&self, id: u64) -> bool {
        self.h.epts.contains_key(&id)
    }

    /// Install the leaf entry for a mapping of `len` (4 KiB or 2 MiB) at `gpa` to `host`. Every refusal leaves the tables as they were.
    pub(super) fn ept_install_leaf(&mut self, eid: u64, gpa: u64, len: u64, host: u64, perms: Perms, wx_ok: bool) -> Result<(), HvError> {
        // (write+execute without the named right is refused by the leaf ENCODER below -- one rule, one place -- before any table is looked at)
        let level = if len == LARGE { 2u8 } else { 1u8 };
        let Some(tree) = self.ept_tree(eid) else { return Err(HvError::Denied) };
        if gpa >= tree.fmt.gpa_limit() {
            return Err(HvError::Invalid);
        }
        // the entry holds the REAL physical address (what the CPU walks): identity for the default arena, the region's address for a kernel built over real memory. It is ENCODED first: the encoder is
        // the one place the backend's permission rule lives (no execute-only entry in NPT / stage-2, no write+execute without the named right), so a refused permission is refused before any table is
        // looked at -- a missing level never hides it.
        let device = self.spaces.is_device(host);
        let e = encode_leaf(tree.fmt, self.spaces.real_phys_dev(host), level == 2, perms, wx_ok, device)?;
        let legacy = match self.ept_rec(eid) {
            Some(e) => e.legacy,
            None => false,
        };
        let mut made = 0u8;
        let table = loop {
            match self.ept_table_at(eid, gpa, level) {
                Some(Found::Table(t)) => break t,
                // a LEGACY (pre-seal, allocator-backed) EPT provisions its own missing tables from the allocator, uncharged, as every legacy object does; a retyped EPT never does
                Some(Found::Missing(l)) if legacy && made < 3 => {
                    self.ept_provision_one(eid, gpa, l)?;
                    made = made.saturating_add(1);
                }
                Some(Found::Missing(_)) => return Err(HvError::MissingLevel),
                Some(Found::Blocked) => return Err(HvError::AlreadyMapped),
                None => return Err(HvError::Denied),
            }
        };
        let off = slot(gpa, level);
        if self.ent(table, off) != 0 {
            return Err(HvError::AlreadyMapped);
        }
        // a refused write (the window said no, or the emulation is full) is REPORTED: `Ok` with nothing stored would be a mapping that does not exist (review F4)
        if !self.obj_set_word_ok(table, off, e) {
            return Err(HvError::Exhausted);
        }
        Ok(())
    }

    /// Legacy path: make the table of `level` (3, 2 or 1) for `gpa` in EPT `eid` out of an allocator frame and link it under its (installed) parent.
    fn ept_provision_one(&mut self, eid: u64, gpa: u64, level: u8) -> Result<(), HvError> {
        let Some(tree) = self.ept_tree(eid) else { return Err(HvError::Denied) };
        let Some(Found::Table(parent)) = self.tree_table_at(tree, gpa, level.saturating_add(1)) else { return Err(HvError::Invalid) };
        let off = slot(gpa, level.saturating_add(1));
        if self.ent(parent, off) != 0 {
            return Err(HvError::AlreadyMapped);
        }
        // F29-MAP: the table index is bounded (bidx::table_capacity): a full index refuses BEFORE a frame is taken, and an insert that still fails undoes the link and returns the frame
        if self.h.tables.is_full() {
            return Err(HvError::Exhausted);
        }
        let Some(frame) = self.spaces.alloc_frame() else { return Err(HvError::Exhausted) };
        self.scrub_table(frame);
        let phys = self.spaces.real_phys(frame);
        if !self.obj_set_word_ok(parent, off, table_entry(tree.fmt, phys)) {
            let _ = self.spaces.free_frame(frame);
            return Err(HvError::Exhausted);
        }
        self.h.next_table = self.h.next_table.saturating_add(1);
        let id = self.h.next_table;
        if !self.h.tables.insert(id, TableRec { frame, at: Some(TableAt { owner: Owner::Ept(eid), level, base: span_base(gpa, level) }), legacy: true }) {
            let _ = self.obj_set_word_ok(parent, off, 0);
            let _ = self.spaces.free_frame(frame);
            return Err(HvError::Exhausted);
        }
        Ok(())
    }

    /// **The physical address of EPT `eid`'s root table** (HEAP-1 E1): its charged frame. Read-only, for the tests that read the entries through the memory they attached and for the arch layer's EPTP.
    pub fn ept_root_frame(&self, eid: u64) -> Option<u64> {
        match self.ept_rec(eid) {
            Some(e) => Some(self.spaces.real_phys(e.root)),
            None => None,
        }
    }

    /// The physical address of the frame a retyped table object holds (needs MAP on the object capability).
    pub fn ept_table_phys(&self, table: &SealedCap) -> Option<u64> {
        let tid = self.retyped_ept_table_id(table)?;
        self.h.tables.get(&tid).map(|r| self.spaces.real_phys(r.frame))
    }

    /// **The value the CPU's table pointer takes for EPT `eid`** (HEAP-1 E4): Intel, the EPTP (root physical address, write-back, 4-level walk, no A/D); AMD, N_CR3 (the root's physical address);
    /// ARM, VTTBR_EL2 (the level-1 root's physical address, VMID in the top byte). The root is the space's own charged frame, so the CPU walks the kernel's words, not a copy.
    pub fn ept_table_pointer(&self, eid: u64, vmid: u8) -> Option<u64> {
        let tree = self.ept_tree(eid)?;
        let root = self.spaces.real_phys(tree.root);
        Some(match tree.fmt {
            Fmt::Intel => hypervisor::eptp(root, EPT_MT_WB, 4, false).ok()?,
            Fmt::Npt => root,
            Fmt::Arm => root | (u64::from(vmid) << 48),
        })
    }

    /// Whether EPT `eid` holds a write+execute leaf (its hardware tables need the W+X encoding): a walk of every leaf.
    pub fn ept_holds_write_execute(&self, ept: &SealedCap) -> Option<bool> {
        let id = self.ept_of(ept, Rights::READ).ok()?;
        let mut from = 0u64;
        for _ in 0..LEAF_LIMIT {
            let Some((g, _, l, p)) = self.ept_leaf_from(id, from) else { return Some(false) };
            if p.write && p.execute {
                return Some(true);
            }
            from = g.saturating_add(l);
        }
        Some(false)
    }

    /// How many leaves EPT `eid` holds.
    pub(super) fn ept_leaf_count(&self, eid: u64) -> usize {
        let mut n = 0usize;
        let mut from = 0u64;
        for _ in 0..LEAF_LIMIT {
            let Some((g, _, l, _)) = self.ept_leaf_from(eid, from) else { return n };
            n = n.saturating_add(1);
            from = g.saturating_add(l);
        }
        n
    }

    /// **Which level a mapping at `gpa` is missing** (needs READ): `None` when the table that holds its entry is installed (a 4 KiB mapping needs level 1, a 2 MiB mapping level 2), else the highest
    /// missing level (3 = PDPT, 2 = PD, 1 = PT). The holder retypes a table and installs it at that level, then maps.
    pub fn ept_missing_level(&self, ept: &SealedCap, gpa: u64, large: bool) -> Option<Option<u8>> {
        let id = self.ept_of(ept, Rights::READ).ok()?;
        Some(match self.ept_table_at(id, gpa, if large { 2 } else { 1 })? {
            Found::Missing(l) => Some(l),
            _ => None,
        })
    }

    /// **Make every table a mapping at `gpa` needs, out of region `ut`** (the holder's own untyped; needs MAP on the EPT and WRITE on the region): retype a table for each missing level and install it.
    /// A convenience over `retype` + `ept_install_table` for a holder that wants "make this address mappable"; each table is its own object, charged one frame to `ut`. `Exhausted` when the region is full.
    pub fn ept_provision(&mut self, ept: &SealedCap, ut: &SealedCap, gpa: u64, large: bool) -> Result<(), HvError> {
        for _ in 0..3 {
            match self.ept_missing_level(ept, gpa, large) {
                None => return Err(HvError::Denied),
                Some(None) => return Ok(()),
                Some(Some(l)) => {
                    let made = self.retype(ut, crate::RetypeKind::EptTable, 1).map_err(|e| if e == crate::ObjError::Exhausted { HvError::Exhausted } else { HvError::Denied })?;
                    let t = made.first().ok_or(HvError::Invalid)?;
                    self.ept_install_table(ept, t, l, span_base(gpa, l))?;
                }
            }
        }
        Ok(())
    }

    /// **Install a retyped table into an EPT** (needs MAP on the EPT and MAP on the table object). `level` is which table it is (3 = PDPT, 2 = PD, 1 = PT) and `gpa` the first guest-physical address
    /// it will cover (aligned to its span: 512 GiB, 1 GiB, 2 MiB). The table one level up must already be installed ([`HvError::MissingLevel`]), the slot must be empty ([`HvError::AlreadyMapped`]),
    /// and a table is installed once ([`HvError::Invalid`]). The entry written is the table's real physical address with read, write and execute: the permissions live in the leaves.
    pub fn ept_install_table(&mut self, ept: &SealedCap, table: &SealedCap, level: u8, gpa: u64) -> Result<(), HvError> {
        let eid = self.ept_of(ept, Rights::MAP)?;
        let tid = self.retyped_ept_table_id(table).ok_or(HvError::Denied)?;
        let tree = self.ept_tree(eid).ok_or(HvError::Denied)?;
        // the levels a table can be installed at are those below the root's: 3, 2, 1 under a four-level root, 2 and 1 under ARM's three-level one
        if level < 1 || level >= tree.fmt.root_level() || gpa != span_base(gpa, level) || gpa >= tree.fmt.gpa_limit() {
            return Err(HvError::Invalid);
        }
        let Some(rec) = self.h.tables.get(&tid).copied() else { return Err(HvError::Denied) };
        if rec.at.is_some() {
            return Err(HvError::Invalid);
        }
        let parent = match self.tree_table_at(tree, gpa, level.saturating_add(1)) {
            Some(Found::Table(t)) => t,
            Some(Found::Missing(_)) => return Err(HvError::MissingLevel),
            Some(Found::Blocked) => return Err(HvError::AlreadyMapped),
            None => return Err(HvError::Denied),
        };
        let off = slot(gpa, level.saturating_add(1));
        if self.ent(parent, off) != 0 {
            return Err(HvError::AlreadyMapped);
        }
        let phys = self.spaces.real_phys(rec.frame);
        if !table_addr_ok(tree.fmt, phys) {
            return Err(HvError::Invalid);
        }
        // the entry first, the record second: a refused write leaves the table uninstalled and unrecorded (review F4)
        if !self.obj_set_word_ok(parent, off, table_entry(tree.fmt, phys)) {
            return Err(HvError::Exhausted);
        }
        if let Some(r) = self.h.tables.get_mut(&tid) {
            r.at = Some(TableAt { owner: Owner::Ept(eid), level, base: gpa });
        }
        Ok(())
    }

    /// A table made by `retype`: born empty and unbound. `frame` is the MODEL address of the frame it was charged.
    /// `None`: the table index is full (bounded by `bidx::table_capacity`, one record per arena frame): nothing was made.
    pub(crate) fn hv_new_table(&mut self, frame: u64) -> Option<u64> {
        #[cfg(not(feature = "plant_f29_tables_precheck_dropped"))]
        if self.h.tables.is_full() {
            return None;
        }
        self.h.next_table = self.h.next_table.saturating_add(1);
        let id = self.h.next_table;
        self.scrub_table(frame);
        if !self.h.tables.insert(id, TableRec { frame, at: None, legacy: false }) {
            return None;
        }
        Some(id)
    }

    fn scrub_table(&mut self, frame: u64) {
        for i in 0..ENTRIES {
            self.obj_set_word(frame, i << 3, 0);
        }
    }

    /// **May the table object `tid` die now?** For a table installed in an IO space: every leaf under it is released through the backend first, and a refusal says no (the table, its leaves and their
    /// records stay until the backend lets go; the revoke waits). Any other table: yes.
    pub(crate) fn hv_table_may_die(&mut self, tid: u64) -> bool {
        let Some(at) = self.h.tables.get(&tid).and_then(|r| r.at) else { return true };
        match at.owner {
            Owner::Io(sid) => self.io_table_release(sid, at.base, span(at.level)),
            Owner::Ept(_) => true,
        }
    }

    /// A table object is being deleted (its untyped was revoked): its parent entry is cleared, every leaf under it dies (the guest loses those pages and the IO-space mirror of each goes first), any
    /// table installed below it is orphaned and scrubbed, and its own frame is scrubbed.
    pub(crate) fn hv_destroy_table(&mut self, tid: u64) {
        let Some(rec) = self.h.tables.remove(&tid) else { return };
        if let Some(at) = rec.at {
            // the device loses every page under the table BEFORE the guest does (B24); the parent entry goes after
            if let Owner::Ept(eid) = at.owner {
                self.hv_mirror_span(eid, at.base, span(at.level));
            }
            // an IO space's leaves under this table go to the IOMMU backend, page by page, BEFORE the parent entry is cleared (the walk reaches them through it)
            if let Owner::Io(sid) = at.owner {
                self.io_table_dying(sid, at.base, span(at.level));
            }
            // (a plain `if let` on the tree, not `and_then`: no closure is passed to a consumer)
            if let Some(tr) = self.owner_tree(at.owner) {
                if let Some(Found::Table(parent)) = self.tree_table_at(tr, at.base, at.level.saturating_add(1)) {
                    self.obj_set_word(parent, slot(at.base, at.level.saturating_add(1)), 0);
                }
            }
            // DESTROY-HEAP-1 kind B (U-B3): ONE counted pass over the table index with a cursor (no list is built: destroying a table allocates nothing, and no closure is passed to an iterator consumer). Each record
            // under the table is orphaned in place (`at` cleared) and scrubbed; the cursor only moves forward, so the pass is at most `cap` steps (the index's own capacity)
            let end = at.base.saturating_add(span(at.level));
            let mut cursor = 0u64;
            for _ in 0..crate::bidx::IDX_MAX_RECORDS {
                let Some((k, r)) = self.h.tables.first_from(cursor) else { break };
                cursor = k.saturating_add(1);
                let Some(a) = r.at else { continue };
                let under = a.owner == at.owner && a.level < at.level && a.base >= at.base && a.base < end;
                if !under {
                    continue;
                }
                self.scrub_table(r.frame);
                if let Some(r) = self.h.tables.get_mut(&k) {
                    r.at = None;
                }
            }
        }
        self.scrub_table(rec.frame);
    }

    /// The guest pages in `[base, base + len)` of EPT `eid` are about to go with their table: each leaf's device mirror (B24) is released first. R14 (MIRROR-WALK-1): ONE pass of the table nest (`tree_mirror_walk`), not a leaf-by-leaf search that is itself a walk.
    fn hv_mirror_span(&mut self, eid: u64, base: u64, len: u64) {
        // PLANT (`plant_b24_unmap_leaves_io`): the device mirror is left in place (as `hv_mirror_unmap` leaves it)
        #[cfg(feature = "plant_b24_unmap_leaves_io")]
        {
            let _ = (eid, base, len);
        }
        #[cfg(not(feature = "plant_b24_unmap_leaves_io"))]
        {
            let end = base.saturating_add(len);
            let Some(sp) = self.io_space_of_guest(eid) else { return };
            let Some(tree) = self.ept_tree(eid) else { return };
            self.tree_mirror_walk(tree, sp, base, end);
        }
    }

    /// **R14 (MIRROR-WALK-1): release the device mirror of every leaf of `tree` that STARTS at or after `from` and before `end`**, in guest-address order: ONE pass of the same four-level nest as [`Kernel::tree_leaf_from`] (a table is read once, from its one present parent entry, and a tree holds at
    /// most its root plus `IDX_MAX_RECORDS` installed tables). It unmaps exactly the pages the leaf-by-leaf walk it replaces unmapped (a 4 KiB leaf's page, a 2 MiB leaf's first page; a 1 GiB leaf is never a mirrored leaf); that walk was a counted loop of `tree_leaf_from` calls, each itself the nest, so the
    /// static cost multiplied LEAF_LIMIT by the whole nest. A refusal by the backend leaves the page recorded (best effort, as before).
    pub(super) fn tree_mirror_walk(&mut self, tree: Tree, sp: u64, from: u64, end: u64) {
        let f = tree.fmt;
        // x86: four levels, 512 entries in the root. ARM: the root IS the level-3 table (level 1 of the architecture), so the top loop runs once
        let four = f.root_level() == 4;
        let (lo, hi) = if four { ((from >> 39) & 511, ENTRIES) } else { (0, 1) };
        for i4 in lo..hi {
            let b4 = i4 << 39;
            if b4 >= end {
                return;
            }
            let t3 = if four {
                let e4 = self.ent(tree.root, i4 << 3);
                if !present(f, e4) {
                    continue;
                }
                self.ent_table(f, e4)
            } else {
                tree.root
            };
            let lo3 = if from > b4 { ((from - b4) >> 30).min(ENTRIES) } else { 0 };
            for i3 in lo3..ENTRIES {
                let e3 = self.ent(t3, i3 << 3);
                if !present(f, e3) || is_large(f, e3) {
                    continue;
                }
                let t2 = self.ent_table(f, e3);
                let b3 = b4 | (i3 << 30);
                if b3 >= end {
                    return;
                }
                let lo2 = if from > b3 { ((from - b3) >> 21).min(ENTRIES) } else { 0 };
                for i2 in lo2..ENTRIES {
                    let e2 = self.ent(t2, i2 << 3);
                    if !present(f, e2) {
                        continue;
                    }
                    let base2 = b3 | (i2 << 21);
                    if base2 >= end {
                        return;
                    }
                    if is_large(f, e2) {
                        if base2 >= from {
                            let _ = self.guest_io_unmap(sp, base2);
                        }
                        continue;
                    }
                    let t1 = self.ent_table(f, e2);
                    let lo1 = if from > base2 { ((from - base2) >> 12).min(ENTRIES) } else { 0 };
                    for i1 in lo1..ENTRIES {
                        let e1 = self.ent(t1, i1 << 3);
                        let start = base2 | (i1 << 12);
                        if start >= end {
                            return;
                        }
                        if present(f, e1) && start >= from {
                            let _ = self.guest_io_unmap(sp, start);
                        }
                    }
                }
            }
        }
    }

    /// Release EPT `eid`'s tables when the EPT dies: every table installed in it is orphaned and scrubbed, and the root is scrubbed.
    pub(super) fn hv_release_tables(&mut self, eid: u64) {
        // DESTROY-HEAP-1 kind B (U-B3): ONE counted pass over the table index with a cursor (no list is built, no closure is passed to an iterator consumer); a legacy table leaves the index, a retyped one is orphaned
        // (`at` cleared). The cursor only moves forward, so the pass is at most `cap` steps (the index's own capacity)
        let mut cursor = 0u64;
        for _ in 0..crate::bidx::IDX_MAX_RECORDS {
            let Some((k, r)) = self.h.tables.first_from(cursor) else { break };
            cursor = k.saturating_add(1);
            let Some(a) = r.at else { continue };
            let mine = a.owner == Owner::Ept(eid);
            if !mine {
                continue;
            }
            self.scrub_table(r.frame);
            if r.legacy {
                self.h.tables.remove(&k);
                let _ = self.spaces.free_frame(r.frame);
            } else if let Some(r) = self.h.tables.get_mut(&k) {
                r.at = None;
            }
        }
        if let Some(e) = self.ept_rec(eid) {
            self.scrub_table(e.root);
        }
    }

    /// Zero a new EPT's root.
    pub(super) fn hv_init_root(&mut self, frame: u64) {
        self.scrub_table(frame);
    }
}
