// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRIONFS store: the copy-on-write B-tree, the free-space map, atomic commits, snapshots, scrub.
//!
//! Layout and rules are specified in `docs/SYNTHYRIONFS_ONDISK_FORMAT.md`. The short version:
//!
//! * Nothing is ever overwritten in place except the two superblock slots and the two free-space-map
//!   regions, which alternate by generation parity.
//! * A transaction writes new tree nodes and data blocks into FREE blocks, then the new free-space map into
//!   the inactive region, FLUSHES, then writes the new superblock (one sector) into the inactive slot, and
//!   FLUSHES again. The superblock write is the commit point. A cut anywhere leaves the old superblock the
//!   highest valid one, so mount returns the last committed state.
//! * Every pointer carries the SHA-512 of the block it names, so integrity is checked top-down from the
//!   sealed superblock on every read.
//!
//! This module's mutators are `pub(crate)`: the public, capability-gated surface is `volume.rs`.

use alloc::collections::{BTreeMap, BTreeSet};
use core::cell::RefCell;
use alloc::vec;
use alloc::vec::Vec;

use synthyrion_storage::BlockDevice;

use crate::format::*;

/// Which side of the commit a cut-everything test plants a defect on. Test builds only.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Defect {
    None,
    /// Omit the flush between "data and map written" and "superblock written": the superblock may reach the
    /// media before the blocks it names.
    NoBarrier,
    /// Write the superblock into the ACTIVE slot (overwriting the last good commit in place).
    SbInPlace,
}

/// A scrub's findings.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ScrubReport {
    pub nodes: u64,
    pub data_blocks: u64,
    /// Block numbers whose bytes do not match the SHA-512 their parent recorded, or that failed to decode
    /// or read. Feeds bad-block retirement.
    pub bad: Vec<u64>,
    /// Blocks whose ALTERNATE (mirror) copy fails its digest while the primary verifies. Empty on an
    /// unmirrored device.
    pub alt_bad: Vec<u64>,
}

/// What [`Store::heal`] did.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HealReport {
    /// Primary copies rewritten from a verified mirror copy.
    pub repaired_primary: usize,
    /// Mirror copies rewritten from a verified primary copy.
    pub repaired_alternate: usize,
    /// Blocks with no good copy anywhere, now retired so they are never allocated again.
    pub retired: Vec<u64>,
    /// Objects re-copied from the newest readable snapshot (the "revert by re-copy" self-heal).
    pub restored: Vec<u64>,
    /// Objects with a block that no copy and no snapshot can supply. Reads of them fail by name.
    pub lost: Vec<u64>,
    /// Tree nodes with no good copy: the volume structure itself is damaged; `snapshot_rollback` is the remedy.
    pub damaged_metadata: Vec<u64>,
}

pub(crate) enum Ins {
    One(BlockPtr),
    Two { left: BlockPtr, sep: Key, right: BlockPtr, level: u8 },
}

enum Rem {
    Same,
    New(BlockPtr),
    Empty,
}

/// The store. `D` is any sector device (RAM image, file image on the host, AHCI/virtio in the kernel).
pub struct Store<D: BlockDevice> {
    pub(crate) dev: D,
    ss: usize,
    spb: u64,
    total: u64,
    nbm: u64,
    data_start: u64,
    /// Last durably committed generation.
    gen: u64,
    next_obj: u64,
    /// Working (possibly uncommitted) tree root.
    root: BlockPtr,
    snaps: Vec<SnapEntry>,
    snaps_dirty: bool,
    snap_ptr: BlockPtr,
    /// The free-space map as it will be written at the next commit (1 = in use).
    used: Vec<u8>,
    /// Blocks released by this transaction that the last COMMITTED tree still references: cleared in `used`
    /// but not allocatable until the commit that stops referencing them is durable.
    pending: BTreeSet<u64>,
    /// Blocks written by this transaction (no committed state references them).
    born: BTreeSet<u64>,
    /// Retired (bad) blocks: permanently in use, never allocated.
    bad: BTreeSet<u64>,
    hint: u64,
    dirty: bool,
    /// Blocks whose PRIMARY copy failed its digest while the alternate copy verified: `(lba, digest)`.
    /// Filled by reads (which are `&self`), drained by [`Store::repair_from_alternate`].
    repairs: RefCell<Vec<(u64, [u8; 64])>>,
    #[cfg(test)]
    pub(crate) defect: Defect,
}

fn bit(v: &[u8], i: u64) -> bool {
    v[(i / 8) as usize] & (1 << (i % 8)) != 0
}
fn set_bit(v: &mut [u8], i: u64, on: bool) {
    let b = &mut v[(i / 8) as usize];
    if on {
        *b |= 1 << (i % 8);
    } else {
        *b &= !(1 << (i % 8));
    }
}

fn route(ents: &[(Key, BlockPtr)], key: Key) -> usize {
    let p = ents.partition_point(|e| e.0 <= key);
    if p == 0 {
        0
    } else {
        p - 1
    }
}

impl<D: BlockDevice> Store<D> {
    // ---------------------------------------------------------------- geometry + raw block I/O

    fn geometry(dev: &D) -> Result<(usize, u64, u64), FsErr> {
        let ss = dev.sector_size();
        if ss < SB_BYTES || !BLOCK_SIZE.is_multiple_of(ss) {
            return Err(FsErr::BadGeometry);
        }
        let spb = (BLOCK_SIZE / ss) as u64;
        Ok((ss, spb, dev.sector_count() / spb))
    }

    /// Read block `lba` into the caller's buffer. The by-value forms below are wrappers; the hot recursive paths (`read_node`, `read_range`, `load_state`, `write_at`) use THIS one so each frame
    /// holds ONE 4 KiB block, not the three copies a `Result<[u8; BLOCK_SIZE]>` costs per call (measured: 12.4 KB frames, five deep, on the UEFI boot stack).
    fn read_raw_into(&self, lba: u64, out: &mut [u8; BLOCK_SIZE]) -> Result<(), FsErr> {
        if !self.dev.read_sectors(lba * self.spb, out) {
            return Err(FsErr::Io(lba));
        }
        Ok(())
    }

    fn read_raw(&self, lba: u64) -> Result<[u8; BLOCK_SIZE], FsErr> {
        let mut out = [0u8; BLOCK_SIZE];
        self.read_raw_into(lba, &mut out)?;
        Ok(out)
    }

    fn write_raw(&mut self, lba: u64, b: &[u8; BLOCK_SIZE]) -> Result<(), FsErr> {
        if !self.dev.write_sectors(lba * self.spb, b) {
            return Err(FsErr::Io(lba));
        }
        Ok(())
    }

    fn flush(&mut self, at: u64) -> Result<(), FsErr> {
        if self.dev.flush() {
            Ok(())
        } else {
            Err(FsErr::Io(at))
        }
    }

    /// Read the block `p` names and VERIFY its SHA-512. This is the integrity gate: nothing read from
    /// the device is believed until its digest matches the one its parent recorded.
    pub(crate) fn read_ptr(&self, p: &BlockPtr) -> Result<[u8; BLOCK_SIZE], FsErr> {
        let mut out = [0u8; BLOCK_SIZE];
        self.read_ptr_into(p, &mut out)?;
        Ok(out)
    }

    /// [`Store::read_ptr`] into the caller's buffer (no by-value copies of the block).
    pub(crate) fn read_ptr_into(&self, p: &BlockPtr, out: &mut [u8; BLOCK_SIZE]) -> Result<(), FsErr> {
        if p.is_null() || p.lba < self.data_start || p.lba >= self.total {
            return Err(FsErr::Corrupt(p.lba));
        }
        let mut failure = FsErr::Corrupt(p.lba);
        match self.read_raw_into(p.lba, out) {
            Ok(()) if block_hash(out) == p.hash => return Ok(()),
            Ok(()) => {}
            Err(e) => failure = e,
        }
        // The primary copy is unreadable or fails its digest. A mirrored device has a second copy: believe
        // it only if it carries the digest the parent recorded, and remember to repair the primary.
        if self.dev.has_alternate() && self.dev.read_alternate_sectors(p.lba * self.spb, out) && block_hash(out) == p.hash {
            self.repairs.borrow_mut().push((p.lba, p.hash));
            return Ok(());
        }
        Err(failure)
    }

    fn read_node(&self, p: &BlockPtr) -> Result<Node, FsErr> {
        let mut b = [0u8; BLOCK_SIZE];
        self.read_ptr_into(p, &mut b)?;
        Node::decode(&b).ok_or(FsErr::Corrupt(p.lba))
    }

    // ---------------------------------------------------------------- allocator

    fn alloc(&mut self) -> Result<u64, FsErr> {
        let span = self.total - self.data_start;
        let mut cand = self.hint.max(self.data_start);
        for _ in 0..span {
            if cand >= self.total {
                cand = self.data_start;
            }
            if !bit(&self.used, cand) && !self.pending.contains(&cand) && !self.bad.contains(&cand) {
                set_bit(&mut self.used, cand, true);
                self.born.insert(cand);
                self.hint = cand + 1;
                return Ok(cand);
            }
            cand += 1;
        }
        Err(FsErr::NoSpace)
    }

    fn snap_floor(&self) -> u64 {
        self.snaps.iter().map(|s| s.gen).max().unwrap_or(0)
    }

    /// The tree no longer references `p`. Free it when that is provably safe:
    /// * written by THIS transaction: nothing committed names it, free and reusable now;
    /// * committed, but born after the newest snapshot: no snapshot can hold it, so free in the next map but
    ///   not reusable until that commit is durable (the last commit still names it);
    /// * otherwise a snapshot MAY hold it: keep it in use. `reclaim` (mark and sweep) returns it later.
    fn retire(&mut self, p: BlockPtr) {
        if p.is_null() || self.bad.contains(&p.lba) {
            return;
        }
        if self.born.remove(&p.lba) {
            set_bit(&mut self.used, p.lba, false);
        } else if p.birth > self.snap_floor() {
            set_bit(&mut self.used, p.lba, false);
            self.pending.insert(p.lba);
        }
    }

    fn write_node(&mut self, n: &Node) -> Result<BlockPtr, FsErr> {
        let lba = self.alloc()?;
        let buf = n.encode();
        self.write_raw(lba, &buf)?;
        Ok(BlockPtr { lba, birth: self.gen + 1, hash: block_hash(&buf) })
    }

    fn write_data(&mut self, buf: &[u8; BLOCK_SIZE]) -> Result<BlockPtr, FsErr> {
        let lba = self.alloc()?;
        self.write_raw(lba, buf)?;
        Ok(BlockPtr { lba, birth: self.gen + 1, hash: block_hash(buf) })
    }

    // ---------------------------------------------------------------- the CoW B-tree

    pub(crate) fn get_at(&self, root: &BlockPtr, key: Key) -> Result<Option<Val>, FsErr> {
        let mut p = *root;
        loop {
            if p.is_null() {
                return Ok(None);
            }
            match self.read_node(&p)? {
                Node::Leaf { ents, .. } => {
                    return Ok(ents.binary_search_by(|e| e.0.cmp(&key)).ok().map(|i| ents[i].1));
                }
                Node::Int { ents, .. } => p = ents[route(&ents, key)].1,
            }
        }
    }

    fn emit_leaf(&mut self, mut ents: Vec<(Key, Val)>) -> Result<Ins, FsErr> {
        let birth = self.gen + 1;
        if ents.len() <= LEAF_CAP {
            let p = self.write_node(&Node::Leaf { birth, ents })?;
            return Ok(Ins::One(p));
        }
        let right = ents.split_off(ents.len() / 2);
        let sep = right[0].0;
        let l = self.write_node(&Node::Leaf { birth, ents })?;
        let r = self.write_node(&Node::Leaf { birth, ents: right })?;
        Ok(Ins::Two { left: l, sep, right: r, level: 0 })
    }

    fn emit_int(&mut self, level: u8, mut ents: Vec<(Key, BlockPtr)>) -> Result<Ins, FsErr> {
        let birth = self.gen + 1;
        if ents.len() <= INT_CAP {
            let p = self.write_node(&Node::Int { level, birth, ents })?;
            return Ok(Ins::One(p));
        }
        let right = ents.split_off(ents.len() / 2);
        let sep = right[0].0;
        let l = self.write_node(&Node::Int { level, birth, ents })?;
        let r = self.write_node(&Node::Int { level, birth, ents: right })?;
        Ok(Ins::Two { left: l, sep, right: r, level })
    }

    fn ins(&mut self, ptr: BlockPtr, key: Key, val: Val) -> Result<Ins, FsErr> {
        match self.read_node(&ptr)? {
            Node::Leaf { mut ents, .. } => {
                match ents.binary_search_by(|e| e.0.cmp(&key)) {
                    Ok(i) => ents[i].1 = val,
                    Err(i) => ents.insert(i, (key, val)),
                }
                let r = self.emit_leaf(ents)?;
                self.retire(ptr);
                Ok(r)
            }
            Node::Int { level, mut ents, .. } => {
                let i = route(&ents, key);
                match self.ins(ents[i].1, key, val)? {
                    Ins::One(np) => ents[i].1 = np,
                    Ins::Two { left, sep, right, .. } => {
                        ents[i].1 = left;
                        ents.insert(i + 1, (sep, right));
                    }
                }
                let r = self.emit_int(level, ents)?;
                self.retire(ptr);
                Ok(r)
            }
        }
    }

    fn tree_insert(&mut self, key: Key, val: Val) -> Result<(), FsErr> {
        if self.root.is_null() {
            let birth = self.gen + 1;
            self.root = self.write_node(&Node::Leaf { birth, ents: vec![(key, val)] })?;
            return Ok(());
        }
        match self.ins(self.root, key, val)? {
            Ins::One(p) => self.root = p,
            Ins::Two { left, sep, right, level } => {
                let birth = self.gen + 1;
                let ents = vec![((0, 0), left), (sep, right)];
                self.root = self.write_node(&Node::Int { level: level + 1, birth, ents })?;
            }
        }
        Ok(())
    }

    fn rem(&mut self, ptr: BlockPtr, key: Key) -> Result<Rem, FsErr> {
        match self.read_node(&ptr)? {
            Node::Leaf { mut ents, birth } => match ents.binary_search_by(|e| e.0.cmp(&key)) {
                Err(_) => Ok(Rem::Same),
                Ok(i) => {
                    ents.remove(i);
                    if ents.is_empty() {
                        self.retire(ptr);
                        return Ok(Rem::Empty);
                    }
                    let _ = birth;
                    let np = self.write_node(&Node::Leaf { birth: self.gen + 1, ents })?;
                    self.retire(ptr);
                    Ok(Rem::New(np))
                }
            },
            Node::Int { level, mut ents, .. } => {
                let i = route(&ents, key);
                match self.rem(ents[i].1, key)? {
                    Rem::Same => return Ok(Rem::Same),
                    Rem::New(np) => ents[i].1 = np,
                    Rem::Empty => {
                        ents.remove(i);
                        if ents.is_empty() {
                            self.retire(ptr);
                            return Ok(Rem::Empty);
                        }
                    }
                }
                let np = self.write_node(&Node::Int { level, birth: self.gen + 1, ents })?;
                self.retire(ptr);
                Ok(Rem::New(np))
            }
        }
    }

    fn tree_remove(&mut self, key: Key) -> Result<(), FsErr> {
        if self.root.is_null() {
            return Ok(());
        }
        match self.rem(self.root, key)? {
            Rem::Same => return Ok(()),
            Rem::New(p) => self.root = p,
            Rem::Empty => self.root = BlockPtr::NULL,
        }
        // Collapse a root that has a single child.
        while !self.root.is_null() {
            match self.read_node(&self.root)? {
                Node::Int { ents, .. } if ents.len() == 1 => {
                    let old = self.root;
                    self.root = ents[0].1;
                    self.retire(old);
                }
                _ => break,
            }
        }
        Ok(())
    }

    /// Every entry with `lo <= key <= hi`, in key order.
    pub(crate) fn scan_at(&self, root: &BlockPtr, lo: Key, hi: Key) -> Result<Vec<(Key, Val)>, FsErr> {
        let mut out = Vec::new();
        if !root.is_null() {
            self.scan_node(root, lo, hi, &mut out)?;
        }
        Ok(out)
    }

    fn scan_node(&self, p: &BlockPtr, lo: Key, hi: Key, out: &mut Vec<(Key, Val)>) -> Result<(), FsErr> {
        match self.read_node(p)? {
            Node::Leaf { ents, .. } => {
                for (k, v) in ents {
                    if k >= lo && k <= hi {
                        out.push((k, v));
                    }
                }
            }
            Node::Int { ents, .. } => {
                for i in 0..ents.len() {
                    if i + 1 < ents.len() && ents[i + 1].0 <= lo {
                        continue;
                    }
                    if i > 0 && ents[i].0 > hi {
                        break;
                    }
                    self.scan_node(&ents[i].1, lo, hi, out)?;
                }
            }
        }
        Ok(())
    }

    // ---------------------------------------------------------------- format / mount / commit

    /// Lay down a fresh, empty SYNTHYRIONFS on `dev`, destroying whatever was there. Both superblock slots are
    /// zeroed FIRST, so a cut during format leaves "no filesystem" and never a half-formatted one.
    pub fn format(dev: D) -> Result<Self, FsErr> {
        let (ss, spb, total) = Self::geometry(&dev)?;
        let nbm = bitmap_blocks_for(total);
        let data_start = SB_SLOTS + 2 * nbm;
        if total < data_start + 16 {
            return Err(FsErr::BadGeometry);
        }
        let mut used = vec![0u8; (nbm as usize) * BLOCK_SIZE];
        for i in 0..data_start {
            set_bit(&mut used, i, true);
        }
        // Blocks past the device end can never be allocated.
        for i in total..nbm * (BLOCK_SIZE as u64) * 8 {
            set_bit(&mut used, i, true);
        }
        let mut s = Store {
            dev,
            ss,
            spb,
            total,
            nbm,
            data_start,
            gen: 0,
            next_obj: OBJ_FIRST_USER,
            root: BlockPtr::NULL,
            snaps: Vec::new(),
            snaps_dirty: false,
            snap_ptr: BlockPtr::NULL,
            used,
            pending: BTreeSet::new(),
            born: BTreeSet::new(),
            bad: BTreeSet::new(),
            hint: data_start,
            dirty: false,
            repairs: RefCell::new(Vec::new()),
            #[cfg(test)]
            defect: Defect::None,
        };
        let zero = [0u8; BLOCK_SIZE];
        s.write_raw(0, &zero)?;
        s.write_raw(1, &zero)?;
        s.flush(0)?;
        s.tree_insert((OBJ_ROOT_DIR, IDX_INODE), Val::Inode { kind: KIND_DIR, size: 0, mgen: 1 })?;
        s.tree_insert((OBJ_BADBLOCKS, IDX_INODE), Val::Inode { kind: KIND_FILE, size: 0, mgen: 1 })?;
        s.dirty = true;
        s.commit()?;
        Ok(s)
    }

    fn read_sb_slot(&self, slot: u64) -> Option<Superblock> {
        let mut buf = vec![0u8; self.ss];
        if !self.dev.read_sector(slot * self.spb, &mut buf) {
            return None;
        }
        Superblock::decode(&buf)
    }

    /// Mount the last committed state. Both superblock slots are read; the valid one with the highest
    /// generation wins. If the free-space map of the winner does not verify, it is rebuilt from the tree
    /// (mark and sweep) rather than trusted.
    pub fn mount(dev: D) -> Result<Self, FsErr> {
        let (ss, spb, dev_blocks) = Self::geometry(&dev)?;
        let mut s = Store {
            dev,
            ss,
            spb,
            total: 0,
            nbm: 0,
            data_start: 0,
            gen: 0,
            next_obj: OBJ_FIRST_USER,
            root: BlockPtr::NULL,
            snaps: Vec::new(),
            snaps_dirty: false,
            snap_ptr: BlockPtr::NULL,
            used: Vec::new(),
            pending: BTreeSet::new(),
            born: BTreeSet::new(),
            bad: BTreeSet::new(),
            hint: 0,
            dirty: false,
            repairs: RefCell::new(Vec::new()),
            #[cfg(test)]
            defect: Defect::None,
        };
        let mut cands: Vec<Superblock> = (0..SB_SLOTS).filter_map(|i| s.read_sb_slot(i)).collect();
        cands.sort_by_key(|sb| core::cmp::Reverse(sb.generation));
        let mut last = FsErr::NoSuperblock;
        for sb in cands {
            if sb.total_blocks > dev_blocks {
                last = FsErr::BadGeometry;
                continue;
            }
            match s.load_state(&sb) {
                Ok(()) => return Ok(s),
                Err(e) => last = e,
            }
        }
        Err(last)
    }

    fn load_state(&mut self, sb: &Superblock) -> Result<(), FsErr> {
        self.total = sb.total_blocks;
        self.nbm = sb.bitmap_blocks;
        self.data_start = sb.data_start;
        self.gen = sb.generation;
        self.next_obj = sb.next_obj;
        self.root = sb.tree_root;
        self.snap_ptr = sb.snap_table;
        self.pending.clear();
        self.born.clear();
        self.bad.clear();
        self.dirty = false;
        self.snaps_dirty = false;
        self.hint = self.data_start;
        self.snaps = if sb.snap_table.is_null() {
            Vec::new()
        } else {
            let mut b = [0u8; BLOCK_SIZE];
            self.read_ptr_into(&sb.snap_table, &mut b)?;
            decode_snaps(&b).ok_or(FsErr::Corrupt(sb.snap_table.lba))?
        };
        // Free-space map from this generation's region; verify against the superblock's hash.
        let region = SB_SLOTS + (sb.generation % 2) * self.nbm;
        let mut used = Vec::with_capacity((self.nbm as usize) * BLOCK_SIZE);
        let mut map_ok = true;
        let mut b = [0u8; BLOCK_SIZE];
        for k in 0..self.nbm {
            match self.read_raw_into(region + k, &mut b) {
                Ok(()) => used.extend_from_slice(&b),
                Err(_) => {
                    map_ok = false;
                    break;
                }
            }
        }
        if map_ok && bitmap_hash(&used) == sb.bitmap_hash {
            self.used = used;
        } else {
            // Do not trust it. The tree is authoritative: rebuild by marking everything reachable.
            self.used = self.reachable_map()?;
        }
        self.load_bad_list()?;
        Ok(())
    }

    fn load_bad_list(&mut self) -> Result<(), FsErr> {
        let root = self.root;
        let raw = self.read_range(&root, OBJ_BADBLOCKS, 0, u64::MAX)?;
        self.bad = raw.chunks_exact(8).map(|c| rd_u64(c, 0)).collect();
        for &b in &self.bad {
            if b < self.total {
                set_bit(&mut self.used, b, true);
            }
        }
        Ok(())
    }

    /// Discard every uncommitted change and reload the last committed state from the device.
    pub(crate) fn rollback(&mut self) -> Result<(), FsErr> {
        let slot = self.gen % 2;
        let sb = self.read_sb_slot(slot).ok_or(FsErr::NoSuperblock)?;
        if sb.generation != self.gen {
            return Err(FsErr::NoSuperblock);
        }
        self.load_state(&sb)
    }

    /// Run a mutation as an all-or-nothing step: on any error the working state is rolled back to the last
    /// commit, so a failed operation can never leave a half-applied tree (or a freed block still named).
    pub(crate) fn atomic<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T, FsErr>) -> Result<T, FsErr> {
        match f(self) {
            Ok(v) => Ok(v),
            Err(e) => {
                let _ = self.rollback();
                Err(e)
            }
        }
    }

    /// Make every change since the last commit durable, atomically.
    pub fn commit(&mut self) -> Result<(), FsErr> {
        if !self.dirty && !self.snaps_dirty {
            return Ok(());
        }
        self.atomic(|s| s.commit_inner())
    }

    fn commit_inner(&mut self) -> Result<(), FsErr> {
        let ng = self.gen + 1;
        // 1. snapshot table (if changed)
        let mut new_snap_ptr = self.snap_ptr;
        if self.snaps_dirty {
            let old = self.snap_ptr;
            new_snap_ptr = if self.snaps.is_empty() {
                BlockPtr::NULL
            } else {
                let buf = encode_snaps(&self.snaps);
                self.write_data(&buf)?
            };
            // Never captured by a snapshot: free-after-commit whenever it was committed.
            if !old.is_null() {
                if self.born.remove(&old.lba) {
                    set_bit(&mut self.used, old.lba, false);
                } else {
                    set_bit(&mut self.used, old.lba, false);
                    self.pending.insert(old.lba);
                }
            }
        }
        // 2. the free-space map into the INACTIVE region
        let region = SB_SLOTS + (ng % 2) * self.nbm;
        for k in 0..self.nbm {
            let mut b = [0u8; BLOCK_SIZE];
            b.copy_from_slice(&self.used[(k as usize) * BLOCK_SIZE..(k as usize + 1) * BLOCK_SIZE]);
            self.write_raw(region + k, &b)?;
        }
        let bm_hash = bitmap_hash(&self.used);
        // 3. barrier: every block the new superblock will name is on the media before it can be.
        #[cfg(test)]
        let skip = self.defect == Defect::NoBarrier;
        #[cfg(not(test))]
        let skip = false;
        if !skip {
            self.flush(region)?;
        }
        // 4. THE COMMIT POINT: one sector.
        let sb = Superblock {
            block_size: BLOCK_SIZE as u32,
            total_blocks: self.total,
            generation: ng,
            next_obj: self.next_obj,
            bitmap_blocks: self.nbm,
            data_start: self.data_start,
            tree_root: self.root,
            snap_table: new_snap_ptr,
            bitmap_hash: bm_hash,
        };
        #[cfg(test)]
        let slot = if self.defect == Defect::SbInPlace { self.gen % 2 } else { ng % 2 };
        #[cfg(not(test))]
        let slot = ng % 2;
        let mut sector = vec![0u8; self.ss];
        sector[..SB_BYTES].copy_from_slice(&sb.encode());
        if !self.dev.write_sector(slot * self.spb, &sector) {
            return Err(FsErr::Io(slot));
        }
        // 5. barrier: the commit is durable before we report it.
        self.flush(slot)?;
        self.gen = ng;
        self.snap_ptr = new_snap_ptr;
        self.snaps_dirty = false;
        self.dirty = false;
        self.pending.clear();
        self.born.clear();
        Ok(())
    }

    /// Commit and hand the device back.
    pub fn unmount(mut self) -> Result<D, FsErr> {
        self.commit()?;
        Ok(self.dev)
    }

    pub fn generation(&self) -> u64 {
        self.gen
    }
    pub fn total_blocks(&self) -> u64 {
        self.total
    }
    pub fn free_blocks(&self) -> u64 {
        (self.data_start..self.total).filter(|&i| !bit(&self.used, i)).count() as u64
    }
    pub fn device(&self) -> &D {
        &self.dev
    }
    pub fn device_mut(&mut self) -> &mut D {
        &mut self.dev
    }

    // ---------------------------------------------------------------- objects

    pub(crate) fn inode_at(&self, root: &BlockPtr, obj: u64) -> Result<(u8, u64), FsErr> {
        match self.get_at(root, (obj, IDX_INODE))? {
            Some(Val::Inode { kind, size, .. }) => Ok((kind, size)),
            _ => Err(FsErr::NotFound),
        }
    }

    pub(crate) fn stat(&self, obj: u64) -> Result<(u8, u64), FsErr> {
        self.inode_at(&self.root, obj)
    }

    pub(crate) fn create_obj(&mut self, kind: u8) -> Result<u64, FsErr> {
        self.atomic(|s| {
            let id = s.next_obj;
            s.next_obj += 1;
            let mg = s.gen + 1;
            s.tree_insert((id, IDX_INODE), Val::Inode { kind, size: 0, mgen: mg })?;
            s.dirty = true;
            Ok(id)
        })
    }

    pub(crate) fn read_range(&self, root: &BlockPtr, obj: u64, off: u64, len: u64) -> Result<Vec<u8>, FsErr> {
        let (_, size) = self.inode_at(root, obj)?;
        if off >= size {
            return Ok(Vec::new());
        }
        let end = off.saturating_add(len).min(size);
        let mut out = vec![0u8; (end - off) as usize];
        let bs = BLOCK_SIZE as u64;
        for bi in off / bs..=(end - 1) / bs {
            if let Some(Val::Data(p)) = self.get_at(root, (obj, bi))? {
                let mut blk = [0u8; BLOCK_SIZE];
                self.read_ptr_into(&p, &mut blk)?;
                let b0 = bi * bs;
                let s = off.max(b0);
                let e = end.min(b0 + bs);
                out[(s - off) as usize..(e - off) as usize].copy_from_slice(&blk[(s - b0) as usize..(e - b0) as usize]);
            }
        }
        Ok(out)
    }

    pub(crate) fn read_all(&self, obj: u64) -> Result<Vec<u8>, FsErr> {
        self.read_range(&self.root, obj, 0, u64::MAX)
    }

    fn set_inode(&mut self, obj: u64, kind: u8, size: u64) -> Result<(), FsErr> {
        let mg = self.gen + 1;
        self.tree_insert((obj, IDX_INODE), Val::Inode { kind, size, mgen: mg })
    }

    pub(crate) fn write_at(&mut self, obj: u64, off: u64, data: &[u8]) -> Result<(), FsErr> {
        self.atomic(|s| s.write_at_inner(obj, off, data))
    }

    fn write_at_inner(&mut self, obj: u64, off: u64, data: &[u8]) -> Result<(), FsErr> {
        let (kind, size) = self.stat(obj)?;
        if data.is_empty() {
            return Ok(());
        }
        let end = off.checked_add(data.len() as u64).ok_or(FsErr::TooLarge)?;
        let bs = BLOCK_SIZE as u64;
        for bi in off / bs..=(end - 1) / bs {
            let b0 = bi * bs;
            let s = off.max(b0);
            let e = end.min(b0 + bs);
            let old = match self.get_at(&self.root, (obj, bi))? {
                Some(Val::Data(p)) => Some(p),
                _ => None,
            };
            let mut buf = [0u8; BLOCK_SIZE];
            if let Some(p) = old {
                if e - s < bs {
                    self.read_ptr_into(&p, &mut buf)?;
                }
            }
            buf[(s - b0) as usize..(e - b0) as usize].copy_from_slice(&data[(s - off) as usize..(e - off) as usize]);
            let np = self.write_data(&buf)?;
            self.tree_insert((obj, bi), Val::Data(np))?;
            if let Some(p) = old {
                self.retire(p);
            }
        }
        self.set_inode(obj, kind, size.max(end))?;
        self.dirty = true;
        Ok(())
    }

    pub(crate) fn truncate(&mut self, obj: u64, new_size: u64) -> Result<(), FsErr> {
        self.atomic(|s| s.truncate_inner(obj, new_size))
    }

    fn truncate_inner(&mut self, obj: u64, new_size: u64) -> Result<(), FsErr> {
        let (kind, size) = self.stat(obj)?;
        let bs = BLOCK_SIZE as u64;
        if new_size < size {
            let first_drop = new_size.div_ceil(bs);
            let drop: Vec<(Key, Val)> = self.scan_at(&self.root, (obj, first_drop), (obj, IDX_INODE - 1))?;
            for (k, v) in drop {
                self.tree_remove(k)?;
                if let Val::Data(p) = v {
                    self.retire(p);
                }
            }
            if !new_size.is_multiple_of(bs) {
                let bi = new_size / bs;
                if let Some(Val::Data(p)) = self.get_at(&self.root, (obj, bi))? {
                    let mut buf = [0u8; BLOCK_SIZE];
                    self.read_ptr_into(&p, &mut buf)?;
                    for b in &mut buf[(new_size % bs) as usize..] {
                        *b = 0;
                    }
                    let np = self.write_data(&buf)?;
                    self.tree_insert((obj, bi), Val::Data(np))?;
                    self.retire(p);
                }
            }
        }
        self.set_inode(obj, kind, new_size)?;
        self.dirty = true;
        Ok(())
    }

    pub(crate) fn remove_obj(&mut self, obj: u64) -> Result<(), FsErr> {
        self.atomic(|s| {
            s.stat(obj)?;
            let all = s.scan_at(&s.root, (obj, 0), (obj, IDX_INODE))?;
            for (k, v) in all {
                s.tree_remove(k)?;
                if let Val::Data(p) = v {
                    s.retire(p);
                }
            }
            s.dirty = true;
            Ok(())
        })
    }

    /// Every object id with its kind and size, current tree.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn list_objects(&self, root: &BlockPtr) -> Result<Vec<(u64, u8, u64)>, FsErr> {
        let all = self.scan_at(root, (0, 0), (u64::MAX, u64::MAX))?;
        Ok(all
            .into_iter()
            .filter_map(|(k, v)| match v {
                Val::Inode { kind, size, .. } if k.1 == IDX_INODE => Some((k.0, kind, size)),
                _ => None,
            })
            .collect())
    }

    pub(crate) fn root_ptr(&self) -> BlockPtr {
        self.root
    }

    // ---------------------------------------------------------------- snapshots

    pub fn snapshots(&self) -> &[SnapEntry] {
        &self.snaps
    }

    /// Capture the current committed state as a named snapshot. Costs two commits and no data copying.
    pub fn snapshot_create(&mut self, label: &[u8]) -> Result<u64, FsErr> {
        if self.snaps.len() >= MAX_SNAPSHOTS {
            return Err(FsErr::TooManySnapshots);
        }
        self.commit()?;
        let id = self.snaps.iter().map(|s| s.id).max().unwrap_or(0) + 1;
        let mut l = [0u8; LABEL_BYTES];
        let n = label.len().min(LABEL_BYTES);
        l[..n].copy_from_slice(&label[..n]);
        self.snaps.push(SnapEntry { id, gen: self.gen, label: l, root: self.root });
        self.snaps_dirty = true;
        self.commit()?;
        Ok(id)
    }

    pub(crate) fn snap_root(&self, id: u64) -> Result<BlockPtr, FsErr> {
        self.snaps.iter().find(|s| s.id == id).map(|s| s.root).ok_or(FsErr::NotFound)
    }

    /// Forget a snapshot and return the blocks only it held (mark and sweep).
    pub fn snapshot_delete(&mut self, id: u64) -> Result<(), FsErr> {
        self.commit()?;
        let i = self.snaps.iter().position(|s| s.id == id).ok_or(FsErr::NotFound)?;
        self.snaps.remove(i);
        self.snaps_dirty = true;
        self.sweep()?;
        self.commit()
    }

    /// Make the whole filesystem exactly as it was at snapshot `id` (the self-heal "re-copy from the master"
    /// at volume scope). The snapshot itself remains.
    pub fn snapshot_rollback(&mut self, id: u64) -> Result<(), FsErr> {
        let r = self.snap_root(id)?;
        self.commit()?;
        self.root = r;
        self.dirty = true;
        self.sweep()?;
        self.commit()
    }

    /// Copy one file's contents out of snapshot `id` over the live file (file-scope re-copy).
    pub(crate) fn snapshot_restore_obj(&mut self, id: u64, obj: u64) -> Result<(), FsErr> {
        let r = self.snap_root(id)?;
        let (kind, _) = self.inode_at(&r, obj)?;
        let bytes = self.read_range(&r, obj, 0, u64::MAX)?;
        self.atomic(|s| {
            if s.stat(obj).is_err() {
                s.set_inode(obj, kind, 0)?;
            }
            s.truncate_inner(obj, 0)?;
            s.write_at_inner(obj, 0, &bytes)?;
            s.dirty = true;
            Ok(())
        })
    }

    // ---------------------------------------------------------------- mark and sweep, scrub, bad blocks

    fn mark_tree(&self, p: &BlockPtr, map: &mut [u8]) -> Result<(), FsErr> {
        if p.is_null() {
            return Ok(());
        }
        if bit(map, p.lba) && p.lba >= self.data_start {
            // Already marked: a shared subtree (snapshots share nodes). Its children were marked with it.
            return Ok(());
        }
        let n = self.read_node(p)?;
        set_bit(map, p.lba, true);
        match n {
            Node::Leaf { ents, .. } => {
                for (_, v) in ents {
                    if let Val::Data(d) = v {
                        set_bit(map, d.lba, true);
                    }
                }
            }
            Node::Int { ents, .. } => {
                for (_, c) in ents {
                    self.mark_tree(&c, map)?;
                }
            }
        }
        Ok(())
    }

    /// The free-space map implied by the reachable structure: reserved region, the working tree, every
    /// snapshot tree, the snapshot table, and the bad-block list. Read-only; fails (and frees nothing) if
    /// any reachable block cannot be read and verified.
    fn reachable_map(&self) -> Result<Vec<u8>, FsErr> {
        let mut map = vec![0u8; (self.nbm as usize) * BLOCK_SIZE];
        for i in 0..self.data_start {
            set_bit(&mut map, i, true);
        }
        for i in self.total..self.nbm * (BLOCK_SIZE as u64) * 8 {
            set_bit(&mut map, i, true);
        }
        self.mark_tree(&self.root, &mut map)?;
        for s in &self.snaps {
            self.mark_tree(&s.root, &mut map)?;
        }
        if !self.snap_ptr.is_null() {
            set_bit(&mut map, self.snap_ptr.lba, true);
        }
        for &b in &self.bad {
            if b < self.total {
                set_bit(&mut map, b, true);
            }
        }
        Ok(map)
    }

    /// Recompute the free-space map from the reachable structure and return unreferenced blocks to the pool
    /// (reusable after the next commit). Run after a snapshot delete or rollback, or on demand.
    pub(crate) fn sweep(&mut self) -> Result<(), FsErr> {
        let map = self.reachable_map()?;
        for lba in self.data_start..self.total {
            let was = bit(&self.used, lba);
            let now = bit(&map, lba);
            if was && !now {
                // Unreferenced by the working tree and every snapshot. The LAST COMMITTED tree may still
                // name it (rollback / snapshot delete), so it is reusable only after the next commit.
                set_bit(&mut self.used, lba, false);
                self.pending.insert(lba);
            } else if !was && now {
                set_bit(&mut self.used, lba, true);
            }
        }
        self.dirty = true;
        Ok(())
    }

    /// Public name for [`sweep`](Self::sweep) + commit: give back every block nothing references.
    pub fn reclaim(&mut self) -> Result<(), FsErr> {
        self.commit()?;
        self.sweep()?;
        self.commit()
    }

    /// Verify every reachable block against its recorded SHA-512. Never stops at the first failure.
    pub fn scrub(&self) -> Result<ScrubReport, FsErr> {
        let mut rep = ScrubReport::default();
        let mut seen = BTreeSet::new();
        self.scrub_ptr(&self.root, &mut seen, &mut rep, true);
        for s in &self.snaps {
            self.scrub_ptr(&s.root, &mut seen, &mut rep, true);
        }
        if !self.snap_ptr.is_null() {
            self.scrub_ptr(&self.snap_ptr, &mut seen, &mut rep, false);
        }
        rep.bad.sort_unstable();
        rep.bad.dedup();
        rep.alt_bad.sort_unstable();
        rep.alt_bad.dedup();
        Ok(rep)
    }

    fn scrub_ptr(&self, p: &BlockPtr, seen: &mut BTreeSet<u64>, rep: &mut ScrubReport, is_node: bool) {
        if p.is_null() || !seen.insert(p.lba) {
            return;
        }
        let blk = match self.read_ptr(p) {
            Ok(b) => b,
            Err(_) => {
                rep.bad.push(p.lba);
                return;
            }
        };
        if self.dev.has_alternate() {
            let mut alt = [0u8; BLOCK_SIZE];
            if !(self.dev.read_alternate_sectors(p.lba * self.spb, &mut alt) && block_hash(&alt) == p.hash) {
                rep.alt_bad.push(p.lba);
            }
        }
        if !is_node {
            rep.data_blocks += 1;
            return;
        }
        match Node::decode(&blk) {
            None => rep.bad.push(p.lba),
            Some(Node::Leaf { ents, .. }) => {
                rep.nodes += 1;
                for (_, v) in ents {
                    if let Val::Data(d) = v {
                        self.scrub_ptr(&d, seen, rep, false);
                    }
                }
            }
            Some(Node::Int { ents, .. }) => {
                rep.nodes += 1;
                for (_, c) in ents {
                    self.scrub_ptr(&c, seen, rep, true);
                }
            }
        }
    }

    /// Retire a block: record it in the persistent bad-block list and mark it permanently in use so the
    /// allocator never hands it out again. The caller is responsible for re-homing the data it held
    /// (restore from a snapshot or a mirror) -- this is the allocation half of HW-FAILOVER-1's remap.
    pub(crate) fn retire_bad_block(&mut self, lba: u64) -> Result<(), FsErr> {
        if lba < self.data_start || lba >= self.total {
            return Err(FsErr::NotFound);
        }
        if self.bad.contains(&lba) {
            return Ok(());
        }
        self.atomic(|s| {
            let size = s.stat(OBJ_BADBLOCKS)?.1;
            s.write_at_inner(OBJ_BADBLOCKS, size, &lba.to_le_bytes())?;
            s.bad.insert(lba);
            set_bit(&mut s.used, lba, true);
            s.dirty = true;
            Ok(())
        })
    }

    pub fn bad_blocks(&self) -> Vec<u64> {
        self.bad.iter().copied().collect()
    }

    /// Mark a block as written by this transaction without going through the allocator (test helper for
    /// planting corruption is on the device; this is for the mirror-heal path).
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn rewrite_block_raw(&mut self, lba: u64, b: &[u8; BLOCK_SIZE]) -> Result<(), FsErr> {
        self.write_raw(lba, b)?;
        self.flush(lba)
    }

    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn raw_unverified(&self, lba: u64) -> Result<[u8; BLOCK_SIZE], FsErr> {
        self.read_raw(lba)
    }
}

impl<D: BlockDevice> Store<D> {
    /// Rewrite every PRIMARY block that was served from the mirror since the last call (reads queue them).
    /// Each repair is verified by reading the primary back against the recorded digest.
    pub fn repair_from_alternate(&mut self) -> usize {
        let mut q = core::mem::take(&mut *self.repairs.borrow_mut());
        q.sort_unstable();
        q.dedup();
        let mut done = 0;
        for (lba, hash) in q {
            let mut alt = [0u8; BLOCK_SIZE];
            if !(self.dev.read_alternate_sectors(lba * self.spb, &mut alt) && block_hash(&alt) == hash) {
                continue;
            }
            if self.dev.repair_sectors(lba * self.spb, &alt) && self.dev.flush() {
                if let Ok(b) = self.read_raw(lba) {
                    if block_hash(&b) == hash {
                        done += 1;
                    }
                }
            }
        }
        done
    }

    /// The storage self-heal (HW-FAILOVER-1's bad-block remap hook). In order:
    /// 1. verify everything reachable; rewrite any primary copy from a good mirror copy, and any mirror
    ///    copy from a good primary;
    /// 2. a block with NO good copy is retired (persistently, never allocated again);
    /// 3. each file that owned such a data block is re-copied from the newest snapshot that can still be
    ///    read whole; a file no snapshot can supply is reported lost (its reads fail by name, never wrong);
    /// 4. a damaged tree node with no good copy is reported as damaged metadata.
    pub fn heal(&mut self) -> Result<HealReport, FsErr> {
        let mut rep = HealReport::default();
        self.commit()?;
        let first = self.scrub()?;
        rep.repaired_primary = self.repair_from_alternate();
        for &lba in &first.alt_bad {
            if let Ok(b) = self.read_raw(lba) {
                if self.dev.repair_alternate_sectors(lba * self.spb, &b) {
                    rep.repaired_alternate += 1;
                }
            }
        }
        let _ = self.dev.flush();
        let after = self.scrub()?;
        if after.bad.is_empty() {
            return Ok(rep);
        }
        let mut owner: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
        let mut node_lbas: BTreeSet<u64> = BTreeSet::new();
        let root = self.root;
        self.collect_owners(&root, &mut owner, &mut node_lbas);
        let mut affected: BTreeSet<u64> = BTreeSet::new();
        for &lba in &after.bad {
            if let Some(objs) = owner.get(&lba) {
                affected.extend(objs.iter().copied());
            } else if node_lbas.contains(&lba) {
                rep.damaged_metadata.push(lba);
            }
        }
        for &lba in &after.bad {
            self.retire_bad_block(lba)?;
            rep.retired.push(lba);
        }
        let snap_ids: Vec<u64> = self.snaps.iter().rev().map(|s| s.id).collect();
        for obj in affected {
            let mut ok = false;
            for &id in &snap_ids {
                if self.snapshot_restore_obj(id, obj).is_ok() {
                    ok = true;
                    break;
                }
            }
            if ok {
                rep.restored.push(obj);
            } else {
                rep.lost.push(obj);
            }
        }
        self.commit()?;
        Ok(rep)
    }

    /// Map every data block of the current tree to the objects that reference it, and list its node blocks.
    /// Best effort: an unreadable node simply is not descended (its lba is recorded as a node).
    fn collect_owners(&self, p: &BlockPtr, owner: &mut BTreeMap<u64, Vec<u64>>, nodes: &mut BTreeSet<u64>) {
        if p.is_null() {
            return;
        }
        nodes.insert(p.lba);
        let Ok(n) = self.read_node(p) else { return };
        match n {
            Node::Leaf { ents, .. } => {
                for ((obj, _), v) in ents {
                    if let Val::Data(d) = v {
                        owner.entry(d.lba).or_default().push(obj);
                    }
                }
            }
            Node::Int { ents, .. } => {
                for (_, c) in ents {
                    self.collect_owners(&c, owner, nodes);
                }
            }
        }
    }
}

#[cfg(test)]
impl<D: BlockDevice> Store<D> {
    /// Blocks marked in use that nothing (tree, snapshots, snapshot table, bad list) references.
    pub(crate) fn leaked_blocks(&self) -> Result<u64, FsErr> {
        let map = self.reachable_map()?;
        Ok((self.data_start..self.total).filter(|&i| bit(&self.used, i) && !bit(&map, i)).count() as u64)
    }
    /// Blocks something references that the free-space map says are free (the dangerous direction).
    pub(crate) fn unaccounted_blocks(&self) -> Result<u64, FsErr> {
        let map = self.reachable_map()?;
        Ok((self.data_start..self.total).filter(|&i| !bit(&self.used, i) && bit(&map, i)).count() as u64)
    }
    /// Levels in the working tree (1 = a single leaf).
    pub(crate) fn tree_height(&self) -> Result<u32, FsErr> {
        if self.root.is_null() {
            return Ok(0);
        }
        match self.read_node(&self.root)? {
            Node::Leaf { .. } => Ok(1),
            Node::Int { level, .. } => Ok(level as u32 + 1),
        }
    }
}
