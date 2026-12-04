// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — storage bring-up seam (`synthyrion_storage`).
//!
//! # Why this crate exists: three layers that never met
//!
//! The storage stack was built bottom-up, each layer proven **in isolation**:
//! - [`synthyrion_blockio`] schedules sector I/O (elevator ordering + contiguous merge) — but carries only an
//!   *opaque buffer handle*, never a backing store, so on its own it moves no bytes.
//! - [`synthyrion_fs_fat`] parses a FAT32 volume — but only from a whole-image `&[u8]` **already in RAM**, via
//!   private slice helpers. A real disk is never wholly in RAM.
//! - [`synthyrion_vfs`] is an in-memory inode tree — with no way to fill itself from a disk.
//!
//! A real OS reads the *specific* sectors a lookup touches, on demand, **through the scheduler** — the boot
//! sector, then the root-directory clusters, then only the data clusters of the one file it wants. This
//! crate is that missing seam:
//!
//! 1. [`BlockDevice`] — a sector-addressable device (RAM-backed [`RamDisk`] now; virtio-blk / AHCI / NVMe
//!    via the HAL DMA path later).
//! 2. [`read_file`] — a FAT32 file read that fetches every sector it needs **through an
//!    [`synthyrion_blockio::RequestQueue`]**, navigating with `synthyrion_fs_fat`'s *public* primitives ([`Bpb`],
//!    [`next_cluster`], [`DirEntry`]). It never reads the whole volume.
//! 3. [`mount_file`] — lands those bytes in an [`synthyrion_vfs::Vfs`], bridging FAT volume → VFS.
//!
//! This is the integration proof: block layer + FAT parser + VFS composing to read one real file, not three
//! green-but-disconnected crates. Pure safe Rust — `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;

use alloc::vec;
use alloc::vec::Vec;

/// A self-verifying record (SHA-512 over a domain-separated frame) for content that is read back after a
/// reboot and acted on. See the module doc for what the digest does and does not defend.
pub mod record;

/// Where persistence may write on a disk that also carries the OS image: the MBR data partition, its
/// validation, and a block device confined to it. See the module doc.
pub mod partition;
/// GPT: which partitions are SYNTHYRION's (DOM-STORAGE, the UEFI storage path).
pub mod gpt;
pub mod bootsrc;

/// Every FAT copy READ, not only written: the per-entry rule the chain walks follow, allocation across every
/// copy, the copy report a caller logs, and the repair `reclaim_orphans` runs. See the module doc.
mod fat_copies;
pub use fat_copies::{fat_copy_report, FatCopyReport, FatDifference};

/// The sealed record of every name a volume has committed -- what tells "never written" from "written, now
/// gone" when the root directory is damaged -- and the guarded read / create / replace / reclaim / format that
/// act on it. See the module doc.
pub mod history;

use synthyrion_blockio::{BlockOp, BlockRequest, RequestQueue, Scheduler};
use synthyrion_fs_fat::{Bpb, DirEntry, FatEntry};
use synthyrion_vfs::{Vfs, VfsError};

/// A sector-addressable block device. The FAT bring-up path is read-only, so a single read primitive is all
/// it needs; writes and flush land when the CoW-backed SYNTHYRION-native filesystem drives this trait.
pub trait BlockDevice {
    /// Bytes in one logical sector (512 for every FAT32 volume we bring up; kept dynamic for 4Kn devices).
    fn sector_size(&self) -> usize;
    /// How many whole sectors the device addresses.
    fn sector_count(&self) -> u64;
    /// Copy logical sector `lba` into the first [`sector_size`](Self::sector_size) bytes of `buf`. Returns
    /// `false` if `lba` is past the device, `buf` is smaller than one sector, or the offset math overflows.
    fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool;

    /// Write the first [`sector_size`](Self::sector_size) bytes of `buf` into logical sector `lba`. The
    /// default is a READ-ONLY device (returns `false`) so existing read-only backings are unaffected; a
    /// writable device overrides this. Returns `false` on an out-of-range `lba` or a short buffer. This is
    /// the block-level write path persistence is built on.
    fn write_sector(&mut self, _lba: u64, _buf: &[u8]) -> bool {
        false
    }

    /// Flush buffered writes to stable storage so they survive a power loss / reboot. Default no-op.
    fn flush(&mut self) -> bool {
        true
    }

    /// Read `buf.len() / sector_size` consecutive sectors starting at `lba` (`buf.len()` must be a whole
    /// number of sectors). The default loops [`read_sector`](Self::read_sector); a device whose transport
    /// can move several sectors per request (virtio-blk, AHCI) overrides it. Returns `false` on any failure.
    fn read_sectors(&self, lba: u64, buf: &mut [u8]) -> bool {
        let ss = self.sector_size();
        if ss == 0 || !buf.len().is_multiple_of(ss) {
            return false;
        }
        for (i, chunk) in buf.chunks_mut(ss).enumerate() {
            if !self.read_sector(lba + i as u64, chunk) {
                return false;
            }
        }
        true
    }

    /// Does this device keep a SECOND copy of every sector (a mirror)? A filesystem that verifies its own
    /// checksums asks for the other copy when the first fails its digest (HW-FAILOVER-1). Default: no.
    fn has_alternate(&self) -> bool {
        false
    }

    /// Read the SECOND copy of `buf.len() / sector_size` sectors at `lba`. Default: there is none (false).
    fn read_alternate_sectors(&self, _lba: u64, _buf: &mut [u8]) -> bool {
        false
    }

    /// Rewrite the PRIMARY copy only, from a verified good alternate. Default: an ordinary write.
    fn repair_sectors(&mut self, lba: u64, buf: &[u8]) -> bool {
        self.write_sectors(lba, buf)
    }

    /// Rewrite the ALTERNATE copy only, from a verified good primary. Default: nothing to repair (true).
    fn repair_alternate_sectors(&mut self, _lba: u64, _buf: &[u8]) -> bool {
        true
    }

    /// Write `buf.len() / sector_size` consecutive sectors starting at `lba`. The default loops
    /// [`write_sector`](Self::write_sector), so a power cut part-way leaves a PREFIX of the sectors
    /// written -- the model the SYNTHYRIONFS crash tests enumerate.
    fn write_sectors(&mut self, lba: u64, buf: &[u8]) -> bool {
        let ss = self.sector_size();
        if ss == 0 || !buf.len().is_multiple_of(ss) {
            return false;
        }
        for (i, chunk) in buf.chunks(ss).enumerate() {
            if !self.write_sector(lba + i as u64, chunk) {
                return false;
            }
        }
        true
    }
}

/// A RAM-backed block device: the whole image is a byte `Vec`, addressed in fixed-size sectors. Stands in
/// for a real virtio-blk / AHCI device until the HAL DMA path drives one — the FAT reader above cannot tell
/// the difference, which is the point.
pub struct RamDisk {
    bytes: Vec<u8>,
    sector_size: usize,
}

impl RamDisk {
    /// Wrap `bytes` as a disk of `sector_size`-byte sectors. A trailing partial sector (when `bytes.len()`
    /// is not a sector multiple) is simply unaddressable.
    pub fn new(bytes: Vec<u8>, sector_size: usize) -> Self {
        RamDisk { bytes, sector_size }
    }

    /// The raw backing image — used to model persistence: reconstructing a `RamDisk` from this is a "reboot"
    /// against the same storage (a real driver's blocks are on the disk itself; here they are these bytes).
    pub fn image(&self) -> &[u8] {
        &self.bytes
    }
}

impl BlockDevice for RamDisk {
    fn sector_size(&self) -> usize {
        self.sector_size
    }

    fn sector_count(&self) -> u64 {
        self.bytes.len().checked_div(self.sector_size).unwrap_or(0) as u64
    }

    fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool {
        let bps = self.sector_size;
        if bps == 0 || buf.len() < bps {
            return false;
        }
        let start = match (lba as usize).checked_mul(bps) {
            Some(s) => s,
            None => return false,
        };
        match self.bytes.get(start..start.saturating_add(bps)) {
            Some(src) if src.len() == bps => {
                buf[..bps].copy_from_slice(src);
                true
            }
            _ => false,
        }
    }

    fn write_sector(&mut self, lba: u64, buf: &[u8]) -> bool {
        let bps = self.sector_size;
        if bps == 0 || buf.len() < bps {
            return false;
        }
        let start = match (lba as usize).checked_mul(bps) {
            Some(s) => s,
            None => return false,
        };
        match self.bytes.get_mut(start..start.saturating_add(bps)) {
            Some(dst) if dst.len() == bps => {
                dst.copy_from_slice(&buf[..bps]);
                true
            }
            _ => false,
        }
    }
}

/// Why a FAT bring-up read failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FatError {
    /// A sector read ran past the end of the device (or the buffer maths overflowed).
    DeviceRead,
    /// The boot sector was not a parseable FAT32 BPB (or reported a zero sectors-per-cluster).
    BadBpb,
    /// The named file is not in the root directory.
    NotFound,
    /// The cluster chain was malformed — a free/bad cluster reached mid-file, or a FAT offset ran off the end.
    BadChain,
    /// [`write_file`] target name already has a (non-deleted) entry in the root directory.
    AlreadyExists,
    /// [`write_file`] could not find enough free clusters in the FAT for the content's length.
    NoSpace,
    /// [`write_file`] walked every cluster of the root directory's chain without finding a free
    /// (`0x00` or `0xE5`) 32-byte slot to write the new entry into. The root directory does not grow
    /// itself here — see the note on [`write_file`].
    NoFreeSlot,
    /// Two FAT copies hold DIFFERENT valid links for a cluster a reader followed. Nothing here can tell which
    /// chain is the file, so nothing guesses. See `fat_copies`.
    FatCopiesDisagree,
    /// The volume's sealed history records a file the root directory no longer has: the directory lost
    /// entries. REFUSED -- "never written" and "written, now gone" are not the same answer. See [`history`].
    RecordMissing,
    /// Neither copy of the volume's history reads and verifies: evidence of prior state that cannot be read.
    HistoryUnreadable,
    /// The volume's layout has no place for a history (see [`history::MIN_RESERVED`]).
    HistoryUnsupported,
    /// A history-blind function was called on a volume that carries a history. Use [`history`]'s.
    HistoryUnverified,
    /// The history already holds [`history::MAX_NAMES`] names.
    HistoryFull,
}

/// Failure of [`mount_file`]: either the FAT read or the VFS insert.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MountError {
    /// The FAT read failed.
    Fat(FatError),
    /// The VFS create/write failed (e.g. the parent path does not exist, or the name is taken).
    Vfs(VfsError),
}

/// Read `count` consecutive sectors from `dev` starting at `start_lba`, **scheduling them through an
/// [`synthyrion_blockio::RequestQueue`]** (elevator) before touching the device: one request per sector, coalesced
/// into wider transfers by the scheduler, then serviced in ascending-sector order. Each request carries its
/// destination sector-slot as its opaque `buf` handle, so bytes always land in LBA order in `out` regardless
/// of the *dispatch* order the elevator chose — exactly the seek-optimised-read / correct-placement split a
/// real driver relies on. Returns the concatenated sectors, or `None` on any out-of-range read.
///
/// MEASURED LIMIT of that last sentence, so it is not read as more than it is. A run submitted here is
/// always sector-contiguous with contiguous `buf` handles, which is exactly `BlockRequest::can_merge`'s
/// condition, so `Scheduler::Elevator` folds the whole run into ONE request whose `buf` is 0. The
/// `req.buf + k` slot arithmetic below is therefore correct-but-unreached *from this function*: replacing
/// it with plain `k` changes no observable behaviour, because there is never a second request to place.
/// The reordering the sentence describes is real in `synthyrion_blockio` and is that crate's to demonstrate;
/// what THIS function's callers can actually observe, and what `proof_s2` pins, is that a merged run's
/// `count` sectors land in ascending-LBA order.
fn read_run(dev: &dyn BlockDevice, start_lba: u64, count: u64) -> Option<Vec<u8>> {
    let bps = dev.sector_size();
    if count == 0 {
        return Some(Vec::new());
    }
    if bps == 0 {
        return None;
    }

    // Hand the block layer one request per sector. `buf` = the sector's slot index in `out`; contiguous
    // sectors therefore get contiguous handles, which is precisely what lets the elevator merge them.
    let mut q = RequestQueue::new(Scheduler::Elevator);
    for i in 0..count {
        q.submit(BlockRequest {
            id: i,
            sector: start_lba.checked_add(i)?,
            count: 1,
            op: BlockOp::Read,
            buf: u32::try_from(i).ok()?,
        });
    }

    let mut out = vec![0u8; (count as usize).checked_mul(bps)?];
    // Drain in scheduler order. A (possibly merged) request covers `req.count` sectors from `req.sector`,
    // its k-th sector landing in slot `req.buf + k` of `out`.
    while let Some(req) = q.next() {
        for k in 0..req.count as u64 {
            let lba = req.sector.checked_add(k)?;
            let slot = (req.buf as u64).checked_add(k)?;
            let off = (slot as usize).checked_mul(bps)?;
            let end = off.checked_add(bps)?;
            if !dev.read_sector(lba, out.get_mut(off..end)?) {
                return None;
            }
        }
    }
    Some(out)
}

/// Write `data` (exactly `count * dev.sector_size()` bytes) to `count` consecutive sectors starting at
/// `start_lba`, **scheduling them through an [`synthyrion_blockio::RequestQueue`]** exactly like [`read_run`] —
/// the write-side counterpart, same elevator/merge machinery, same LBA-order guarantee for where each
/// sector of `data` lands. Returns `None` if `data`'s length does not match, the device refuses a sector
/// (out of range), or the sector-count arithmetic overflows.
fn write_run(dev: &mut dyn BlockDevice, start_lba: u64, count: u64, data: &[u8]) -> Option<()> {
    let bps = dev.sector_size();
    if count == 0 {
        return Some(());
    }
    if bps == 0 || data.len() != (count as usize).checked_mul(bps)? {
        return None;
    }

    let mut q = RequestQueue::new(Scheduler::Elevator);
    for i in 0..count {
        q.submit(BlockRequest {
            id: i,
            sector: start_lba.checked_add(i)?,
            count: 1,
            op: BlockOp::Write,
            buf: u32::try_from(i).ok()?,
        });
    }

    while let Some(req) = q.next() {
        for k in 0..req.count as u64 {
            let lba = req.sector.checked_add(k)?;
            let slot = (req.buf as u64).checked_add(k)?;
            let off = (slot as usize).checked_mul(bps)?;
            let end = off.checked_add(bps)?;
            if !dev.write_sector(lba, data.get(off..end)?) {
                return None;
            }
        }
    }
    Some(())
}

/// The FAT32 table entry for `cluster`, read by fetching only the single FAT sector that holds it (a FAT
/// entry is 4 bytes and a sector length is always a multiple of 4, so an entry never straddles a sector).
/// Reuses [`synthyrion_fs_fat::next_cluster`] for the masking/decoding by presenting it the in-sector index.
/// How many FAT entries the volume's FAT region holds — `fat_size_32 * bytes_per_sector / 4`.
///
/// Two things hang off this number, and both were missing.
///
/// * It is the **highest cluster the table can describe**. `fat_next` derived a FAT sector from the
///   cluster number with no upper bound, so a cluster past the end of the FAT read a sector from the
///   *data region* and decoded four of its bytes as a chain pointer — a hostile image could steer the
///   walk through file contents it also controls. [`synthyrion_fs_fat::next_cluster`] is handed a bounded
///   slice and returns `None` there, so the whole-image reader refused what this one followed.
/// * It is the **exact bound on chain length**: an acyclic chain visits distinct clusters, of which
///   there are at most this many, so a longer walk has provably revisited one.
fn fat_entry_count(bpb: &Bpb) -> u64 {
    (bpb.fat_size_32 as u64).saturating_mul(bpb.bytes_per_sector as u64) / 4
}

/// **A cycle in a cluster chain is refused in O(chain length), never in O(declared FAT size).**
///
/// # The defect this closes (2026-09-13, lane KERNEL10, `tests/hostile_input.rs`)
///
/// Every walk in this crate stopped a cyclic chain only after [`fat_entry_count`] links, and that count
/// is `fat_size_32 * bytes_per_sector / 4` -- FOUR BYTES OF THE BOOT SECTOR. A two-cluster cycle was
/// refused with the right `BadChain` after the whole declared table's worth of links, each at least one
/// device read and, in `list_dir` and `chain_of`, one `push`. MEASURED on an 8-sector image that differs
/// only in the declared field: `fat_size_32` 16 / 64 / 256 cost `list_dir` 4,099 / 16,387 / 65,539 reads
/// and 1,967,104 / 7,865,344 / 31,458,304 B peak heap. `num_fats = 0` keeps the root readable while the
/// declared FAT is 4 billion sectors, so the true ceiling was ~5.5 x 10^11 links: a boot that never ends
/// and a heap that runs out, on a disk someone else wrote.
///
/// # Why Brent's algorithm and not a visited set
///
/// A visited set costs memory proportional to the chain -- the thing being bounded. Brent's cycle
/// detection holds ONE remembered cluster and two counters: the remembered cluster is re-anchored at
/// every power of two, and a chain that revisits it is a cycle. Once the walk is inside a cycle of length
/// `lambda`, the anchor is placed on the cycle as soon as the power reaches `lambda`, and the walk returns
/// to it within `lambda` further links, so a chain with a tail of `mu` links is refused within about
/// `2 * (mu + lambda)` links. It evaluates nothing the walk was not already reading -- it is handed the
/// cluster the walk has just decided to move to -- so it adds no device read.
///
/// [`fat_entry_count`]'s step bound is KEPT beside it (never deleted): an acyclic chain longer than the
/// table can describe is still refused by that bound, and the two answer different questions.
pub(crate) struct CycleGuard {
    anchor: u32,
    power: u64,
    since: u64,
}

impl CycleGuard {
    /// Start a walk whose first cluster is `start`.
    pub(crate) fn new(start: u32) -> Self {
        CycleGuard { anchor: start, power: 1, since: 0 }
    }

    /// The walk is about to move to `next`. [`FatError::BadChain`] if that revisits the anchor.
    pub(crate) fn step(&mut self, next: u32) -> Result<(), FatError> {
        if next == self.anchor {
            return Err(FatError::BadChain);
        }
        self.since += 1;
        if self.since == self.power {
            self.anchor = next;
            self.power = self.power.saturating_mul(2);
            self.since = 0;
        }
        Ok(())
    }
}

/// The chain walks refuse a cluster the FAT cannot describe BEFORE they touch it — one guard, at the
/// top of each loop, covering both the data read and the table lookup that follow it for the same
/// cluster. Duplicating it inside `fat_next` as well made the copy unreachable: no input could get
/// past the caller's guard to reach it, so removing it changed nothing observable and the copy was a
/// check with no subject. One guard, in the place a caller can actually be shown to need it.
///
/// **BOTH bounds, not just the upper one (WD-8.4).** FAT32 reserves cluster numbers 0 and 1: the
/// first addressable cluster of the data region is 2, so neither 0 nor 1 is ever a cluster of this
/// volume. `read_file` enforced the lower bound for a FILE's first cluster, but `find_in_root`
/// started its walk at `bpb.root_cluster` with only this function's UPPER bound in the way — so a
/// `root_cluster` of 0 or 1 was accepted as a directory location. It was harmless only by arithmetic
/// accident: `Bpb::first_sector_of_cluster` computes `first_data_sector + n.saturating_sub(2) * spc`,
/// and `saturating_sub` floors 0 and 1 to 0, aliasing them onto cluster 2. That is a coincidence of
/// this layout, not a decision — a different `first_data_sector`, or a future non-saturating
/// implementation, turns the same acceptance into a read of the wrong sector. The format forbids it,
/// so the reader refuses it here, next to the upper bound, where every walk already passes.
fn describable(bpb: &Bpb, cluster: u32) -> Result<(), FatError> {
    if cluster < 2 || cluster as u64 >= fat_entry_count(bpb) {
        return Err(FatError::BadChain);
    }
    Ok(())
}

/// PRECONDITION: `cluster` has passed [`describable`]. Both callers check it at the top of their walk.
///
/// EVERY FAT COPY IS CONSULTED (2026-09-13, lane KERNEL5). This read copy 0 alone, so a zeroed or unreadable
/// copy-0 sector broke every chain on the volume while copy 1 held them intact. `fat_copies`'s doc has the
/// rule -- the one valid link among the copies, `FatCopiesDisagree` for two different ones -- and the
/// measurement behind it.
fn fat_next(dev: &dyn BlockDevice, bpb: &Bpb, cluster: u32) -> Result<FatEntry, FatError> {
    fat_copies::next(dev, bpb, cluster)
}

/// Set the FAT32 table entry for `cluster` to `value` (masked to 28 bits; the reserved top nibble already
/// on disk is preserved) — in **every** FAT copy the volume declares (`bpb.num_fats`), not just the first.
///
/// A FAT32 volume conventionally carries a second, identical FAT copy purely as a mirror — nothing in this
/// tree's *read* path ever consults copy 1, so a write that updated only copy 0 would pass every test that
/// reads its own writes back and would still leave a volume that silently disagrees with itself the moment
/// anything else (a real OS, `fsck`, another driver) trusts the copy this one skipped. This is the write-side
/// half of "two readers, one truth" from `fat_proofs.rs`: here it is two FAT COPIES, one truth, enforced by
/// writing the identical masked value to each `fat_start_sector() + copy * fat_size_32` in turn.
fn fat_set_all_copies(dev: &mut dyn BlockDevice, bpb: &Bpb, cluster: u32, value: u32) -> Result<(), FatError> {
    let bps = dev.sector_size() as u64;
    if bps == 0 {
        return Err(FatError::DeviceRead);
    }
    let byte_off = cluster as u64 * 4;
    let sector_in_fat = byte_off / bps;
    let local = (byte_off % bps) as usize;
    for copy in 0..bpb.num_fats as u64 {
        let fat_start = bpb.fat_start_sector() as u64 + copy * bpb.fat_size_32 as u64;
        let lba = fat_start.checked_add(sector_in_fat).ok_or(FatError::DeviceRead)?;
        let mut sector = read_run(&*dev, lba, 1).ok_or(FatError::DeviceRead)?;
        let entry = sector.get_mut(local..local + 4).ok_or(FatError::DeviceRead)?;
        let orig = u32::from_le_bytes([entry[0], entry[1], entry[2], entry[3]]);
        let updated = (orig & 0xF000_0000) | (value & 0x0FFF_FFFF);
        entry.copy_from_slice(&updated.to_le_bytes());
        if !dev.write_sector(lba, &sector) {
            return Err(FatError::DeviceRead);
        }
    }
    Ok(())
}

/// Find a short-name (8.3) entry by its packed 11-byte `name` in the root directory, walking the root's
/// cluster chain one cluster at a time — reading each root cluster through the block layer on demand.
/// A chain longer than [`fat_entry_count`] links has provably cycled and is refused.
fn find_in_root(dev: &dyn BlockDevice, bpb: &Bpb, name: &[u8; 11]) -> Result<DirEntry, FatError> {
    find_slot_in_root(dev, bpb, name).map(|slot| slot.entry)
}

/// A live root-directory entry AND the place it lives on the device: the sector holding its 32-byte
/// record and the record's byte offset inside that sector. [`replace_file`] needs the place, because the
/// whole of its commit is one rewrite of that one sector.
struct RootSlot {
    entry: DirEntry,
    lba: u64,
    off: usize,
}

/// [`find_in_root`]'s walk, keeping the location of the match. ONE walk, not two: `find_in_root` is now
/// this function with the location thrown away, so the reader that finds a file and the writer that
/// rewrites its entry cannot disagree about which record the name refers to.
///
/// The location is computed from the byte offset of the record inside the run [`read_run`] returned,
/// divided by the DEVICE's sector size — the unit that run was actually assembled in — so it is the
/// sector the bytes came from by construction, not by the assumption that the BPB and the device agree.
fn find_slot_in_root(dev: &dyn BlockDevice, bpb: &Bpb, name: &[u8; 11]) -> Result<RootSlot, FatError> {
    let spc = bpb.sectors_per_cluster as u64;
    let bps = dev.sector_size();
    let mut cluster = bpb.root_cluster;
    let mut steps = fat_entry_count(bpb);
    let mut cycle = CycleGuard::new(cluster);
    loop {
        // Same rule as the data walk: a directory cluster the FAT cannot describe is not a cluster.
        describable(bpb, cluster)?;
        let first = bpb.first_sector_of_cluster(cluster) as u64;
        let dir = read_run(dev, first, spc).ok_or(FatError::DeviceRead)?;
        for (idx, rec) in dir.chunks_exact(32).enumerate() {
            if rec[0] == 0x00 {
                return Err(FatError::NotFound); // end of directory — the name is not present
            }
            let de = match DirEntry::parse(rec) {
                Some(d) => d,
                None => continue,
            };
            if de.is_free() || de.is_lfn() {
                continue;
            }
            if &de.name == name {
                // `read_run` returned `Some`, so `bps` is non-zero and the division cannot trap.
                let byte = idx.checked_mul(32).ok_or(FatError::DeviceRead)?;
                let lba = first.checked_add((byte / bps) as u64).ok_or(FatError::DeviceRead)?;
                return Ok(RootSlot { entry: de, lba, off: byte % bps });
            }
        }
        match fat_next(dev, bpb, cluster)? {
            FatEntry::Next(n) => {
                steps = steps.checked_sub(1).ok_or(FatError::BadChain)?;
                cycle.step(n)?;
                cluster = n;
            }
            _ => return Err(FatError::NotFound), // directory ended without the name
        }
    }
}

/// Find the first free 32-byte directory slot in the root directory — either never-used (`0x00`, which
/// also ends the search since every slot after it is unused by construction) or deleted (`0xE5`, reusable).
/// Returns the slot's `(lba, offset_in_sector)`. [`FatError::NoFreeSlot`] if the root's whole cluster chain
/// is full of live entries — this function does not grow the root directory by allocating it another
/// cluster; see the note on [`write_file`].
fn find_free_slot_in_root(dev: &dyn BlockDevice, bpb: &Bpb) -> Result<(u64, usize), FatError> {
    let spc = bpb.sectors_per_cluster as u64;
    // ── WAS `bytes_per_sector / 32`, AND A STRANGER'S DISK COULD MAKE IT ZERO (2026-09-11, H3-SATA) ──
    // `Bpb::parse` refuses only a zero sector size, so a BPB claiming 1..31-byte sectors made that
    // quotient 0 and the `idx / entries_per_sector` below a divide-by-zero PANIC — measured, with an
    // empty file (which allocates nothing and so reaches this search first): `tests/hostile_sector_size.rs`
    // panicked at this line. The slot is now located from the record's byte offset in the run the DEVICE
    // returned, divided by the device's own sector size, which `read_run` has already proven non-zero by
    // returning at all — the same mapping `find_slot_in_root` uses, so both searches agree on where a
    // record lives.
    let bps = dev.sector_size();
    let mut cluster = bpb.root_cluster;
    let mut steps = fat_entry_count(bpb);
    let mut cycle = CycleGuard::new(cluster);
    loop {
        describable(bpb, cluster)?;
        let first = bpb.first_sector_of_cluster(cluster) as u64;
        let dir = read_run(dev, first, spc).ok_or(FatError::DeviceRead)?;
        for (idx, rec) in dir.chunks_exact(32).enumerate() {
            if rec[0] == 0x00 || rec[0] == 0xE5 {
                let byte = idx.checked_mul(32).ok_or(FatError::DeviceRead)?;
                let lba = first.checked_add((byte / bps) as u64).ok_or(FatError::DeviceRead)?;
                return Ok((lba, byte % bps));
            }
        }
        match fat_next(dev, bpb, cluster)? {
            FatEntry::Next(n) => {
                steps = steps.checked_sub(1).ok_or(FatError::BadChain)?;
                cycle.step(n)?;
                cluster = n;
            }
            _ => return Err(FatError::NoFreeSlot), // chain ended, every slot in it was live
        }
    }
}

/// Read a whole file from the FAT32 **root directory** of `dev` by its packed 8.3 `name_8_3`
/// (e.g. `b"HELLO   TXT"`), reading only the sectors the lookup and the file's cluster chain actually touch
/// — never the whole volume. This is the block-device-backed, sector-on-demand counterpart of
/// [`synthyrion_fs_fat::read_file`] (which requires the entire image in RAM).
///
/// # On a volume that carries a history ([`history`])
///
/// This function cannot verify a history (it has no digest), so on such a volume it never answers
/// `NotFound`: a missing name there may be a file the damaged directory forgot. It answers
/// [`FatError::HistoryUnverified`] instead; [`history::read_file`] makes the real decision. A file that IS
/// found reads exactly as before.
pub fn read_file(dev: &dyn BlockDevice, name_8_3: &[u8; 11]) -> Result<Vec<u8>, FatError> {
    match read_file_unguarded(dev, name_8_3) {
        Err(FatError::NotFound) if history::carried(dev) => Err(FatError::HistoryUnverified),
        other => other,
    }
}

/// [`read_file`] without the history gate: [`history::read_file`] consults the history itself.
pub(crate) fn read_file_unguarded(dev: &dyn BlockDevice, name_8_3: &[u8; 11]) -> Result<Vec<u8>, FatError> {
    // 1) Boot sector (LBA 0) -> BPB geometry.
    let boot = read_run(dev, 0, 1).ok_or(FatError::DeviceRead)?;
    let bpb = Bpb::parse(&boot).ok_or(FatError::BadBpb)?;
    if bpb.sectors_per_cluster == 0 {
        return Err(FatError::BadBpb);
    }
    let spc = bpb.sectors_per_cluster as u64;

    // 2) Locate the directory entry by walking the root chain.
    let entry = find_in_root(dev, &bpb, name_8_3)?;

    // 3) Follow the file's cluster chain, reading each data cluster's sectors on demand.
    let mut out = Vec::new();
    let mut cluster = entry.first_cluster;
    if cluster < 2 {
        return Ok(out); // zero-length file: no data cluster allocated
    }
    // AN OUTPUT BOUND, BESIDE THE STEP BOUND — the identical bound `synthyrion_fs_fat::read_file` carries,
    // derived the same way, because "two readers, one truth" is the property this pair exists to hold.
    //
    // `steps` stops the WALK; it does not stop the ALLOCATION, and those are two different claims. A
    // cyclic chain is refused correctly and spends the whole step budget growing `out` first —
    // measured on the sibling reader at HEAD, a 156,160-byte image drove 201,326,592 bytes of peak
    // allocation (1,289x) for a file whose directory entry declared 64 bytes. On bare metal that is a
    // dead machine from a mounted disk, with the correct error returned.
    //
    // The bound is the two facts already in hand: the size the directory entry declares (`truncate`
    // below discards the rest anyway, and it keeps the PREFIX, so the returned bytes are unchanged)
    // and the device's own capacity — a file cannot hold more bytes than the volume it lives on.
    let volume_bytes = (dev.sector_count()).saturating_mul(dev.sector_size() as u64);
    let cap = (entry.size as u64).min(volume_bytes) as usize;
    let mut steps = fat_entry_count(&bpb);
    let mut cycle = CycleGuard::new(cluster);
    loop {
        // Validate the cluster BEFORE reading it. A cluster the FAT cannot describe is not a cluster
        // of this volume, and finding that out only after the read gave the wrong answer twice: it
        // spent a device transfer on bytes that were going to be discarded, and — when the cluster
        // was also past the end of the device — it reported `DeviceRead`, blaming healthy hardware
        // for a malformed image. The error a caller acts on must name what is actually wrong.
        describable(&bpb, cluster)?;
        let first = bpb.first_sector_of_cluster(cluster) as u64;
        // The device read still happens every step — this bounds what is KEPT, never what is checked.
        // Skipping it would turn a `DeviceRead` on a malformed image into a silent success.
        let chunk = read_run(dev, first, spc).ok_or(FatError::DeviceRead)?;
        if out.len() < cap {
            out.extend_from_slice(&chunk);
        }
        match fat_next(dev, &bpb, cluster)? {
            FatEntry::Next(n) => {
                steps = steps.checked_sub(1).ok_or(FatError::BadChain)?;
                cycle.step(n)?;
                cluster = n;
            }
            FatEntry::EndOfChain => break,
            FatEntry::Free | FatEntry::Bad | FatEntry::Reserved => return Err(FatError::BadChain),
        }
    }
    out.truncate(entry.size as usize);
    Ok(out)
}

/// **List the live entries of the FAT32 root directory** — the operation this crate could not perform.
///
/// # Why this did not exist, and why its absence was load-bearing
///
/// [`read_file`] requires the caller to already KNOW the name it wants. That is fine for a boot scene
/// with a compiled-in name and useless for a person: "what is installed on this machine?" had no answer
/// anywhere in this estate, and a system where an operator cannot enumerate what is on a volume is one
/// where they cannot reason about why something was refused, or notice a file they did not put there.
/// `boot_legacy/kernel_legacy/src/main.rs`'s `cmd_ls` walks a root directory by hand over PIO ATA — a
/// second, read-only, `BlockDevice`-blind implementation of exactly this, which is what a missing
/// primitive looks like from the outside.
///
/// Walks the root's cluster chain the same way [`find_in_root`] does, through the same bounded
/// [`fat_next`] (a chain longer than [`fat_entry_count`] links has provably cycled and is refused as
/// [`FatError::BadChain`]) and the same on-demand [`read_run`]. Long-file-name fragments, the volume
/// label, deleted slots and never-used slots are all skipped; `0x00` ends the directory, because every
/// slot after a never-used one is unused by construction.
///
/// **The output is bounded by the directory, not by the caller's patience.** `entries` cannot exceed
/// the number of 32-byte records in the root's cluster chain, and the chain walk is already bounded, so
/// a malformed volume cannot make this allocate without limit — the hazard [`read_file`] documents at
/// length for its own output, answered here the same way rather than left as an exercise.
pub fn list_dir(dev: &dyn BlockDevice) -> Result<Vec<DirEntry>, FatError> {
    let boot = read_run(dev, 0, 1).ok_or(FatError::DeviceRead)?;
    let bpb = Bpb::parse(&boot).ok_or(FatError::BadBpb)?;
    if bpb.sectors_per_cluster == 0 {
        return Err(FatError::BadBpb);
    }
    let spc = bpb.sectors_per_cluster as u64;
    let mut out: Vec<DirEntry> = Vec::new();
    let mut cluster = bpb.root_cluster;
    let mut steps = fat_entry_count(&bpb);
    let mut cycle = CycleGuard::new(cluster);
    loop {
        describable(&bpb, cluster)?;
        let first = bpb.first_sector_of_cluster(cluster) as u64;
        let dir = read_run(dev, first, spc).ok_or(FatError::DeviceRead)?;
        for rec in dir.chunks_exact(32) {
            if rec[0] == 0x00 {
                return Ok(out); // never-used slot: the directory ends here
            }
            let Some(de) = DirEntry::parse(rec) else { continue };
            // `is_free` covers the 0xE5 deleted marker; `is_lfn` covers long-name fragments, whose
            // bytes are NOT a name and would otherwise be listed as garbage 8.3 entries. The volume
            // label (ATTR_VOLUME_ID, 0x08) is not a file and is skipped for the same reason `cmd_ls`
            // skips it: an operator asking what is installed is not asking what the disk is called.
            if de.is_free() || de.is_lfn() || de.attr & 0x08 != 0 {
                continue;
            }
            out.push(de);
        }
        match fat_next(dev, &bpb, cluster)? {
            FatEntry::Next(n) => {
                steps = steps.checked_sub(1).ok_or(FatError::BadChain)?;
                cycle.step(n)?;
                cluster = n;
            }
            FatEntry::EndOfChain => return Ok(out),
            FatEntry::Free | FatEntry::Bad | FatEntry::Reserved => return Err(FatError::BadChain),
        }
    }
}

/// How many clusters `len` bytes occupy. Zero bytes occupy ZERO clusters: an empty file has no chain
/// at all (first cluster 0), which is what [`read_file`] reads back and what every FAT writer records.
fn clusters_for(len: usize, cluster_bytes: usize) -> u64 {
    if len == 0 || cluster_bytes == 0 {
        0
    } else {
        len.div_ceil(cluster_bytes) as u64
    }
}

/// One past the highest cluster number this volume, on this device, can use: the LOWER of the FAT's
/// structural capacity, the device's sectors, and the volume's own declared size. The reason for each
/// bound is written out in [`allocate_free_clusters`], where it was measured. `spc` must be non-zero.
fn cluster_ceiling(dev: &dyn BlockDevice, bpb: &Bpb, spc: u64) -> u64 {
    if spc == 0 {
        return 0;
    }
    let first_data_sector = bpb.first_data_sector() as u64;
    let dev_sectors = dev.sector_count();
    let addressable_clusters =
        if dev_sectors > first_data_sector { (dev_sectors - first_data_sector) / spc } else { 0 };
    let device_cluster_ceiling = 2u64.saturating_add(addressable_clusters); // candidates must be < this
    let volume_sectors = bpb.total_sectors_32 as u64;
    let volume_clusters =
        if volume_sectors > first_data_sector { (volume_sectors - first_data_sector) / spc } else { 0 };
    let volume_cluster_ceiling = 2u64.saturating_add(volume_clusters);
    fat_entry_count(bpb).min(device_cluster_ceiling).min(volume_cluster_ceiling)
}

/// Choose `needed` FREE clusters, lowest-numbered first, WITHOUT WRITING ANYTHING -- the caller writes
/// the data and lays the chain. Shared by [`write_file`] and [`replace_file`] so the three bounds below
/// exist exactly once.
///
/// MOVED VERBATIM out of `write_file`, 2026-09-11 (lane H3-SATA), comment and all: a second writer
/// needed the same allocator, and a second copy of these bounds is precisely the drift the comment
/// below records this crate paying for once already. [`FatError::NoSpace`] if they run out first.
fn allocate_free_clusters(dev: &dyn BlockDevice, bpb: &Bpb, needed: u64) -> Result<Vec<u32>, FatError> {
    let spc = bpb.sectors_per_cluster as u64;
    if spc == 0 {
        return Err(FatError::BadBpb); // divided by below; `Bpb::parse` refuses 0 today, this does not rely on it
    }
    //
    // The bound is the LOWER of two, deliberately: `fat_entry_count` is the FAT's structural capacity
    // (a whole number of sectors, so it is usually padded past the volume's real cluster count), while
    // `device_cluster_ceiling` is how many clusters the DEVICE actually has sectors for. An entry inside
    // the padding reads back `FatEntry::Free` — it is zero-initialized bytes like any other free entry —
    // but its "sectors" run off the end of the device, so accepting it here would let `write_run` below
    // fail with `DeviceRead` on a volume that plainly has no room, rather than this function saying so
    // up front, before any byte is written. `describable`'s own upper bound is the FAT-only one for the
    // same reason `read_file`'s walk uses it: reads FAIL CLOSED on an out-of-range sector anyway, so the
    // extra bound there would only change which error came back. Allocation is different — it must not
    // ever pick a "free" cluster that write_run cannot subsequently reach.
    // The first two bounds and the third are computed together in [`cluster_ceiling`] (moved there
    // 2026-09-13 so [`reclaim_orphans`] reads the SAME ceiling rather than a second copy of it).
    // ── THE THIRD BOUND, AND IT IS THE ONLY ONE THAT IS ABOUT THE VOLUME (2026-09-08, lane
    // OS-FOUNDATION). The two bounds above are the FAT's structural capacity and the DEVICE's, and a
    // volume is neither of those things. `total_sectors_32` is the volume's own declaration of how big
    // it is, so `(total_sectors_32 - first_data_sector) / spc` is how many data clusters it actually
    // HAS -- which is the number every other FAT implementation on earth computes when it reads this
    // disk.
    //
    // WHY IT WAS MISSING FOR SO LONG, AND WHY NO TEST CAUGHT IT: every `BlockDevice` in this crate's
    // test suite is a `RamDisk` built from `fat32_blank_image`, i.e. a device whose sector count is
    // EXACTLY the volume's. On such a device `device_cluster_ceiling == volume_cluster_ceiling`, so the
    // device bound silently did the volume bound's job and every test passed. **The check's subject was
    // the device, and the tests supplied a device that made the two indistinguishable.**
    //
    // MEASURED ON REAL (EMULATED) HARDWARE, 2026-09-08. A 1 MiB SATA disk carrying a volume formatted
    // with 8 data clusters (4,096 bytes): the kernel wrote a 4,627-byte ML-DSA-87 signature into it and
    // `write_file` returned `Ok(())`. `fat_entry_count` is 128 there -- one 512-byte FAT sector holds
    // 128 entries regardless of how few clusters the volume declares -- and the padding entries read
    // back as `FatEntry::Free` because they are zeroed bytes like any other free entry. The device is a
    // whole megabyte, so `device_cluster_ceiling` was ~2,046 and stopped nothing. Ten clusters were
    // allocated OUTSIDE the volume's declared data area; the writes succeeded (they are inside the
    // DISK), the directory entry claimed 4,627 bytes, and this crate's own `read_file` would have
    // followed the very chain it had just laid down and agreed. Only an outside reader disagreed:
    // 7-Zip listed the file at 4,627 bytes, reported `Free Space = 0`, and extracted ZERO bytes.
    //
    // That is the shape this estate keeps finding -- a bound enforced by the environment rather than by
    // the code -- and it is why the QEMU harness asks 7-Zip instead of asking the guest.
    let total = cluster_ceiling(dev, bpb, spc);
    let mut allocated: Vec<u32> = Vec::new();
    let mut candidate: u32 = 2;
    while (allocated.len() as u64) < needed {
        if candidate as u64 >= total {
            return Err(FatError::NoSpace);
        }
        // FREE IN EVERY COPY, not in copy 0 (2026-09-13, lane KERNEL5): with copy 0 zeroed, copy 0 calls every
        // live cluster free, and taking one would overwrite a file copy 1 still reaches.
        if fat_copies::free_in_every_copy(dev, bpb, candidate)? {
            allocated.push(candidate);
        }
        candidate = candidate.checked_add(1).ok_or(FatError::NoSpace)?;
    }
    Ok(allocated)
}

/// Write `content` as a new file `name_8_3` into the FAT32 **root directory** of `dev` — the missing join
/// this crate exists to close: [`read_file`] above can already fetch sectors a real driver actually needs,
/// but nothing put a file ONTO a disk this reader could then find again after a reboot. This is that write.
///
/// Three on-disk structures change, in this order, and each is load-bearing for what comes after it:
///
/// 1. **Allocate.** Scan the FAT (via [`fat_next`], the same reader `read_file`'s chain walk uses) from
///    cluster 2 upward for `content.len().div_ceil(cluster_bytes)` clusters reporting [`FatEntry::Free`].
///    [`FatError::NoSpace`] if the volume's FAT runs out first.
/// 2. **Write the data**, one [`write_run`] per allocated cluster.
/// 3. **Chain the FAT**, cluster *n* -> cluster *n+1*, last -> end-of-chain — via [`fat_set_all_copies`],
///    which is the one property this function exists to prove: every copy the volume declares
///    (`bpb.num_fats`) gets the identical update, not just the first. A volume with a second FAT copy that
///    silently diverges from the first is corrupt in a way nothing here would notice again until something
///    else — a real OS, `fsck`, another driver — trusts the copy this write skipped.
/// 4. **Write the directory entry** into the first free (`0x00`/`0xE5`) slot [`find_free_slot_in_root`]
///    finds, LAST — so a crash or a failed step before this point leaves the volume exactly as it was
///    (the newly-touched clusters are unreachable garbage, not a half-linked file) rather than a directory
///    entry pointing at a chain that was never finished.
///
/// Refuses [`FatError::AlreadyExists`] if `name_8_3` already names a live root entry, and
/// [`FatError::NoFreeSlot`] if the root directory's existing cluster chain has no free slot — this
/// function does not grow the root directory by allocating it another cluster; a root that started with
/// enough capacity (as [`fat32_blank_image`] and every real formatter's default root size do) never hits
/// this in practice, and a fixed-capacity root refusing gracefully rather than silently overflowing is the
/// correct behavior for the capacity it does have.
///
/// Refuses [`FatError::HistoryUnverified`], writing nothing, on a volume that carries a history: a create
/// that skipped the history would leave a file nothing records. Use [`history::write_file`].
pub fn write_file(dev: &mut dyn BlockDevice, name_8_3: &[u8; 11], content: &[u8]) -> Result<(), FatError> {
    if history::carried(&*dev) {
        return Err(FatError::HistoryUnverified);
    }
    write_file_unguarded(dev, name_8_3, content)
}

/// [`write_file`] without the history gate.
pub(crate) fn write_file_unguarded(dev: &mut dyn BlockDevice, name_8_3: &[u8; 11], content: &[u8]) -> Result<(), FatError> {
    let boot = read_run(&*dev, 0, 1).ok_or(FatError::DeviceRead)?;
    let bpb = Bpb::parse(&boot).ok_or(FatError::BadBpb)?;
    if bpb.sectors_per_cluster == 0 || bpb.num_fats == 0 {
        return Err(FatError::BadBpb);
    }
    let spc = bpb.sectors_per_cluster as u64;
    let cluster_bytes = (spc as usize)
        .checked_mul(bpb.bytes_per_sector as usize)
        .filter(|&n| n > 0)
        .ok_or(FatError::BadBpb)?;

    // A live entry of this name already exists — refuse rather than shadow it silently.
    match find_in_root(&*dev, &bpb, name_8_3) {
        Ok(_) => return Err(FatError::AlreadyExists),
        Err(FatError::NotFound) => {}
        Err(e) => return Err(e),
    }

    // The directory entry records the size in 32 bits; a longer content would be written TRUNCATED and
    // reported as success. (2026-09-11, lane H3-SATA, added with `replace_file`, which checks the same.)
    if u32::try_from(content.len()).is_err() {
        return Err(FatError::NoSpace);
    }

    // 1) Allocate -- `allocate_free_clusters` carries the three bounds and the reason for each.
    let allocated = allocate_free_clusters(&*dev, &bpb, clusters_for(content.len(), cluster_bytes))?;

    // 2) Write the content into the allocated clusters, in chain order.
    for (i, &cluster) in allocated.iter().enumerate() {
        let first = bpb.first_sector_of_cluster(cluster) as u64;
        let start = i * cluster_bytes;
        let end = (start + cluster_bytes).min(content.len());
        let mut buf = alloc::vec![0u8; cluster_bytes];
        buf[..end - start].copy_from_slice(&content[start..end]);
        write_run(dev, first, spc, &buf).ok_or(FatError::DeviceRead)?;
    }

    // 3) Chain the FAT — every copy, cluster[i] -> cluster[i+1], last -> EndOfChain.
    for (i, &cluster) in allocated.iter().enumerate() {
        let value = allocated.get(i + 1).copied().unwrap_or(0x0FFF_FFFF);
        fat_set_all_copies(dev, &bpb, cluster, value)?;
    }

    // 4) Write the directory entry last, once the chain it points at is real.
    let (lba, off) = find_free_slot_in_root(&*dev, &bpb)?;
    let mut sector = read_run(&*dev, lba, 1).ok_or(FatError::DeviceRead)?;
    let entry = sector.get_mut(off..off + 32).ok_or(FatError::DeviceRead)?;
    entry.fill(0);
    entry[0..11].copy_from_slice(name_8_3);
    entry[0x0B] = synthyrion_fs_fat::ATTR_ARCHIVE;
    let first_cluster = allocated.first().copied().unwrap_or(0);
    entry[0x14..0x16].copy_from_slice(&((first_cluster >> 16) as u16).to_le_bytes());
    entry[0x1A..0x1C].copy_from_slice(&((first_cluster & 0xFFFF) as u16).to_le_bytes());
    entry[0x1C..0x20].copy_from_slice(&(content.len() as u32).to_le_bytes());
    if !dev.write_sector(lba, &sector) {
        return Err(FatError::DeviceRead);
    }
    if !dev.flush() {
        return Err(FatError::DeviceRead);
    }
    Ok(())
}

/// What a COMMITTED [`replace_file`] did with the cluster chain the file used to have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReplaceReport {
    /// Clusters of the old chain returned to the free pool — every FAT copy updated, then flushed.
    pub freed: u32,
    /// Clusters of the old chain that could NOT be returned. Non-zero means the replace COMMITTED (the
    /// file reads back as the new content) and the device then refused a FAT write or the final flush,
    /// so those clusters are unreachable but still marked in use: SPACE lost, never DATA. It is reported
    /// here rather than turned into an `Err` on purpose — an `Err` from [`replace_file`] tells the caller
    /// the old content may still be what is on the disk, and after the commit that is false.
    pub leaked: u32,
}

/// The clusters of `entry`'s chain, in order, walked and validated IN FULL — the same bounds
/// [`read_file`]'s walk applies ([`describable`] before every step, at most [`fat_entry_count`] links, a
/// free/bad/reserved link is [`FatError::BadChain`]). A zero-length file (first cluster below 2) has no
/// chain, exactly as `read_file` reads it: two readers, one truth.
fn chain_of(dev: &dyn BlockDevice, bpb: &Bpb, entry: &DirEntry) -> Result<Vec<u32>, FatError> {
    let mut out = Vec::new();
    let mut cluster = entry.first_cluster;
    if cluster < 2 {
        return Ok(out);
    }
    let mut steps = fat_entry_count(bpb);
    let mut cycle = CycleGuard::new(cluster);
    loop {
        describable(bpb, cluster)?;
        out.push(cluster);
        match fat_next(dev, bpb, cluster)? {
            FatEntry::Next(n) => {
                steps = steps.checked_sub(1).ok_or(FatError::BadChain)?;
                cycle.step(n)?;
                cluster = n;
            }
            FatEntry::EndOfChain => return Ok(out),
            FatEntry::Free | FatEntry::Bad | FatEntry::Reserved => return Err(FatError::BadChain),
        }
    }
}

/// Refuse [`FatError::BadChain`] if any OTHER live root entry's chain shares a cluster with `old`.
///
/// Why this is not paranoia: [`replace_file`] ends by FREEING the old chain. On a volume a stranger
/// wrote, two directory entries can point into one chain (a cross-link), and freeing "our" clusters
/// would then free clusters another file still reads — silent corruption of a file this call never
/// named, delivered the next time anything allocates. `write_file` never frees, so it never needed this;
/// the first function in this crate that returns clusters to the pool is the first that must ask whose
/// they are. The scan is bounded: the root walk is bounded, and every chain it follows is [`chain_of`].
fn refuse_cross_links(dev: &dyn BlockDevice, bpb: &Bpb, own: &RootSlot, old: &[u32]) -> Result<(), FatError> {
    if old.is_empty() {
        return Ok(());
    }
    let spc = bpb.sectors_per_cluster as u64;
    let mut cluster = bpb.root_cluster;
    let mut steps = fat_entry_count(bpb);
    let mut cycle = CycleGuard::new(cluster);
    loop {
        describable(bpb, cluster)?;
        let first = bpb.first_sector_of_cluster(cluster) as u64;
        let dir = read_run(dev, first, spc).ok_or(FatError::DeviceRead)?;
        for rec in dir.chunks_exact(32) {
            if rec[0] == 0x00 {
                return Ok(());
            }
            let de = match DirEntry::parse(rec) {
                Some(d) => d,
                None => continue,
            };
            if de.is_free() || de.is_lfn() || de.name == own.entry.name {
                continue;
            }
            let theirs = chain_of(dev, bpb, &de)?;
            if theirs.iter().any(|c| old.contains(c)) {
                return Err(FatError::BadChain);
            }
        }
        match fat_next(dev, bpb, cluster)? {
            FatEntry::Next(n) => {
                steps = steps.checked_sub(1).ok_or(FatError::BadChain)?;
                cycle.step(n)?;
                cluster = n;
            }
            _ => return Ok(()),
        }
    }
}

/// **Replace the content of an EXISTING file — the operation that makes this a writable filesystem
/// rather than a write-once one.**
///
/// # The gap this closes, measured 2026-09-11 (lane H3-SATA)
///
/// This crate could create a file ([`write_file`]) and read it ([`read_file`]). It could not change one:
/// `write_file` refuses [`FatError::AlreadyExists`], and there was no replace and no delete anywhere in
/// it. Every persistence scene the kernel has — T29's `PERSIST.TXT`, T37's `IDENTITY.KEY`, T32's app —
/// wrote its file ONCE and could only ever read it again. T37's own commit says the A/B write it needed
/// "IS NOT BUILT". So "a writable filesystem that survives reboot" did not exist: a file survived, and
/// nothing a later boot learned could ever be recorded.
///
/// # How it stays crash-consistent — the only property that matters for a replace
///
/// The directory entry is the ONE thing that says which chain is the file. Everything before the commit
/// builds a complete second copy nothing can reach; the commit repoints the entry in a single sector
/// write; everything after it only returns space. So after a power cut at ANY point the file reads back
/// as either its old content or its new content, in full — never a mixture, never garbage.
///
/// 1. **Validate everything first.** Find the live entry and where it sits; walk the old chain in full
///    ([`chain_of`]); refuse if another entry is cross-linked into it ([`refuse_cross_links`]); allocate
///    the new clusters ([`allocate_free_clusters`] — the old chain is in use, so it cannot be handed
///    back). A refusal at any of these writes NOTHING.
/// 2. **Build the new copy.** Data into the fresh clusters, then their chain into every FAT copy.
/// 3. **FLUSH — the barrier.** A device with a write cache may persist writes in any order. Without this
///    flush, a cut could leave the commit sector on the media and the data it points at still in the
///    cache: a directory entry naming garbage. `tests/replace_file_atomic.rs` models exactly that
///    reordering and convicts a replace that skips this.
/// 4. **COMMIT** — rewrite the entry's first cluster and size in its one sector, then flush. The name in
///    the slot is re-checked immediately before the write.
/// 5. **Reclaim** — the old chain's clusters are freed in every FAT copy and flushed. A failure here
///    loses space, not data, and is reported in [`ReplaceReport::leaked`], not as an `Err`.
///
/// # What `Err` means — read this before relying on it
///
/// `Err` means the replace is NOT KNOWN to have committed. If the failure was the commit's own flush,
/// the device may already hold the new entry, so after `Err` the file is the old content OR the new
/// content — still never anything else. `Ok` means committed and flushed.
///
/// # Limits, stated rather than implied
///
/// * **Sector-write atomicity is ASSUMED.** A commit torn inside one 512-byte sector is below what this
///   code can defend; every real ATA/AHCI device is specified to write a sector whole or not at all.
/// * **Root directory only**, like every function in this crate.
/// * **Space leaked by a crash is not reclaimed** — there is no fsck here. A cut between the new chain
///   being laid down and the commit leaves those clusters marked used and unreachable, as `write_file`
///   already does on the same kind of failure. A best-effort release is attempted when the failure is
///   seen rather than a cut.
/// * **Integrity of the CONTENT is the caller's.** This makes the switch atomic; it does not prove the
///   bytes are the ones someone meant to write. The kernel's T42 scene seals its record with SHA-512 for
///   exactly that reason.
///
/// Refuses [`FatError::HistoryUnverified`], writing nothing, on a volume that carries a history. Use
/// [`history::replace_file`], which also refuses a volume whose directory lost entries.
pub fn replace_file(dev: &mut dyn BlockDevice, name_8_3: &[u8; 11], content: &[u8]) -> Result<ReplaceReport, FatError> {
    if history::carried(&*dev) {
        return Err(FatError::HistoryUnverified);
    }
    replace_file_unguarded(dev, name_8_3, content)
}

/// [`replace_file`] without the history gate.
pub(crate) fn replace_file_unguarded(dev: &mut dyn BlockDevice, name_8_3: &[u8; 11], content: &[u8]) -> Result<ReplaceReport, FatError> {
    let boot = read_run(&*dev, 0, 1).ok_or(FatError::DeviceRead)?;
    let bpb = Bpb::parse(&boot).ok_or(FatError::BadBpb)?;
    // The commit is "one sector write" only if a BPB sector IS a device sector. A volume that disagrees
    // with its device about that is refused rather than committed across two writes.
    if bpb.sectors_per_cluster == 0 || bpb.num_fats == 0 || bpb.bytes_per_sector as usize != dev.sector_size() {
        return Err(FatError::BadBpb);
    }
    let spc = bpb.sectors_per_cluster as u64;
    let cluster_bytes = (spc as usize)
        .checked_mul(bpb.bytes_per_sector as usize)
        .filter(|&n| n > 0)
        .ok_or(FatError::BadBpb)?;
    // The directory entry records the size in 32 bits. Anything longer would be committed TRUNCATED.
    let size = u32::try_from(content.len()).map_err(|_| FatError::NoSpace)?;

    // 1) Validate everything before the first write.
    let slot = find_slot_in_root(&*dev, &bpb, name_8_3)?;
    let old = chain_of(&*dev, &bpb, &slot.entry)?;
    refuse_cross_links(&*dev, &bpb, &slot, &old)?;
    let fresh = allocate_free_clusters(&*dev, &bpb, clusters_for(content.len(), cluster_bytes))?;

    // 2) The new copy: data first, then its chain in every FAT copy. Nothing reachable has changed.
    let built = (|| -> Result<(), FatError> {
        for (i, &cluster) in fresh.iter().enumerate() {
            let first = bpb.first_sector_of_cluster(cluster) as u64;
            let start = i * cluster_bytes;
            let end = (start + cluster_bytes).min(content.len());
            let mut buf = vec![0u8; cluster_bytes];
            buf[..end - start].copy_from_slice(&content[start..end]);
            write_run(dev, first, spc, &buf).ok_or(FatError::DeviceRead)?;
        }
        for (i, &cluster) in fresh.iter().enumerate() {
            let value = fresh.get(i + 1).copied().unwrap_or(0x0FFF_FFFF);
            fat_set_all_copies(dev, &bpb, cluster, value)?;
        }
        // 3) THE BARRIER. See the doc: without it a write cache may persist the commit before this.
        if !dev.flush() {
            return Err(FatError::DeviceRead);
        }
        Ok(())
    })();
    if let Err(e) = built {
        // Best effort, and only best effort: the device just refused a write, so these may fail too.
        // Their failure changes nothing reachable — the entry still names the old chain.
        for &cluster in &fresh {
            let _ = fat_set_all_copies(dev, &bpb, cluster, 0);
        }
        let _ = dev.flush();
        return Err(e);
    }

    // 4) COMMIT — one sector.
    let mut sector = read_run(&*dev, slot.lba, 1).ok_or(FatError::DeviceRead)?;
    let entry = sector.get_mut(slot.off..slot.off + 32).ok_or(FatError::DeviceRead)?;
    if entry[0..11] != name_8_3[..] {
        // Unreachable from a single caller — nothing ran between the walk and here that writes the
        // directory — and checked anyway, because committing into a slot that no longer names this
        // file would overwrite someone else's entry.
        return Err(FatError::NotFound);
    }
    let first_cluster = fresh.first().copied().unwrap_or(0);
    entry[0x14..0x16].copy_from_slice(&((first_cluster >> 16) as u16).to_le_bytes());
    entry[0x1A..0x1C].copy_from_slice(&((first_cluster & 0xFFFF) as u16).to_le_bytes());
    entry[0x1C..0x20].copy_from_slice(&size.to_le_bytes());
    if !dev.write_sector(slot.lba, &sector) || !dev.flush() {
        return Err(FatError::DeviceRead);
    }

    // 5) Reclaim. Committed from here on, so nothing below may return `Err`.
    let mut report = ReplaceReport { freed: 0, leaked: 0 };
    for &cluster in &old {
        match fat_set_all_copies(dev, &bpb, cluster, 0) {
            Ok(()) => report.freed += 1,
            Err(_) => report.leaked += 1,
        }
    }
    if report.freed > 0 && !dev.flush() {
        report.leaked += report.freed;
        report.freed = 0;
    }
    Ok(report)
}

/// Orphan reclaim, and the FAT-copy repair it runs. Moved to its own file 2026-09-13 (lane KERNEL5), verbatim.
mod reclaim;
pub(crate) use reclaim::reclaim_orphans_unguarded;
pub use reclaim::{reclaim_orphans, ReclaimError, ReclaimReport, RECLAIM_MAX_CLUSTERS};

/// Read `name_8_3` off `dev` and land it in `vfs` at `path` (the parent directory must already exist). The
/// bytes written are returned so the caller can prove the round-trip. This is the FAT-volume → VFS bridge:
/// after it succeeds, `vfs.read(path)` yields the file's on-disk contents.
pub fn mount_file(
    dev: &dyn BlockDevice,
    name_8_3: &[u8; 11],
    vfs: &mut Vfs,
    path: &str,
) -> Result<Vec<u8>, MountError> {
    let bytes = read_file(dev, name_8_3).map_err(MountError::Fat)?;
    vfs.create(path).map_err(MountError::Vfs)?;
    vfs.write(path, &bytes).map_err(MountError::Vfs)?;
    Ok(bytes)
}

/// FAT32 volume images for bring-up and tests. Moved to their own file 2026-09-13 (lane KERNEL5), verbatim.
mod images;
pub use images::{fat32_blank_image, fat32_demo_image};

#[cfg(test)]
mod tests;
