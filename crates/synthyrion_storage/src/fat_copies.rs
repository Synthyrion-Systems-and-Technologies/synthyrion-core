// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Every FAT copy a volume declares is READ, not only written.**
//!
//! # The defect this closes, measured 2026-09-13 (lane KERNEL5)
//!
//! [`crate::write_file`], [`crate::replace_file`] and [`crate::reclaim_orphans`] have always written every FAT
//! copy (`fat_set_all_copies`). Every READER consulted copy 0 alone. `tests/torn_sector.rs` measured what that
//! buys: with FAT copy 0's sector zeroed or unreadable, 16 of 32 settled media lost EVERY file on the volume
//! -- `PERSIST.TXT` and `IDENTITY.KEY` stopped reading although copy 1 still held every chain intact. The
//! mirror was write-side redundancy only. And with copy 1 unreadable, the record still read but the boot
//! after could never commit again (8 of 32 "stuck"), because reclaim refused a copy it could not read.
//!
//! # The rule, per entry -- and why per entry rather than per sector
//!
//! FAT carries no per-sector checksum, so "copy 0 is damaged" cannot be decided about a sector. It CAN be
//! decided about one entry a reader is following, because a live chain has exactly one legal shape: every
//! entry on it is end-of-chain or a link to a cluster the table can describe. So, for the entry of `cluster`:
//!
//! * every readable copy that holds a VALID LINK holds the SAME one -> that link. A copy whose sector did
//!   not read, or whose entry is not a valid link (free, bad, reserved, out of range -- what a zeroed or
//!   garbled sector reads as), is outvoted by any copy that holds one;
//! * two readable copies holding DIFFERENT valid links -> [`FatError::FatCopiesDisagree`]. Nothing here can
//!   tell which chain is the file, so nothing guesses;
//! * no copy holds a valid link -> the first readable copy's entry, exactly as before, so a genuinely ended
//!   or broken chain is reported by the callers' existing rules;
//! * no copy reads at all -> [`FatError::DeviceRead`].
//!
//! Why taking the one valid link is not a guess: no crash-consistent state of this crate's writers leaves a
//! LIVE chain's entry valid in one copy and not in the other. New chains are laid in every copy and flushed
//! before the one-sector commit makes them live; old chains are freed only after it. A live entry that is a
//! link in one copy and free in another is therefore damage to the copy that says free. The content is still
//! checked above this layer (T42's SHA-512 record, T37's sealed seed), so a wrong link still cannot be read as
//! a right record.
//!
//! **Allocation is the opposite question** and gets the opposite rule: a cluster is free only if EVERY copy
//! says so. With copy 0 zeroed, copy 0 calls every live cluster free; taking one would overwrite a file
//! another copy still reaches.
//!
//! # Repair -- stated policy
//!
//! [`repair_live_entries`] runs inside `reclaim_orphans`, only after that function has walked every live
//! chain in full through the rule above (a disagreement refuses before this runs). It rewrites a FAT sector
//! in a copy only when that copy's sector did not read, or when one of its REACHABLE or reserved entries
//! differs from what every reader already resolves. The value written for a reachable entry is that
//! resolution, so the repair cannot change what any file reads. Unreachable entries are copied from the
//! first readable copy (a bad-cluster mark present in ANY copy is kept); the orphan pass after it frees what
//! nothing reaches, in every copy. Differences confined to unreachable entries -- the normal leftover of a
//! power cut between two copies' writes -- are left to that orphan pass, as before.

use alloc::vec::Vec;

use synthyrion_fs_fat::{next_cluster, Bpb, FatEntry};

use crate::{cluster_ceiling, describable, read_run, BlockDevice, FatError};

/// FAT32's bad-cluster mark, masked.
const BAD: u32 = 0x0FFF_FFF7;
/// The end-of-chain value this crate writes.
const EOC: u32 = 0x0FFF_FFFF;

/// Every copy the BPB declares. A BPB declaring zero copies is read as its one table at `fat_start_sector`,
/// as it always was; every writer refuses such a volume.
fn copies(bpb: &Bpb) -> u64 {
    (bpb.num_fats as u64).max(1)
}

/// The LBA of sector `index` of FAT copy `copy`.
fn copy_sector_lba(bpb: &Bpb, copy: u64, index: u64) -> Option<u64> {
    copy.checked_mul(bpb.fat_size_32 as u64)?.checked_add(bpb.fat_start_sector() as u64)?.checked_add(index)
}

/// Copy `copy`'s entry for `cluster`; `Ok(None)` when that copy's sector does not read.
fn entry_in_copy(dev: &dyn BlockDevice, bpb: &Bpb, copy: u64, cluster: u32) -> Result<Option<FatEntry>, FatError> {
    let bps = dev.sector_size() as u64;
    if bps == 0 {
        return Err(FatError::DeviceRead);
    }
    let byte_off = cluster as u64 * 4;
    let lba = copy_sector_lba(bpb, copy, byte_off / bps).ok_or(FatError::DeviceRead)?;
    let Some(sector) = read_run(dev, lba, 1) else {
        return Ok(None);
    };
    let local = ((byte_off % bps) / 4) as u32;
    next_cluster(&sector, local).map(Some).ok_or(FatError::BadChain)
}

/// End-of-chain, or a link to a cluster the table can describe: the only legal entries of a live chain.
fn is_link(bpb: &Bpb, e: FatEntry) -> bool {
    match e {
        FatEntry::EndOfChain => true,
        FatEntry::Next(n) => describable(bpb, n).is_ok(),
        FatEntry::Free | FatEntry::Bad | FatEntry::Reserved => false,
    }
}

/// The entry for `cluster` as every chain walk in this crate reads it -- the module doc's rule.
///
/// PRECONDITION (unchanged from the single-copy reader): `cluster` has passed [`describable`].
pub(crate) fn next(dev: &dyn BlockDevice, bpb: &Bpb, cluster: u32) -> Result<FatEntry, FatError> {
    let mut first: Option<FatEntry> = None;
    let mut link: Option<FatEntry> = None;
    for copy in 0..copies(bpb) {
        let Some(e) = entry_in_copy(dev, bpb, copy, cluster)? else { continue };
        if first.is_none() {
            first = Some(e);
        }
        if is_link(bpb, e) {
            match link {
                None => link = Some(e),
                Some(l) if l == e => {}
                Some(_) => return Err(FatError::FatCopiesDisagree),
            }
        }
    }
    link.or(first).ok_or(FatError::DeviceRead)
}

/// `true` only if EVERY copy reads and marks `cluster` free. A copy that does not read is
/// [`FatError::DeviceRead`]: the allocation's own chain writes would fail on it anyway.
pub(crate) fn free_in_every_copy(dev: &dyn BlockDevice, bpb: &Bpb, cluster: u32) -> Result<bool, FatError> {
    for copy in 0..copies(bpb) {
        match entry_in_copy(dev, bpb, copy, cluster)? {
            None => return Err(FatError::DeviceRead),
            Some(FatEntry::Free) => {}
            Some(_) => return Ok(false),
        }
    }
    Ok(true)
}

/// One entry, masked, out of a FAT sector.
fn masked(sector: &[u8], index: usize) -> Option<u32> {
    let b = sector.get(index.checked_mul(4)?..index.checked_mul(4)?.checked_add(4)?)?;
    Some(u32::from_le_bytes([b[0], b[1], b[2], b[3]]) & 0x0FFF_FFFF)
}

/// Replace the masked value of entry `index` in `sector`, keeping the reserved top nibble on disk.
fn set_masked(sector: &mut [u8], index: usize, value: u32) -> Option<()> {
    let at = index.checked_mul(4)?;
    let b = sector.get_mut(at..at.checked_add(4)?)?;
    let orig = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
    b.copy_from_slice(&((orig & 0xF000_0000) | (value & 0x0FFF_FFFF)).to_le_bytes());
    Some(())
}

/// Where two FAT copies first differ, for a diagnostic line. `None` in a field is a sector that did not read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FatDifference {
    pub cluster: u32,
    pub copy0: Option<u32>,
    pub copy1: Option<u32>,
}

/// What [`fat_copy_report`] measured.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FatCopyReport {
    /// FAT copies examined.
    pub copies: u8,
    /// FAT sectors examined per copy: those holding an entry of a cluster the volume can use.
    pub sectors: u32,
    /// (copy, sector) pairs that did not read.
    pub unreadable: u32,
    /// Entries whose masked value is not identical in every copy that read.
    pub differing: u32,
    /// The lowest-numbered such entry.
    pub first_difference: Option<FatDifference>,
}

/// **Compare every FAT copy, entry by entry** -- the diagnostic a caller logs before acting on a volume, so a
/// copy that has gone bad is named on the wire rather than silently outvoted.
///
/// Cost: one read per FAT sector per copy, over the entries [`cluster_ceiling`] allows (the lower of the
/// table, the device and the volume's own declared size). The kernel's volumes have one FAT sector per copy.
pub fn fat_copy_report(dev: &dyn BlockDevice) -> Result<FatCopyReport, FatError> {
    let boot = read_run(dev, 0, 1).ok_or(FatError::DeviceRead)?;
    let bpb = Bpb::parse(&boot).ok_or(FatError::BadBpb)?;
    let spc = bpb.sectors_per_cluster as u64;
    let bps = dev.sector_size() as u64;
    if spc == 0 {
        return Err(FatError::BadBpb);
    }
    if bps < 4 {
        return Err(FatError::DeviceRead);
    }
    let per = bps / 4;
    let total = cluster_ceiling(dev, &bpb, spc);
    let n = copies(&bpb);
    let mut rep = FatCopyReport { copies: n.min(255) as u8, sectors: 0, unreadable: 0, differing: 0, first_difference: None };
    for s in 0..total.div_ceil(per) {
        rep.sectors = rep.sectors.saturating_add(1);
        let secs: Vec<Option<Vec<u8>>> = (0..n).map(|c| copy_sector_lba(&bpb, c, s).and_then(|l| read_run(dev, l, 1))).collect();
        rep.unreadable = rep.unreadable.saturating_add(secs.iter().filter(|x| x.is_none()).count() as u32);
        for i in 0..per {
            let cluster = s * per + i;
            if cluster >= total {
                break;
            }
            let vals: Vec<Option<u32>> = secs.iter().map(|x| x.as_ref().and_then(|b| masked(b, i as usize))).collect();
            let mut readable = vals.iter().flatten();
            let differs = match readable.next() {
                Some(v0) => readable.any(|v| v != v0),
                None => false,
            };
            if differs {
                rep.differing = rep.differing.saturating_add(1);
                if rep.first_difference.is_none() {
                    rep.first_difference = Some(FatDifference {
                        cluster: cluster as u32,
                        copy0: vals.first().copied().flatten(),
                        copy1: vals.get(1).copied().flatten(),
                    });
                }
            }
        }
    }
    Ok(rep)
}

/// Refuse [`FatError::DeviceRead`] if any FAT sector over `[0, total)` reads in NO copy. Called by
/// `reclaim_orphans` before its first write: with no readable copy of a sector, neither the orphan judgement
/// nor a repair of that sector has anything to stand on.
pub(crate) fn every_sector_readable_somewhere(dev: &dyn BlockDevice, bpb: &Bpb, total: u64) -> Result<(), FatError> {
    let bps = dev.sector_size() as u64;
    if bps < 4 {
        return Err(FatError::DeviceRead);
    }
    for s in 0..total.div_ceil(bps / 4) {
        let any = (0..copies(bpb)).any(|c| copy_sector_lba(bpb, c, s).and_then(|l| read_run(dev, l, 1)).is_some());
        if !any {
            return Err(FatError::DeviceRead);
        }
    }
    Ok(())
}

/// The module doc's repair. `reachable(c)` is `reclaim_orphans`'s reachability map. Returns
/// `(repaired, unrepaired)` sector writes; a write the device refused is counted, never an `Err`, because
/// the sector it aimed at is no worse than before and the caller still has orphans to free.
///
/// PRECONDITIONS, all established by `reclaim_orphans` before it calls this: every live chain resolved
/// without disagreement; [`every_sector_readable_somewhere`] passed; nothing is in flight on the volume.
pub(crate) fn repair_live_entries(
    dev: &mut dyn BlockDevice,
    bpb: &Bpb,
    total: u64,
    reachable: &dyn Fn(u32) -> bool,
) -> Result<(u32, u32), FatError> {
    let bps = dev.sector_size() as u64;
    if bps < 4 {
        return Err(FatError::DeviceRead);
    }
    let per = bps / 4;
    let n = copies(bpb);
    let (mut repaired, mut unrepaired) = (0u32, 0u32);
    for s in 0..total.div_ceil(per) {
        let secs: Vec<Option<Vec<u8>>> =
            (0..n).map(|c| copy_sector_lba(bpb, c, s).and_then(|l| read_run(&*dev, l, 1))).collect();
        let Some(mut truth) = secs.iter().flatten().next().cloned() else {
            return Err(FatError::DeviceRead); // precondition broken: refuse rather than invent a sector
        };
        // `needs[c]`: this copy's sector must be rewritten.
        let mut needs: Vec<bool> = secs.iter().map(|x| x.is_none()).collect();
        for i in 0..per as usize {
            let cluster = s * per + i as u64;
            if cluster >= total {
                break;
            }
            let c32 = cluster as u32;
            let vals: Vec<Option<u32>> = secs.iter().map(|x| x.as_ref().and_then(|b| masked(b, i))).collect();
            if c32 < 2 {
                // The two reserved entries: a copy that lost its value (zero) takes one that kept it.
                if let Some(v) = vals.iter().flatten().copied().find(|&v| v != 0) {
                    set_masked(&mut truth, i, v).ok_or(FatError::DeviceRead)?;
                    for (k, val) in vals.iter().enumerate() {
                        if *val == Some(0) {
                            needs[k] = true;
                        }
                    }
                }
            } else if reachable(c32) {
                let want = match next(&*dev, bpb, c32)? {
                    FatEntry::EndOfChain => None,
                    FatEntry::Next(nx) => Some(nx),
                    FatEntry::Free | FatEntry::Bad | FatEntry::Reserved => return Err(FatError::BadChain),
                };
                let decodes_to_want = |v: u32| match want {
                    None => v >= 0x0FFF_FFF8,
                    Some(nx) => v == nx,
                };
                if !masked(&truth, i).is_some_and(decodes_to_want) {
                    set_masked(&mut truth, i, want.unwrap_or(EOC)).ok_or(FatError::DeviceRead)?;
                }
                for (k, val) in vals.iter().enumerate() {
                    if !val.is_some_and(decodes_to_want) {
                        needs[k] = true;
                    }
                }
            } else if vals.iter().flatten().any(|&v| v == BAD) {
                set_masked(&mut truth, i, BAD).ok_or(FatError::DeviceRead)?;
            }
        }
        for (k, need) in needs.iter().enumerate() {
            if !*need {
                continue;
            }
            match copy_sector_lba(bpb, k as u64, s) {
                Some(lba) if dev.write_sector(lba, &truth) => repaired = repaired.saturating_add(1),
                _ => unrepaired = unrepaired.saturating_add(1),
            }
        }
    }
    Ok((repaired, unrepaired))
}
