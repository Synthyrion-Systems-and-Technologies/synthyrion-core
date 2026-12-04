// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Orphan reclaim** -- [`reclaim_orphans`] and everything only it uses.
//!
//! MOVED VERBATIM out of `lib.rs` 2026-09-13 (lane KERNEL5), with no change to any line of code, to bring
//! `lib.rs` back under its R2 file-size ceiling after that lane's FAT-copy and history work grew it. The
//! crate root re-exports every public name, so the API is unchanged.

use super::*;

/// What [`reclaim_orphans`] found and did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReclaimReport {
    /// Clusters marked in use in ANY FAT copy that neither the root directory's own chain nor any live
    /// root entry's chain reaches.
    pub orphans: u32,
    /// Orphans returned to the free pool in every FAT copy, then flushed.
    pub freed: u32,
    /// Orphans the device would not let this free (a FAT write or the final flush was refused). Still
    /// unreachable and still marked used: space, never data.
    pub leaked: u32,
    /// FAT sectors rewritten in a copy whose sector did not read, or whose reachable or reserved entries
    /// differed from what every reader resolves (`fat_copies`'s repair policy), then flushed.
    pub repaired: u32,
    /// Such sectors the device would not let this rewrite (or whose final flush failed). The readers still
    /// resolve through the other copy; the damaged copy stays damaged.
    pub unrepaired: u32,
}

/// Why [`reclaim_orphans`] freed nothing. Every refusal happens before the first write.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReclaimError {
    /// The volume did not read or parse, or a chain in it is malformed, cycles, is cross-linked, or runs
    /// outside the volume's data area. A volume this cannot account for completely is not one it frees
    /// space on: on a corrupt volume "unreachable" is exactly the judgement that cannot be trusted.
    Fat(FatError),
    /// A root entry is a SUBDIRECTORY. This crate reads the root directory only, so every file inside one
    /// is invisible here and would look orphaned. Refused, never guessed.
    Subdirectory,
    /// More clusters than this holds a reachability map for ([`RECLAIM_MAX_CLUSTERS`]). Refused, never
    /// truncated -- a partial map would call every cluster past its end an orphan.
    VolumeTooLarge,
}

impl ReclaimError {
    /// A stable kebab-case name for logs and serial markers.
    pub fn name(self) -> &'static str {
        match self {
            ReclaimError::Fat(_) => "volume-not-accountable",
            ReclaimError::Subdirectory => "subdirectory-present",
            ReclaimError::VolumeTooLarge => "volume-too-large",
        }
    }
}

impl From<FatError> for ReclaimError {
    fn from(e: FatError) -> Self {
        ReclaimError::Fat(e)
    }
}

/// The largest cluster count [`reclaim_orphans`] maps: 2^24 clusters, a 2 MiB bitmap per map. Far above
/// every volume this tree formats, and a bound on what a hostile BPB can make it allocate.
pub const RECLAIM_MAX_CLUSTERS: u64 = 1 << 24;

/// Hand `f(cluster, masked_value)` every entry of FAT copy `copy` for clusters `[0, total)`, reading the
/// copy one sector at a time rather than one sector per cluster.
fn for_each_fat_entry(
    dev: &dyn BlockDevice,
    bpb: &Bpb,
    copy: u64,
    total: u64,
    mut f: impl FnMut(u32, u32),
) -> Result<(), FatError> {
    let bps = dev.sector_size() as u64;
    if bps < 4 {
        return Err(FatError::DeviceRead);
    }
    let per_sector = bps / 4;
    let base = copy
        .checked_mul(bpb.fat_size_32 as u64)
        .and_then(|o| o.checked_add(bpb.fat_start_sector() as u64))
        .ok_or(FatError::DeviceRead)?;
    for s in 0..total.div_ceil(per_sector) {
        let lba = base.checked_add(s).ok_or(FatError::DeviceRead)?;
        // A sector this copy cannot read contributes nothing; `reclaim_orphans` has already required that
        // some OTHER copy reads it (`fat_copies::every_sector_readable_somewhere`), and repairs this one.
        let Some(sector) = read_run(dev, lba, 1) else { continue };
        for (i, e) in sector.chunks_exact(4).enumerate() {
            let cluster = s * per_sector + i as u64;
            if cluster >= total {
                break;
            }
            f(cluster as u32, u32::from_le_bytes([e[0], e[1], e[2], e[3]]) & 0x0FFF_FFFF);
        }
    }
    Ok(())
}

/// Record `cluster` as reachable, refusing one outside the volume or one reached twice (a cross-link, or
/// a chain that cycles back through itself).
fn mark_reachable(map: &mut [u64], total: u64, cluster: u32) -> Result<(), ReclaimError> {
    if cluster as u64 >= total {
        return Err(FatError::BadChain.into());
    }
    let bit = 1u64 << (cluster % 64);
    let slot = map.get_mut((cluster / 64) as usize).ok_or(ReclaimError::Fat(FatError::BadChain))?;
    if *slot & bit != 0 {
        return Err(FatError::BadChain.into());
    }
    *slot |= bit;
    Ok(())
}

/// **Return to the free pool every cluster a crash left allocated and unreachable.**
///
/// # The weakness this closes, measured 2026-09-13
///
/// [`replace_file`] and [`write_file`] are crash-consistent for DATA -- a cut leaves the old content or the
/// new -- and both say in their docs that a cut between laying down a chain and committing it leaves
/// those clusters "marked used and unreachable", and that nothing reclaims them. On the kernel's real
/// volume that is not a footnote. T29 formats 8 data clusters; PERSIST.TXT, IDENTITY.KEY and BOOTLOG.BIN
/// hold 3; T42 replaces BOOTLOG.BIN on every boot. `tests/replace_file_atomic.rs` cuts the power just
/// before the commit, boot after boot: each cut leaks exactly one cluster, and after the FIFTH every
/// replace on that volume returns [`FatError::NoSpace`] -- forever, on every later boot. Five badly-timed
/// power losses end persistence on the node permanently, and each of them individually "left the old
/// content", so no single test of crash consistency could see it.
///
/// # What it does
///
/// Builds a reachability map from the root directory's own chain and every live root entry's chain --
/// each walked with the same bounds [`read_file`] uses, and every cluster required to be inside the volume
/// and reached exactly once. Then every cluster that is in use in ANY FAT copy and reached by nothing is an
/// orphan, and is set free in EVERY copy, then flushed. "Any copy" is deliberate: a cut between two FAT
/// copies' writes leaves them disagreeing, and this is the step that makes them agree again.
///
/// # When it is safe to call -- read this
///
/// Only when no create or replace is in flight on this volume, i.e. by its single writer, before that
/// writer's next mutation. The new chain an unfinished [`replace_file`] has laid down IS an orphan until
/// its commit lands, so calling this in the middle of one would free it. The kernel calls it at the start
/// of a boot's persistence work, which is the one point where that is true by construction.
///
/// # Crash safety of the reclaim itself
///
/// It only ever writes FREE into clusters nothing reaches. A cut part-way leaves some freed and some not,
/// or one copy freed and another not; the next call finds the remainder (a copy still marking it used) and
/// finishes. Nothing reachable is ever written.
///
/// # Refusals -- every one before the first write
///
/// [`ReclaimError::Fat`] for an unreadable or unaccountable volume (bad BPB, a chain that is malformed,
/// cycles, cross-links or leaves the volume), [`ReclaimError::Subdirectory`] when the root holds a
/// directory whose contents this crate cannot see, [`ReclaimError::VolumeTooLarge`] above
/// [`RECLAIM_MAX_CLUSTERS`].
///
/// On a volume that carries a history this refuses [`FatError::HistoryUnverified`] before any write: if the
/// directory lost entries, "reachable from nothing" includes the forgotten files. Use
/// [`history::reclaim_orphans`].
pub fn reclaim_orphans(dev: &mut dyn BlockDevice) -> Result<ReclaimReport, ReclaimError> {
    if history::carried(&*dev) {
        return Err(FatError::HistoryUnverified.into());
    }
    reclaim_orphans_unguarded(dev)
}

/// [`reclaim_orphans`] without the history gate.
pub(crate) fn reclaim_orphans_unguarded(dev: &mut dyn BlockDevice) -> Result<ReclaimReport, ReclaimError> {
    let boot = read_run(&*dev, 0, 1).ok_or(FatError::DeviceRead)?;
    let bpb = Bpb::parse(&boot).ok_or(FatError::BadBpb)?;
    if bpb.sectors_per_cluster == 0 || bpb.num_fats == 0 || bpb.bytes_per_sector as usize != dev.sector_size() {
        return Err(FatError::BadBpb.into());
    }
    let spc = bpb.sectors_per_cluster as u64;
    let total = cluster_ceiling(&*dev, &bpb, spc);
    if total > RECLAIM_MAX_CLUSTERS {
        return Err(ReclaimError::VolumeTooLarge);
    }
    let words = (total as usize).div_ceil(64);
    let mut reach = vec![0u64; words];

    // 1) The root directory's own chain. It must end in end-of-chain: a root that runs into a free, bad or
    //    reserved entry is corrupt, and a corrupt volume is refused rather than reclaimed.
    let mut dir_clusters = Vec::new();
    let mut cluster = bpb.root_cluster;
    let mut steps = fat_entry_count(&bpb);
    let mut cycle = CycleGuard::new(cluster);
    loop {
        describable(&bpb, cluster)?;
        mark_reachable(&mut reach, total, cluster)?;
        dir_clusters.push(cluster);
        match fat_next(&*dev, &bpb, cluster)? {
            FatEntry::Next(n) => {
                steps = steps.checked_sub(1).ok_or(FatError::BadChain)?;
                cycle.step(n)?;
                cluster = n;
            }
            FatEntry::EndOfChain => break,
            FatEntry::Free | FatEntry::Bad | FatEntry::Reserved => return Err(FatError::BadChain.into()),
        }
    }

    // 2) Every live root entry's chain. A 0x00 first byte ends the directory, exactly as every reader here
    //    stops at it -- "reachable" means reachable by the readers this crate has.
    'dir: for &dc in &dir_clusters {
        let first = bpb.first_sector_of_cluster(dc) as u64;
        let dir = read_run(&*dev, first, spc).ok_or(FatError::DeviceRead)?;
        for rec in dir.chunks_exact(32) {
            if rec[0] == 0x00 {
                break 'dir;
            }
            let Some(de) = DirEntry::parse(rec) else { continue };
            if de.is_free() || de.is_lfn() {
                continue;
            }
            if de.is_dir() {
                return Err(ReclaimError::Subdirectory);
            }
            for c in chain_of(&*dev, &bpb, &de)? {
                mark_reachable(&mut reach, total, c)?;
            }
        }
    }

    // 3) Orphans: in use in ANY copy (not free, not marked bad), reachable from nothing. Clusters 0 and 1
    //    are reserved table entries, never data. A copy whose sector does not read is skipped, as long as
    //    some copy of that sector reads (refused before any write otherwise).
    fat_copies::every_sector_readable_somewhere(&*dev, &bpb, total)?;
    let mut orphan = vec![0u64; words];
    let mut orphans = 0u32;
    for copy in 0..bpb.num_fats as u64 {
        for_each_fat_entry(&*dev, &bpb, copy, total, |c, v| {
            if c < 2 || v == 0 || v == 0x0FFF_FFF7 {
                return;
            }
            let w = (c / 64) as usize;
            let bit = 1u64 << (c % 64);
            // A missing word would be an index this function computed wrongly; treat it as REACHABLE, the
            // answer that frees nothing.
            let reached = reach.get(w).is_none_or(|r| r & bit != 0);
            if let (false, Some(o)) = (reached, orphan.get_mut(w)) {
                if *o & bit == 0 {
                    *o |= bit;
                    orphans += 1;
                }
            }
        })?;
    }

    // 3b) REPAIR a FAT copy that lost live entries, from what every reader already resolves (`fat_copies`'s
    //     doc states the policy). Safe HERE: every live chain above resolved with no disagreement, and the
    //     one writer this volume has is not mid-mutation. Its only `Err`s are those preconditions broken.
    let (repaired, unrepaired) = fat_copies::repair_live_entries(dev, &bpb, total, &|c: u32| {
        reach.get((c / 64) as usize).is_some_and(|r| r & (1u64 << (c % 64)) != 0)
    })?;

    // 4) Free them in every copy, lowest first, then flush once.
    let mut report = ReclaimReport { orphans, freed: 0, leaked: 0, repaired, unrepaired };
    for (w, &bits) in orphan.iter().enumerate() {
        for b in 0..64u32 {
            if bits & (1u64 << b) != 0 {
                match fat_set_all_copies(dev, &bpb, (w as u32) * 64 + b, 0) {
                    Ok(()) => report.freed += 1,
                    Err(_) => report.leaked += 1,
                }
            }
        }
    }
    if (report.freed > 0 || report.repaired > 0) && !dev.flush() {
        report.leaked += report.freed;
        report.freed = 0;
        report.unrepaired += report.repaired;
        report.repaired = 0;
    }
    Ok(report)
}
