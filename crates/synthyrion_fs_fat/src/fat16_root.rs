// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Where a FAT12/16 volume's ROOT DIRECTORY lies on a disk addressed by 28-bit LBA -- decided from the
//! partition start (off a hostile MBR) and the BPB (off a hostile boot sector), with every sum checked and every
//! refusal NAMED. Lane KERNEL13, 2026-09-16 (lane KERNEL12 REMAINING R3). The kernel's `ls`
//! (`boot_legacy/kernel_legacy/src/shell_cmds.rs` `cmd_ls`) is the caller; this is its host seam.
//!
//! # The defect it replaces
//!
//! `cmd_ls` computed `root_start = part_lba + reserved + num_fats * sec_per_fat` and read `root_start + s` with
//! plain `u32` arithmetic, which WRAPS in the release kernel (`overflow-checks` off), and handed the result to
//! a 28-bit-LBA PIO read that keeps only the low 28 bits -- so a partition entry claiming LBA `0x1000_0800` was
//! read at LBA `0x800`: a disk could make `ls` list a directory from any sector it chose while claiming another.
//! Wrong-sector reads, not memory corruption (fixed 512-byte buffers).
//!
//! # The rule
//!
//! Every sector the root directory occupies must be addressable in 28 bits, computed without wrapping; anything
//! else is refused with a [`RootRefusal`] whose [`name`](RootRefusal::name) the kernel prints.

/// One past the last sector a 28-bit LBA command can address.
pub const LBA28_END: u64 = 1 << 28;

/// Why a root directory was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RootRefusal {
    /// `bytes_per_sector` (BPB @0x0B) is not 512 -- the only size the 512-byte PIO reader can serve.
    SectorSize,
    /// `sectors_per_cluster` (BPB @0x0D) is zero: a degenerate geometry (see [`crate::Bpb::parse`]).
    ZeroClusterSize,
    /// The partition's own first sector (off the MBR) is not addressable in 28 bits.
    PartitionBeyondLba28,
    /// The root directory's first or last sector is not addressable in 28 bits (including any sum that would
    /// have wrapped a `u32`).
    RootBeyondLba28,
    /// The BPB declares a root directory of zero entries: nothing to list, and on FAT32 (where this field is 0)
    /// the root is a cluster chain this reader does not walk.
    NoFixedRoot,
}

impl RootRefusal {
    /// Stable kebab-case name, printed by the kernel.
    pub fn name(self) -> &'static str {
        match self {
            RootRefusal::SectorSize => "bpb-sector-size",
            RootRefusal::ZeroClusterSize => "bpb-zero-cluster-size",
            RootRefusal::PartitionBeyondLba28 => "partition-beyond-lba28",
            RootRefusal::RootBeyondLba28 => "root-beyond-lba28",
            RootRefusal::NoFixedRoot => "no-fixed-root",
        }
    }

    /// Every refusal, for tests and for a scene that must see each name.
    pub const ALL: [RootRefusal; 5] = [
        RootRefusal::SectorSize,
        RootRefusal::ZeroClusterSize,
        RootRefusal::PartitionBeyondLba28,
        RootRefusal::RootBeyondLba28,
        RootRefusal::NoFixedRoot,
    ];
}

/// The root directory's sector range: `start .. start + sectors`, every sector `< LBA28_END`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RootDir {
    pub start: u32,
    pub sectors: u32,
}

impl RootDir {
    /// The LBA of root-directory sector `s`, or `None` past the end. Cannot wrap: `start + sectors <= 2^28`.
    pub fn sector(&self, s: u32) -> Option<u32> {
        if s < self.sectors {
            self.start.checked_add(s)
        } else {
            None
        }
    }
}

/// Is `lba` addressable by a 28-bit LBA command?
pub fn lba28(lba: u32) -> bool {
    u64::from(lba) < LBA28_END
}

/// Locate the fixed root directory of the FAT12/16 volume whose boot sector `bpb` was read at `part_lba`.
pub fn fat16_root_dir(part_lba: u32, bpb: &[u8; 512]) -> Result<RootDir, RootRefusal> {
    let bytes_per_sec = u16::from_le_bytes([bpb[11], bpb[12]]);
    if bytes_per_sec != 512 {
        return Err(RootRefusal::SectorSize);
    }
    if bpb[13] == 0 {
        return Err(RootRefusal::ZeroClusterSize);
    }
    if !lba28(part_lba) {
        return Err(RootRefusal::PartitionBeyondLba28);
    }
    let reserved = u64::from(u16::from_le_bytes([bpb[14], bpb[15]]));
    let num_fats = u64::from(bpb[16]);
    let root_entries = u64::from(u16::from_le_bytes([bpb[17], bpb[18]]));
    let sec_per_fat = u64::from(u16::from_le_bytes([bpb[22], bpb[23]]));
    if root_entries == 0 {
        return Err(RootRefusal::NoFixedRoot);
    }
    // u64 cannot overflow here: < 2^28 + 2^16 + 2^8 * 2^16.
    let start = u64::from(part_lba) + reserved + num_fats * sec_per_fat;
    let sectors = (root_entries * 32).div_ceil(512);
    if start + sectors > LBA28_END {
        return Err(RootRefusal::RootBeyondLba28);
    }
    // Both fit in u32: start + sectors <= 2^28.
    Ok(RootDir { start: start as u32, sectors: sectors as u32 })
}
