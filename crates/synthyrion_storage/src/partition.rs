// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Where persistence may write on a disk that also carries the OS image.**
//!
//! # The gap this closes (H3 on the installed node)
//!
//! `replace_file` made the filesystem rewritable, and the kernel's T42 scene proves a record survives a
//! reboot — but only on a SCRATCH disk under QEMU. On the installed node there is one disk, and it IS the
//! boot disk: LBA 0 is stage-1, the next 8,191 sectors are stage-2 and the kernels. Every disk-writing
//! scene is `under_qemu()`-gated precisely because "the first SATA disk" is that boot disk, and
//! `synthyrion_ahci::sector0_claims_the_disk` refuses a disk with a partition table outright. So the installed
//! node had no place a write could go without destroying the thing that boots it.
//!
//! The answer is a DATA PARTITION after the image, declared in the MBR the image already carries, and a
//! block device that can only address that partition. This module is both halves, as pure functions
//! over bytes so every refusal is driven by a host test:
//!
//! * [`plan_data_partition`] — the INSTALL side. Given the image's sector 0 and the target disk's size,
//!   place one data entry after the end of EVERY existing entry, aligned, in a free slot. Nothing is
//!   written to `sector0` unless the entry it produced parses back to exactly the region it meant.
//! * [`find_data_region`] — the BOOT side. Exactly one data entry, non-empty, never at LBA 0, inside the
//!   disk, overlapping no other entry. Anything else is refused by name.
//! * [`PartitionView`] — a [`BlockDevice`] over that region. `lba` is window-relative; a sector at or past
//!   the window's end, or one whose translation overflows, is refused (`false`) and never reaches the
//!   device. The filesystem code above it cannot address the OS image because the address does not exist.
//! * [`classify_volume`] — what the first sector of the partition is: `Blank` (all zero — the only state
//!   that may be formatted), `Volume` (a FAT32 boot sector this code can use), or `Foreign` (anything
//!   else — refused, NEVER formatted, because formatting what one cannot recognise is how T29 once came
//!   one lucky read from reformatting an SYNTHYRION boot disk).
//!
//! # Why partition type `0xDA`
//!
//! `0xDA` is the conventional "non-filesystem data" type. The volume inside IS FAT32, but declaring it
//! `0x0B`/`0x0C` would invite every other OS — and this kernel's own `find_fat_partition`, which already
//! matches the image's `0x0C` entry — to mount it. A type nothing auto-mounts is an ownership statement.
//!
//! # Limits, stated rather than implied
//!
//! * **MBR only.** A GPT disk carries a protective MBR (`0xEE`) and no `0xDA` entry, so it is refused as
//!   `NoDataEntry`; the planner refuses it as having no image entry of its own shape.
//! * **512-byte sectors.** MBR fields count 512-byte sectors on the disks this targets; a 4Kn device is
//!   refused by [`PartitionView::new`] rather than addressed in the wrong unit.
//! * **2 TiB.** MBR start and count are 32-bit, so the planned region is clamped to end at sector
//!   `u32::MAX`; the rest of a larger disk is simply not offered.
//! * **Integrity and rollback are not this module's.** It confines WHERE writes land; what is written is
//!   sealed by `record`, and a restored older disk cannot be told apart from inside (see T42's note).

use crate::BlockDevice;
use synthyrion_fs_fat::Bpb;

/// The sector size every MBR field here is counted in.
pub const SECTOR: usize = 512;

/// The partition type of an SYNTHYRION data partition. See the module doc for why not a FAT type.
pub const SYNTHYRION_DATA_TYPE: u8 = 0xDA;

const ENTRY_BASE: usize = 446;
const ENTRY_LEN: usize = 16;

/// A run of absolute device sectors: `[start, start + count)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Region {
    /// First absolute sector.
    pub start: u64,
    /// Number of sectors.
    pub count: u64,
}

impl Region {
    /// One past the last sector, or `None` if that does not fit a `u64`.
    pub fn end(&self) -> Option<u64> {
        self.start.checked_add(self.count)
    }
}

/// One decoded MBR partition-table entry. CHS fields are not decoded: nothing here uses them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    /// `0x80` active, `0x00` inactive. Anything else is refused by [`entries`].
    pub status: u8,
    /// Partition type; `0` is an empty slot.
    pub ptype: u8,
    /// First sector (LBA).
    pub start: u32,
    /// Sector count.
    pub count: u32,
}

impl Entry {
    fn range(&self) -> (u64, u64) {
        let s = u64::from(self.start);
        (s, s + u64::from(self.count)) // two u32s: cannot overflow a u64
    }
}

/// Why a partition table, a planned entry or a window was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PartError {
    /// Fewer than 512 bytes were supplied as a sector.
    ShortSector,
    /// No `0x55AA` at offset 510: not an MBR.
    NoSignature,
    /// A status byte other than `0x00`/`0x80`: not a partition table this code will guess at.
    BadStatus,
    /// No entry of type [`SYNTHYRION_DATA_TYPE`].
    NoDataEntry,
    /// More than one data entry: which one persistence owns would be a guess.
    DuplicateDataEntry,
    /// The data entry is marked active; a second bootable entry confuses USB-HDD firmware detection.
    ActiveDataEntry,
    /// The data entry (or a window) has zero sectors.
    EmptyDataEntry,
    /// The data entry (or a window) starts at LBA 0 — stage-1 and the table itself.
    StartsAtZero,
    /// The region ends past the disk, or its end does not fit a `u64`.
    BeyondDisk,
    /// The data entry intersects another non-empty entry.
    Overlap,
    /// Slot 0 is empty or zero-length: there is no image entry to place the data partition after.
    ImageEntryMissing,
    /// The table already declares a data partition; the planner does not replace one.
    AlreadyHasData,
    /// Slots 1-3 are all in use.
    NoFreeSlot,
    /// After the image and alignment, fewer than the required sectors remain.
    TooSmall,
    /// Alignment is zero or not a power of two.
    BadAlign,
    /// The device's sectors are not 512 bytes.
    DeviceSectorSize,
    /// The entry the planner wrote did not parse back to the region it computed.
    SelfCheck,
}

impl PartError {
    /// A stable token for a serial line.
    pub fn name(self) -> &'static str {
        match self {
            PartError::ShortSector => "short-sector",
            PartError::NoSignature => "no-signature",
            PartError::BadStatus => "bad-status",
            PartError::NoDataEntry => "no-data-entry",
            PartError::DuplicateDataEntry => "duplicate-data-entry",
            PartError::ActiveDataEntry => "active-data-entry",
            PartError::EmptyDataEntry => "empty-data-entry",
            PartError::StartsAtZero => "starts-at-zero",
            PartError::BeyondDisk => "beyond-disk",
            PartError::Overlap => "overlap",
            PartError::ImageEntryMissing => "image-entry-missing",
            PartError::AlreadyHasData => "already-has-data",
            PartError::NoFreeSlot => "no-free-slot",
            PartError::TooSmall => "too-small",
            PartError::BadAlign => "bad-align",
            PartError::DeviceSectorSize => "device-sector-size",
            PartError::SelfCheck => "self-check",
        }
    }
}

/// Decode the four partition-table entries of an MBR sector.
pub fn entries(sector0: &[u8]) -> Result<[Entry; 4], PartError> {
    if sector0.len() < SECTOR {
        return Err(PartError::ShortSector);
    }
    if sector0[510] != 0x55 || sector0[511] != 0xAA {
        return Err(PartError::NoSignature);
    }
    let mut out = [Entry { status: 0, ptype: 0, start: 0, count: 0 }; 4];
    for (i, slot) in out.iter_mut().enumerate() {
        let e = &sector0[ENTRY_BASE + i * ENTRY_LEN..ENTRY_BASE + (i + 1) * ENTRY_LEN];
        if e[0] != 0x00 && e[0] != 0x80 {
            return Err(PartError::BadStatus);
        }
        *slot = Entry {
            status: e[0],
            ptype: e[4],
            start: u32::from_le_bytes([e[8], e[9], e[10], e[11]]),
            count: u32::from_le_bytes([e[12], e[13], e[14], e[15]]),
        };
    }
    Ok(out)
}

/// Partition type of the region an A/B image reserves for slot B and the boot flag (disk LBA 8192 .. 18431). Not a filesystem; the type only
/// keeps other tools, and [`plan_data_partition`], off it.
pub const AB_RESERVED_TYPE: u8 = 0xDB;
/// First sector of the reserved region (slot B's base) and its length: slot B (8192 sectors) + the flag sector at 16384 + padding to a 1 MiB edge.
pub const AB_RESERVED_START: u32 = 8192;
/// Sectors reserved.
pub const AB_RESERVED_COUNT: u32 = 10240;

/// Is `sector0` the MBR of a `build_image.py --ab` image? Stage-1 of such an image stores the `ABV1` validity dword for the kernel, so those four
/// bytes appear in the boot code (bytes 0..446) and nowhere in a classic image's stage-1.
pub fn is_ab_image(sector0: &[u8]) -> bool {
    sector0.len() >= SECTOR && sector0[..ENTRY_BASE].windows(4).any(|w| w == b"ABV1")
}

/// Declare the A/B reserved region in the first free slot (1-3) of `sector0`, so a data partition planned afterwards starts after it and an
/// installed A/B disk never has its slot B or flag inside the data partition. Modified only on `Ok`.
pub fn reserve_ab_region(sector0: &mut [u8]) -> Result<(), PartError> {
    let es = entries(sector0)?;
    if es.iter().any(|e| e.ptype == AB_RESERVED_TYPE) {
        return Ok(()); // already declared (an upgrade of an AB disk)
    }
    let (rs, re) = (u64::from(AB_RESERVED_START), u64::from(AB_RESERVED_START) + u64::from(AB_RESERVED_COUNT));
    for e in es.iter().filter(|e| e.ptype != 0) {
        let (s, en) = e.range();
        if s < re && rs < en {
            return Err(PartError::Overlap);
        }
    }
    let slot = (1..4).find(|&k| es[k].ptype == 0).ok_or(PartError::NoFreeSlot)?;
    let off = ENTRY_BASE + slot * ENTRY_LEN;
    let e = &mut sector0[off..off + ENTRY_LEN];
    e[0] = 0x00;
    e[1..4].copy_from_slice(&[0xFE, 0xFF, 0xFF]);
    e[4] = AB_RESERVED_TYPE;
    e[5..8].copy_from_slice(&[0xFE, 0xFF, 0xFF]);
    e[8..12].copy_from_slice(&AB_RESERVED_START.to_le_bytes());
    e[12..16].copy_from_slice(&AB_RESERVED_COUNT.to_le_bytes());
    Ok(())
}

/// The SYNTHYRION data partition declared by `sector0`, validated against a disk of `disk_sectors` sectors.
pub fn find_data_region(sector0: &[u8], disk_sectors: u64) -> Result<Region, PartError> {
    let es = entries(sector0)?;
    let mut found: Option<usize> = None;
    for (i, e) in es.iter().enumerate() {
        if e.ptype == SYNTHYRION_DATA_TYPE {
            if found.is_some() {
                return Err(PartError::DuplicateDataEntry);
            }
            found = Some(i);
        }
    }
    let i = found.ok_or(PartError::NoDataEntry)?;
    let d = es[i];
    if d.status != 0x00 {
        return Err(PartError::ActiveDataEntry);
    }
    if d.count == 0 {
        return Err(PartError::EmptyDataEntry);
    }
    if d.start == 0 {
        return Err(PartError::StartsAtZero);
    }
    let (start, end) = d.range();
    if end > disk_sectors {
        return Err(PartError::BeyondDisk);
    }
    for (j, e) in es.iter().enumerate() {
        if j == i || e.ptype == 0 {
            continue;
        }
        let (s, en) = e.range();
        if s < end && start < en {
            return Err(PartError::Overlap);
        }
    }
    Ok(Region { start, count: end - start })
}

/// Declare an SYNTHYRION data partition in `sector0` (an image's MBR about to be written to a disk of
/// `disk_sectors` sectors): after the end of every existing entry, rounded up to `align` sectors, running
/// to the end of the disk (clamped to the 32-bit MBR limit), in the first free slot of 1-3.
///
/// `sector0` is modified ONLY on `Ok`: the entry is built in a copy, and the copy must parse back through
/// [`find_data_region`] to exactly the planned region before a byte of `sector0` changes.
pub fn plan_data_partition(sector0: &mut [u8], disk_sectors: u64, align: u64, min_count: u64) -> Result<Region, PartError> {
    if align == 0 || !align.is_power_of_two() {
        return Err(PartError::BadAlign);
    }
    let es = entries(sector0)?;
    if es.iter().any(|e| e.ptype == SYNTHYRION_DATA_TYPE) {
        return Err(PartError::AlreadyHasData);
    }
    if es[0].ptype == 0 || es[0].count == 0 {
        return Err(PartError::ImageEntryMissing);
    }
    // After EVERY non-empty entry, not just the image: never place data over anything the table declares.
    let occupied_end = es.iter().filter(|e| e.ptype != 0).map(|e| e.range().1).max().unwrap_or(0);
    let start = occupied_end.checked_add(align - 1).ok_or(PartError::BeyondDisk)? & !(align - 1);
    let limit = core::cmp::min(disk_sectors, u64::from(u32::MAX));
    if start >= limit {
        return Err(PartError::TooSmall);
    }
    let count = limit - start;
    if count < min_count.max(1) {
        return Err(PartError::TooSmall);
    }
    let start32 = u32::try_from(start).map_err(|_| PartError::BeyondDisk)?;
    let count32 = u32::try_from(count).map_err(|_| PartError::BeyondDisk)?;
    let slot = (1..4).find(|&k| es[k].ptype == 0).ok_or(PartError::NoFreeSlot)?;

    let mut staged = [0u8; SECTOR];
    staged.copy_from_slice(&sector0[..SECTOR]);
    let off = ENTRY_BASE + slot * ENTRY_LEN;
    let e = &mut staged[off..off + ENTRY_LEN];
    e[0] = 0x00; // inactive: the image entry stays the only bootable one
    e[1..4].copy_from_slice(&[0xFE, 0xFF, 0xFF]); // CHS: "use LBA"
    e[4] = SYNTHYRION_DATA_TYPE;
    e[5..8].copy_from_slice(&[0xFE, 0xFF, 0xFF]);
    e[8..12].copy_from_slice(&start32.to_le_bytes());
    e[12..16].copy_from_slice(&count32.to_le_bytes());

    let planned = Region { start, count };
    if find_data_region(&staged, disk_sectors)? != planned {
        return Err(PartError::SelfCheck);
    }
    sector0[..SECTOR].copy_from_slice(&staged);
    Ok(planned)
}

/// What the first sector of a data partition holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VolumeState {
    /// Every byte zero: never written. The ONLY state that may be formatted.
    Blank,
    /// A FAT32 boot sector with 512-byte sectors, the `0x55AA` signature and the `FAT32   ` type label.
    Volume,
    /// Anything else. Refused, never formatted.
    Foreign,
}

/// Classify a partition's first sector. A short buffer is `Foreign`: an unreadable answer is not blank.
pub fn classify_volume(boot: &[u8]) -> VolumeState {
    if boot.len() < SECTOR {
        return VolumeState::Foreign;
    }
    let boot = &boot[..SECTOR];
    if boot.iter().all(|&b| b == 0) {
        return VolumeState::Blank;
    }
    let fat32 = boot[510] == 0x55
        && boot[511] == 0xAA
        && &boot[0x52..0x5A] == b"FAT32   "
        && matches!(Bpb::parse(boot), Some(b) if b.bytes_per_sector as usize == SECTOR && b.sectors_per_cluster != 0 && b.num_fats != 0);
    if fat32 {
        VolumeState::Volume
    } else {
        VolumeState::Foreign
    }
}

/// A [`BlockDevice`] confined to one [`Region`] of another device. Sector `lba` of the view is sector
/// `region.start + lba` of the device; `lba >= region.count` does not exist.
pub struct PartitionView<'a> {
    dev: &'a mut dyn BlockDevice,
    start: u64,
    count: u64,
}

impl<'a> PartitionView<'a> {
    /// Confine `dev` to `region`. Refused if the device's sectors are not 512 bytes, or the region is
    /// empty, starts at LBA 0, or ends past the device.
    pub fn new(dev: &'a mut dyn BlockDevice, region: Region) -> Result<Self, PartError> {
        if dev.sector_size() != SECTOR {
            return Err(PartError::DeviceSectorSize);
        }
        if region.count == 0 {
            return Err(PartError::EmptyDataEntry);
        }
        if region.start == 0 {
            return Err(PartError::StartsAtZero);
        }
        match region.end() {
            Some(end) if end <= dev.sector_count() => {}
            _ => return Err(PartError::BeyondDisk),
        }
        Ok(PartitionView { dev, start: region.start, count: region.count })
    }

    /// The absolute region this view is confined to.
    pub fn region(&self) -> Region {
        Region { start: self.start, count: self.count }
    }

    /// Window-relative `lba` to an absolute device sector, or `None` if it is outside the window.
    fn map(&self, lba: u64) -> Option<u64> {
        if lba >= self.count {
            return None;
        }
        self.start.checked_add(lba)
    }
}

impl BlockDevice for PartitionView<'_> {
    fn sector_size(&self) -> usize {
        self.dev.sector_size()
    }

    fn sector_count(&self) -> u64 {
        self.count
    }

    fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool {
        match self.map(lba) {
            Some(abs) => self.dev.read_sector(abs, buf),
            None => false,
        }
    }

    fn write_sector(&mut self, lba: u64, buf: &[u8]) -> bool {
        match self.map(lba) {
            Some(abs) => self.dev.write_sector(abs, buf),
            None => false,
        }
    }

    fn flush(&mut self) -> bool {
        self.dev.flush()
    }
}
