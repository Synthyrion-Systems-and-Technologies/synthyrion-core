// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Finding SYNTHYRIONFS on a device, and confining a mount to its partition.
//!
//! The rule for what this code is willing to TOUCH is deliberately narrow, because a mount routine that
//! guesses is how a boot disk gets formatted:
//!
//! * a region whose first block carries a valid, sealed SYNTHYRIONFS superblock is MOUNTED (nothing is written
//!   by looking);
//! * a region whose first sector begins with [`FORMAT_MARKER`] and whose next [`BLANK_PROBE_SECTORS`]
//!   sectors are all zero is FORMATTED -- the marker is the explicit statement of intent, written by whoever
//!   provisioned the disk (the installer, or the QEMU test harness), and the all-zero check refuses a
//!   marker that someone stamped onto a disk that already holds something;
//! * anything else -- a FAT boot partition, an NTFS volume, random data -- is `NotOurs` and is never read
//!   past sector 0 and never written.
//!
//! A disk with an MBR that declares an SYNTHYRION data partition (type 0xDA, `synthyrion_storage::partition`) is
//! confined to that partition; the boot partition in front of it (FAT, required by the firmware) is
//! outside the [`SubDisk`] and is not addressable through it.

use synthyrion_storage::partition::{find_data_region, Region};
use synthyrion_storage::BlockDevice;

use crate::format::{Superblock, SB_BYTES};

/// 32 bytes at the very start of a blank region that say "format me".
pub const FORMAT_MARKER: &[u8; 32] = b"SYNTFS-FORMAT-ME-BLANK-DISK-0001";
/// Sectors after the marker sector that must be all zero for the marker to be honoured.
pub const BLANK_PROBE_SECTORS: u64 = 63;

/// What lives where on a device.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Located {
    /// A formatted SYNTHYRIONFS starts at `region`.
    Synthyrionfs(Region),
    /// A blank region explicitly marked for formatting.
    BlankToFormat(Region),
    /// Nothing this code may touch.
    NotOurs,
}

fn sector<D: BlockDevice>(d: &D, lba: u64) -> Option<alloc::vec::Vec<u8>> {
    let mut b = alloc::vec![0u8; d.sector_size()];
    if d.read_sector(lba, &mut b) {
        Some(b)
    } else {
        None
    }
}

fn classify<D: BlockDevice>(d: &D, r: Region) -> Located {
    let ss = d.sector_size() as u64;
    if ss < SB_BYTES as u64 || !(crate::format::BLOCK_SIZE as u64).is_multiple_of(ss) {
        return Located::NotOurs;
    }
    let spb = crate::format::BLOCK_SIZE as u64 / ss;
    // Either superblock slot (blocks 0 and 1) being valid makes it an SYNTHYRIONFS.
    for slot in 0..2u64 {
        if slot * spb >= r.count {
            break;
        }
        if let Some(b) = sector(d, r.start + slot * spb) {
            if Superblock::decode(&b).is_some() {
                return Located::Synthyrionfs(r);
            }
        }
    }
    if let Some(b) = sector(d, r.start) {
        if b.len() >= 32 && &b[..32] == FORMAT_MARKER && b[32..].iter().all(|&x| x == 0) && r.count > BLANK_PROBE_SECTORS + 1 {
            for i in 1..=BLANK_PROBE_SECTORS {
                match sector(d, r.start + i) {
                    Some(z) if z.iter().all(|&x| x == 0) => {}
                    _ => return Located::NotOurs,
                }
            }
            return Located::BlankToFormat(r);
        }
    }
    Located::NotOurs
}

/// Decide what to do with `d`. Reads sector 0 and, when an SYNTHYRION data partition is declared, the first
/// sectors of that partition. Never writes.
pub fn locate<D: BlockDevice>(d: &D) -> Located {
    let total = d.sector_count();
    if let Some(s0) = sector(d, 0) {
        if let Ok(r) = find_data_region(&s0, total) {
            return classify(d, r);
        }
    }
    classify(d, Region { start: 0, count: total })
}

/// What lives in a region the CALLER chose (a GPT partition `synthyrion_storage::gpt` named): the same decision as [`locate`], without the MBR step. Reads only inside `r`
/// (its first sector, the two superblock slots and the blank probe); never writes.
pub fn locate_region<D: BlockDevice>(d: &D, r: Region) -> Located {
    classify(d, r)
}

/// A window onto a device: sector `i` of the view is sector `start + i` of the device, and nothing outside
/// `[start, start + count)` is addressable.
pub struct SubDisk<D: BlockDevice> {
    inner: D,
    start: u64,
    count: u64,
}

impl<D: BlockDevice> SubDisk<D> {
    pub fn new(inner: D, region: Region) -> Option<Self> {
        let end = region.start.checked_add(region.count)?;
        if end > inner.sector_count() {
            return None;
        }
        Some(SubDisk { inner, start: region.start, count: region.count })
    }
    pub fn into_inner(self) -> D {
        self.inner
    }
    pub fn inner(&self) -> &D {
        &self.inner
    }
    fn span_ok(&self, lba: u64, sectors: u64) -> bool {
        lba.checked_add(sectors).is_some_and(|e| e <= self.count)
    }
}

impl<D: BlockDevice> BlockDevice for SubDisk<D> {
    fn sector_size(&self) -> usize {
        self.inner.sector_size()
    }
    fn sector_count(&self) -> u64 {
        self.count
    }
    fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool {
        self.span_ok(lba, 1) && self.inner.read_sector(self.start + lba, buf)
    }
    fn write_sector(&mut self, lba: u64, buf: &[u8]) -> bool {
        self.span_ok(lba, 1) && self.inner.write_sector(self.start + lba, buf)
    }
    fn flush(&mut self) -> bool {
        self.inner.flush()
    }
    fn read_sectors(&self, lba: u64, buf: &mut [u8]) -> bool {
        let ss = self.inner.sector_size();
        ss != 0 && buf.len().is_multiple_of(ss) && self.span_ok(lba, (buf.len() / ss) as u64) && self.inner.read_sectors(self.start + lba, buf)
    }
    fn write_sectors(&mut self, lba: u64, buf: &[u8]) -> bool {
        let ss = self.inner.sector_size();
        ss != 0 && buf.len().is_multiple_of(ss) && self.span_ok(lba, (buf.len() / ss) as u64) && self.inner.write_sectors(self.start + lba, buf)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::Store;
    use alloc::vec;
    use synthyrion_storage::RamDisk;

    fn disk(sectors: usize) -> RamDisk {
        RamDisk::new(vec![0u8; sectors * 512], 512)
    }

    fn put_marker(d: &mut RamDisk, lba: u64) {
        let mut s = vec![0u8; 512];
        s[..32].copy_from_slice(FORMAT_MARKER);
        d.write_sector(lba, &s);
    }

    /// An MBR with one type-0xDA entry at `start` for `count` sectors, plus a FAT-ish boot entry before it.
    fn mbr(d: &mut RamDisk, start: u32, count: u32) {
        let mut s = vec![0u8; 512];
        // entry 0: type 0x0C (FAT32 LBA) sectors 1..start (the boot partition)
        s[446 + 4] = 0x0C;
        s[446 + 8..446 + 12].copy_from_slice(&1u32.to_le_bytes());
        s[446 + 12..446 + 16].copy_from_slice(&(start - 1).to_le_bytes());
        // entry 1: the data partition
        s[462 + 4] = 0xDA;
        s[462 + 8..462 + 12].copy_from_slice(&start.to_le_bytes());
        s[462 + 12..462 + 16].copy_from_slice(&count.to_le_bytes());
        s[510] = 0x55;
        s[511] = 0xAA;
        d.write_sector(0, &s);
    }

    #[test]
    fn a_blank_unmarked_disk_is_not_ours_and_is_never_written() {
        let d = disk(4096);
        assert_eq!(locate(&d), Located::NotOurs);
        assert!(d.image().iter().all(|&b| b == 0));
    }

    #[test]
    fn a_marked_blank_disk_is_formattable_and_then_mounts() {
        let mut d = disk(4096);
        put_marker(&mut d, 0);
        let r = Region { start: 0, count: 4096 };
        assert_eq!(locate(&d), Located::BlankToFormat(r));
        let s = Store::format(d).unwrap();
        let d = s.unmount().unwrap();
        assert_eq!(locate(&d), Located::Synthyrionfs(r), "after format the marker is gone and the superblock is found");
    }

    #[test]
    fn a_marker_stamped_on_a_disk_that_holds_data_is_refused() {
        for dirty in [1u64, 2, 30, 63] {
            let mut d = disk(4096);
            put_marker(&mut d, 0);
            d.write_sector(dirty, &[1u8; 512]); // a stray non-zero sector inside the probe window
            assert_eq!(locate(&d), Located::NotOurs, "dirty sector {dirty}");
        }
        let mut d = disk(4096);
        let mut s = vec![0u8; 512];
        s[..32].copy_from_slice(FORMAT_MARKER);
        s[100] = 7; // junk after the marker in the marker sector
        d.write_sector(0, &s);
        assert_eq!(locate(&d), Located::NotOurs);
    }

    #[test]
    fn a_fat_boot_disk_is_never_touched() {
        let mut d = disk(4096);
        let mut s = vec![0u8; 512];
        s[0] = 0xEB;
        s[3..11].copy_from_slice(b"MSDOS5.0");
        s[510] = 0x55;
        s[511] = 0xAA;
        d.write_sector(0, &s);
        let before = d.image().to_vec();
        assert_eq!(locate(&d), Located::NotOurs);
        assert_eq!(d.image(), &before[..]);
    }

    #[test]
    fn the_data_partition_is_found_and_the_boot_partition_in_front_of_it_is_not_addressable() {
        let mut d = disk(8192);
        mbr(&mut d, 2048, 6144);
        put_marker(&mut d, 2048);
        let r = Region { start: 2048, count: 6144 };
        assert_eq!(locate(&d), Located::BlankToFormat(r));
        // fill the boot partition with a pattern we can check is untouched
        for lba in 1..2048u64 {
            d.write_sector(lba, &[0xB0; 512]);
        }
        let boot_before: alloc::vec::Vec<u8> = d.image()[512..2048 * 512].to_vec();
        let sub = SubDisk::new(d, r).unwrap();
        let mut s = Store::format(sub).unwrap();
        let f = s.create_obj(crate::format::KIND_FILE).unwrap();
        s.write_at(f, 0, &vec![0x77; 100_000]).unwrap();
        s.commit().unwrap();
        let d = s.unmount().unwrap().into_inner();
        assert_eq!(&d.image()[512..2048 * 512], &boot_before[..], "the boot partition was written through the SYNTHYRIONFS view");
        assert_eq!(locate(&d), Located::Synthyrionfs(r));
        // and the filesystem is really inside the partition
        let sub = SubDisk::new(d, r).unwrap();
        let s = Store::mount(sub).unwrap();
        assert_eq!(s.read_all(f).unwrap(), vec![0x77; 100_000]);
    }

    #[test]
    fn a_subdisk_refuses_every_access_outside_its_window() {
        let d = disk(1024);
        let mut sub = SubDisk::new(d, Region { start: 100, count: 50 }).unwrap();
        let mut b = vec![0u8; 512];
        assert!(sub.read_sector(49, &mut b));
        assert!(!sub.read_sector(50, &mut b));
        assert!(!sub.write_sector(50, &b));
        assert!(!sub.write_sectors(49, &vec![0u8; 1024]), "a write that starts inside and ends outside");
        assert!(!sub.read_sectors(u64::MAX, &mut b));
        assert!(SubDisk::new(disk(1024), Region { start: 1000, count: 100 }).is_none());
        assert!(SubDisk::new(disk(1024), Region { start: u64::MAX, count: 2 }).is_none());
    }
}
