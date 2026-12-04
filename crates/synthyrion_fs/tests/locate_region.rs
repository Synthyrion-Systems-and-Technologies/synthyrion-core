// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! DOM-STORAGE: `locate_region` -- the mount-or-format decision for a region the caller chose (a GPT partition), driven both ways and shown to read ONLY inside the region.
#![forbid(unsafe_code)]
use synthyrion_fs::mount::{locate_region, Located, FORMAT_MARKER};
use synthyrion_storage::partition::Region;
use synthyrion_storage::{BlockDevice, RamDisk};
use std::cell::RefCell;

/// A disk that records every sector read.
struct Spy {
    inner: RamDisk,
    reads: RefCell<Vec<u64>>,
}

impl BlockDevice for Spy {
    fn sector_size(&self) -> usize {
        512
    }
    fn sector_count(&self) -> u64 {
        self.inner.sector_count()
    }
    fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool {
        self.reads.borrow_mut().push(lba);
        self.inner.read_sector(lba, buf)
    }
    fn write_sector(&mut self, lba: u64, buf: &[u8]) -> bool {
        self.inner.write_sector(lba, buf)
    }
    fn flush(&mut self) -> bool {
        true
    }
}

fn disk(sectors: usize) -> Spy {
    Spy { inner: RamDisk::new(vec![0u8; sectors * 512], 512), reads: RefCell::new(vec![]) }
}

const R: Region = Region { start: 4096, count: 2048 };

#[test]
fn a_marked_blank_region_is_formatted_and_nothing_outside_it_is_read() {
    let mut d = disk(8192);
    let mut s = [0u8; 512];
    s[..32].copy_from_slice(FORMAT_MARKER);
    assert!(d.write_sector(R.start, &s));
    // junk OUTSIDE the region must never matter
    assert!(d.write_sector(100, &[0xEE; 512]));
    assert_eq!(locate_region(&d, R), Located::BlankToFormat(R));
    assert!(d.reads.borrow().iter().all(|&l| (R.start..R.start + R.count).contains(&l)), "reads: {:?}", d.reads.borrow());
}

#[test]
fn anything_else_is_not_ours() {
    // a region that is plain zeros (no marker): not ours
    assert_eq!(locate_region(&disk(8192), R), Located::NotOurs);
    // the marker but a non-zero sector after it: the marker was stamped over something
    let mut d = disk(8192);
    let mut s = [0u8; 512];
    s[..32].copy_from_slice(FORMAT_MARKER);
    assert!(d.write_sector(R.start, &s));
    assert!(d.write_sector(R.start + 7, &[1; 512]));
    assert_eq!(locate_region(&d, R), Located::NotOurs);
    // Windows-looking data (an NTFS boot sector) in the region: not ours
    let mut d = disk(8192);
    let mut n = [0u8; 512];
    n[3..11].copy_from_slice(b"NTFS    ");
    n[510] = 0x55;
    n[511] = 0xAA;
    assert!(d.write_sector(R.start, &n));
    assert_eq!(locate_region(&d, R), Located::NotOurs);
}
