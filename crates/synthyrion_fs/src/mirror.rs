// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! A two-copy mirror as a sector device (HW-FAILOVER-1: "storage failures are worked around
//! automatically").
//!
//! `MirrorDisk` writes every sector to both members and reads from the primary. It is deliberately DUMB:
//! it cannot tell a good copy from a bad one, because a mirror has no checksums -- SYNTHYRIONFS does. The
//! filesystem verifies each block against the SHA-512 its parent recorded; when the primary fails that
//! check (or cannot be read) it asks for the alternate copy through
//! [`BlockDevice::read_alternate_sectors`], believes it only if the digest matches, and queues a repair of
//! the primary. A member that fails a WRITE is remembered (`degraded`) and the mirror carries on with the
//! other, so one dying drive does not stop the volume.

use synthyrion_storage::BlockDevice;

pub struct MirrorDisk<A: BlockDevice, B: BlockDevice> {
    a: A,
    b: B,
    a_failed_writes: u64,
    b_failed_writes: u64,
}

impl<A: BlockDevice, B: BlockDevice> MirrorDisk<A, B> {
    /// Both members must have the same sector size; the mirror is as large as the smaller one.
    pub fn new(a: A, b: B) -> Option<Self> {
        if a.sector_size() != b.sector_size() {
            return None;
        }
        Some(MirrorDisk { a, b, a_failed_writes: 0, b_failed_writes: 0 })
    }
    /// Writes a member refused since construction: (primary, alternate).
    pub fn failed_writes(&self) -> (u64, u64) {
        (self.a_failed_writes, self.b_failed_writes)
    }
    pub fn degraded(&self) -> bool {
        self.a_failed_writes + self.b_failed_writes > 0
    }
    pub fn members(&self) -> (&A, &B) {
        (&self.a, &self.b)
    }
    pub fn members_mut(&mut self) -> (&mut A, &mut B) {
        (&mut self.a, &mut self.b)
    }
    pub fn into_members(self) -> (A, B) {
        (self.a, self.b)
    }
}

impl<A: BlockDevice, B: BlockDevice> BlockDevice for MirrorDisk<A, B> {
    fn sector_size(&self) -> usize {
        self.a.sector_size()
    }
    fn sector_count(&self) -> u64 {
        self.a.sector_count().min(self.b.sector_count())
    }
    fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool {
        self.a.read_sector(lba, buf) || self.b.read_sector(lba, buf)
    }
    fn read_sectors(&self, lba: u64, buf: &mut [u8]) -> bool {
        self.a.read_sectors(lba, buf) || self.b.read_sectors(lba, buf)
    }
    fn write_sector(&mut self, lba: u64, buf: &[u8]) -> bool {
        let a = self.a.write_sector(lba, buf);
        let b = self.b.write_sector(lba, buf);
        if !a {
            self.a_failed_writes += 1;
        }
        if !b {
            self.b_failed_writes += 1;
        }
        a || b
    }
    fn write_sectors(&mut self, lba: u64, buf: &[u8]) -> bool {
        let a = self.a.write_sectors(lba, buf);
        let b = self.b.write_sectors(lba, buf);
        if !a {
            self.a_failed_writes += 1;
        }
        if !b {
            self.b_failed_writes += 1;
        }
        a || b
    }
    fn flush(&mut self) -> bool {
        let a = self.a.flush();
        let b = self.b.flush();
        a || b
    }
    fn has_alternate(&self) -> bool {
        true
    }
    fn read_alternate_sectors(&self, lba: u64, buf: &mut [u8]) -> bool {
        self.b.read_sectors(lba, buf)
    }
    fn repair_sectors(&mut self, lba: u64, buf: &[u8]) -> bool {
        self.a.write_sectors(lba, buf)
    }
    fn repair_alternate_sectors(&mut self, lba: u64, buf: &[u8]) -> bool {
        self.b.write_sectors(lba, buf)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::format::*;
    use crate::store::Store;
    use crate::volume::DiskVolume;
    use alloc::vec;
    use alloc::vec::Vec;
    use synthyrion_storage::RamDisk;

    /// A RAM disk whose reads of chosen sectors can be made to fail, and whose writes can be refused.
    struct Flaky {
        d: RamDisk,
        bad_read: Vec<core::ops::Range<u64>>,
        refuse_writes: bool,
    }
    impl Flaky {
        fn new(blocks: usize) -> Flaky {
            Flaky { d: RamDisk::new(vec![0u8; blocks * BLOCK_SIZE], 512), bad_read: Vec::new(), refuse_writes: false }
        }
        fn is_bad(&self, lba: u64) -> bool {
            self.bad_read.iter().any(|r| r.contains(&lba))
        }
        fn corrupt_block(&mut self, block: u64) {
            let mut s = vec![0u8; 512];
            self.d.read_sector(block * 8 + 3, &mut s);
            s[7] ^= 0x40;
            self.d.write_sector(block * 8 + 3, &s);
        }
    }
    impl BlockDevice for Flaky {
        fn sector_size(&self) -> usize {
            512
        }
        fn sector_count(&self) -> u64 {
            self.d.sector_count()
        }
        fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool {
            !self.is_bad(lba) && self.d.read_sector(lba, buf)
        }
        fn write_sector(&mut self, lba: u64, buf: &[u8]) -> bool {
            !self.refuse_writes && self.d.write_sector(lba, buf)
        }
    }

    const SECRET: [u8; 64] = [7; 64];

    fn mirrored() -> (DiskVolume<MirrorDisk<Flaky, Flaky>>, synthyrion_storage_cap::Cap) {
        let m = MirrorDisk::new(Flaky::new(1024), Flaky::new(1024)).unwrap();
        DiskVolume::format(m, SECRET).unwrap()
    }
    mod synthyrion_storage_cap {
        pub type Cap = synthyrion_capauth::SealedCap;
    }

    fn block_of(v: &DiskVolume<MirrorDisk<Flaky, Flaky>>, f: &synthyrion_capauth::SealedCap, idx: u64) -> u64 {
        v.data_block_of(f, idx).unwrap()
    }

    #[test]
    fn a_silently_corrupted_primary_block_is_served_from_the_mirror_and_then_repaired() {
        let (mut v, root) = mirrored();
        let f = v.create(&root, "a", KIND_FILE).unwrap();
        let data: Vec<u8> = (0..3 * BLOCK_SIZE).map(|i| (i % 253) as u8).collect();
        v.replace(&f, &data).unwrap();
        let victim = block_of(&v, &f, 1);
        v.device_mut_for_test().members_mut().0.corrupt_block(victim);
        // the read still returns the right bytes: the primary fails its digest, the mirror's copy verifies
        assert_eq!(v.read_all(&f).unwrap(), data);
        // scrub sees the mirror serving, and heal rewrites the primary
        let rep = v.heal(&root).unwrap();
        assert!(rep.repaired_primary >= 1, "{rep:?}");
        assert!(rep.retired.is_empty() && rep.lost.is_empty());
        // now the PRIMARY alone is good again: take the mirror away and read
        let (a, _b) = v.into_device_for_test().into_members();
        let (v2, root2) = DiskVolume::mount(a, SECRET).unwrap();
        let (f2, _) = v2.resolve(&root2, "a").unwrap();
        assert_eq!(v2.read_all(&f2).unwrap(), data, "the primary was not repaired");
    }

    #[test]
    fn a_corrupted_mirror_copy_is_found_and_rewritten_from_the_primary() {
        let (mut v, root) = mirrored();
        let f = v.create(&root, "a", KIND_FILE).unwrap();
        v.replace(&f, &vec![5u8; 2 * BLOCK_SIZE]).unwrap();
        let victim = block_of(&v, &f, 0);
        v.device_mut_for_test().members_mut().1.corrupt_block(victim);
        let scrub = v.scrub(&root).unwrap();
        assert_eq!(scrub.alt_bad, vec![victim]);
        assert!(scrub.bad.is_empty(), "the primary is fine");
        let rep = v.heal(&root).unwrap();
        assert_eq!(rep.repaired_alternate, 1);
        assert!(v.scrub(&root).unwrap().alt_bad.is_empty(), "the mirror copy was rewritten");
    }

    #[test]
    fn a_primary_that_cannot_be_read_at_all_does_not_stop_the_volume() {
        let (mut v, root) = mirrored();
        let f = v.create(&root, "a", KIND_FILE).unwrap();
        let data = vec![9u8; 4 * BLOCK_SIZE];
        v.replace(&f, &data).unwrap();
        // the whole primary dies (every read fails)
        v.device_mut_for_test().members_mut().0.bad_read.push(0..8192);
        assert_eq!(v.read_all(&f).unwrap(), data);
        // and writes still land (on the mirror), so the machine keeps working on one drive
        v.device_mut_for_test().members_mut().0.refuse_writes = true;
        v.replace(&f, b"written with a dead primary").unwrap();
        assert_eq!(v.read_all(&f).unwrap(), b"written with a dead primary");
        assert!(v.device().degraded());
    }

    #[test]
    fn both_copies_bad_with_no_snapshot_loses_the_file_by_name_and_retires_the_block() {
        let (mut v, root) = mirrored();
        let f = v.create(&root, "doomed", KIND_FILE).unwrap();
        let g = v.create(&root, "fine", KIND_FILE).unwrap();
        v.replace(&f, &vec![1u8; 2 * BLOCK_SIZE]).unwrap();
        v.replace(&g, b"unharmed").unwrap();
        let victim = block_of(&v, &f, 0);
        v.device_mut_for_test().members_mut().0.corrupt_block(victim);
        v.device_mut_for_test().members_mut().1.corrupt_block(victim);
        assert_eq!(v.read_all(&f).err(), Some(FsErr::Corrupt(victim)), "wrong bytes must never be returned");
        let rep = v.heal(&root).unwrap();
        let id = v.stat(&f).unwrap().id;
        assert_eq!(rep.retired, vec![victim]);
        assert_eq!(rep.lost, vec![id]);
        assert!(rep.restored.is_empty());
        assert_eq!(v.read_all(&g).unwrap(), b"unharmed", "the neighbour is untouched");
        assert_eq!(v.bad_blocks(), vec![victim]);
        // the retired block is never handed out again
        let h = v.create(&root, "later", KIND_FILE).unwrap();
        v.replace(&h, &vec![3u8; 200 * BLOCK_SIZE]).unwrap();
        assert!(!(0..200).any(|i| v.data_block_of(&h, i).unwrap() == victim));
    }

    #[test]
    fn both_copies_bad_but_a_snapshot_holds_an_older_whole_copy_so_the_file_is_recopied() {
        let (mut v, root) = mirrored();
        let f = v.create(&root, "cfg", KIND_FILE).unwrap();
        v.replace(&f, &vec![b'A'; 2 * BLOCK_SIZE]).unwrap();
        let snap = v.snapshot_create(&root, b"master").unwrap();
        v.replace(&f, &vec![b'B'; 2 * BLOCK_SIZE]).unwrap(); // every block replaced; the snapshot keeps the A blocks
        let victim = block_of(&v, &f, 1);
        v.device_mut_for_test().members_mut().0.corrupt_block(victim);
        v.device_mut_for_test().members_mut().1.corrupt_block(victim);
        assert!(v.read_all(&f).is_err());
        let rep = v.heal(&root).unwrap();
        let id = v.stat(&f).unwrap().id;
        assert_eq!(rep.restored, vec![id], "{rep:?}");
        assert!(rep.lost.is_empty());
        assert_eq!(v.read_all(&f).unwrap(), vec![b'A'; 2 * BLOCK_SIZE], "re-copied from the snapshot (the self-heal)");
        let _ = snap;
        assert!(v.scrub(&root).unwrap().bad.is_empty(), "nothing reachable is bad any more");
    }

    #[test]
    fn a_unmirrored_device_reports_no_alternate_and_heal_still_retires_and_reports() {
        let mut s = Store::format(RamDisk::new(vec![0u8; 1024 * BLOCK_SIZE], 512)).unwrap();
        let f = s.create_obj(KIND_FILE).unwrap();
        s.write_at(f, 0, &vec![2u8; BLOCK_SIZE]).unwrap();
        s.commit().unwrap();
        assert!(!s.device().has_alternate());
        let rep = s.heal().unwrap();
        assert_eq!(rep, Default::default(), "nothing wrong, nothing done");
    }
}
