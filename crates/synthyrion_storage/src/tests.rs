// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `synthyrion_storage`'s unit tests. MOVED VERBATIM out of `lib.rs` 2026-09-13 (lane KERNEL5), dedented one level
//! and otherwise unchanged, for the R2 file-size reason `reclaim.rs` gives.

use super::*;

// The FAT image builder is the public `fat32_demo_image`; tests share it with the kernel boot proof.
use super::fat32_demo_image as make_image;

#[test]
fn a_written_sector_persists_across_a_reboot() {
    // Write the block-level path, then reconstruct the device from its image (a "reboot") and read
    // it back — the property a persistent, writable filesystem is built on.
    let mut disk = RamDisk::new(vec![0u8; 512 * 4], 512);
    let mut sector = [0u8; 512];
    sector[..12].copy_from_slice(b"SYNT-PERSIST");
    assert!(disk.write_sector(2, &sector), "in-range write succeeds");
    assert!(!disk.write_sector(99, &sector), "out-of-range write refused, no panic");
    assert!(disk.flush());

    // "reboot": a fresh device over the same persisted image
    let image = disk.image().to_vec();
    let rebooted = RamDisk::new(image, 512);
    let mut back = [0u8; 512];
    assert!(rebooted.read_sector(2, &mut back));
    assert_eq!(&back[..12], b"SYNT-PERSIST", "the write survived the remount");
}

#[test]
fn a_default_read_only_device_refuses_writes() {
    // A backing that does not override write_sector is read-only via the trait default.
    struct RomDisk(Vec<u8>);
    impl BlockDevice for RomDisk {
        fn sector_size(&self) -> usize {
            512
        }
        fn sector_count(&self) -> u64 {
            (self.0.len() / 512) as u64
        }
        fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool {
            let s = lba as usize * 512;
            if let Some(src) = self.0.get(s..s + 512) {
                buf[..512].copy_from_slice(src);
                true
            } else {
                false
            }
        }
    }
    let mut rom = RomDisk(vec![0u8; 512]);
    assert!(!rom.write_sector(0, &[1u8; 512]), "read-only device rejects writes by default");
}

#[test]
fn ramdisk_reads_and_bounds_check() {
    let mut bytes = vec![0u8; 1024];
    bytes[512] = 0xAB; // first byte of sector 1
    let disk = RamDisk::new(bytes, 512);
    assert_eq!(disk.sector_count(), 2);
    let mut buf = [0u8; 512];
    assert!(disk.read_sector(1, &mut buf));
    assert_eq!(buf[0], 0xAB);
    // Out-of-range sector fails, does not panic.
    assert!(!disk.read_sector(2, &mut buf));
    // Too-small buffer fails.
    let mut small = [0u8; 8];
    assert!(!disk.read_sector(0, &mut small));
}

#[test]
fn read_run_places_sectors_in_lba_order_through_the_scheduler() {
    // Four sectors, each stamped with its LBA, read as one run. The elevator may dispatch them in any
    // order internally; the result MUST come back in ascending-LBA order.
    let mut bytes = vec![0u8; 512 * 4];
    for lba in 0..4u8 {
        bytes[lba as usize * 512] = 0xF0 | lba;
    }
    let disk = RamDisk::new(bytes, 512);
    let run = read_run(&disk, 0, 4).expect("run reads");
    assert_eq!(run.len(), 512 * 4);
    for lba in 0..4usize {
        assert_eq!(run[lba * 512], 0xF0 | lba as u8, "sector {lba} out of place");
    }
}

#[test]
fn reads_a_single_cluster_file_off_the_block_device() {
    let content = b"hello from a real FAT32 volume, read sector by sector";
    let disk = RamDisk::new(make_image(b"HELLO   TXT", content), 512);
    let got = read_file(&disk, b"HELLO   TXT").expect("file reads");
    assert_eq!(got, content);
}

#[test]
fn follows_the_cluster_chain_across_sectors() {
    // 600 bytes > 512 -> two clusters (3 -> 4). Proves fat_next actually walks the chain, not just
    // reading one cluster. Byte i = (i * 7 + 3) mod 251, a pattern that differs per sector.
    let mut content = vec![0u8; 600];
    for (i, b) in content.iter_mut().enumerate() {
        *b = ((i * 7 + 3) % 251) as u8;
    }
    let disk = RamDisk::new(make_image(b"BIG     BIN", &content), 512);
    let got = read_file(&disk, b"BIG     BIN").expect("multi-cluster file reads");
    assert_eq!(got.len(), 600);
    assert_eq!(got, content);
}

#[test]
fn missing_file_is_not_found() {
    let disk = RamDisk::new(make_image(b"HELLO   TXT", b"x"), 512);
    assert_eq!(read_file(&disk, b"NOPE    TXT"), Err(FatError::NotFound));
}

#[test]
fn a_non_fat_device_is_rejected() {
    let disk = RamDisk::new(vec![0u8; 512 * 4], 512); // all zeros: bytes_per_sector = 0 in the BPB
    assert_eq!(read_file(&disk, b"HELLO   TXT"), Err(FatError::BadBpb));
}

#[test]
fn mount_file_bridges_fat_volume_into_the_vfs() {
    let content = b"mounted through the block layer into the VFS";
    let disk = RamDisk::new(make_image(b"README  TXT", content), 512);
    let mut vfs = Vfs::new();
    let written = mount_file(&disk, b"README  TXT", &mut vfs, "/readme.txt").expect("mounts");
    assert_eq!(written, content);
    // The end-to-end proof: the VFS now serves the on-disk bytes.
    assert_eq!(vfs.read("/readme.txt").expect("vfs read"), content);
}

#[test]
fn agrees_with_the_whole_image_reader() {
    // The block-device, sector-on-demand read must yield EXACTLY what synthyrion_fs_fat's whole-image reader
    // does from the same bytes — same file, two independent code paths, identical result.
    let content = b"two readers, one truth: block-backed must equal whole-image";
    let image = make_image(b"TRUTH   TXT", content);
    let whole = synthyrion_fs_fat::read_file(&image, b"TRUTH   TXT").expect("whole-image reads");
    let disk = RamDisk::new(image, 512);
    let ondemand = read_file(&disk, b"TRUTH   TXT").expect("on-demand reads");
    assert_eq!(ondemand, whole);
}

// ── write_file: the missing join. A file put on the disk here must still be there — bit for bit —
// after the volume is reconstructed from nothing but its own bytes, which is what a reboot is. ──

#[test]
fn a_written_file_survives_a_reboot() {
    let mut disk = RamDisk::new(fat32_blank_image(2, 4), 512);
    let content = b"a file, written to a real FAT32 volume, that must still be there tomorrow";
    write_file(&mut disk, b"PERSIST TXT", content).expect("write succeeds");

    // "reboot": reconstruct the device from nothing but the bytes write_file left behind.
    let image = disk.image().to_vec();
    let rebooted = RamDisk::new(image, 512);
    let got = read_file(&rebooted, b"PERSIST TXT").expect("the file is still there");
    assert_eq!(got, content);
}

#[test]
fn write_file_spans_multiple_clusters_and_reads_back_byte_for_byte() {
    // sectors_per_cluster = 1, 512 B/cluster in fat32_blank_image — 1400 bytes needs 3 clusters,
    // so this actually exercises fat_set_all_copies chaining cluster -> cluster -> cluster -> EOC.
    let mut disk = RamDisk::new(fat32_blank_image(2, 8), 512);
    let mut content = alloc::vec![0u8; 1400];
    for (i, b) in content.iter_mut().enumerate() {
        *b = ((i * 7 + 3) % 251) as u8; // a pattern that differs per byte, per sector
    }
    write_file(&mut disk, b"BIG     BIN", &content).expect("multi-cluster write succeeds");
    let got = read_file(&disk, b"BIG     BIN").expect("multi-cluster read succeeds");
    assert_eq!(got, content);
}

#[test]
fn write_file_updates_every_fat_copy_identically() {
    // Read the FAT REGION BYTES DIRECTLY off the finished image — not through fat_next / read_file,
    // which only ever consult copy 0 and so could not tell a divergent copy 1 apart from a correct
    // one. This is the check the brief calls out by name: a write that touched only the first FAT
    // copy passes every test that reads its own writes back.
    const NUM_FATS: u8 = 3; // more than the conventional 2, so a "just do it twice" bug still fails
    let mut disk = RamDisk::new(fat32_blank_image(NUM_FATS, 6), 512);
    write_file(&mut disk, b"MIRROR  BIN", &[0xAB; 1200]).expect("write succeeds");

    let image = disk.image();
    let bpb = Bpb::parse(&image[0..512]).expect("valid BPB");
    let fat_bytes = (bpb.fat_size_32 as usize) * (bpb.bytes_per_sector as usize);
    let fat0_start = (bpb.fat_start_sector() as usize) * (bpb.bytes_per_sector as usize);
    let fat0 = &image[fat0_start..fat0_start + fat_bytes];
    for copy in 1..bpb.num_fats as usize {
        let start = fat0_start + copy * fat_bytes;
        let this_copy = &image[start..start + fat_bytes];
        assert_eq!(this_copy, fat0, "FAT copy {copy} diverged from copy 0 after write_file");
    }
}

#[test]
fn write_file_refuses_a_name_already_present() {
    let mut disk = RamDisk::new(fat32_blank_image(2, 4), 512);
    write_file(&mut disk, b"DUP     TXT", b"first").expect("first write succeeds");
    assert_eq!(
        write_file(&mut disk, b"DUP     TXT", b"second"),
        Err(FatError::AlreadyExists)
    );
    // and the first file's content is undisturbed by the refused second write
    assert_eq!(read_file(&disk, b"DUP     TXT").unwrap(), b"first");
}

#[test]
fn write_file_refuses_when_the_fat_has_no_free_clusters_left() {
    // Only 2 free clusters offered; a 3-cluster file must be refused, not partially written.
    let mut disk = RamDisk::new(fat32_blank_image(2, 2), 512);
    let content = alloc::vec![0x11u8; 3 * 512];
    assert_eq!(write_file(&mut disk, b"TOOBIG  BIN", &content), Err(FatError::NoSpace));
    // Refused BEFORE any cluster was claimed: a second, smaller write still succeeds using the
    // same free clusters the failed attempt did not consume.
    assert!(write_file(&mut disk, b"FITS    BIN", &[0x22u8; 512]).is_ok());
}

#[test]
fn write_file_zero_length_creates_an_entry_with_no_data_cluster() {
    let mut disk = RamDisk::new(fat32_blank_image(2, 4), 512);
    write_file(&mut disk, b"EMPTY   TXT", b"").expect("empty write succeeds");
    assert_eq!(read_file(&disk, b"EMPTY   TXT").unwrap(), b"");
}

// ── the plausible corruption from the brief, demonstrated: a write that reaches only FAT copy 0 is
// exactly the bug `write_file_updates_every_fat_copy_identically` exists to catch. Proven by temporarily
// narrowing `fat_set_all_copies`'s `for copy in 0..bpb.num_fats as u64` to `for copy in 0..1u64`,
// rerunning `cargo test -p synthyrion_storage --lib write_file_updates_every_fat_copy_identically`, observing
// it fail (copy 1's bytes stayed all-zero/free while copy 0 carried the real chain), then reverting —
// this file's diff carries no such plant; the war-game was run interactively and is reported, not left
// behind as a second code path.

#[test]
fn independent_reader_agrees_disk_backed_write_then_disk_backed_read() {
    // Two independent code paths over the SAME bytes: synthyrion_fs_fat's whole-image reader (never touches
    // the block layer) against the file write_file just placed on a block device. If write_file ever
    // wrote a chain or entry the whole-image reader parses differently, this is where it would show.
    let mut disk = RamDisk::new(fat32_blank_image(2, 4), 512);
    let content = b"two readers, one truth: this time the write side is under test";
    write_file(&mut disk, b"TRUTH2  TXT", content).expect("write succeeds");
    let image = disk.image();
    let whole = synthyrion_fs_fat::read_file(image, b"TRUTH2  TXT").expect("whole-image reader agrees");
    assert_eq!(whole, content);
}

// ── the flush hazard, modeled directly rather than assumed away ──────────────────────────────────
//
// `AhciDisk::flush` (`boot_legacy/kernel_legacy/src/ahci.rs`, the real AHCI-backed `BlockDevice`) is a
// single line deciding whether a write that already reported success can be silently undone by a
// power loss: it either issues FLUSH CACHE EXT for real, or (the planted defect this pair of tests
// exists to catch) trivially returns `true` without telling the device anything. That specific bug
// was planted in `AhciDisk::flush` and driven through this crate's real two-boot QEMU proof
// (`proofs/qemu_test.sh --ahci-fat`, format+write, independently verified by 7-Zip, then a
// SEPARATE QEMU process reading the file back) — and it was NOT caught. Both boots stayed green,
// 7-Zip agreed, because QEMU's own clean process teardown flushes its raw-file disk backend to the
// HOST's page cache regardless of whether the guest ever asked for a flush — the oracle's "power
// off" is not a real power loss, so it cannot distinguish a driver that asked for durability from
// one that didn't. `WritebackDisk` below models the hazard directly, at the `BlockDevice` seam
// itself, so THIS oracle cannot share that blind spot: `reboot()` reconstructs a device from the
// DURABLE store alone, discarding the CACHE the way a real power loss discards a disk's own
// volatile write cache — never by asking QEMU (or anything else) to actually lose power.
/// A `BlockDevice` with a volatile write CACHE separate from its DURABLE store — the two-tier
/// structure any real disk with a write cache has, and the one `AhciDisk::flush` exists to bridge.
/// `flush_is_real = false` reproduces `AhciDisk::flush`'s planted defect exactly: `flush()` returns
/// `true` (write_file cannot tell it apart from a real one) without copying `cache` into `durable`.
struct WritebackDisk {
    cache: Vec<u8>,
    durable: Vec<u8>,
    sector_size: usize,
    flush_is_real: bool,
}

impl WritebackDisk {
    fn new(image: Vec<u8>, sector_size: usize, flush_is_real: bool) -> Self {
        WritebackDisk { cache: image.clone(), durable: image, sector_size, flush_is_real }
    }

    /// "Power loss": a fresh device holding only what actually reached `durable` — the way a real
    /// machine, after losing power, has only what its disk's own hardware actually committed, never
    /// whatever its volatile write cache happened to be holding.
    fn power_loss_reboot(&self) -> RamDisk {
        RamDisk::new(self.durable.clone(), self.sector_size)
    }
}

impl BlockDevice for WritebackDisk {
    fn sector_size(&self) -> usize {
        self.sector_size
    }
    fn sector_count(&self) -> u64 {
        (self.cache.len() / self.sector_size) as u64
    }
    fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool {
        let bps = self.sector_size;
        let start = (lba as usize).saturating_mul(bps);
        match self.cache.get(start..start.saturating_add(bps)) {
            Some(src) if src.len() == bps => {
                buf[..bps].copy_from_slice(src);
                true
            }
            _ => false,
        }
    }
    fn write_sector(&mut self, lba: u64, buf: &[u8]) -> bool {
        let bps = self.sector_size;
        let start = (lba as usize).saturating_mul(bps);
        match self.cache.get_mut(start..start.saturating_add(bps)) {
            Some(dst) if buf.len() >= bps => {
                dst.copy_from_slice(&buf[..bps]);
                true
            }
            _ => false,
        }
    }
    fn flush(&mut self) -> bool {
        if self.flush_is_real {
            self.durable.copy_from_slice(&self.cache);
        }
        true // a broken flush reports success too — that is exactly what makes it dangerous.
    }
}

#[test]
fn write_file_survives_power_loss_when_flush_actually_commits() {
    let mut disk = WritebackDisk::new(fat32_blank_image(2, 4), 512, true);
    write_file(&mut disk, b"SURVIVE TXT", b"still here after power loss").expect("write succeeds");
    let rebooted = disk.power_loss_reboot();
    assert_eq!(read_file(&rebooted, b"SURVIVE TXT").unwrap(), b"still here after power loss");
}

#[test]
fn a_flush_that_reports_ok_without_committing_loses_the_write_on_power_loss() {
    // THE PLANT, driven directly: `flush_is_real = false` is `AhciDisk::flush`'s bug, reproduced at
    // this seam. `write_file` cannot detect it — `flush()` returns `true` either way — so its own
    // `Ok(())` return is not evidence of durability, only of "the write path ran with no error".
    let mut disk = WritebackDisk::new(fat32_blank_image(2, 4), 512, false);
    write_file(&mut disk, b"GONE    TXT", b"vanishes on power loss").expect("write_file still reports Ok");

    // Same-session read (before power loss) sees it — the CACHE has it. A test that only ever reads
    // back through the SAME live device (never modeling power loss at all) would call this proof
    // complete right here, exactly the way the QEMU two-boot proof's FIRST boot alone would have.
    assert!(read_file(&disk, b"GONE    TXT").is_ok(), "the write is visible before power loss");

    // "Power loss": reconstruct from the DURABLE store alone, which the broken flush() never touched.
    let rebooted = disk.power_loss_reboot();
    assert_eq!(
        read_file(&rebooted, b"GONE    TXT"),
        Err(FatError::NotFound),
        "a flush() that reports success without committing loses the write across a power loss — \
         the exact bug class the real QEMU two-boot proof (qemu_test.sh --ahci-fat), independently \
         checked by 7-Zip, measurably could NOT catch: QEMU flushes its own raw-file disk backend on \
         clean process teardown regardless of what the guest asked for, so that oracle's notion of \
         'power off' shares this bug's blind spot instead of testing for it."
    );
}
