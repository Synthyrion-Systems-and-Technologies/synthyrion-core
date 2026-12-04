// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! The refusal defect (2026-10-03): an upgrade was ARMED, and went on to write, against the disk the box booted from.
//! These tests state the rule from the boot-source side: the verdict must REFUSE whenever the target is the boot disk
//! -- even when its body is stale so content identity says "not on disk" -- and whenever the boot source is unknown.
use synthyrion_storage::bootsrc::*;

fn boot_sector(sig: u8) -> [u8; 512] {
    let mut s = [0u8; 512];
    s[..4].copy_from_slice(b"SYNT"); // stage-1 banner text
    s[4..8].copy_from_slice(&[0x88, 0x16, 0x58, 0x7C]); // mov [0x7C58],dl: stage-1 stores the firmware boot drive at offset 88
    s[440] = sig; // disk signature byte
    s[446] = 0x80;
    s[510] = 0x55;
    s[511] = 0xAA;
    s
}
const NOT_ON_DISK: Result<u64, &'static str> = Err("running-kernel-not-on-disk");

#[test]
fn arming_against_the_boot_disk_with_a_stale_tail_must_refuse() {
    let boot = boot_sector(1);
    // The disk the box booted from: LBA 0 is the boot sector it loaded, but its body no longer hashes to the
    // running kernel (stale tail / interrupted upgrade), so the content scan answers "not on disk".
    let f = Facts { stash: Some(&boot), target_s0: Some(&boot), disks_matching_stash: 1, identity: NOT_ON_DISK };
    assert_eq!(upgrade_target_verdict(&f), Err("target-is-the-boot-source-disk"));
}

#[test]
fn no_boot_source_record_must_refuse() {
    let other = boot_sector(2);
    let f = Facts { stash: None, target_s0: Some(&other), disks_matching_stash: 0, identity: NOT_ON_DISK };
    assert_eq!(upgrade_target_verdict(&f), Err("boot-source-unknown"));
    let zeros = [0u8; 512]; // memory the firmware never filled
    let f = Facts { stash: Some(&zeros), target_s0: Some(&other), disks_matching_stash: 0, identity: NOT_ON_DISK };
    assert_eq!(upgrade_target_verdict(&f), Err("boot-source-unknown"));
}

#[test]
fn a_different_disk_is_permitted_only_on_positive_evidence() {
    let (boot, other) = (boot_sector(1), boot_sector(2));
    let ok = Facts { stash: Some(&boot), target_s0: Some(&other), disks_matching_stash: 0, identity: NOT_ON_DISK };
    assert_eq!(upgrade_target_verdict(&ok), Ok(()));
    // content identity is only ever an extra refusal
    let id = Facts { identity: Ok(1), ..ok };
    assert_eq!(upgrade_target_verdict(&id), Err("target-is-the-running-boot-device"));
}

#[test]
fn unreadable_ambiguous_and_unprovable_all_refuse() {
    let (boot, other) = (boot_sector(1), boot_sector(2));
    let f = Facts { stash: Some(&boot), target_s0: None, disks_matching_stash: 0, identity: NOT_ON_DISK };
    assert_eq!(upgrade_target_verdict(&f), Err("target-sector0-unreadable"));
    let f = Facts { stash: Some(&boot), target_s0: Some(&other), disks_matching_stash: 2, identity: NOT_ON_DISK };
    assert_eq!(upgrade_target_verdict(&f), Err("boot-source-ambiguous"));
    let f = Facts { stash: Some(&boot), target_s0: Some(&other), disks_matching_stash: 0, identity: Err("identity-read-image") };
    assert_eq!(upgrade_target_verdict(&f), Err("cannot-prove-target-is-not-the-boot-device"));
}

#[test]
fn the_install_label_claims_the_boot_device_only_on_evidence() {
    let (boot, other) = (boot_sector(1), boot_sector(2));
    assert_eq!(label(Some(&boot), &boot, false), "protected (boot device)");
    assert_eq!(label(Some(&boot), &other, false), "SYNTHYRION image (not the boot device)");
    assert_eq!(label(None, &other, false), "SYNTHYRION image (boot source unknown -- protected)");
    assert_eq!(label(None, &other, true), "protected (boot device)");
}

#[test]
fn the_sector_in_ram_differs_from_the_disk_by_the_stored_boot_drive_and_is_an_exact_match() {
    // Stage-1 writes the firmware boot drive into its own image (offset 88, found from its own `mov [0x7C58],dl`). The first QEMU P5 run
    // armed a lookalike disk because an exact byte compare never matched.
    let disk = boot_sector(1);
    let mut ram = disk;
    ram[88] = 0x80;
    assert_eq!(runtime_written_offset(&disk), Some(88));
    assert_eq!(compare(&ram, &disk), Match::Exact, "the one runtime-written byte is explained, so this is the boot source");
    let f = Facts { stash: Some(&ram), target_s0: Some(&disk), disks_matching_stash: 1, identity: NOT_ON_DISK };
    assert_eq!(upgrade_target_verdict(&f), Err("target-is-the-boot-source-disk"));
}

#[test]
fn a_difference_at_an_unlisted_offset_is_not_absorbed_it_is_a_loud_near_match_and_still_refused() {
    let disk = boot_sector(1);
    let mut ram = disk;
    ram[88] = 0x80; // explained
    ram[100] ^= 0xFF; // NOT explained: a changed stage-1 that writes somewhere new
    assert_eq!(compare(&ram, &disk), Match::Near, "an unexplained byte must NOT be Exact");
    let f = Facts { stash: Some(&ram), target_s0: Some(&disk), disks_matching_stash: 1, identity: NOT_ON_DISK };
    assert_eq!(upgrade_target_verdict(&f), Err("target-nearly-matches-the-boot-sector"), "refused, under its own reason");
    // far enough apart is a different boot sector, and then the verdict does not refuse on the stash
    let mut far = disk;
    for i in 0..40 {
        far[100 + i] ^= 0xFF;
    }
    assert_eq!(compare(&far, &disk), Match::No);
    // without the store instruction nothing is explained at all
    let mut bare = disk;
    bare[4] = 0;
    assert_eq!(runtime_written_offset(&bare), None);
    let mut ram2 = bare;
    ram2[88] = 0x80;
    assert_eq!(compare(&ram2, &bare), Match::Near, "no known store: even the drive byte is unexplained (refused, loudly)");
}

#[test]
fn a_different_signature_or_partition_table_never_matches() {
    let a = boot_sector(1);
    for off in [440usize, 443, 446, 450, 470, 509] {
        let mut b = a;
        b[off] ^= 0x01;
        assert!(!matches_stash(&a, &b), "a change at byte {off} (signature/table) must not match");
    }
}

#[test]
fn the_explained_offset_comes_from_the_sectors_own_store_instruction_not_a_constant() {
    // A stage-1 whose `mov [drive],dl` targets 0x7C60 (offset 96): THAT byte is the explained one, offset 88 is not.
    let mut disk = boot_sector(1);
    disk[4..8].copy_from_slice(&[0x88, 0x16, 0x60, 0x7C]);
    assert_eq!(runtime_written_offset(&disk), Some(96));
    let mut ram = disk;
    ram[96] = 0x80;
    assert_eq!(compare(&ram, &disk), Match::Exact);
    let mut other = disk;
    other[88] = 0x80;
    assert_eq!(compare(&other, &disk), Match::Near, "offset 88 is not what THIS stage-1 writes");
    // a store that points outside the code area explains nothing
    disk[4..8].copy_from_slice(&[0x88, 0x16, 0x00, 0x7E]);
    assert_eq!(runtime_written_offset(&disk), None);
}
