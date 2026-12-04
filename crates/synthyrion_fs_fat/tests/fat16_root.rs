// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it.
#![forbid(unsafe_code)]

//! **THE KERNEL `ls` ROOT-DIRECTORY GEOMETRY, AGAINST AN INDEPENDENT MODEL.** Lane KERNEL13, 2026-09-16 -- `src/fat16_root.rs`.
//!
//! The model below is written separately in `u128` arithmetic (so nothing in it can wrap) and states the rule
//! directly: accept iff 512-byte sectors, non-zero cluster size, a non-empty fixed root, and every root sector
//! below 2^28. The sweep crosses boundary values of every field -- 11 partition starts x 5 reserved x 4 FAT
//! counts x 5 FAT sizes x 5 root sizes x 3 sector sizes x 2 cluster sizes = 33,000 cases -- and requires the
//! crate to agree with the model on EVERY one, and every accepted range to lie wholly below 2^28.

use synthyrion_fs_fat::fat16_root::{fat16_root_dir, lba28, RootDir, RootRefusal, LBA28_END};

fn bpb(bytes_per_sec: u16, spc: u8, reserved: u16, fats: u8, root_entries: u16, sec_per_fat: u16) -> [u8; 512] {
    let mut b = [0u8; 512];
    b[11..13].copy_from_slice(&bytes_per_sec.to_le_bytes());
    b[13] = spc;
    b[14..16].copy_from_slice(&reserved.to_le_bytes());
    b[16] = fats;
    b[17..19].copy_from_slice(&root_entries.to_le_bytes());
    b[22..24].copy_from_slice(&sec_per_fat.to_le_bytes());
    b
}

fn model(part: u32, bps: u16, spc: u8, reserved: u16, fats: u8, root: u16, spf: u16) -> Result<(u128, u128), &'static str> {
    if bps != 512 {
        return Err("bpb-sector-size");
    }
    if spc == 0 {
        return Err("bpb-zero-cluster-size");
    }
    if u128::from(part) >= 1u128 << 28 {
        return Err("partition-beyond-lba28");
    }
    if root == 0 {
        return Err("no-fixed-root");
    }
    let start = u128::from(part) + u128::from(reserved) + u128::from(fats) * u128::from(spf);
    let n = (u128::from(root) * 32).div_ceil(512);
    if start + n > 1u128 << 28 {
        return Err("root-beyond-lba28");
    }
    Ok((start, n))
}

#[test]
fn the_crate_agrees_with_the_model_on_every_boundary_case() {
    let parts = [0u32, 1, 0x800, 0x0FFF_0000, 0x0FFF_FFFE, 0x0FFF_FFFF, 0x1000_0000, 0x1000_0800, 0x7FFF_FFFF, 0xFFFF_FF00, u32::MAX];
    let reserveds = [0u16, 1, 32, 0xFFFE, 0xFFFF];
    let fatss = [0u8, 1, 2, 255];
    let spfs = [0u16, 1, 0x100, 0xFFFE, 0xFFFF];
    let roots = [0u16, 1, 16, 512, 0xFFFF];
    let bpss = [0u16, 512, 4096];
    let spcs = [0u8, 4];
    let (mut cases, mut accepted) = (0u32, 0u32);
    let mut names_seen = std::collections::BTreeSet::new();
    for &p in &parts {
        for &r in &reserveds {
            for &f in &fatss {
                for &s in &spfs {
                    for &e in &roots {
                        for &bps in &bpss {
                            for &c in &spcs {
                                cases += 1;
                                let got = fat16_root_dir(p, &bpb(bps, c, r, f, e, s));
                                match (got, model(p, bps, c, r, f, e, s)) {
                                    (Ok(RootDir { start, sectors }), Ok((ms, mn))) => {
                                        assert_eq!((u128::from(start), u128::from(sectors)), (ms, mn), "p={p:#x} r={r} f={f} s={s} e={e}");
                                        assert!(u64::from(start) + u64::from(sectors) <= LBA28_END);
                                        let last = RootDir { start, sectors }.sector(sectors - 1).expect("last sector exists");
                                        assert!(lba28(last), "an accepted root's last sector {last:#x} is not 28-bit addressable");
                                        assert_eq!(RootDir { start, sectors }.sector(sectors), None);
                                        accepted += 1;
                                    }
                                    (Err(refusal), Err(name)) => {
                                        assert_eq!(refusal.name(), name, "p={p:#x} r={r} f={f} s={s} e={e} bps={bps} spc={c}");
                                        names_seen.insert(name);
                                    }
                                    (g, m) => panic!("crate {g:?} vs model {m:?} at p={p:#x} r={r} f={f} s={s} e={e} bps={bps} spc={c}"),
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(cases, 33_000, "the sweep ran every case");
    assert!(accepted > 1_000, "the sweep must exercise the ACCEPT path, not only refusals ({accepted})");
    assert_eq!(names_seen.len(), RootRefusal::ALL.len(), "every refusal name was produced: {names_seen:?}");
}

/// The exact arithmetic `cmd_ls` shipped with (u32, wrapping in release, then a 28-bit PIO read keeping the low
/// 28 bits) reads a sector the disk chose. This pins WHY the refusal exists; the live-kernel proof is the QEMU
/// `ls` scene (`proofs/ls_hostile_scene.py`).
#[test]
fn the_old_arithmetic_aliased_a_partition_above_2_28_onto_a_low_sector() {
    let part: u32 = 0x1000_0800;
    let old_pio_lba = part & 0x0FFF_FFFF; // what the 28-bit command register pair actually carried
    assert_eq!(old_pio_lba, 0x800, "the old read landed on LBA 0x800");
    assert_eq!(fat16_root_dir(part, &bpb(512, 4, 1, 2, 16, 8)), Err(RootRefusal::PartitionBeyondLba28));
    // And a wrap: 0xFFFF_FF00 + 1 + 2*0xFFFF wraps a u32 to a small start.
    let wrapped = 0xFFFF_FF00u32.wrapping_add(1).wrapping_add(2u32.wrapping_mul(0xFFFF));
    assert!(wrapped < 0x0002_0000, "the old sum wrapped to {wrapped:#x}");
    assert_eq!(fat16_root_dir(0xFFFF_FF00, &bpb(512, 4, 1, 2, 16, 0xFFFF)), Err(RootRefusal::PartitionBeyondLba28));
}
