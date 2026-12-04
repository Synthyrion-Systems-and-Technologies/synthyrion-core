// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F24 part 2 (lane X86-KERNEL): the kernel's memory IS real physical regions (`Kernel::with_secret_and_memory`), the boot information reports their real addresses, and a region that
//! overlaps the kernel image (a reserved range) is refused. Each test names the cargo feature (a PLANT, never shipped) that turns it RED:
//! `cargo test -p microkernel --test bootmem --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use microkernel::{BootDevice, BootError, Kernel, MemError, MEM_FLOOR};

// A kernel over real regions keeps its objects' state through the window the arch layer attaches (`Kernel::attach_object_memory`); these tests attach a test one, as the images do.
#[path = "support/region_ram.rs"]
mod region_ram;
use region_ram::attach;

const SECRET: [u8; 64] = *b"synt.microkernel.bootmem.test.01synt.microkernel.bootmem.test.01";
const MIB: u64 = 1 << 20;

/// The kernel image the loader put at 8 MiB (4 MiB long): reserved.
const IMAGE: (u64, u64) = (8 * MIB, 4 * MIB);

fn devs() -> Vec<BootDevice> {
    vec![BootDevice { object: 0x3F8, rights: Rights::READ.union(Rights::WRITE) }]
}

/// **The boot information reports the REAL addresses of the regions it was given.** Two conventional-memory regions (16 MiB and 1 GiB), each handed over whole: the untyped
/// capabilities' physical addresses are exactly those, ascending, and the boot information validates and survives encode/decode. Planted fault `plant_mem_identity` (the model
/// address is reported as physical) -> RED.
#[test]
fn the_boot_information_reports_the_real_physical_regions() {
    // each region is larger than the untyped carved from it: the boot also needs the root CNode's frames (the largest region keeps `ROOT_CNODE_SLACK_FRAMES` back, the other one frame)
    let regions = [(16 * MIB, 513u64 + microkernel::MODEL_KERNEL_OWN_FRAMES as u64), (0x4000_0000, 1025u64 + microkernel::ROOT_CNODE_SLACK_FRAMES as u64)];
    let mut k = Kernel::with_secret_and_memory(SECRET, &regions, &[IMAGE]).expect("two regions outside the image");
    attach(&mut k, &regions);
    let sizes: Vec<usize> = (0..regions.len()).map(|i| microkernel::region_untyped_frames(&regions, i).expect("a region keeps frames")).collect();
    assert_eq!(sizes, vec![512, 1025], "the small region gives back one frame (and the share table's), the large one the root CNode's");
    let rt = k.boot_root_task(&sizes, &devs(), 6).expect("boot");
    let phys: Vec<u64> = rt.info.untyped.iter().map(|u| u.phys).collect();
    assert_eq!(phys, vec![16 * MIB, 0x4000_0000], "each untyped sits exactly on its real region");
    let frames: Vec<usize> = rt.info.untyped.iter().map(|u| u.frames).collect();
    // the information describes what the root task may USE: the region less its own header frame (HEADER-FRAMES-TOP-1)
    let hdr = microkernel::hdr_frames_for(1);
    assert_eq!(frames, vec![512 - hdr, 1025 - hdr]);
    assert_eq!(rt.info.validate(), Ok(()));
    assert_eq!(microkernel::BootInfo::decode(&rt.info.encode()).as_ref(), Ok(&rt.info));
    for (cap, want) in rt.untyped.iter().zip(&phys) {
        assert_eq!(k.untyped_phys(cap), Some(*want));
    }
}

/// **The boot root CNode's whole charge is kept back in ONE region** (F6/F7 gap 6). A CNode is charged for every slot FULL (`cnode_frames`: 12 frames at 64 slots, 47 at 256), so a boot
/// that kept one frame back per region (the old rule) cannot carve the root CNode's private untyped: it is refused `Exhausted`. `region_untyped_frames` keeps
/// `ROOT_CNODE_SLACK_FRAMES` back in the largest region and boots with a root CNode of every size up to `CNODE_MAX_BITS`.
/// Planted fault: the slack is one frame again -> this goes RED.
#[test]
fn the_boot_root_cnode_region_keeps_the_whole_root_cnode_charge_back() {
    let regions = [(16 * MIB, 600u64 + microkernel::MODEL_KERNEL_OWN_FRAMES as u64), (0x4000_0000, 2048u64)];
    assert_eq!(microkernel::root_cnode_region(&regions), Some(1), "the largest region keeps the root CNode's frames");
    assert_eq!(microkernel::ROOT_CNODE_SLACK_FRAMES, microkernel::region_frames_for(microkernel::cnode_frames(microkernel::CNODE_MAX_BITS).expect("a size"), 1), "the root CNode charge plus its region's own header frame");
    assert!(microkernel::ROOT_CNODE_SLACK_FRAMES > 1, "a root CNode costs more than the one frame it used to");
    for bits in [4u8, 6, 8] {
        let mut k = Kernel::with_secret_and_memory(SECRET, &regions, &[]).expect("regions");
        attach(&mut k, &regions);
        let sizes: Vec<usize> = (0..regions.len()).map(|i| microkernel::region_untyped_frames(&regions, i).expect("frames")).collect();
        let rt = k.boot_root_task(&sizes, &devs(), bits);
        assert!(rt.is_ok(), "a root CNode of {bits} bits boots with the slack region_untyped_frames keeps back: {:?}", rt.err());
    }
    // the old rule, one frame back per region, is refused for a 64-slot root CNode
    let mut k = Kernel::with_secret_and_memory(SECRET, &regions, &[]).expect("regions");
    attach(&mut k, &regions);
    let old_sizes = [599usize, 2047];
    assert_eq!(k.boot_root_task(&old_sizes, &devs(), 6).err(), Some(BootError::Exhausted), "one frame of slack no longer holds the root CNode");
}

/// **A region that overlaps the kernel image (or the loader) is refused**, by one page or entirely, in front, behind or across it; a region right next to it is fine. Planted
/// fault `plant_mem_overlap_ok` (the reserved ranges are not looked at) -> RED.
#[test]
fn a_region_overlapping_the_kernel_image_is_refused() {
    let (img, len) = IMAGE;
    for (what, start, frames) in [
        ("inside the image", img + MIB, 16u64),
        ("exactly the image", img, len / 4096),
        ("across its start (one page over)", img - 4096 * 15, 16),
        ("across its end (one page over)", img + len - 4096, 16),
        ("swallowing it", img - MIB, (len + 2 * MIB) / 4096),
    ] {
        assert_eq!(Kernel::with_secret_and_memory(SECRET, &[(start, frames)], &[IMAGE]).err(), Some(MemError::OverlapsReserved), "{what}");
    }
    assert!(Kernel::with_secret_and_memory(SECRET, &[(img - (6 + microkernel::MODEL_KERNEL_OWN_FRAMES as u64) * 4096, 6 + microkernel::MODEL_KERNEL_OWN_FRAMES as u64)], &[IMAGE]).is_ok(), "a region ending exactly at the image is adjacent, not overlapping");
    assert!(Kernel::with_secret_and_memory(SECRET, &[(img + len, 6 + microkernel::MODEL_KERNEL_OWN_FRAMES as u64)], &[IMAGE]).is_ok(), "and so is one starting exactly at its end");
}

/// **Malformed region lists are refused by name.** None / zero frames, an unaligned start, a region below 1 MiB, overlapping or out-of-order regions, and more memory than the model manages.
#[test]
fn malformed_region_lists_are_refused_by_name() {
    let e = |r: &[(u64, u64)]| Kernel::with_secret_and_memory(SECRET, r, &[]).err();
    assert_eq!(e(&[]), Some(MemError::Empty));
    assert_eq!(e(&[(16 * MIB, 0)]), Some(MemError::Empty));
    assert_eq!(e(&[(16 * MIB + 1, 4)]), Some(MemError::Unaligned));
    assert_eq!(e(&[(MEM_FLOOR - 4096, 4)]), Some(MemError::BelowFloor));
    assert_eq!(e(&[(16 * MIB, 512), (16 * MIB + 4096, 4)]), Some(MemError::Overlap));
    assert_eq!(e(&[(64 * MIB, 4), (16 * MIB, 4)]), Some(MemError::Overlap), "out of order");
    assert_eq!(e(&[(16 * MIB, microkernel::MEM_MAX_FRAMES)]), Some(MemError::TooLarge));
    assert_eq!(e(&[(MEM_FLOOR, 4)]), Some(MemError::NoRoomForShareTable), "no region can hold the share table");
    assert!(e(&[(MEM_FLOOR, microkernel::MODEL_KERNEL_OWN_FRAMES as u64)]).is_none(), "exactly at the floor, with room for the share table, is fine");
}

/// **An untyped region never straddles two real regions.** Two regions that are adjacent in the model arena but NOT in memory: a boot asking for one untyped bigger than either
/// is `Exhausted` and changes nothing (a guard frame sits between them). Planted fault `plant_mem_no_guard` -> RED.
#[test]
fn an_untyped_region_cannot_straddle_two_real_regions() {
    let small = [(16 * MIB, 64 + microkernel::region_frames_for(microkernel::cnode_frames(4).expect("a size"), 1) as u64 + microkernel::MODEL_KERNEL_OWN_FRAMES as u64), (0x4000_0000, 64)];
    let mut k = Kernel::with_secret_and_memory(SECRET, &small, &[]).expect("two small regions");
    attach(&mut k, &small);
    let free = k.frames_free();
    assert_eq!(k.boot_root_task(&[100], &[], 4).err(), Some(BootError::Exhausted), "100 frames would have to span both 64-frame regions");
    assert_eq!(k.frames_free(), free, "a refused boot changes nothing");
    assert!(k.boot_root_task(&[64, 64], &[], 4).is_ok(), "each region whole is fine");
}

/// The default kernel is unchanged: model addresses are its physical addresses.
#[test]
fn the_default_kernel_keeps_its_model_addresses() {
    let mut k = Kernel::with_secret(SECRET);
    let rt = k.boot_root_task(&[8], &[], 4).expect("boot");
    assert_eq!(rt.info.untyped[0].phys % 4096, 0);
    assert!(rt.info.untyped[0].phys >= 0x1000_0000, "the default arena starts at 0x1000_0000");
}
