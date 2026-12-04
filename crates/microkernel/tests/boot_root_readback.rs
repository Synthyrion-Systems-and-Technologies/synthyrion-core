// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE BOOT ROOT CNODE READS BACK ITS CAPABILITIES ON A KERNEL OVER REAL MEMORY, AND A BOOT WITH NO OBJECT MEMORY IS REFUSED** (lane main_fix_arm_cnode_frames, 2026-11-05). The AArch64 EL1 image boots
//! a kernel built over REAL regions (`Kernel::init_in_with_memory_or_model`, the same as `Kernel::with_secret_and_memory`). Since HEAP-1 2a/2b the capability records (and since 2c the CNode's
//! header and slots) live in the frames of the CNode, written through the object-memory window the ARCH LAYER attaches (`Kernel::attach_object_memory`); a real-memory kernel has no host
//! emulation, so with no window every nonzero write was REFUSED and counted, and `A64-TEST bootroot-the-root-cnode-holds-exactly-what-the-information-declares` went RED: `boot_root_task` reported
//! the root, the untyped regions and the devices, and `cnode_lookup` returned EMPTY for every slot. No host test read a root CNode back on a kernel over real regions (the model arena has the
//! emulation), so none noticed. These tests do, with a test window over the regions at the AArch64 image's addresses (RAM at 0x4000_0000) and at x86 ones, and assert what `boot_readback`
//! asserts on the image; and a real-memory kernel with NO window must now REFUSE the boot (`BootError::NoObjectMemory`) instead of handing the root task an empty CNode.
//!
//! Planted fault `plant_boot_no_window_check` (the boot goes ahead with no object memory): the refusal test goes RED. The image side (the attach in `boot_aarch64/src/bootroot.rs`) is convicted by
//! the QEMU run: with the attach removed the image reports `bootroot-boot_root_task-admits-the-root FAIL`.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use microkernel::{BootDevice, BootError, Kernel};

#[path = "support/region_ram.rs"]
mod region_ram;
use region_ram::{attach, RegionRam};

const SECRET: [u8; 64] = *b"synt.microkernel.bootroot.rb.001synt.microkernel.bootroot.rb.001";
const MIB: u64 = 1 << 20;

fn devs() -> Vec<BootDevice> {
    vec![
        BootDevice { object: 0x0900_0000, rights: Rights::READ.union(Rights::WRITE) },
        BootDevice { object: 0x0800_0000, rights: Rights::READ },
        BootDevice { object: microkernel::IRQ_CONTROL_OBJECT, rights: Rights::WRITE },
    ]
}

fn boot_and_read_back(mut k: Kernel, regions: &[(u64, u64)], bits: u8, what: &str) {
    let sizes: Vec<usize> = (0..regions.len()).map(|i| microkernel::region_untyped_frames(regions, i).expect("a region keeps frames")).collect();
    attach(&mut k, regions);
    let rt = k.boot_root_task(&sizes, &devs(), bits).unwrap_or_else(|e| panic!("{what}: boot: {e:?}"));
    let rb = k.boot_readback(&rt);
    assert!(rb.only_task && rb.info_valid, "{what}: the boot information and the one task");
    assert!(rb.caps_ok, "{what}: the root CNode must hold exactly what the information declares (slots 1..{} filled)", rt.info.first_free);
    // and by hand: slot 0 empty, then one capability per declared object, the first free slot empty
    let first = rt.info.first_free as usize;
    let view = |i: usize| k.cnode_lookup(&rt.cnode, i).unwrap_or_else(|e| panic!("{what}: slot {i}: {e:?}"));
    assert!(view(0).is_none(), "{what}: slot 0 is empty");
    for i in 1..first {
        assert!(view(i).is_some(), "{what}: slot {i} of {first} declared must hold a capability");
    }
    assert!(view(first).is_none(), "{what}: the first free slot is empty");
    assert_eq!(k.object_memory_faults(), 0, "{what}: no object-memory access was refused");
    k.cspace_invariants().unwrap_or_else(|e| panic!("{what}: {e}"));
}

/// The model arena (the default kernel, with the host emulation): what the host suites run.
#[test]
fn the_root_cnode_reads_back_on_the_model_arena() {
    let mut k = Kernel::with_secret(SECRET);
    let rt = k.boot_root_task(&[512usize], &devs(), 6).expect("boot");
    let rb = k.boot_readback(&rt);
    assert!(rb.caps_ok, "the root CNode must hold exactly what the information declares");
}

/// A kernel over real regions at the AArch64 image's addresses (RAM at 0x4000_0000: one region, then two), with the window the image attaches.
#[test]
fn the_root_cnode_reads_back_over_real_regions_at_the_aarch64_addresses() {
    let one = [(0x4040_0000u64, 4096u64 + microkernel::ROOT_CNODE_SLACK_FRAMES as u64 + microkernel::SHARE_TABLE_FRAMES as u64)];
    boot_and_read_back(Kernel::with_secret_and_memory(SECRET, &one, &[(0x4000_0000, 0x40_0000)]).expect("one region"), &one, 6, "AArch64, one region");
    let two = [(0x4040_0000u64, 1024u64 + microkernel::SHARE_TABLE_FRAMES as u64), (0x5000_0000, 2048 + microkernel::ROOT_CNODE_SLACK_FRAMES as u64)];
    boot_and_read_back(Kernel::with_secret_and_memory(SECRET, &two, &[(0x4000_0000, 0x40_0000)]).expect("two regions"), &two, 6, "AArch64, two regions");
}

/// A kernel over real regions at x86 addresses, root CNodes of every size the boot supports.
#[test]
fn the_root_cnode_reads_back_over_real_regions_at_x86_addresses() {
    let regions = [(16 * MIB, 600u64 + microkernel::SHARE_TABLE_FRAMES as u64), (0x4000_0000, 2048u64)];
    for bits in [4u8, 6, 8] {
        boot_and_read_back(Kernel::with_secret_and_memory(SECRET, &regions, &[]).expect("regions"), &regions, bits, &format!("x86, root CNode of {bits} bits"));
    }
}

/// **A kernel over real memory with NO window cannot be booted**: the boot is refused (`NoObjectMemory`), nothing created, no task admitted, no frame taken; and after the window is attached the
/// same kernel boots. (Before this check the boot "succeeded" and the root task's CNode was empty: the AArch64 failure.) Planted fault `plant_boot_no_window_check` -> RED.
#[test]
fn a_real_memory_kernel_with_no_object_memory_refuses_the_boot() {
    let regions = [(0x4040_0000u64, 4096u64 + microkernel::ROOT_CNODE_SLACK_FRAMES as u64 + microkernel::SHARE_TABLE_FRAMES as u64)];
    let mut k = Kernel::with_secret_and_memory(SECRET, &regions, &[(0x4000_0000, 0x40_0000)]).expect("one region");
    let sizes: Vec<usize> = vec![microkernel::region_untyped_frames(&regions, 0).expect("frames")];
    assert_eq!(k.boot_root_task(&sizes, &devs(), 6).err(), Some(BootError::NoObjectMemory), "no window: the boot is refused");
    assert_eq!(k.task_count(), 0, "and admits no task");
    // the same kernel, once the arch layer attaches its window, boots and reads back
    attach(&mut k, &regions);
    let rt = k.boot_root_task(&sizes, &devs(), 6).expect("boot with a window");
    assert!(k.boot_readback(&rt).caps_ok);
    // and a window that does not cover the regions is the alarm: every record write is refused and counted
    let mut k2 = Kernel::with_secret_and_memory(SECRET, &regions, &[(0x4000_0000, 0x40_0000)]).expect("one region");
    k2.attach_object_memory(Box::new(RegionRam::new(&[(0x9000_0000, 16)]))).unwrap_or_else(|_| panic!("attached"));
    let rt2 = k2.boot_root_task(&sizes, &devs(), 6);
    assert!(k2.object_memory_faults() > 0, "a window over the wrong memory is counted: {rt2:?}");
}

/// **A CNode whose header the object memory refuses is not created** (HEAP-1 unit 2c; review of sched_2b2d, finding 2a): on a real-memory kernel whose window covers the wrong memory, retyping a
/// CNode is REFUSED, nothing is created, and the untyped keeps its frames; before, the retype answered a capability for a CNode that did not exist (its header write was dropped and counted).
#[test]
fn a_cnode_whose_header_the_memory_refuses_is_not_created() {
    let regions = [(0x4040_0000u64, 4096u64 + microkernel::ROOT_CNODE_SLACK_FRAMES as u64 + microkernel::SHARE_TABLE_FRAMES as u64)];
    let mut k = Kernel::with_secret_and_memory(SECRET, &regions, &[(0x4000_0000, 0x40_0000)]).expect("one region");
    attach(&mut k, &[(0x9000_0000, 16)]); // a window over memory the kernel does not own
    // HEADER-FRAMES-TOP-1 / ROOT-HEADER-SELF-1: the root's OWN header is the first thing written into its region, so a memory that refuses it refuses the root itself: no region, nothing created,
    // and the refusal is counted (it used to be the CNode's record that met the refusal)
    assert!(k.create_root_untyped(64).is_none(), "the header write is refused: no root region");
    assert!(k.object_memory_faults() > 0, "and counted");
    assert_eq!(k.untyped_invariants(), Ok(()), "nothing half-made");
}

/// **The object-memory window cannot be attached once a CNode or a capability record exists** (review of sched_2b2d, finding 8): their records live in the previous backing (the host emulation, or
/// nowhere on a real-memory kernel); the window would answer every read with whatever it holds there (zero) and the capabilities would be gone, silently. The attach is refused and the window handed
/// back; before any CNode exists it still attaches. Planted fault `plant_attach_after_records` (the guard is dropped) -> RED.
#[test]
fn the_object_memory_window_is_refused_once_a_cnode_exists() {
    let mut k = Kernel::with_secret(SECRET);
    let ut = k.create_root_untyped(64).expect("a region");
    let cn = k.retype(&ut, microkernel::RetypeKind::CNode { bits: 3 }, 1).expect("a CNode").remove(0);
    let regions = [(0x4040_0000u64, 64u64)];
    assert!(k.attach_object_memory(Box::new(region_ram::RegionRam::new(&regions))).is_err(), "a CNode exists: its header would be stranded, the attach is refused");
    // the kernel is unchanged: the CNode still reads
    assert!(k.cnode_lookup(&cn, 0).is_ok());
    // with nothing created, the attach works
    let mut fresh = Kernel::with_secret(SECRET);
    assert!(fresh.attach_object_memory(Box::new(region_ram::RegionRam::new(&regions))).is_ok());
}
