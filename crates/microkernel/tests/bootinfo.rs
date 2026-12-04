// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! B16 (lane X86-KERNEL): the boot protocol -- the boot information and a root task that holds every initial capability. Each test names the cargo feature
//! (a PLANT, never shipped) that turns it RED: `cargo test -p microkernel --test bootinfo --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_abi::SysResult;
use synthyrion_caps::{ObjKind, Rights};
use microkernel::{ImageDesc, 
    BootDevice, BootError, BootInfo, BootInfoError, Kernel, RetypeKind, NO_TASK, SLOT_FIRST_UNTYPED, SLOT_NULL, SLOT_ROOT_CNODE, SLOT_ROOT_TASK, SLOT_SCHEDULE, SLOT_SPAWN,
};

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.b16.boot.test.1synt.microkernel.b16.boot.test.1")
}

fn devs() -> Vec<BootDevice> {
    vec![
        BootDevice { object: 0x10, rights: Rights::READ.union(Rights::WRITE) },
        BootDevice { object: 0x11, rights: Rights::READ },
    ]
}

/// **No frame the boot carved stays with the kernel.** The frames taken from the allocator are exactly the regions plus the frames of the root CNode (`cnode_frames`),
/// every region is a capability in the root CNode at the slot the boot information names, and every one of them is fully usable. Planted fault
/// `plant_boot_holdback`: the last region is carved and described but never installed -> RED.
#[test]
fn every_boot_region_is_a_capability_in_the_root_cnode() {
    let mut k = kernel();
    let before = k.frames_free();
    let rt = k.boot_root_task(&[8, 4, 16], &devs(), 6).expect("boot");
    assert_eq!(before - k.frames_free(), 8 + 4 + 16 + microkernel::region_frames_for(microkernel::cnode_frames(6).expect("a size"), 1), "regions plus the frames of the root CNode (every slot charged full): nothing else was taken, nothing was held back");
    let dump = k.cnode_dump(&rt.cnode).expect("the root CNode is readable with its own capability");
    for (u, cap) in rt.info.untyped.iter().zip(&rt.untyped) {
        let v = dump[u.slot].clone().unwrap_or_else(|| panic!("slot {} of the root CNode is empty: the region was carved but never handed over", u.slot));
        assert_eq!((v.kind, v.object), (ObjKind::Memory, cap.object()));
        assert_eq!(k.untyped_free_frames(cap), Some(u.frames), "the region is whole and usable");
        assert_eq!(k.untyped_phys(cap), Some(u.phys));
    }
    let mut frames: Vec<usize> = rt.info.untyped.iter().map(|u| u.frames).collect();
    frames.sort();
    // what the root task may USE: each region less its own header frame (HEADER-FRAMES-TOP-1)
    let h = microkernel::hdr_frames_for(1);
    assert_eq!(frames, vec![4 - h, 8 - h, 16 - h]);
    assert!(rt.info.untyped.windows(2).all(|w| w[0].phys < w[1].phys), "ascending physical order");
}

/// **The root CNode holds exactly what the boot information names.** The fixed slots are the task, the CNode and the schedule authority, then the untypeds,
/// then the devices; every other slot is empty. Planted fault `plant_boot_extracap`: an undeclared capability is installed -> RED.
#[test]
fn the_root_cnode_holds_exactly_the_declared_capabilities() {
    let mut k = kernel();
    let rt = k.boot_root_task(&[8, 8], &devs(), 6).expect("boot");
    let dump = k.cnode_dump(&rt.cnode).expect("dump");
    assert_eq!(dump.len(), 64);
    assert!(dump[SLOT_NULL].is_none(), "slot 0 is the null slot");
    let t = dump[SLOT_ROOT_TASK].clone().expect("its own task");
    assert_eq!((t.kind, t.object), (ObjKind::Task, rt.info.root_task));
    let c = dump[SLOT_ROOT_CNODE].clone().expect("its own cnode");
    assert_eq!((c.kind, c.object), (ObjKind::Memory, rt.cnode.object()));
    assert!(dump[SLOT_SCHEDULE].is_some());
    let filled: Vec<usize> = dump.iter().enumerate().filter(|(_, s)| s.is_some()).map(|(i, _)| i).collect();
    let declared: Vec<usize> = (1..rt.info.first_free).collect();
    assert_eq!(filled, declared, "every filled slot is declared by the boot information, and every declared slot is filled; nothing else");
    assert_eq!(rt.info.first_free, SLOT_FIRST_UNTYPED + 2 + 2);
    for (d, cap) in rt.info.devices.iter().zip(&rt.devices) {
        let v = dump[d.slot].clone().expect("device slot");
        // the boot description names a plain device by its id; the slot and the capability hold the object id of that device (its own range, never the raw number, never a line)
        let object = microkernel::device_object(d.object).unwrap_or(d.object);
        assert_eq!((v.kind, v.object, v.rights.bits()), (ObjKind::Device, object, d.rights));
        assert_eq!(cap.object(), object);
    }
}

/// **The kernel admits exactly one task, and it can build from what it was given.** The root task is the only task; it holds the highest priority authority
/// (so it can delegate); it retypes frames out of its first untyped.
#[test]
fn the_root_task_is_the_only_task_and_can_build_from_its_untyped() {
    let mut k = kernel();
    assert_eq!(k.task_count(), 0);
    assert!(k.boot_info().is_none());
    let rt = k.boot_root_task(&[8], &[], 4).expect("boot");
    assert_eq!(k.task_count(), 1, "the kernel admitted exactly the root task");
    assert_eq!(k.boot_info(), Some(&rt.info));
    assert_eq!(k.task_mcp(rt.info.root_task), Some(255), "the root of the priority delegation chain");
    let frames = k.retype(&rt.untyped[0], RetypeKind::Frame, 3).expect("the root task retypes its untyped");
    assert_eq!(frames.len(), 3);
    assert_eq!(k.untyped_free_frames(&rt.untyped[0]), Some(8 - microkernel::hdr_frames_for(1) - 3), "the region: its frames less its own header frame less the three retyped");
    assert_eq!(k.set_task_priority(rt.info.root_task, &rt.task, &rt.task, 200), SysResult::Ok(200));
    rt.info.validate().expect("what the kernel built is valid");
}

/// **A kernel boots its root task once.** A second boot is refused and changes nothing (no frames taken, no second task). Planted fault `plant_boot_twice`:
/// the second boot goes through -> RED.
#[test]
fn a_second_boot_is_refused_and_changes_nothing() {
    let mut k = kernel();
    let first = k.boot_root_task(&[4], &[], 4).expect("first boot");
    let free = k.frames_free();
    assert_eq!(k.boot_root_task(&[4], &[], 4).err(), Some(BootError::AlreadyBooted));
    assert_eq!(k.frames_free(), free);
    assert_eq!(k.task_count(), 1);
    assert_eq!(k.boot_info(), Some(&first.info));
}

/// **A refused boot changes nothing and the kernel can still boot.** Too few CNode slots, no regions, a zero region, and a region the allocator cannot
/// provide all leave the frame count and the task table as they were -- including the regions carved before the one that failed.
#[test]
fn a_refused_boot_changes_nothing_and_a_later_boot_still_works() {
    let mut k = kernel();
    let free = k.frames_free();
    assert_eq!(k.boot_root_task(&[4, 4], &devs(), 2).err(), Some(BootError::BadCnode), "6 slots needed, 4 exist");
    assert_eq!(k.boot_root_task(&[], &[], 4).err(), Some(BootError::BadRegions));
    assert_eq!(k.boot_root_task(&[4, 0], &[], 4).err(), Some(BootError::BadRegions));
    assert_eq!(k.boot_root_task(&[4], &[], 0).err(), Some(BootError::BadCnode));
    assert_eq!(k.boot_root_task(&[4], &[], 9).err(), Some(BootError::BadCnode));
    assert_eq!(k.boot_root_task(&[4, usize::MAX / 2], &[], 4).err(), Some(BootError::Exhausted), "the second region cannot be carved: the first is given back");
    assert_eq!(k.frames_free(), free, "nothing leaked");
    assert_eq!(k.task_count(), 0);
    assert!(k.boot_info().is_none());
    assert!(k.boot_root_task(&[4], &[], 4).is_ok());
}

/// **The same device cannot be handed over twice.** Planted fault `plant_boot_dupdevice`: the duplicate check is gone -> RED.
#[test]
fn a_device_named_twice_is_refused() {
    let mut k = kernel();
    let twice = [devs()[0], devs()[0]];
    assert_eq!(k.boot_root_task(&[4], &twice, 4).err(), Some(BootError::DuplicateDevice));
    assert_eq!(k.task_count(), 0);
}

fn sample() -> BootInfo {
    let mut k = kernel();
    k.boot_root_task(&[8, 4, 16], &devs(), 6).expect("boot").info
}

/// **The boot information round-trips and a received one is not trusted.** Every strict prefix (a truncation), a flipped magic, a wrong version, an inflated
/// count, trailing bytes, a repeated slot and overlapping regions are all refused by `decode`. Planted faults: `plant_boot_decode_trust` (decode skips
/// `validate`) and `plant_boot_overlap` (validate skips the overlap check) -> RED.
#[test]
fn the_boot_information_round_trips_and_every_malformed_form_is_refused() {
    let info = sample();
    let bytes = info.encode();
    assert_eq!(BootInfo::decode(&bytes), Ok(info.clone()));
    for n in 0..bytes.len() {
        assert!(BootInfo::decode(&bytes[..n]).is_err(), "a prefix of {n} bytes must be refused");
    }
    let mut extra = bytes.clone();
    extra.extend_from_slice(&[0; 8]);
    assert_eq!(BootInfo::decode(&extra), Err(BootInfoError::Length));
    let mut bad_magic = bytes.clone();
    bad_magic[0] ^= 1;
    assert_eq!(BootInfo::decode(&bad_magic), Err(BootInfoError::Magic));
    let set = |b: &[u8], word: usize, v: u64| {
        let mut o = b.to_vec();
        o[word * 8..word * 8 + 8].copy_from_slice(&v.to_le_bytes());
        o
    };
    assert_eq!(BootInfo::decode(&set(&bytes, 1, 1)), Err(BootInfoError::Version), "version 1 (no image descriptor) is no longer spoken");
    assert_eq!(BootInfo::decode(&set(&bytes, 1, 3)), Err(BootInfoError::Version), "a version from the future");
    assert_eq!(BootInfo::decode(&set(&bytes, 5, 1 << 40)), Err(BootInfoError::Count), "an inflated count is refused before anything is allocated");
    assert_eq!(BootInfo::decode(&set(&bytes, 3, 0)), Err(BootInfoError::Count), "a zero-slot CNode");
    assert_eq!(BootInfo::decode(&set(&bytes, 7, 9)), Err(BootInfoError::Slot), "the first untyped is not at slot 4");
    assert_eq!(BootInfo::decode(&set(&bytes, 10, 5)), Err(BootInfoError::Slot), "a repeated slot");
    assert_eq!(BootInfo::decode(&set(&bytes, 4, 99)), Err(BootInfoError::Slot), "first_free past the last filled slot");
    // overlap: the second region starts inside the first
    let first_phys = info.untyped[0].phys;
    assert_eq!(BootInfo::decode(&set(&bytes, 12, first_phys + 4096)), Err(BootInfoError::Region), "overlapping regions");
    assert_eq!(BootInfo::decode(&set(&bytes, 8, 0)), Err(BootInfoError::Region), "a zero-frame region");
}

/// **Once the root task exists the kernel admits nobody on its own.** The ungated spawns (`spawn`, `spawn_weighted`, `spawn_rt`) return `NO_TASK` and create
/// nothing; the spawn authority in the root CNode (slot 4) still creates a task, a READ-only or forged one does not, and BEFORE the boot the ungated spawn
/// works as ever. Planted fault `plant_boot_spawnopen`: the ungated spawn ignores the boot -> RED.
#[test]
#[allow(deprecated)] // the ungated spawns are exactly what is under test
fn after_the_boot_only_the_spawn_authority_creates_tasks() {
    let mut k = kernel();
    assert_ne!(k.spawn(), NO_TASK, "before the boot the retained boot spawn works");
    let mut k = kernel();
    let rt = k.boot_root_task(&[24], &[], 4).expect("boot");
    assert_eq!(k.task_count(), 1);
    assert_eq!(k.spawn(), NO_TASK);
    assert_eq!(k.spawn_weighted(3), NO_TASK);
    assert_eq!(k.spawn_rt(10, 5), NO_TASK);
    assert_eq!(k.task_count(), 1, "the refused spawns created nothing");
    let dump = k.cnode_dump(&rt.cnode).expect("dump");
    assert_eq!(dump[SLOT_SPAWN].as_ref().map(|v| v.object), Some(Kernel::SPAWN_OBJECT), "the root task holds the spawn authority in slot 4");
    // REPLACED RULE (TASK-HEAP-ROW-BOUND-1 (e) amended: the hand-off closes the authorised spawn). The old assertion was:
    //   let t = k.spawn_authorized(&rt.spawn, false, 2).expect("the spawn authority still creates tasks"); assert_ne!(t, NO_TASK); assert_eq!(k.task_count(), 2);
    // After the hand-off the spawn authority no longer makes a task out of nothing: a task is retyped out of the root's untyped (the seL4 way), which is not a heap row.
    assert_eq!(k.spawn_authorized(&rt.spawn, false, 2), Err(SysResult::Denied), "after the hand-off even the spawn authority creates no task out of nothing");
    assert_eq!(k.task_count(), 1);
    let t = k.retype(&rt.untyped[0], RetypeKind::Task, 1).ok().and_then(|v| v.first().and_then(|c| k.retyped_task_id(c))).expect("a task is retyped out of the root's untyped");
    assert_ne!(t, NO_TASK);
    assert_eq!(k.task_count(), 2);
    let ro = k.sealed_spawn_cap(Rights::READ);
    assert_eq!(k.spawn_authorized(&ro, false, 1), Err(SysResult::Denied), "a READ-only authority cannot spawn");
    let forged = Kernel::with_secret(*b"another.kernel.secret.xxxxxxxxxxanother.kernel.secret.xxxxxxxxxx").sealed_spawn_cap(Rights::WRITE);
    assert_eq!(k.spawn_authorized(&forged, false, 1), Err(SysResult::Denied));
    assert_eq!(k.task_count(), 2);
}

/// **AFTER THE HAND-OFF NO TASK ROW IS MADE BY A SPAWN** (TASK-HEAP-ROW-BOUND-1 (e), amended: B). A kernel that is never sealed would keep `spawn_authorized` open, so the hand-off closes it: afterwards EVERY
/// spawn path is refused (`spawn`, `spawn_weighted`, `spawn_rt` answer `NO_TASK`; `spawn_authorized`, `spawn_authorized_rt` answer `Denied`, whoever holds the authority) and a task comes
/// only from `retype`. Planted fault `plant_boot_authspawn_open`: the authorised spawn ignores the hand-off -> RED.
#[test]
#[allow(deprecated)] // the ungated spawns are exactly what is under test
fn after_the_hand_off_every_spawn_path_is_refused_and_a_task_comes_only_from_retype() {
    let mut k = kernel();
    let rt = k.boot_root_task(&[24], &[], 4).expect("boot");
    let n = k.task_count();
    assert_eq!(k.spawn(), NO_TASK);
    assert_eq!(k.spawn_weighted(3), NO_TASK);
    assert_eq!(k.spawn_rt(10, 5), NO_TASK);
    assert_eq!(k.spawn_authorized(&rt.spawn, false, 1), Err(SysResult::Denied));
    assert_eq!(k.spawn_authorized(&rt.spawn, true, 1), Err(SysResult::Denied));
    assert_eq!(k.spawn_authorized_rt(&rt.spawn, false, 10, 100), Err(SysResult::Denied));
    assert_eq!(k.task_count(), n, "no spawn path made a row");
    assert!(k.retype(&rt.untyped[0], RetypeKind::Task, 1).is_ok(), "retype out of the root's untyped still makes a task");
    assert_eq!(k.task_count(), n + 1);
}

// ───────────────────────────────────────── SCHED-DOMAIN-1 at the boot path ─────────────────────────────────────────

const BOX: u64 = 0xA000_0000;

/// **The boot arms domain isolation; the root task does not have to remember to.** After `boot_root_task` the kernel is armed and (one task, one partition)
/// `SingleDomain`. A confined task released by the spawn authority parks, and placing it in a box while no partition schedule exists is `Denied` and leaves
/// it parked -- a second partition would put the kernel on the global scheduler, which leaks timing across partitions. Installing a schedule with the schedule
/// authority from slot 3 makes the same placement fine, and the schedule cannot then be reset away.
/// Planted fault `plant_boot_unarmed`: the boot does not arm -> RED.
#[test]
fn the_boot_arms_domain_isolation_so_a_second_partition_needs_a_schedule() {
    use microkernel::{DomainIsolation, KERNEL_ASPACE_ROOT, Window};
    let mut k = kernel();
    assert!(!k.domain_isolation_armed(), "control: a fresh kernel is not armed");
    let rt = k.boot_root_task(&[24], &[], 4).expect("boot");
    assert!(k.domain_isolation_armed(), "the boot armed it");
    assert_eq!(k.domain_isolation(), DomainIsolation::SingleDomain);

    let sandbox = k.sealed_sandbox_cap(Rights::WRITE);
    // (was `spawn_authorized(&rt.spawn, true, 1)`: after the hand-off a confined task is retyped out of the root's untyped, and a retyped task is born parked)
    let boxed = k.retype(&rt.untyped[0], RetypeKind::Task, 1).ok().and_then(|v| v.first().and_then(|c| k.retyped_task_id(c))).expect("a confined task parks");
    assert_eq!(k.place_authorized(&sandbox, boxed, BOX), Err(SysResult::Denied), "a second partition without a schedule is refused");
    assert!(k.awaiting_placement(boxed), "and the task stays parked");
    assert_eq!(k.domain_isolation(), DomainIsolation::SingleDomain);

    let windows = vec![Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }, Window { partition: BOX, ticks: 1 }];
    assert_eq!(k.set_partition_schedule_sealed(&rt.schedule, windows), SysResult::Ok(2), "the schedule authority the boot handed over installs the schedule");
    assert_eq!(k.place_authorized(&sandbox, boxed, BOX), Ok(true), "with a schedule the same placement is fine");
    assert_eq!(k.domain_isolation(), DomainIsolation::Partitioned);
    assert_eq!(k.reset_partition_schedule_sealed(&rt.schedule), SysResult::Denied, "and it cannot be reset away while two partitions exist");
}

/// **A boot that would start the system `Unprotected` is refused, and changes nothing.** The kernel already holds a task in a box and one in the kernel
/// partition, with no schedule: the root task would make it unprotected (or it already is). The boot returns the named error, takes no frame, admits no
/// task, leaves the kernel unarmed and unbooted. With a schedule installed first, the same kernel boots fine and is `Partitioned`.
/// Planted fault `plant_boot_unprotected_ok`: the pre-check is gone, so the arming refuses only after the regions were carved -> RED (frames leaked).
#[test]
#[allow(deprecated)] // the control kernel needs a kernel-partition task, as the idle task is
fn a_boot_that_would_start_unprotected_is_refused_and_changes_nothing() {
    use microkernel::{DomainIsolation, KERNEL_ASPACE_ROOT, Window};
    let mut k = kernel();
    let (sp, sb, sched) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE), k.sealed_schedule_cap(Rights::WRITE));
    let _kt = k.spawn();
    let b = k.spawn_authorized(&sp, true, 1).expect("a confined task parks");
    assert_eq!(k.place_authorized(&sb, b, BOX), Ok(true), "unarmed: nothing refuses");
    assert_eq!(k.domain_isolation(), DomainIsolation::Unprotected, "control: two partitions and no schedule");

    let (free, tasks) = (k.frames_free(), k.task_count());
    assert_eq!(k.boot_root_task(&[8, 4], &devs(), 6).err(), Some(BootError::Unprotected));
    assert_eq!(k.frames_free(), free, "no frame was taken (nothing leaked)");
    assert_eq!(k.task_count(), tasks, "no root task was admitted");
    assert!(k.boot_info().is_none() && !k.domain_isolation_armed(), "unbooted and unarmed");

    assert_eq!(k.set_partition_schedule_sealed(&sched, vec![Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }, Window { partition: BOX, ticks: 1 }]), SysResult::Ok(2));
    let rt = k.boot_root_task(&[8, 4], &devs(), 6).expect("with a partition schedule the same kernel boots");
    assert!(k.domain_isolation_armed() && k.domain_isolation() == DomainIsolation::Partitioned);
    assert_eq!(k.task_count(), tasks + 1);
    let _ = rt;
}

/// F24: `boot_readback` is the one verdict about a boot. After a good boot all three facts hold; after the boot of a SECOND task by the spawn authority `only_task` is false (the read-back
/// sees what is in the kernel, not what the call returned); and a boot information that was altered after the fact no longer round-trips.
#[test]
fn boot_readback_says_what_the_kernel_holds_after_the_boot() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.bootinfo.test.1synt.microkernel.bootinfo.test.1");
    let rt = k.boot_root_task(&[24, 4], &[], 6).expect("a boot");
    assert_eq!(k.boot_readback(&rt), microkernel::BootReadback { only_task: true, info_valid: true, caps_ok: true });
    let second = k.retype(&rt.untyped[0], microkernel::RetypeKind::Task, 1).ok().and_then(|v| v.first().and_then(|c| k.retyped_task_id(c))).expect("a task object");
    assert!(k.admit_task_object(&rt.spawn, second, false).is_ok());
    let rb = k.boot_readback(&rt);
    assert!(!rb.only_task, "a second task is in the kernel now");
    assert!(rb.info_valid && rb.caps_ok);
    let mut altered = rt;
    altered.info.first_free += 1;
    let rb = k.boot_readback(&altered);
    assert!(!rb.caps_ok, "the CNode no longer holds what the altered information declares");
}

/// **F28a U3: the root task's two endpoint capabilities on the second task.** `boot_endpoint_pair` installs a WRITE slot and a READ-only slot right after the declared ones; a gate `send`
/// through the READ-only slot is DENIED and nothing is queued, through the WRITE slot it is delivered, and the slots are where the boot information's `first_free` says. Planted fault
/// `plant_boot_ep_readable_writes`: the "read-only" slot carries WRITE -> the first send is delivered -> RED.
#[test]
fn the_boot_endpoint_pair_denies_the_read_only_send_and_delivers_the_write_send() {
    use microkernel::{GateCall, UserMem};
    struct NoMem;
    impl UserMem for NoMem {
        fn read(&self, _: u64, _: &mut [u8]) -> bool {
            false
        }
        fn write(&mut self, _: u64, _: &[u8]) -> bool {
            false
        }
    }
    let mut k = kernel();
    let rt = k.boot_root_task(&[24, 8], &devs(), 6).expect("boot");
    let second = k.retype(&rt.untyped[0], RetypeKind::Task, 1).ok().and_then(|v| v.first().and_then(|c| k.retyped_task_id(c))).expect("a second task");
    k.admit_task_object(&rt.spawn, second, false).expect("admit");
    let (w, r) = (rt.info.first_free + 3, rt.info.first_free + 7);
    assert_eq!(k.boot_endpoint_pair(&rt, second, rt.info.first_free - 1, r), Err(BootError::BadCnode), "a slot under the declared ones is refused");
    k.boot_endpoint_pair(&rt, second, w, r).expect("the pair is installed");
    
    let send = |k: &mut Kernel, slot: usize| k.kernel_gate(rt.info.root_task, GateCall { selector: 1, cptr: slot as u64, depth: 6, args: [0xC0DE, 0, 0, 0] }, &mut NoMem).status;
    assert_eq!(send(&mut k, r), microkernel::gate_st::DENIED, "a READ-only endpoint capability cannot send");
    assert_eq!(send(&mut k, w), microkernel::gate_st::OK, "the WRITE one can");
    #[allow(deprecated)]
    let got = k.syscall(second, synthyrion_abi::Request { call: synthyrion_abi::Syscall::Recv, cap: Kernel::endpoint_cap(second, Rights::READ), args: [0; 4] });
    assert!(matches!(got, SysResult::Ok(0xC0DE)), "exactly the WRITE send was delivered to the second task: {got:?}");
}

// ---- F24 bootinfo image (version 2, lane f24_bootinfo_image, 2026-11-04) ----

fn image() -> ImageDesc {
    let mut sha = [0u64; 8];
    for (i, w) in sha.iter_mut().enumerate() {
        *w = 0xA0A0_A0A0_A0A0_A0A0 ^ (i as u64) << 8;
    }
    ImageDesc { addr: 0x0030_1000, len: 257, sha512: sha }
}

/// **The boot information carries the child image descriptor, and it survives encode / decode exactly.** The descriptor sits in a fixed 10-word trailer at `image_word_index(untyped, devices)`: the
/// words a root task reads straight out of the page are the address, the length and the 64 digest bytes (eight little-endian words). Planted fault `plant_boot_image_dropped` (decode throws it away) -> RED.
#[test]
fn the_image_descriptor_round_trips_at_its_fixed_word_position() {
    let mut k = kernel();
    let rt = k.boot_root_task(&[8, 4], &devs(), 6).expect("boot");
    assert_eq!(rt.info.image, ImageDesc::NONE, "the boot itself names no image");
    assert_eq!(k.set_boot_image(&rt.schedule, image()), Ok(()));
    let info = k.boot_info().cloned().expect("the kernel's boot information");
    assert_eq!(info.image, image());
    let bytes = info.encode();
    assert_eq!(BootInfo::decode(&bytes), Ok(info.clone()), "the whole information round-trips with the descriptor");
    assert_eq!(BootInfo::decode(&bytes).map(|i| i.image), Ok(image()), "and the descriptor is what was named");
    let at = microkernel::image_word_index(info.untyped.len(), info.devices.len());
    assert_eq!(bytes.len(), (at + microkernel::IMAGE_DESC_WORDS) * 8, "the trailer is the last ten words");
    let w = |i: usize| u64::from_le_bytes(bytes[i * 8..i * 8 + 8].try_into().unwrap());
    assert_eq!((w(at), w(at + 1)), (0x0030_1000, 257));
    for i in 0..8 {
        assert_eq!(w(at + 2 + i), image().sha512[i], "digest word {i}");
    }
    assert_eq!(k.boot_info().map(|i| i.image), Some(image()), "the kernel keeps what it told the root");
}

/// **A boot that names no image says so with an all-zero descriptor, and the plain `boot_root_task` is exactly that.**
#[test]
fn a_boot_that_names_no_image_carries_the_zero_descriptor() {
    let info = sample();
    assert_eq!(info.image, ImageDesc::NONE);
    assert!(!info.image.is_named());
    assert!(image().is_named());
    assert_eq!(BootInfo::decode(&info.encode()).map(|i| i.image), Ok(ImageDesc::NONE));
}

/// **A descriptor that is not wholly absent and not a bounded range is refused at the boot and at validate**: a zero length with an address or a digest, a length over the bound, a range that wraps. A refused
/// boot changes nothing. Planted fault `plant_boot_image_unvalidated` (neither the boot nor `validate` looks at it) -> RED.
#[test]
fn a_malformed_image_descriptor_is_refused_and_a_refused_boot_changes_nothing() {
    let mut k = kernel();
    assert_eq!(k.set_boot_image(&k.sealed_schedule_cap(Rights::WRITE), image()), Err(BootError::NotBooted), "before the boot there is nothing to name an image in");
    let rt = k.boot_root_task(&[4], &[], 4).expect("boot");
    let mut bad = image();
    bad.len = 0; // a digest and an address with no length
    assert_eq!(k.set_boot_image(&rt.schedule, bad), Err(BootError::BadImage), "no length but an address and a digest");
    let mut big = image();
    big.len = microkernel::MAX_BOOT_IMAGE + 1;
    assert_eq!(k.set_boot_image(&rt.schedule, big), Err(BootError::BadImage), "over the bound");
    let mut wrap = image();
    wrap.addr = u64::MAX - 10;
    assert_eq!(k.set_boot_image(&rt.schedule, wrap), Err(BootError::BadImage), "the range wraps");
    assert_eq!(k.set_boot_image(&k.sealed_task_cap(rt.info.root_task, Rights::WRITE), image()), Err(BootError::NoAuthority), "not the schedule authority");
    assert_eq!(k.boot_info().map(|i| i.image), Some(ImageDesc::NONE), "every refusal changed nothing");
    // the same rule on what a root received
    let ok = BootInfo { image: image(), ..sample() };
    assert_eq!(ok.validate(), Ok(()));
    for (what, i) in [("zero length, nonzero digest", bad), ("over the bound", big), ("wraps", wrap)] {
        assert_eq!(BootInfo { image: i, ..ok.clone() }.validate(), Err(BootInfoError::Image), "{what}");
    }
    assert_eq!(k.set_boot_image(&rt.schedule, image()), Ok(()), "a well-formed descriptor is named");
    assert_eq!(k.set_boot_image(&rt.schedule, image()), Err(BootError::BadImage), "the image is named once");
}

/// **The image index is bounded, and a count that would not be is refused before any index is formed.** At the maximum counts (64 untyped, 64 devices) the descriptor sits at word 391 and the length check is exact; one past the maximum, and a count of `u64::MAX` (which would overflow any unchecked index), are refused as `Count`, never read.
#[test]
fn image_index_is_bounded_and_oversized_counts_are_refused_before_any_index() {
    assert_eq!(microkernel::image_word_index(64, 64), 7 + 3 * 128);
    let mut bytes = sample().encode();
    let set = |b: &mut Vec<u8>, i: usize, v: u64| b[i * 8..i * 8 + 8].copy_from_slice(&v.to_le_bytes());
    // at the maximum counts: the length rule is exact (too short is Length, never a wrong-word read)
    set(&mut bytes, 5, 64);
    set(&mut bytes, 6, 64);
    assert_eq!(BootInfo::decode(&bytes), Err(BootInfoError::Length));
    bytes.resize((microkernel::image_word_index(64, 64) + microkernel::IMAGE_DESC_WORDS) * 8, 0);
    assert_ne!(BootInfo::decode(&bytes), Err(BootInfoError::Length), "the exact length passes the length rule");
    for (nu, nd) in [(65u64, 0u64), (0, 65), (u64::MAX, 0), (0, u64::MAX), (u64::MAX, u64::MAX)] {
        set(&mut bytes, 5, nu);
        set(&mut bytes, 6, nd);
        assert_eq!(BootInfo::decode(&bytes), Err(BootInfoError::Count), "counts {nu},{nd} are refused as Count before any index is formed");
    }
}
