// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! B13 (lane X86-KERNEL): ASID pools, 2 MiB / 1 GiB frames and cache maintenance as kernel objects behind capabilities. The DECISIONS are `synthyrion_vmm::{asid,bigpage,cachemaint}`
//! (host-tested against models there); these tests prove the KERNEL uses them. Each test names the cargo feature (a PLANT, never shipped) that turns it RED:
//! `cargo test -p microkernel --test b13_objects --features <plant>`.
#![forbid(unsafe_code)]

use synthyrion_caps::Rights;
use synthyrion_vmm::asid::SwitchKind;
use synthyrion_vmm::bigpage::PageSize;
use microkernel::{FlushError, Kernel, ObjError, RetypeKind, RevokeStep};

/// Arena frames one legacy tree costs at its first map: `TABLE_COST_FRAMES (2) * (1 root + 3 tables + 1 spare record frame)` (F28d unit A; MEASURED in `frames_reclaimed.rs`).
const LEGACY_TREE_FRAMES: usize = 2 * (1 + 3 + 1);
/// The 2 MiB and 1 GiB maps of the unmap test sit at other addresses in the same tree: up to four more tables (a PDPT, two PDs, a PT), each a pair of frames.
const LEGACY_MORE_TABLES: usize = 2 * 4;

const M2: u64 = 2 << 20;

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.b13.objects.t01synt.microkernel.b13.objects.t01")
}

fn revoke_all(k: &mut Kernel, ut: &MicrokernelCap) {
    for _ in 0..64 {
        if let Ok(RevokeStep::Done { .. }) = k.revoke_untyped_step(ut, 8) {
            return;
        }
    }
    panic!("revoke did not finish");
}

type MicrokernelCap = synthyrion_capauth::SealedCap;

/// **A 2 MiB frame is naturally aligned, and the padding is CHARGED to the region.** Three plain frames first (watermark 3), then a 2 MiB frame: its physical base is a
/// multiple of 2 MiB, the region is charged `padding + 512` frames (it is full afterwards: 3 + 509 + 512 = 1024), the tiling invariant holds, and revoking the region
/// returns the padding with the object. Planted faults: `plant_big_retype_unaligned` (the object lands on the watermark) and `plant_big_pad_uncharged` (the padding is
/// not charged, so the tiling breaks) -> RED.
#[test]
fn a_two_mib_frame_is_naturally_aligned_and_its_padding_is_charged_to_the_region() {
    let mut k = kernel();
    let root = k.create_root_untyped_for(1024, 8).expect("a 1024-frame region");
    k.retype(&root, RetypeKind::Frame, 3).expect("three plain frames: the watermark is not aligned");
    let big = k.retype(&root, RetypeKind::Frame2M, 1).expect("a 2 MiB frame fits: padding + 512 <= 1021");
    assert_eq!(k.frame_size(&big[0]), Some(PageSize::M2));
    let base = k.frame_base(&big[0]).expect("a frame has a base");
    assert_eq!(base % M2, 0, "the 2 MiB frame is naturally aligned (base {base:#x})");
    assert_eq!(k.untyped_invariants(), Ok(()), "the children still tile the region exactly, padding included");
    assert_eq!(k.untyped_free_frames(&root), Some(0), "3 plain + padding + 512 fill the 1024-frame region: the padding is charged, not given away");
    assert_eq!(k.retype(&root, RetypeKind::Frame2M, 1).err(), Some(ObjError::Exhausted), "no room for another");
    assert_eq!(k.untyped_free_frames(&root), Some(0), "a refused retype changes nothing");
    revoke_all(&mut k, &root);
    assert_eq!(k.untyped_free_frames(&root), Some(1024), "revoking returns the padding with the objects");
    assert_eq!(k.untyped_invariants(), Ok(()));
    assert!(k.frame_size(&big[0]).is_none(), "the capability is dead");
}

/// **A 1 GiB frame needs a 1 GiB region.** The kernel's modelled arena is 256 MiB, so a 1 GiB retype is `Exhausted` and changes nothing; the decision (natural alignment, padding,
/// the refusal) is the same `synthyrion_vmm::bigpage::retype_base` a larger arena would use, proven there for the 1 GiB size.
#[test]
fn a_one_gib_frame_does_not_fit_the_modelled_arena_and_changes_nothing() {
    let mut k = kernel();
    let root = k.create_root_untyped_for(2048, 1).expect("a region");
    assert_eq!(k.retype(&root, RetypeKind::Frame1G, 1).err(), Some(ObjError::Exhausted));
    assert_eq!(k.untyped_free_frames(&root), Some(2048));
    assert_eq!(k.untyped_invariants(), Ok(()));
    assert!(k.retype(&root, RetypeKind::Frame, 1).is_ok(), "the region is still usable");
}

/// A task placed in a box (its own address space), ready for `map_frame`.
fn task_in_box(k: &mut Kernel, box_root: u64) -> u64 {
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.place_authorized(&sb, t, box_root), Ok(true));
    t
}

const VA2: u64 = 0x4000_0000; // 2 MiB (and 1 GiB) aligned
const GB: u64 = 1 << 30;

/// **A 2 MiB frame maps as ONE leaf, translates through it, and its mapping goes with the object.** Writable at a 2 MiB-aligned address: the translation of any byte inside is
/// `base + offset`, the byte past the end is unmapped, the frame reports one writable mapping. A misaligned or non-canonical address is `Invalid`, a second mapping at the same address
/// and a 4 KiB page inside the range are `Occupied`, and revoking the region removes the mapping. Planted fault `plant_big_misaligned_ok` is covered by the decision tests; this test
/// goes RED with `plant_big_map_nocheck` (the second mapping is not diagnosed as `Occupied`).
#[test]
fn a_two_mib_frame_maps_as_one_leaf_and_its_mapping_goes_with_the_object() {
    let mut k = kernel();
    let root = k.create_root_untyped(2048).expect("region");
    let t = task_in_box(&mut k, 0xA000_0000);
    let big = k.retype(&root, RetypeKind::Frame2M, 1).expect("2 MiB")[0];
    let base = k.frame_base(&big).expect("base");
    assert_eq!(k.map_frame(t, &big, VA2, true, false, None), Ok(()));
    assert_eq!(k.translate(t, VA2 + 0x1234).0.map(|x| x.0), Some(base + 0x1234), "the translation goes through the 2 MiB leaf");
    assert_eq!(k.translate(t, VA2 + M2 - 1).0.map(|x| x.0), Some(base + M2 - 1), "the last byte");
    assert!(k.translate(t, VA2 + M2).0.is_none(), "the byte past the end is not mapped");
    assert_eq!(k.frame_mapping_counts(&big), Some((1, 0)));
    let other = k.retype(&root, RetypeKind::Frame2M, 1).expect("a second 2 MiB frame")[0];
    assert_eq!(k.map_frame(t, &other, VA2 + 4096, false, false, None), Err(microkernel::MapError::Invalid), "misaligned virtual address");
    assert_eq!(k.map_frame(t, &other, 0x0000_8000_0000_0000, false, false, None), Err(microkernel::MapError::Invalid), "non-canonical");
    assert_eq!(k.map_frame(t, &other, VA2, false, false, None), Err(microkernel::MapError::Occupied), "the address already holds a leaf");
    let small = k.retype(&root, RetypeKind::Frame, 1).expect("4 KiB")[0];
    assert_eq!(k.map_frame(t, &small, VA2 + 5 * 4096, false, false, None), Err(microkernel::MapError::Occupied), "a 4 KiB page inside a 2 MiB leaf");
    assert_eq!(k.frame_mapping_counts(&other), Some((0, 0)), "every refusal mapped nothing");
    revoke_all(&mut k, &root);
    assert!(k.translate(t, VA2 + 0x1234).0.is_none(), "deleting the object removed its mapping");
}

/// **A 2 MiB frame over an existing 4 KiB page is `Occupied`, and over a FROZEN executable page is `FrozenOverlap` by its own name.** Planted faults: `plant_big_overlap_ok`,
/// `plant_big_frozen_overlap_ok` (the decision accepts) and `plant_big_map_nocheck` (the kernel does not ask) -> RED.
#[test]
fn a_two_mib_frame_over_an_existing_page_is_refused_and_over_frozen_code_by_name() {
    let mut k = kernel();
    let root = k.create_root_untyped(4096).expect("region");
    let t = task_in_box(&mut k, 0xA000_0000);
    let small = k.retype(&root, RetypeKind::Frame, 1).expect("4 KiB")[0];
    assert_eq!(k.map_frame(t, &small, VA2 + 5 * 4096, true, false, None), Ok(()));
    let big = k.retype(&root, RetypeKind::Frame2M, 1).expect("2 MiB")[0];
    assert_eq!(k.map_frame(t, &big, VA2, false, false, None), Err(microkernel::MapError::Occupied), "over a 4 KiB page");
    assert!(k.translate(t, VA2).0.is_none(), "nothing was mapped");

    let code = k.retype(&root, RetypeKind::Frame, 1).expect("code frame")[0];
    assert_eq!(k.freeze_frame(&code), Ok(()));
    let exec = k.sealed_exec_map_cap(Rights::MAP.union(Rights::EXECUTE));
    let v3 = VA2 + 2 * M2;
    assert_eq!(k.map_frame(t, &code, v3 + 7 * 4096, false, true, Some(&exec)), Ok(()), "frozen code, executable");
    let big2 = k.retype(&root, RetypeKind::Frame2M, 1).expect("2 MiB")[0];
    assert_eq!(k.map_frame(t, &big2, v3, true, false, None), Err(microkernel::MapError::FrozenOverlap), "a writable large frame over frozen code");
    assert!(k.translate(t, v3 + 7 * 4096).0.is_some() && !k.is_writable(t, v3 + 7 * 4096).0, "the frozen code is untouched and still not writable");
}

/// **W^X holds for large frames.** Writable + executable is `WriteXorExecute`; executable needs a FROZEN frame and the map-exec authority; a frozen large frame cannot be mapped writable
/// (`Frozen`); freezing a frame with a writable mapping is `WriteXorExecute`.
#[test]
fn a_large_frame_obeys_write_xor_execute_and_freezing() {
    let mut k = kernel();
    let root = k.create_root_untyped(4096).expect("region");
    let t = task_in_box(&mut k, 0xA000_0000);
    let exec = k.sealed_exec_map_cap(Rights::MAP.union(Rights::EXECUTE));
    let big = k.retype(&root, RetypeKind::Frame2M, 1).expect("2 MiB")[0];
    assert_eq!(k.map_frame(t, &big, VA2, true, true, Some(&exec)), Err(microkernel::MapError::WriteXorExecute));
    assert_eq!(k.map_frame(t, &big, VA2, false, true, Some(&exec)), Err(microkernel::MapError::NotFrozen), "executable needs a frozen frame");
    assert_eq!(k.map_frame(t, &big, VA2, true, false, None), Ok(()));
    assert_eq!(k.freeze_frame(&big), Err(microkernel::MapError::WriteXorExecute), "a live writable mapping blocks freezing");
    let b2 = k.retype(&root, RetypeKind::Frame2M, 1).expect("2 MiB")[0];
    assert_eq!(k.freeze_frame(&b2), Ok(()));
    assert_eq!(k.frame_frozen(&b2), Some(true));
    assert_eq!(k.map_frame(t, &b2, VA2 + 2 * M2, true, false, None), Err(microkernel::MapError::Frozen), "a frozen frame is never writable again");
    assert_eq!(k.map_frame(t, &b2, VA2 + 2 * M2, false, true, Some(&exec)), Ok(()), "frozen + authority -> executable");
    assert!(k.is_executable(t, VA2 + 2 * M2).0 && !k.is_writable(t, VA2 + 2 * M2).0);
}

/// **A 1 GiB frame EXISTS and maps as one PDPT leaf, in a kernel whose modelled arena is big enough** (`with_secret_and_arena`, 524,288 frames = 2 GiB: a CONFIGURATION OF THE MODEL, not a
/// claim about the machine). It is naturally aligned to 1 GiB (the padding is charged), translates through the leaf, flushes only inside itself, and a 4 KiB page inside it is `Occupied`.
/// Planted fault `plant_big_retype_unaligned` -> RED.
#[test]
fn a_one_gib_frame_exists_in_a_large_arena_and_maps_as_one_pdpt_leaf() {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.b13.objects.t01synt.microkernel.b13.objects.t01", (1 << 19) + microkernel::MODEL_BOOT_RESERVE_FRAMES); // HEAPROW-INBOX unit 6: plus the 16-task boot reserve
    // F28d unit A: the arena keeps the frames ONE legacy tree costs (a root table, up to three tables and the spare record frame, each with its sidecar: 2 * 5 = 10) free for the box's tree in the table window; the region is that much smaller
    let root = k.create_root_untyped((1 << 19) - microkernel::MODEL_KERNEL_OWN_FRAMES - LEGACY_TREE_FRAMES).expect("a 2 GiB region");
    let t = task_in_box(&mut k, 0xA000_0000);
    let big = k.retype(&root, RetypeKind::Frame1G, 1).expect("a 1 GiB frame fits: padding + 262,144 frames <= 524,288")[0];
    assert_eq!(k.frame_size(&big), Some(PageSize::G1));
    let base = k.frame_base(&big).expect("base");
    assert_eq!(base % GB, 0, "naturally aligned to 1 GiB (base {base:#x})");
    assert_eq!(k.untyped_invariants(), Ok(()));
    let va = 0x40_0000_0000u64; // 256 GiB, 1 GiB aligned
    assert_eq!(k.map_frame(t, &big, va, true, false, None), Ok(()));
    assert_eq!(k.translate(t, va + 0x1234_5678).0.map(|x| x.0), Some(base + 0x1234_5678), "through the 1 GiB leaf");
    assert!(k.translate(t, va + GB).0.is_none());
    let small = k.retype(&root, RetypeKind::Frame, 1).expect("a 4 KiB frame after it")[0];
    assert_eq!(k.map_frame(t, &small, va + 4096, false, false, None), Err(microkernel::MapError::Occupied), "a 4 KiB page inside a 1 GiB leaf");
    assert!(k.frame_flush(&big, GB - 64, 64).is_ok(), "the last line of the 1 GiB frame");
    assert_eq!(k.frame_flush(&big, GB, 1), Err(FlushError::OutOfFrame));
    revoke_all(&mut k, &root);
    assert!(k.translate(t, va + 0x1234_5678).0.is_none(), "deleting the object removed its mapping");
}

/// **A cache flush never leaves the frame its capability names.** A range inside a 4 KiB frame is planned in whole lines; one byte past the end, a range that starts inside and
/// ends outside, and a wrapping range are `OutOfFrame`; an empty range is `Empty`; a 2 MiB frame admits ranges up to 2 MiB and no further; a capability from another kernel is
/// `Denied`; a task object is `Invalid`. Planted fault `plant_cache_range_unchecked` -> RED.
#[test]
fn a_flush_never_leaves_the_frame_its_capability_names() {
    let mut k = kernel();
    let root = k.create_root_untyped_for(1024, 12).expect("region");
    let f = k.retype(&root, RetypeKind::Frame, 1).expect("frame");
    let base = k.frame_base(&f[0]).expect("base");
    let plan = k.frame_flush(&f[0], 63, 2).expect("a range straddling a line");
    assert_eq!((plan.first, plan.count), (base, 2), "widened to whole lines, inside the frame");
    assert_eq!(k.frame_flush(&f[0], 0, 4096).map(|p| p.count), Ok(64), "the whole frame");
    assert_eq!(k.frame_flush(&f[0], 4096, 1), Err(FlushError::OutOfFrame), "one byte past the end");
    assert_eq!(k.frame_flush(&f[0], 4088, 16), Err(FlushError::OutOfFrame), "starts inside, ends outside");
    assert_eq!(k.frame_flush(&f[0], 8, u64::MAX), Err(FlushError::OutOfFrame), "a wrapping range");
    assert_eq!(k.frame_flush(&f[0], 0, 0), Err(FlushError::Empty));
    assert_eq!(k.frame_unify(&f[0], 4096, 1), Err(FlushError::OutOfFrame), "unify has the same range check");
    let big = k.retype(&root, RetypeKind::Frame2M, 1).expect("2 MiB");
    assert!(k.frame_flush(&big[0], M2 - 64, 64).is_ok(), "the last line of a 2 MiB frame");
    assert_eq!(k.frame_flush(&big[0], M2, 1), Err(FlushError::OutOfFrame), "one byte past a 2 MiB frame");
    let other = Kernel::with_secret(*b"synt.microkernel.b13.other.kern1synt.microkernel.b13.other.kern1");
    let mut other = other;
    let oroot = other.create_root_untyped(microkernel::ASID_CONTROL_FRAMES + 4).expect("region"); // F28d: the control is charged ASID_CONTROL_FRAMES frames now (its tables are words in them), plus the pool
    let of = other.retype(&oroot, RetypeKind::Frame, 1).expect("frame");
    assert_eq!(k.frame_flush(&of[0], 0, 8), Err(FlushError::Denied), "another kernel's capability");
    let t = k.retype(&root, RetypeKind::Task, 1);
    if let Ok(t) = t {
        assert_eq!(k.frame_flush(&t[0], 0, 8), Err(FlushError::Invalid), "a task is not a frame");
    }
}

/// An address space the pool can be assigned: a parked confined task placed in a box and given one mapped page creates the space. Returns the space's root.
fn make_space(k: &mut Kernel, root_ut: &MicrokernelCap, box_root: u64) -> u64 {
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.place_authorized(&sb, t, box_root), Ok(true));
    let f = k.retype(root_ut, RetypeKind::Frame, 1).expect("a frame");
    assert_eq!(k.map_frame(t, &f[0], 0x4000_0000, false, false, None), Ok(()));
    box_root
}

/// **The ASID pool object: assignment is gated, switching follows the pool's decision.** Assigning needs WRITE on a POOL capability (an attenuated one, another kernel's and a
/// frame are refused), a root that is not a live address space and a second assignment are `Invalid`. Three spaces on a 2-PCID pool: the first switch of each is a flush, the
/// second switch of the same space is `NoFlush`, the third space's PCID recycles the generation (`FlushAll`), and the first space, whose PCID died, is NOT `NoFlush` when it comes back.
/// Planted fault `plant_asid_noflush_on_reuse` (a new PCID is trusted to be clean) -> RED.
#[test]
fn an_asid_pool_gates_assignment_and_never_lets_a_dead_pcid_run_unflushed() {
    let mut k = kernel();
    let root = k.create_root_untyped(1024).expect("region");
    let ctl = k.retype(&root, RetypeKind::AsidControl, 1).expect("the ASID control")[0];
    let pool = k.asid_pool_make(&ctl, &root, 2).expect("a pool");
    assert_eq!(k.asid_pool_make(&ctl, &root, 0), Err(ObjError::Invalid), "an empty pool");
    assert_eq!(k.asid_pool_make(&ctl, &root, 4096), Err(ObjError::Invalid), "more PCIDs than the hardware has (PCID 0 is the kernel's)");
    let (a, b, c) = (make_space(&mut k, &root, 0xA000_0000), make_space(&mut k, &root, 0xB000_0000), make_space(&mut k, &root, 0xC000_0000));

    let weak = pool.attenuate(Rights::READ);
    assert_eq!(k.asid_assign(&weak, a), Err(ObjError::Denied), "no WRITE on the pool");
    let mut other = Kernel::with_secret(*b"synt.microkernel.b13.other.kern1synt.microkernel.b13.other.kern1");
    let oroot = other.create_root_untyped(microkernel::ASID_CONTROL_FRAMES + 4).expect("region"); // F28d: the control is charged ASID_CONTROL_FRAMES frames now (its tables are words in them), plus the pool
    let octl = other.retype(&oroot, RetypeKind::AsidControl, 1).expect("control")[0];
    let opool = other.asid_pool_make(&octl, &oroot, 2).expect("pool");
    assert_eq!(k.asid_assign(&opool, a), Err(ObjError::Denied), "another kernel's pool");
    let frame = k.retype(&root, RetypeKind::Frame, 1).expect("frame")[0];
    assert_eq!(k.asid_assign(&frame, a), Err(ObjError::Invalid), "a frame is not a pool");
    assert_eq!(k.asid_assign(&pool, 0xDEAD_0000), Err(ObjError::Invalid), "not an address space");
    assert_eq!(k.asid_switch(a), Err(ObjError::Invalid), "an unassigned space has no switch decision");
    assert_eq!(k.asid_assign(&pool, a), Ok(()));
    assert_eq!(k.asid_assign(&pool, a), Err(ObjError::Invalid), "a space belongs to one pool");
    assert_eq!(k.asid_assign(&pool, b), Ok(()));
    assert_eq!(k.asid_assign(&pool, c), Ok(()));

    assert_eq!(k.asid_unmap_invalidation(a), None, "nothing is cached for a space that has not run");
    assert_eq!(k.asid_switch(a), Ok(SwitchKind::FlushAsid), "a fresh PCID is flushed");
    assert_eq!(k.asid_switch(a), Ok(SwitchKind::NoFlush), "the same live PCID again");
    let live = k.asid_of_space(a).expect("a holds a PCID");
    assert_eq!(k.asid_unmap_invalidation(a), Some(live.asid), "a mapping change of a live space names its PCID");
    assert_eq!(k.asid_switch(b), Ok(SwitchKind::FlushAsid), "the second PCID of the pool, flushed");
    assert_eq!(k.asid_switch(c), Ok(SwitchKind::FlushAll), "the pool is out of PCIDs: a new generation, everything flushed");
    assert_ne!(k.asid_switch(a), Ok(SwitchKind::NoFlush), "a's PCID died with the generation: it may not run on its old translations");
}

/// **Deleting a pool frees its spaces.** Revoking the region the pool was made from deletes the pool; its spaces stop having a switch decision and can be assigned to a new pool.
/// Planted fault `plant_asid_pool_delete_keeps` (the assignment outlives the pool) -> RED.
#[test]
fn deleting_a_pool_releases_the_spaces_assigned_to_it() {
    let mut k = kernel();
    let root = k.create_root_untyped(1024).expect("region");
    let pool_ut = k.create_root_untyped(8).expect("a second region just for the pool");
    let ctl = k.retype(&root, RetypeKind::AsidControl, 1).expect("control")[0];
    let pool = k.asid_pool_make(&ctl, &pool_ut, 4).expect("pool");
    let a = make_space(&mut k, &root, 0xA000_0000);
    assert_eq!(k.asid_assign(&pool, a), Ok(()));
    assert_eq!(k.asid_switch(a), Ok(SwitchKind::FlushAsid));
    revoke_all(&mut k, &pool_ut);
    assert_eq!(k.asid_switch(a), Err(ObjError::Invalid), "the pool is gone");
    assert_eq!(k.asid_unmap_invalidation(a), Some(0), "the space lost its pool: it runs as PCID 0, so an unmap names PCID 0");
    let pool2 = k.asid_pool_make(&ctl, &pool_ut, 4).expect("a new pool from the region");
    assert_eq!(k.asid_assign(&pool2, a), Ok(()), "the space is free to join a new pool");
}

/// **A frame capability removes its OWN mapping and the frame survives** (seL4 `Page_Unmap`), for 4 KiB, 2 MiB and 1 GiB frames. After `frame_unmap` the page table holds nothing at that address,
/// the frame keeps its contents and can be mapped again; asking for an address the frame was not mapped at, a frame that was never mapped, or another frame's mapping is `Invalid`; a capability
/// without MAP, from another kernel, or a task that is not placed is `Denied`. Planted fault `plant_unmap_leaves_mapping` (the record is cleared but the page-table entry stays) -> RED.
#[test]
fn a_frame_capability_removes_its_own_mapping_and_the_frame_survives() {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.b13.objects.t01synt.microkernel.b13.objects.t01", (1 << 19) + microkernel::MODEL_BOOT_RESERVE_FRAMES); // HEAPROW-INBOX unit 6: plus the 16-task boot reserve
    // F28d unit A: the arena keeps the frames ONE legacy tree costs (a root table, up to three tables and the spare record frame, each with its sidecar: 2 * 5 = 10) free for the box's tree in the table window; the region is that much smaller
    let root = k.create_root_untyped((1 << 19) - microkernel::MODEL_KERNEL_OWN_FRAMES - LEGACY_TREE_FRAMES - LEGACY_MORE_TABLES).expect("a 2 GiB region");
    let t = task_in_box(&mut k, 0xA000_0000);
    let small = k.retype(&root, RetypeKind::Frame, 1).expect("4 KiB")[0];
    assert!(k.retyped_frame_write(&small, 0xABCD));
    assert_eq!(k.map_frame(t, &small, 0x5000_0000, true, false, None), Ok(()));
    assert!(k.translate(t, 0x5000_0000).0.is_some());
    let un = k.frame_unmap(&small, t, 0x5000_0000).expect("the frame's own mapping");
    assert_eq!((un.root, un.virt, un.size), (0xA000_0000, 0x5000_0000, PageSize::K4));
    assert!(k.translate(t, 0x5000_0000).0.is_none(), "the page table holds nothing there any more");
    assert_eq!(k.retyped_frame_read(&small), Some(0xABCD), "the frame keeps its contents");
    assert_eq!(k.frame_mapping_counts(&small), Some((0, 0)));
    assert_eq!(k.map_frame(t, &small, 0x5000_0000, true, false, None), Ok(()), "and can be mapped again");
    assert_eq!(k.frame_unmap(&small, t, 0x5000_1000), Err(microkernel::MapError::Invalid), "an address this frame is not mapped at");

    let other = k.retype(&root, RetypeKind::Frame, 1).expect("4 KiB")[0];
    assert_eq!(k.frame_unmap(&other, t, 0x5000_0000), Err(microkernel::MapError::Invalid), "a frame cannot unmap another frame's page");
    assert_eq!(k.frame_unmap(&other, t, 0x6000_0000), Err(microkernel::MapError::Invalid), "a frame that was never mapped");
    assert_eq!(k.frame_unmap(&small.attenuate(Rights::READ), t, 0x5000_0000), Err(microkernel::MapError::Denied), "no MAP right");
    let (sp, _) = (k.sealed_spawn_cap(Rights::WRITE), 0);
    let parked = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.frame_unmap(&small, parked, 0x5000_0000), Err(microkernel::MapError::Denied), "a task that is not placed has no address space");
    assert!(k.translate(t, 0x5000_0000).0.is_some(), "every refusal left the mapping alone");

    let big = k.retype(&root, RetypeKind::Frame2M, 1).expect("2 MiB")[0];
    assert_eq!(k.map_frame(t, &big, VA2, true, false, None), Ok(()));
    let un = k.frame_unmap(&big, t, VA2).expect("a 2 MiB mapping");
    assert_eq!(un.size, PageSize::M2);
    assert!(k.translate(t, VA2 + 0x1234).0.is_none());
    assert!(k.frame_flush(&big, 0, 64).is_ok(), "the 2 MiB frame itself is alive");
    assert_eq!(k.map_frame(t, &big, VA2 + 2 * M2, true, false, None), Ok(()), "and maps again elsewhere");

    let gig = k.retype(&root, RetypeKind::Frame1G, 1).expect("1 GiB")[0];
    let gva = 0x40_0000_0000u64;
    assert_eq!(k.map_frame(t, &gig, gva, false, false, None), Ok(()));
    assert_eq!(k.frame_unmap(&gig, t, gva).map(|u| u.size), Ok(PageSize::G1));
    assert!(k.translate(t, gva + 0x1000).0.is_none());
    assert_eq!(k.frame_size(&gig), Some(PageSize::G1), "the 1 GiB frame is alive");
}

/// **An unmap names the TLB entry to drop.** Before the space has run there is nothing cached (`None`); once it holds a live PCID the unmap answers that PCID, so the arch layer invalidates
/// `(pcid, virt)`. Planted fault `plant_unmap_noinval` (the answer is always `None`, so the stale translation would stay usable) -> RED.
#[test]
fn an_unmap_names_the_pcid_whose_tlb_entry_must_be_dropped() {
    let mut k = kernel();
    let root = k.create_root_untyped(1024).expect("region");
    let ctl = k.retype(&root, RetypeKind::AsidControl, 1).expect("control")[0];
    let pool = k.asid_pool_make(&ctl, &root, 4).expect("pool");
    let t = task_in_box(&mut k, 0xA000_0000);
    let f = k.retype(&root, RetypeKind::Frame, 1).expect("frame")[0];
    assert_eq!(k.map_frame(t, &f, 0x5000_0000, false, false, None), Ok(()));
    assert_eq!(k.asid_assign(&pool, 0xA000_0000), Ok(()));
    assert_eq!(k.asid_switch(0xA000_0000), Ok(SwitchKind::FlushAsid));
    let live = k.asid_of_space(0xA000_0000).expect("a live PCID").asid;
    let un = k.frame_unmap(&f, t, 0x5000_0000).expect("unmap");
    assert_eq!(un.invalidate_asid, Some(live), "the TLB entry of (pcid, virt) must be dropped");
    let g = k.retype(&root, RetypeKind::Frame, 1).expect("frame")[0];
    let t2 = task_in_box(&mut k, 0xB000_0000);
    assert_eq!(k.map_frame(t2, &g, 0x5000_0000, false, false, None), Ok(()));
    assert_eq!(k.frame_unmap(&g, t2, 0x5000_0000).map(|u| u.invalidate_asid), Ok(Some(0)), "a space with no PCID runs as PCID 0: its unmap names PCID 0 (F21 U2)");
}
