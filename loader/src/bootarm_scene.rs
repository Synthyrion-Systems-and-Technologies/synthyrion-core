// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **SCHED-DOMAIN-1 on the image that boots** (lane X86-KERNEL, feature `bootarm_scene`): the armed boot of the root task, run INSIDE the UEFI image (QEMU/OVMF),
//! so the plant convicts in the image and not only in the host test. The host proof is `microkernel/tests/bootinfo.rs`; this scene runs the same
//! `Kernel::boot_root_task` on the firmware-booted, no_std build of the kernel and prints one `BOOTARM PASS|FAIL <check>` line per check.
//!
//! What it checks:
//!   1. CONTROL: a kernel with a task in the kernel partition and one placed in a box, no partition schedule, IS `Unprotected` (so the refusal below is not vacuous).
//!   2. `boot_root_task` on that kernel is REFUSED (`BootError::Unprotected`), takes no frame, admits no task, leaves the kernel unarmed and unbooted.
//!   3. `boot_root_task` on a clean kernel succeeds and the kernel is ARMED and `SingleDomain`.
//!   4. Armed and unscheduled, placing a second partition is `Denied` and the task stays parked.
//!   5. With the schedule authority the boot handed over (slot 3), a partition schedule installs and the same placement succeeds (`Partitioned`).
//! Planted faults (never shipped): `bootarm_plant_unarmed` (the boot does not arm), `bootarm_plant_unprotected_ok` (the boot does not refuse an unprotected start).
use core::fmt::Write;

use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use microkernel::{BootError, DomainIsolation, Window, KERNEL_ASPACE_ROOT};

/// A box's address-space root (any non-kernel partition id).
const BOX: u64 = 0xA000_0000;

/// Run the scene; `true` when every check passed.
pub(crate) fn run(com1: &mut impl Write, secret: [u8; 64]) -> bool {
    let mut ok = true;
    let ok = &mut ok;
    let r = scene(com1, secret, ok);
    let _ = writeln!(com1, "{}", if r && *ok { "BOOTARM ALL PASS" } else { "BOOTARM FAILED" });
    r && *ok
}

fn check(com1: &mut dyn Write, ok: &mut bool, name: &str, pass: bool, detail: &str) {
    let _ = writeln!(com1, "BOOTARM {} {}{}{}", if pass { "PASS" } else { "FAIL" }, name, if detail.is_empty() { "" } else { "  -- " }, detail);
    *ok &= pass;
}

#[inline(never)] // its frame belongs to this call, not to efi_main for the whole boot
fn scene(com1: &mut dyn Write, secret: [u8; 64], ok: &mut bool) -> bool {
    let _ = writeln!(com1, "BOOTARM begin: the armed boot of the root task, on kernels over real memory, run in the UEFI image (VM, not bare metal when under QEMU)");

    // 1 + 2: the unprotected kernel.
    // BOOT-SAFETY (12z): built into the boot kernel slot, not held in a local (a Kernel is about 51 KB). `c` is finished with before `k` below reuses the slot.
    // RELEASE-REALMEM-1: both scene kernels are built over REAL, charged-frame memory (`scene_mem`), never the model arena; the control kernel makes two boot tasks (`spawn` and `spawn_authorized`), the clean one the root task
    let Some(mut region) = crate::scene_mem::SceneRegion::new() else {
        check(com1, ok, "a real-memory region for the control kernel", false, "the allocator refused the block");
        return false;
    };
    let Some(c) = region.kernel(secret, 2) else {
        crate::scene_mem::report_fallback(com1, "BOOTARM");
        check(com1, ok, "the control kernel owns real memory (no model-arena fallback)", false, "no real-memory kernel (the object-memory window was not attached)");
        return false;
    };
    let (sp, sb) = (c.sealed_spawn_cap(Rights::WRITE), c.sealed_sandbox_cap(Rights::WRITE));
    #[allow(deprecated)] // the control kernel needs a kernel-partition task, as the idle task is
    let _kernel_task = c.spawn();
    let placed = match c.spawn_authorized(&sp, true, 1) {
        Ok(b) => c.place_authorized(&sb, b, BOX) == Ok(true),
        Err(_) => false,
    };
    check(com1, ok, "control: an unarmed kernel with tasks of two partitions and no schedule is Unprotected", placed && c.domain_isolation() == DomainIsolation::Unprotected, "");
    let (free, tasks) = (c.frames_free(), c.task_count());
    let refused = c.boot_root_task(&[8, 4], &[], 6);
    check(com1, ok, "a boot that would start the system Unprotected is REFUSED (BootError::Unprotected)", refused.as_ref().err() == Some(&BootError::Unprotected), "");
    check(com1, ok, "the refused boot took no frame and admitted no task", c.frames_free() == free && c.task_count() == tasks, "");
    check(com1, ok, "the refused boot left the kernel unarmed and unbooted", !c.domain_isolation_armed() && c.boot_info().is_none(), "");

    // 3 + 4 + 5: a clean kernel.
    let Some(k) = region.kernel(secret, 1) else {
        crate::scene_mem::report_fallback(com1, "BOOTARM");
        check(com1, ok, "the clean kernel owns real memory (no model-arena fallback)", false, "no real-memory kernel (the object-memory window was not attached)");
        return false;
    };
    // the root's region holds one retyped Task object: it was 8 frames when a task object was 5 (3 frames of headers and slack); a task object is now TASK_OBJECT_FRAMES
    // (its row, its reply slot and its whole inbox ring live in its frames: HEAP-1 unit 1b), so the region grows by exactly that difference.
    let Ok(rt) = k.boot_root_task(&[3 + microkernel::TASK_OBJECT_FRAMES], &[], 4) else {
        check(com1, ok, "a clean kernel boots its root task", false, "boot_root_task refused");
        return false;
    };
    check(com1, ok, "the boot ARMED domain isolation and the kernel is SingleDomain", k.domain_isolation_armed() && k.domain_isolation() == DomainIsolation::SingleDomain, "");
    let sandbox = k.sealed_sandbox_cap(Rights::WRITE);
    // TASK-HEAP-ROW-BOUND-1 (e): the hand-off seals object creation, so the old `k.spawn_authorized(&rt.spawn, true, 1)` is refused here. A task after the boot is RETYPED out of
    // the root's untyped (born parked, awaiting placement), which is the seL4 way and not a heap row.
    // (the refusal of `spawn_authorized` after the hand-off is asserted by the lib test `the_hand_off_seals_object_creation_so_every_spawn_path_is_refused`; no new check line here, so the scene's check count is unchanged)
    let Some(boxed) = k.retype(&rt.untyped[0], microkernel::RetypeKind::Task, 1).ok().and_then(|v| v.first().and_then(|c| k.retyped_task_id(c))) else {
        check(com1, ok, "the root's untyped retypes a confined task", false, "retype refused");
        return false;
    };
    let denied = k.place_authorized(&sandbox, boxed, BOX);
    check(com1, ok, "armed and unscheduled, placing a second partition is Denied", denied == Err(SysResult::Denied), "");
    check(com1, ok, "and the task stays parked", k.awaiting_placement(boxed), "");
    let windows = [Window { partition: KERNEL_ASPACE_ROOT, ticks: 1 }, Window { partition: BOX, ticks: 1 }];
    let installed = k.set_partition_schedule_sealed(&rt.schedule, windows.to_vec());
    check(com1, ok, "the schedule authority from slot 3 installs a partition schedule", installed == SysResult::Ok(2), "");
    check(com1, ok, "with a schedule the same placement succeeds and the kernel is Partitioned", k.place_authorized(&sandbox, boxed, BOX) == Ok(true) && k.domain_isolation() == DomainIsolation::Partitioned, "");
    // RELEASE-SEAL-FINDING-1: the scene's kernel is sealed once its checks are done (no scene kernel of the release image stays open); a sealed kernel refuses the plain spawn and the authorised one
    let sealed = k.seal_object_creation(&rt.spawn).is_ok() && k.object_creation_sealed();
    check(com1, ok, "object creation is sealed at the end of the scene", sealed && k.spawn_authorized(&rt.spawn, true, 1).is_err(), "");

    true
}
