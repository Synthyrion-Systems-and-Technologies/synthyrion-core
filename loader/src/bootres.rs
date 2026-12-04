// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The boot-task reserve of a boot_uefi kernel, and the loud fallback** (HEAPROW-INBOX-1c, MODEL-FALLBACK-LOUD-1). Every kernel this image builds names how many tasks it makes BEFORE the hand-off (its own
//! measured count, root task included); the reserve is carved from its arena, so no boot task of these kernels is a heap row (GAP, closed in HEAPROW-INBOX unit 5: the self-test second kernel, built through `kernel::kernel_in`, still spawns three heap-row tasks in `kernel::boot_on`). Always built (the live kernel, the SMP and multikernel scenes and the real-memory scenes all use it).
//! The per-scene counts are the `*_BOOT_TASKS` constants next to each constructor; `tests/boot_task_in_frame.rs` pins each one and convicts a count above `microkernel::MAX_BOOT_TASKS`.
use microkernel::Kernel;

/// Why the last real-memory kernel was NOT built over its regions (0 = it was), as the 1-based index of a `MemError`; read by [`report_fallback`], so a real-memory scene that quietly became a model scene
/// prints a `MODEL-FALLBACK` line and fails (never a silent fallback).
static FALLBACK: core::sync::atomic::AtomicU8 = core::sync::atomic::AtomicU8::new(0);

fn fallback_code(e: &microkernel::MemError) -> u8 {
    use microkernel::MemError as M;
    match e {
        M::Empty => 1,
        M::Unaligned => 2,
        M::BelowFloor => 3,
        M::Overlap => 4,
        M::OverlapsReserved => 5,
        M::TooLarge => 6,
        M::NoRoomForShareTable => 7,
        M::TooManyRegions => 8,
    }
}

/// Forget the last refusal (a scene that rebuilds its kernel starts clean).
pub(crate) fn clear_fallback() {
    FALLBACK.store(0, core::sync::atomic::Ordering::SeqCst);
}

/// Record a refused layout.
pub(crate) fn note_fallback(why: &Option<microkernel::MemError>) {
    if let Some(e) = why {
        FALLBACK.store(fallback_code(e), core::sync::atomic::Ordering::SeqCst);
    }
}

/// Build a kernel INTO `slot` over real `regions` with a boot-task reserve of `boot_tasks`, remembering a refusal for [`report_fallback`]. `true` = the kernel owns the regions; `false` = the layout was refused
/// and the slot holds the model kernel (the caller fails its scene, after [`report_fallback`]).
#[inline(never)]
#[allow(dead_code)] // feature-dependent: not every image has a real-memory scene
pub(crate) fn memory_kernel<'a>(slot: &'a mut Option<Kernel>, secret: [u8; 64], regions: &[(u64, u64)], reserved: &[(u64, u64)], boot_tasks: usize) -> (&'a mut Kernel, bool) {
    clear_fallback();
    let (k, why) = Kernel::init_in_with_memory_or_model_reserve(slot, secret, regions, reserved, boot_tasks);
    note_fallback(&why);
    (k, why.is_none())
}

/// Print the `MODEL-FALLBACK <scene>: <reason>` line when the last kernel's layout was refused. The roll-call row for a real-memory scene treats the line as RED.
#[allow(dead_code)] // feature-dependent: some scene features have no failure path that prints it
pub(crate) fn report_fallback(com1: &mut dyn core::fmt::Write, scene: &str) {
    let code = FALLBACK.load(core::sync::atomic::Ordering::SeqCst);
    let why = match code {
        1 => "empty-region-list",
        2 => "region-unaligned",
        3 => "region-below-floor",
        4 => "regions-overlap-or-unordered",
        5 => "region-overlaps-reserved",
        6 => "too-many-frames",
        7 => "no-region-holds-share-table-and-boot-task-reserve",
        8 => "too-many-regions",
        _ => return,
    };
    let _ = writeln!(com1, "{} {}: {}", microkernel::MODEL_FALLBACK_TAG, scene, why);
}
