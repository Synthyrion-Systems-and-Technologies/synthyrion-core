// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A scene kernel over REAL, CHARGED-FRAME object memory** (F6/F7 gap U4b, lane F6-LEAN, 2026-11-10).
//!
//! The ring-3 scenes of the lean release image (`gate_scene`, `ring_scene`, `bootinfo_scene`) used to build their kernel with `Kernel::init_in`, the MODEL arena: the objects they ran user code
//! against lived in the model's tables. Row F6/F7's bar is "every kernel object's state in the frames it was charged, with no kernel table holding object state", so a scene that runs user code
//! builds its kernel the way the live kernel does (`live_kernel` in `main.rs`): over a region of REAL, 4 KiB-aligned RAM (`Kernel::init_in_with_memory_or_model`), with the object-memory window
//! attached over exactly that region (`objwin::attach_over`) before anything is created. Every task, notification and object the scene makes afterwards is retyped out of an untyped region and
//! admitted BEFORE `Kernel::seal_object_creation` (the scene seals, as `live_boot_root_task` does), so the legacy creators are closed while ring 3 runs.
//!
//! One function, three users, so the three scenes cannot drift apart.
use alloc::boxed::Box;
use alloc::vec::Vec;
use microkernel::Kernel;

#[allow(unused_imports)] // feature-dependent: some scene features have no failure path that prints it
pub(crate) use crate::bootres::report_fallback;

/// One 4 KiB page, 4 KiB aligned and zeroed: a `Vec` of these is a zeroed, page-aligned block from the global allocator in safe Rust (the region is identity-mapped by the firmware).
#[repr(align(4096))]
#[derive(Clone)]
struct Page([u8; 4096]);

/// A scene's real memory held across kernel rebuilds (the gate-table scene builds a FRESH world for every script): one leaked, page-aligned block, zeroed again for each kernel, in safe Rust.
pub(crate) struct SceneRegion {
    pages: &'static mut [Page],
}

impl SceneRegion {
    /// The block: [`SCENE_FRAMES`] zeroed pages from the global allocator, leaked on purpose (the kernel owns this memory for the rest of the boot).
    pub(crate) fn new() -> Option<SceneRegion> {
        let pages: Vec<Page> = (0..SCENE_FRAMES).map(|_| Page([0; 4096])).collect();
        Some(SceneRegion { pages: Box::leak(pages.into_boxed_slice()) })
    }

    /// Build a kernel INTO the boot kernel slot over this region. The previous kernel in the slot is DROPPED first, then the pages are zeroed (so no word of the old world is read by the new one), then
    /// the kernel is built and the object-memory window attached over exactly the region. `None` when the kernel did not take the memory or the window was refused.
    #[inline(never)]
    #[cfg_attr(feature = "scenemem_plant_oversize_reserve", allow(unused_variables))]
    pub(crate) fn kernel(&mut self, secret: [u8; 64], boot_tasks: usize) -> Option<&'static mut Kernel> {
        *crate::boot_kernel_slot() = None;
        for p in self.pages.iter_mut() {
            p.0.fill(0);
        }
        let base = self.pages.as_ptr() as u64;
        if base == 0 || base & 0xFFF != 0 {
            return None;
        }
        let regions = [(base, SCENE_FRAMES)];
        // HEAPROW-INBOX-1c: the scene names how many tasks it makes before the hand-off (its own measured count); the reserve is carved from this region and the refusal reason is kept for the MODEL-FALLBACK line
        crate::bootres::clear_fallback();
        // PLANT (`scenemem_plant_oversize_reserve`, never shipped): a reserve no region holds, so the layout is refused
        #[cfg(feature = "scenemem_plant_oversize_reserve")]
        let boot_tasks = 100_000usize;
        let (k, why) = Kernel::init_in_with_memory_or_model_reserve(crate::boot_kernel_slot(), secret, &regions, &[], boot_tasks);
        crate::bootres::note_fallback(&why);
        (crate::objwin::attach_over(k, why.is_none(), &regions)).then_some(k)
    }
}

/// Frames of real RAM a scene kernel owns: enough for the largest scene's untyped region plus the root CNode's frame and the share table's reserved frames, with room to spare.
/// (HEAPROW-INBOX-1c: 192 plus the boot-task reserve of the busiest scene, the gate-table world: three parked tasks and the root = 4 task objects.)
pub(crate) const SCENE_FRAMES: u64 = 192 + microkernel::EPOCH_TABLE_FRAMES as u64 + microkernel::boot_reserve_frames(SCENE_MAX_BOOT_TASKS) as u64; // EPOCHS-WIRE-1: plus the epoch table's frames
/// The most boot tasks any scene kernel over this region makes before the hand-off (the gate-table world: 3 parked tasks + the root).
pub(crate) const SCENE_MAX_BOOT_TASKS: usize = 4;

/// Build a kernel INTO the boot kernel slot over a fresh zeroed block of [`SCENE_FRAMES`] frames and attach the object-memory window over exactly it. `None` (nothing built that a caller may
/// use) when the allocator refuses the block, the kernel does not own the memory (it fell back to the model arena) or the window was refused: a scene on a model-arena kernel is NOT what this
/// is for, so it is a failure, never a silent fallback. BOOT-SAFETY (12z): the kernel is built into the one static slot and its own frame is tiny; a `Kernel` is about 51 KB.
#[inline(never)]
#[allow(dead_code)] // the bootarm scene uses SceneRegion directly
pub(crate) fn kernel_over_real_memory(secret: [u8; 64], boot_tasks: usize) -> Option<&'static mut Kernel> {
    SceneRegion::new()?.kernel(secret, boot_tasks)
}

/// **The F7 census over the boot slot's kernel** (F28d step 4): `true` when no table page of any address space is on the kernel heap (a legacy tree born on first use lives in the table window like every other) The scenes on a real-memory kernel (the lean
/// release image's gate, ring and bootinfo scenes, and the rootas scene) call it at the end and FAIL by name when it is not: a heap-resident table on the shipped image is a defect, not a number.
/// Compiled where a caller is (VCPU-SCENE-DEADCODE-1): the injection and SVM scenes share this module for `kernel_over_real_memory` only.
#[cfg(any(feature = "gate_scene", feature = "gate_table_scene", feature = "ring_scene", feature = "bootinfo_scene", feature = "release_lean"))]
pub(crate) fn heap_table_census() -> (bool, alloc::string::String) {
    match crate::boot_kernel_slot().as_ref() {
        Some(k) => {
            let c = k.space_heap_census().0;
            let born = k.legacy_born_spaces().len();
            (c.table_pages == 0, alloc::format!("heap table pages {}, window table pages {}, spaces {}, legacy-born trees {}, arena frames free {} of {} (legacy map refusals {})", c.table_pages, c.window_table_pages, c.spaces, born, k.frames_free(), k.frames_total(), k.legacy_window_refusals()))
        }
        None => (false, alloc::string::String::from("no kernel in the boot slot")),
    }
}
