// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! How big is `Kernel`? It is built by `with_secret*` (returned by value) and held by the boot roots, so its size is stack the boot path must have: a fixed-capacity table
//! inside it (the share table is BTab<u64, Share, MAX_SHARES>, 1024 slots) is only safe while this stays bounded and the entry points never move the kernel.
//! Measured 2026-10-22 on the release object (opt-level z): every `&mut self` entry point has a frame under 2.5 KB; `Kernel::build` (the one struct literal; `BTab::new` is a whole-table const)
//! writes the kernel in place with a 1.7 KB frame; moving a finished Kernel into an `Option` slot (`Kernel::init_in*`) costs one Kernel-sized temporary, that safe Rust cannot elide. **2026-10-30:** that temporary was 57 KB (the 41 KB share table was inline; `stack_frames` went RED by 24 B); the table now lives in frames reserved at construction, `Kernel` is 16,216 B and the two builder frames are 16,216 B / 16,520 B (one Kernel-sized temporary; the `stack_frames` parser used to skip UNROLLED page probes and read them as 3,928 B / 136 B).
//! `tests/stack_frames.rs` gates the frames, `tests/boot_stack_depth.rs` gates `efi_main`.
use microkernel::Kernel;

/// 16 KiB (measured 11,072 B on 2026-10-31 after the capability monitors took their spec by reference; 24 KiB at 16,216 B on 2026-10-30 after the share table moved into frames; 57 KB before; the budget was 56 KiB and is TIGHTENED so it can still fail): the budget. Raising it means every boot root that builds a Kernel on a stack needs that much more stack.
const KERNEL_SIZE_BUDGET: usize = 16 * 1024;

#[test]
fn the_kernel_fits_its_stack_budget() {
    let n = core::mem::size_of::<Kernel>();
    eprintln!("SIZE_OF_KERNEL={n}");
    assert!(n <= KERNEL_SIZE_BUDGET, "Kernel is {n} bytes, over the {KERNEL_SIZE_BUDGET}-byte budget");
}

#[test]
fn the_budget_is_not_slack() {
    // a budget that nothing can reach would pass for any size: keep it within 2x of the real size
    assert!(core::mem::size_of::<Kernel>() * 2 > KERNEL_SIZE_BUDGET);
}
