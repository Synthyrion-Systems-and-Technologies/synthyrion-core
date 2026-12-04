// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The measured kernel-stack check of the ring-3 gate scenes** (ROWS lane, F28a follow-up). The gate stub switches to `SYNTHYRION_KSTACK_TOP` on every `syscall`; `demo_own_gdt` points that at a 2 KiB
//! stack, and the scenes call `Kernel::kernel_gate` inside their hook. `kernel_gate` has a frame of 4,304 B (the STACK-GATE-FRAMES-1 pin) and the TCB rows it reaches another 4,496 B, so the
//! default stack is smaller than a frame the dispatcher reserves. `gatestack.rs` gives the scenes a deep PAINTED stack; this file judges how deep the kernel actually wrote (`gatestack::high_water`)
//! against a budget plus a margin. Measured with the 2 KiB default: gate_scene 16,696 B, bootinfo_scene 14,704 B, ring_scene 12,944 B deep (6 to 8 times the stack they had).
//! Plant `gate_kstack_plant_small` holds the SAME measured depth to the 2 KiB budget of the old default stack and the check must FAIL: the measurement is real, only the budget changes.
use crate::gatestack::{high_water, STACK_BYTES};

/// Room that must remain between the deepest write and the end of the budget.
const MARGIN: usize = 1024;
/// The budget the measured depth is held to: the whole stack, or (the plant) 2 KiB, the size of the old default gate stack.
const USABLE: usize = if cfg!(feature = "gate_kstack_plant_small") { 2 * 1024 } else { STACK_BYTES };

/// The verdict every scene prints for this check: whether the deepest write plus the margin fits the budget, and the numbers.
#[cfg_attr(feature = "legacy_syscall_depth", allow(dead_code))]
pub(crate) fn verdict() -> (bool, alloc::string::String) {
    let hw = high_water();
    (
        hw + MARGIN <= USABLE,
        alloc::format!("the kernel wrote {hw} B deep (high-water) of a {USABLE} B usable stack with a {MARGIN} B margin; kernel_gate reserves a 4,304 B frame, the default gate stack was 2,048 B"),
    )
}

/// The same measurement judged against an explicit `budget` and `margin` (the legacy syscall path's budget is the DEFAULT 2 KiB stack).
#[cfg_attr(not(feature = "legacy_syscall_depth"), allow(dead_code))]
pub(crate) fn verdict_against(budget: usize, margin: usize) -> (bool, alloc::string::String) {
    let hw = high_water();
    (hw + margin <= budget, alloc::format!("the kernel wrote {hw} B deep (high-water) of a {budget} B stack with a {margin} B margin"))
}
