// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Geometry of the AP start-up: where things sit in the trampoline page and where each core's stack goes.

/// Most cores this kernel brings up (the BSP + `MAX_CPUS - 1` APs). The per-core tables are sized to it.
pub const MAX_CPUS: usize = 64;
/// One kernel stack per core.
pub const STACK_BYTES: usize = 128 * 1024;

/// The SIPI start vector for a trampoline at physical `base`: the page number, which must fit 8 bits (the page is below 1 MiB) and the base must be page aligned.
pub fn sipi_vector(base: u64) -> Option<u8> {
    if base & 0xFFF != 0 || base >= 0x10_0000 || base == 0 {
        return None;
    }
    Some((base >> 12) as u8)
}

/// Top of AP `idx`'s stack inside the area `[area, area + n_slots * STACK_BYTES)`. Index 0 is the BSP (it keeps the stack it has), so APs are 1.. and
/// index 1 gets the highest slot. `None` for the BSP, for `idx > n_slots`, or for an area that wraps.
pub fn stack_top(area: u64, n_slots: usize, idx: usize) -> Option<u64> {
    if idx == 0 || idx > n_slots {
        return None;
    }
    let total = (n_slots as u64).checked_mul(STACK_BYTES as u64)?;
    let end = area.checked_add(total)?;
    let slot = idx as u64 - 1;
    // PLANT (`plant_stack_overlap`): consecutive cores' stacks overlap by half a slot.
    let step = if cfg!(feature = "plant_stack_overlap") { (STACK_BYTES / 2) as u64 } else { STACK_BYTES as u64 };
    end.checked_sub(slot.checked_mul(step)?)
}

/// Do the stacks of two different AP indices share a byte? (Used by the tests and by the boot-time self-check.)
pub fn stacks_overlap(area: u64, n_slots: usize, a: usize, b: usize) -> bool {
    match (stack_top(area, n_slots, a), stack_top(area, n_slots, b)) {
        (Some(ta), Some(tb)) => {
            let (la, lb) = (ta.saturating_sub(STACK_BYTES as u64), tb.saturating_sub(STACK_BYTES as u64));
            a != b && la < tb && lb < ta
        }
        _ => false,
    }
}

/// The 16-bit trampoline is copied to `base` and assembled for that address; every absolute reference it makes is `base + offset`. These are the offsets
/// of the data words the BSP patches before the first SIPI (they sit after the code, 8-byte aligned).
pub const SLOT_CR3: usize = 0x300; // u32: physical address of the AP page-table root (below 4 GiB)
pub const SLOT_COUNTER: usize = 0x308; // u32: the next AP index to hand out (starts at 1) -- `lock xadd`
pub const SLOT_ENTRY: usize = 0x310; // u64: the 64-bit Rust entry the AP calls with its index
pub const SLOT_STACKTOP: usize = 0x318; // u64: top of AP index 1's stack
pub const SLOT_STEP: usize = 0x320; // u64: bytes between consecutive stacks
/// The whole page the trampoline occupies.
pub const TRAMP_PAGE: usize = 0x1000;
/// All slots lie inside the page and clear of the code (which is `< SLOT_CR3`).
pub const fn slots_inside_page() -> bool {
    SLOT_STEP + 8 <= TRAMP_PAGE && SLOT_CR3 >= 0x100
}
