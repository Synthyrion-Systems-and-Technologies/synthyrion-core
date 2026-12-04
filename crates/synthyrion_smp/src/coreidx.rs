// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The dense core index.** Per-core state (IPI counters, ticks, the kernel's current task, node maps) is indexed by a DENSE core index 0..n (0 = the BSP, then the APs in the order they came up),
//! never by an APIC id: an x2APIC id is 32 bits, and two cores can share their low 8 bits (ids 0x001 and 0x101), which collapses two cores into one slot of any 256-entry table.
//!
//! `core_index(ids, id)` is the one lookup: the position of `id` among the cores' reported ids. First-party, pure, host-tested.
//!
//! PLANT (`plant_smp_lowbits_index`, never shipped): the lookup compares only the low 8 bits, which is what the 256-entry tables used to do; the collision test goes RED.

/// The dense index of the core whose APIC id is `id`, among `ids` (`ids[0]` is the BSP). `None` when no core has that id. An id that appears twice in `ids` resolves to the first,
/// and [`ids_are_distinct`] tells the caller that is a configuration error.
pub fn core_index(ids: &[u32], id: u32) -> Option<usize> {
    if cfg!(feature = "plant_smp_lowbits_index") {
        ids.iter().position(|&x| x & 0xFF == id & 0xFF)
    } else {
        ids.iter().position(|&x| x == id)
    }
}

/// Are all the ids different (as full 32-bit values)?
pub fn ids_are_distinct(ids: &[u32]) -> bool {
    ids.iter().enumerate().all(|(i, a)| ids[i + 1..].iter().all(|b| a != b))
}
