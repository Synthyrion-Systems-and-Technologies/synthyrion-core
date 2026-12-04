// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! PER-TASK TRANSLATION ROOTS (F25c, ASIDs, unit U1). Until now the user layer kept ONE level-1/level-2 pair per core and swapped the level-2 entry of the 2 MiB user slot at every task switch,
//! flushing the whole TLB (`l2_set`). A task that has its OWN root (a level-1 table and the level-2 table under it) needs no swap and, with an ASID in TTBR0 (unit U2), no full flush.
//! This module is the pure part: given the shared map, derive a task's root. The derived tables are the shared tables EXCEPT the user slot, so nothing a task can reach grows: W^X, the device
//! window, the kernel image and the probe region are the same descriptors. Safe, no `alloc`, no indexing that can panic (`get`/`get_mut` only).
use crate::{table_desc, DescError};

/// Entries of a level-2 table (512 x 2 MiB).
pub const L2_ENTRIES: usize = 512;
/// Level-1 entries in use (T0SZ = 0: VA[31:30], four 1 GiB ranges).
pub const L1_ENTRIES: usize = 4;
/// The level-1 entry that covers the RAM map (1..2 GiB): the one that points at the level-2 table.
pub const RAM_L1_INDEX: usize = 1;

/// A task's level-2 table: the shared one with the entry of the user slot replaced by the task's own level-3 table descriptor. `None` when the slot is outside the table.
pub fn derive_task_l2(shared: &[u64; L2_ENTRIES], user_slot: usize, user_desc: u64) -> Option<[u64; L2_ENTRIES]> {
    let mut out = *shared;
    *out.get_mut(user_slot)? = user_desc;
    Some(out)
}

/// A task's level-1 table: the shared one with the RAM entry pointing at the task's own level-2 table (at physical address `task_l2_pa`, which must be 4 KiB aligned).
pub fn derive_task_l1(shared: &[u64; L1_ENTRIES], task_l2_pa: u64) -> Result<[u64; L1_ENTRIES], DescError> {
    let [e0, _, e2, e3] = *shared;
    Ok([e0, table_desc(task_l2_pa)?, e2, e3])
}

/// Do `a` and `b` differ at EXACTLY the index `only` and nowhere else? (An index outside the slices is `false`.) The self-check the boot image runs on every derived table.
pub fn differs_only_at(a: &[u64], b: &[u64], only: usize) -> bool {
    if a.len() != b.len() || a.get(only).is_none() {
        return false;
    }
    let mut diff_at_only = false;
    for (i, (x, y)) in a.iter().zip(b.iter()).enumerate() {
        if x != y {
            if i == only {
                diff_at_only = true;
            } else {
                return false;
            }
        }
    }
    diff_at_only
}
